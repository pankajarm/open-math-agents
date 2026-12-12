import OMAStatements.S_mo_275512
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_275512

namespace X186w3C

theorem split {fork : Bool} {X : Rep fork} (hX : IsIndecomposable X)
    (U W : ∀ i : Fin 3, Submodule ℂ (VertexSpace X.dim i))
    (hc : ∀ i, IsCompl (U i) (W i))
    (hU : ∀ e, ∀ v ∈ U (start fork e), X.arrow e v ∈ U (finish fork e))
    (hW : ∀ e, ∀ v ∈ W (start fork e), X.arrow e v ∈ W (finish fork e)) :
    (∀ i, U i = ⊥) ∨ (∀ i, W i = ⊥) := by
  let p : VertexHom X X := fun i => (U i).projection (W i) (hc i)
  have hp : ∀ i v, v ∈ U i → p i v = v := fun i v hv =>
    Submodule.projection_apply_of_mem_left _ hv
  have hq : ∀ i v, v ∈ W i → p i v = 0 := fun i v hv =>
    Submodule.projection_apply_of_mem_right _ hv
  have hdiff : difference X X p = 0 := by
    funext e
    apply LinearMap.ext
    intro v
    obtain ⟨u, w, huw, -⟩ := Submodule.existsUnique_add_of_isCompl (hc (start fork e)) v
    simp only [difference, LinearMap.sub_apply, LinearMap.comp_apply, Pi.zero_apply,
      LinearMap.zero_apply]
    rw [← huw]
    simp only [map_add, hp _ _ u.2, hq _ _ w.2, hp _ _ (hU e _ u.2), hq _ _ (hW e _ w.2)]
    simp
  have hidem : ∀ i, (p i).comp (p i) = p i := fun i =>
    (Submodule.isIdempotentElem_projection (hc i)).eq
  rcases hX.2 p hdiff hidem with h | h
  · left
    intro i
    rw [eq_bot_iff]
    intro v hv
    have := hp i v hv
    rw [h i] at this
    simp only [LinearMap.zero_apply] at this
    simp [← this]
  · right
    intro i
    rw [eq_bot_iff]
    intro v hv
    have := hq i v hv
    rw [h i] at this
    simpa using this

/-- arrow 0 of the chain -/
def arA (X : Rep false) : VertexSpace X.dim 0 →ₗ[ℂ] VertexSpace X.dim 1 := X.arrow 0
/-- arrow 1 of the chain -/
def arB (X : Rep false) : VertexSpace X.dim 1 →ₗ[ℂ] VertexSpace X.dim 2 := X.arrow 1

/-- dependent triple of submodules -/
def tri {X : Rep false} (S0 : Submodule ℂ (VertexSpace X.dim 0))
    (S1 : Submodule ℂ (VertexSpace X.dim 1)) (S2 : Submodule ℂ (VertexSpace X.dim 2)) :
    ∀ i : Fin 3, Submodule ℂ (VertexSpace X.dim i)
  | ⟨0, _⟩ => S0
  | ⟨1, _⟩ => S1
  | ⟨2, _⟩ => S2

theorem split3 {X : Rep false} (hX : IsIndecomposable X)
    (U0 W0 : Submodule ℂ (VertexSpace X.dim 0)) (U1 W1 : Submodule ℂ (VertexSpace X.dim 1))
    (U2 W2 : Submodule ℂ (VertexSpace X.dim 2))
    (h0 : IsCompl U0 W0) (h1 : IsCompl U1 W1) (h2 : IsCompl U2 W2)
    (ha : ∀ v ∈ U0, arA X v ∈ U1) (ha' : ∀ v ∈ W0, arA X v ∈ W1)
    (hb : ∀ v ∈ U1, arB X v ∈ U2) (hb' : ∀ v ∈ W1, arB X v ∈ W2) :
    (U0 = ⊥ ∧ U1 = ⊥ ∧ U2 = ⊥) ∨ (W0 = ⊥ ∧ W1 = ⊥ ∧ W2 = ⊥) := by
  have := split hX (tri U0 U1 U2) (tri W0 W1 W2)
    (fun i => match i with
      | ⟨0, _⟩ => h0
      | ⟨1, _⟩ => h1
      | ⟨2, _⟩ => h2)
    (fun e => match e with
      | ⟨0, _⟩ => ha
      | ⟨1, _⟩ => hb)
    (fun e => match e with
      | ⟨0, _⟩ => ha'
      | ⟨1, _⟩ => hb')
  rcases this with h | h
  · exact Or.inl ⟨h 0, h 1, h 2⟩
  · exact Or.inr ⟨h 0, h 1, h 2⟩


lemma dim_of_bot {n : ℕ} (S T : Submodule ℂ (Fin n → ℂ)) (h : IsCompl S T) (hT : T = ⊥) :
    n = Module.finrank ℂ S := by
  subst hT
  rw [eq_top_of_isCompl_bot h, finrank_top, Module.finrank_fin_fun]

lemma dim_zero {n : ℕ} (S T : Submodule ℂ (Fin n → ℂ)) (h : IsCompl S T) (hS : S = ⊥)
    (hT : T = ⊥) : n = 0 := by
  rw [dim_of_bot S T h hT, hS, finrank_bot]

lemma dim_line {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) (T : Submodule ℂ (Fin n → ℂ))
    (h : IsCompl (Submodule.span ℂ {v}) T) (hT : T = ⊥) : n = 1 := by
  rw [dim_of_bot _ T h hT, finrank_span_singleton hv]

lemma bij_dim {m n : ℕ} (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hf : Function.Bijective f) :
    m = n := by
  have := (LinearEquiv.ofBijective f hf).finrank_eq
  simpa using this

lemma inj_bij {m n : ℕ} (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hf : Function.Injective f)
    (h : m = n) : Function.Bijective f :=
  ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [h])).mp hf⟩

lemma isCompl_map {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (hf : Function.Bijective f) {S T : Submodule ℂ V} (h : IsCompl S T) :
    IsCompl (S.map f) (T.map f) := by
  constructor
  · rw [disjoint_iff, ← Submodule.map_inf _ hf.1, h.inf_eq_bot, Submodule.map_bot]
  · rw [codisjoint_iff, ← Submodule.map_sup, h.sup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf.2]

lemma line_ne {n : ℕ} (v : Fin n → ℂ) (hv : v ≠ 0) : Submodule.span ℂ {v} ≠ ⊥ := by
  rwa [Ne, Submodule.span_singleton_eq_bot]

lemma mem_line {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (v x : V) (hx : x ∈ Submodule.span ℂ {v}) :
    f x ∈ Submodule.span ℂ {f v} := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

lemma zero_line {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (v x : V) (hfv : f v = 0) (hx : x ∈ Submodule.span ℂ {v}) :
    f x = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul, hfv, smul_zero]

theorem classify (X : Rep false) (hX : IsIndecomposable X) :
    (X.dim 0 = 1 ∧ X.dim 1 = 0 ∧ X.dim 2 = 0) ∨
    (X.dim 0 = 0 ∧ X.dim 1 = 0 ∧ X.dim 2 = 1) ∨
    (X.dim 0 = 0 ∧ X.dim 1 = 1 ∧ X.dim 2 = 0) ∨
    (X.dim 0 = 1 ∧ X.dim 1 = 1 ∧ X.dim 2 = 0 ∧ Function.Bijective (arA X)) ∨
    (X.dim 0 = 0 ∧ X.dim 1 = 1 ∧ X.dim 2 = 1 ∧ Function.Bijective (arB X)) ∨
    (X.dim 0 = 1 ∧ X.dim 1 = 1 ∧ X.dim 2 = 1 ∧ Function.Bijective (arA X) ∧
      Function.Bijective (arB X)) := by
  by_cases hA : Function.Injective (arA X)
  swap
  · -- kernel of the first arrow splits off
    obtain ⟨v, hav, hv⟩ : ∃ v, arA X v = 0 ∧ v ≠ 0 := by
      rw [injective_iff_map_eq_zero] at hA
      push Not at hA
      exact hA
    obtain ⟨C, hC⟩ := (Submodule.span ℂ {v}).exists_isCompl
    rcases split3 hX (Submodule.span ℂ {v}) C ⊥ ⊤ ⊥ ⊤ hC isCompl_bot_top isCompl_bot_top
      (fun x hx => by rw [zero_line _ v x hav hx]; exact Submodule.zero_mem _)
      (fun _ _ => Submodule.mem_top)
      (fun x hx => by rw [(Submodule.mem_bot ℂ).mp hx, map_zero]; exact Submodule.zero_mem _)
      (fun _ _ => Submodule.mem_top) with h | h
    · exact absurd h.1 (line_ne v hv)
    · left
      exact ⟨dim_line v hv C hC h.1, dim_zero _ _ isCompl_bot_top rfl h.2.1,
        dim_zero _ _ isCompl_bot_top rfl h.2.2⟩
  by_cases hB : Function.Surjective (arB X)
  swap
  · obtain ⟨v, hv⟩ : ∃ v, v ∉ LinearMap.range (arB X) := by
      by_contra hcon
      push Not at hcon
      exact hB fun v => hcon v
    have hv0 : v ≠ 0 := fun h => hv (h ▸ Submodule.zero_mem _)
    have hdis : Disjoint (LinearMap.range (arB X)) (Submodule.span ℂ {v}) :=
      (Submodule.disjoint_span_singleton' hv0).mpr hv
    obtain ⟨C, hRC, hC⟩ := hdis.exists_isCompl
    rcases split3 hX ⊥ ⊤ ⊥ ⊤ (Submodule.span ℂ {v}) C isCompl_bot_top isCompl_bot_top hC.symm
      (fun x hx => by rw [(Submodule.mem_bot ℂ).mp hx, map_zero]; exact Submodule.zero_mem _)
      (fun _ _ => Submodule.mem_top)
      (fun x hx => by rw [(Submodule.mem_bot ℂ).mp hx, map_zero]; exact Submodule.zero_mem _)
      (fun x _ => hRC (LinearMap.mem_range_self _ x)) with h | h
    · exact absurd h.2.2 (line_ne v hv0)
    · right; left
      exact ⟨dim_zero _ _ isCompl_bot_top rfl h.1, dim_zero _ _ isCompl_bot_top rfl h.2.1,
        dim_line v hv0 C hC.symm h.2.2⟩
  by_cases hK : Function.Injective (arB X)
  swap
  · obtain ⟨v, hbv, hv⟩ : ∃ v, arB X v = 0 ∧ v ≠ 0 := by
      rw [injective_iff_map_eq_zero] at hK
      push Not at hK
      exact hK
    by_cases hI : ∃ w, arA X w ≠ 0 ∧ arB X (arA X w) = 0
    · obtain ⟨w, haw, hbaw⟩ := hI
      have hw : w ≠ 0 := fun h => haw (by rw [h, map_zero])
      obtain ⟨C0, hC0⟩ := (Submodule.span ℂ {w}).exists_isCompl
      have hdis : Disjoint (C0.map (arA X)) (Submodule.span ℂ {arA X w}) := by
        rw [Submodule.disjoint_span_singleton]
        intro hm
        obtain ⟨c, hc, hca⟩ := Submodule.mem_map.mp hm
        have hcw : c = w := hA hca
        subst hcw
        have := hC0.disjoint
        rw [Submodule.disjoint_def] at this
        rw [this c (Submodule.mem_span_singleton_self c) hc, map_zero]
      obtain ⟨C1, hC1le, hC1⟩ := hdis.exists_isCompl
      rcases split3 hX (Submodule.span ℂ {w}) C0 (Submodule.span ℂ {arA X w}) C1 ⊥ ⊤
        hC0 hC1.symm isCompl_bot_top
        (fun x hx => mem_line _ w x hx)
        (fun x hx => hC1le (Submodule.mem_map_of_mem hx))
        (fun x hx => by rw [zero_line _ _ x hbaw hx]; exact Submodule.zero_mem _)
        (fun _ _ => Submodule.mem_top) with h | h
      · exact absurd h.1 (line_ne w hw)
      · have d0 := dim_line w hw C0 hC0 h.1
        have d1 := dim_line _ haw C1 hC1.symm h.2.1
        right; right; right; left
        exact ⟨d0, d1, dim_zero _ _ isCompl_bot_top rfl h.2.2,
          inj_bij _ hA (by rw [d0, d1])⟩
    · push Not at hI
      have hdis : Disjoint (LinearMap.range (arA X)) (Submodule.span ℂ {v}) := by
        rw [Submodule.disjoint_span_singleton]
        rintro ⟨w, rfl⟩
        by_contra hne
        exact hI w hne hbv
      obtain ⟨C1, hC1le, hC1⟩ := hdis.exists_isCompl
      rcases split3 hX ⊥ ⊤ (Submodule.span ℂ {v}) C1 ⊥ ⊤ isCompl_bot_top hC1.symm
        isCompl_bot_top
        (fun x hx => by rw [(Submodule.mem_bot ℂ).mp hx, map_zero]; exact Submodule.zero_mem _)
        (fun x _ => hC1le (LinearMap.mem_range_self _ x))
        (fun x hx => by rw [zero_line _ _ x hbv hx]; exact Submodule.zero_mem _)
        (fun _ _ => Submodule.mem_top) with h | h
      · exact absurd h.2.1 (line_ne v hv)
      · right; right; left
        exact ⟨dim_zero _ _ isCompl_bot_top rfl h.1, dim_line v hv C1 hC1.symm h.2.1,
          dim_zero _ _ isCompl_bot_top rfl h.2.2⟩
  have hBb : Function.Bijective (arB X) := ⟨hK, hB⟩
  by_cases hS : Function.Surjective (arA X)
  swap
  · obtain ⟨v, hv⟩ : ∃ v, v ∉ LinearMap.range (arA X) := by
      by_contra hcon
      push Not at hcon
      exact hS fun v => hcon v
    have hv0 : v ≠ 0 := fun h => hv (h ▸ Submodule.zero_mem _)
    have hdis : Disjoint (LinearMap.range (arA X)) (Submodule.span ℂ {v}) :=
      (Submodule.disjoint_span_singleton' hv0).mpr hv
    obtain ⟨C1, hC1le, hC1⟩ := hdis.exists_isCompl
    rcases split3 hX ⊥ ⊤ (Submodule.span ℂ {v}) C1 ((Submodule.span ℂ {v}).map (arB X))
      (C1.map (arB X)) isCompl_bot_top hC1.symm (isCompl_map _ hBb hC1.symm)
      (fun x hx => by rw [(Submodule.mem_bot ℂ).mp hx, map_zero]; exact Submodule.zero_mem _)
      (fun x _ => hC1le (LinearMap.mem_range_self _ x))
      (fun x hx => Submodule.mem_map_of_mem hx)
      (fun x hx => Submodule.mem_map_of_mem hx) with h | h
    · exact absurd h.2.1 (line_ne v hv0)
    · have d1 := dim_line v hv0 C1 hC1.symm h.2.1
      right; right; right; right; left
      exact ⟨dim_zero _ _ isCompl_bot_top rfl h.1, d1, (bij_dim _ hBb).symm.trans d1, hBb⟩
  have hAb : Function.Bijective (arA X) := ⟨hA, hS⟩
  have e01 := bij_dim _ hAb
  have e12 := bij_dim _ hBb
  rcases Nat.eq_zero_or_pos (X.dim 0) with h0 | h0
  · exfalso
    obtain ⟨⟨i, hi3⟩, hi⟩ := hX.1
    match i, hi3, hi with
    | 0, _, hi => exact absurd hi (by change ¬ (0 < X.dim 0); omega)
    | 1, _, hi => exact absurd hi (by change ¬ (0 < X.dim 1); omega)
    | 2, _, hi => exact absurd hi (by change ¬ (0 < X.dim 2); omega)
  · let v : VertexSpace X.dim 0 := fun _ => 1
    have hv : v ≠ 0 := by
      intro h
      have := congrFun h ⟨0, h0⟩
      simp [v] at this
    obtain ⟨C0, hC0⟩ := (Submodule.span ℂ {v}).exists_isCompl
    rcases split3 hX (Submodule.span ℂ {v}) C0 ((Submodule.span ℂ {v}).map (arA X))
      (C0.map (arA X)) (((Submodule.span ℂ {v}).map (arA X)).map (arB X))
      ((C0.map (arA X)).map (arB X)) hC0 (isCompl_map _ hAb hC0)
      (isCompl_map _ hBb (isCompl_map _ hAb hC0))
      (fun x hx => Submodule.mem_map_of_mem hx)
      (fun x hx => Submodule.mem_map_of_mem hx)
      (fun x hx => Submodule.mem_map_of_mem hx)
      (fun x hx => Submodule.mem_map_of_mem hx) with h | h
    · exact absurd h.1 (line_ne v hv)
    · have d0 := dim_line v hv C0 hC0 h.1
      right; right; right; right; right
      exact ⟨d0, e01 ▸ d0, e12 ▸ e01 ▸ d0, hAb, hBb⟩


/-- difference as a linear map -/
def diffL {fork : Bool} (X Y : Rep fork) : VertexHom X Y →ₗ[ℂ] ArrowHom X Y where
  toFun := difference X Y
  map_add' f g := by
    funext e
    simp only [difference, Pi.add_apply, LinearMap.comp_add, LinearMap.add_comp]
    abel
  map_smul' c f := by
    funext e
    simp only [difference, Pi.smul_apply, LinearMap.comp_smul, LinearMap.smul_comp,
      RingHom.id_apply, smul_sub]

theorem rigid_le {fork : Bool} (X Y : Rep fork) (h : Function.Surjective (difference X Y)) :
    (∑ e : Fin 2, (X.dim (start fork e) * Y.dim (finish fork e) : ℤ)) ≤
      ∑ i : Fin 3, (X.dim i * Y.dim i : ℤ) := by
  have := LinearMap.finrank_le_finrank_of_surjective (f := diffL X Y) h
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at this
  simp only [Module.finrank_linearMap, Module.finrank_fin_fun] at this
  exact_mod_cast this

lemma triv_arrow {fork : Bool} (X Y : Rep fork) (e : Fin 2)
    (h : X.dim (start fork e) = 0 ∨ X.dim (finish fork e) = 0)
    (f : VertexSpace X.dim (start fork e) →ₗ[ℂ] VertexSpace Y.dim (finish fork e))
    (g : VertexSpace X.dim (start fork e) →ₗ[ℂ] VertexSpace Y.dim (finish fork e))
    (hY : Y.dim (finish fork e) = X.dim (finish fork e)) (v : VertexSpace X.dim (start fork e)) :
    f v = g v := by
  rcases h with h | h
  · have : v = 0 := funext fun j => absurd j.2 (by omega)
    rw [this, map_zero, map_zero]
  · funext j
    exact absurd j.2 (by omega)


lemma src0 {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W] (hn : n = 0)
    (f g : (Fin n → ℂ) →ₗ[ℂ] W) (v : Fin n → ℂ) : f v = g v := by
  have : v = 0 := funext fun j => absurd j.2 (by omega)
  rw [this, map_zero, map_zero]

lemma tgt0 {n : ℕ} (hn : n = 0) (x y : Fin n → ℂ) : x = y :=
  funext fun j => absurd j.2 (by omega)

lemma mk_iso (d : Fin 3 → ℕ) (a a' : (e : Fin 2) → VertexSpace d (start false e) →ₗ[ℂ]
      VertexSpace d (finish false e))
    (f0 : VertexSpace d 0 ≃ₗ[ℂ] VertexSpace d 0) (f1 : VertexSpace d 1 ≃ₗ[ℂ] VertexSpace d 1)
    (f2 : VertexSpace d 2 ≃ₗ[ℂ] VertexSpace d 2)
    (h0 : ∀ v, arA ⟨d, a'⟩ (f0 v) = f1 (arA ⟨d, a⟩ v))
    (h1 : ∀ v, arB ⟨d, a'⟩ (f1 v) = f2 (arB ⟨d, a⟩ v)) :
    IsIso ⟨d, a⟩ ⟨d, a'⟩ :=
  ⟨fun i => match i with
    | ⟨0, _⟩ => f0
    | ⟨1, _⟩ => f1
    | ⟨2, _⟩ => f2,
   fun e v => match e with
    | ⟨0, _⟩ => h0 v
    | ⟨1, _⟩ => h1 v⟩

theorem iso_same (X Y : Rep false) (hX : IsIndecomposable X) (hY : IsIndecomposable Y)
    (h : X.dim = Y.dim) : IsIso X Y := by
  have cX := classify X hX
  have cY := classify Y hY
  obtain ⟨d, a⟩ := X
  obtain ⟨d', a'⟩ := Y
  simp only at h
  subst h
  rcases cX with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2, hA⟩ |
    ⟨h0, h1, h2, hB⟩ | ⟨h0, h1, h2, hA, hB⟩
  · exact mk_iso d a a' (LinearEquiv.refl _ _) (LinearEquiv.refl _ _) (LinearEquiv.refl _ _)
      (fun v => tgt0 h1 _ _) (fun v => src0 h1 _ _ v)
  · exact mk_iso d a a' (LinearEquiv.refl _ _) (LinearEquiv.refl _ _) (LinearEquiv.refl _ _)
      (fun v => src0 h0 _ _ v) (fun v => src0 h1 _ _ v)
  · exact mk_iso d a a' (LinearEquiv.refl _ _) (LinearEquiv.refl _ _) (LinearEquiv.refl _ _)
      (fun v => src0 h0 _ _ v) (fun v => tgt0 h2 _ _)
  · have hA' : Function.Bijective (arA ⟨d, a'⟩) := by
      rcases cY with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, hA'⟩ |
        ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> (try dsimp only at *) <;> first | omega | exact hA'
    exact mk_iso d a a' (LinearEquiv.refl _ _)
      ((LinearEquiv.ofBijective _ hA).symm.trans (LinearEquiv.ofBijective _ hA'))
      (LinearEquiv.refl _ _)
      (fun v => by simp) (fun v => tgt0 h2 _ _)
  · have hB' : Function.Bijective (arB ⟨d, a'⟩) := by
      rcases cY with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ |
        ⟨_, _, _, hB'⟩ | ⟨_, _, _, _, _⟩ <;> (try dsimp only at *) <;> first | omega | exact hB'
    exact mk_iso d a a' (LinearEquiv.refl _ _) (LinearEquiv.refl _ _)
      ((LinearEquiv.ofBijective _ hB).symm.trans (LinearEquiv.ofBijective _ hB'))
      (fun v => src0 h0 _ _ v) (fun v => by simp)
  · obtain ⟨hA', hB'⟩ : Function.Bijective (arA ⟨d, a'⟩) ∧ Function.Bijective (arB ⟨d, a'⟩) := by
      rcases cY with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ |
        ⟨_, _, _, _⟩ | ⟨_, _, _, hA', hB'⟩ <;> (try dsimp only at *) <;> first | omega | exact ⟨hA', hB'⟩
    let f1 := (LinearEquiv.ofBijective _ hA).symm.trans (LinearEquiv.ofBijective _ hA')
    exact mk_iso d a a' (LinearEquiv.refl _ _) f1
      ((LinearEquiv.ofBijective _ hB).symm.trans (f1.trans (LinearEquiv.ofBijective _ hB')))
      (fun v => by simp [f1]) (fun v => by simp)


/-- the six interval dimension vectors -/
def iv : Fin 6 → Fin 3 → ℕ :=
  ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0], ![1, 1, 0], ![0, 1, 1], ![1, 1, 1]]

/-- dimension-level rigidity -/
def R (k l : Fin 6) : Prop :=
  ((iv k 0 : ℤ) * iv l 1 + (iv k 1 : ℤ) * iv l 2) ≤
    (iv k 0 : ℤ) * iv l 0 + (iv k 1 : ℤ) * iv l 1 + (iv k 2 : ℤ) * iv l 2

instance (k l : Fin 6) : Decidable (R k l) := by unfold R; infer_instance

/-- total dimension vector -/
def tv (a b c : Fin 6) (i : Fin 3) : ℤ := (iv a i : ℤ) + iv b i + iv c i

/-- the five tilting total dimension vectors -/
def tl : Fin 5 → Fin 3 → ℤ :=
  ![![2, 1, 2], ![3, 2, 1], ![1, 3, 2], ![1, 2, 3], ![2, 3, 1]]

/-- euler form on totals -/
def E (t u : Fin 3 → ℤ) : ℤ := t 0 * u 1 + t 1 * u 2 - (t 0 * u 0 + t 1 * u 1 + t 2 * u 2)

theorem tot : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → R a b → R b a → R a c → R c a →
    R b c → R c b → ∃ m : Fin 5, ∀ i : Fin 3, tv a b c i = tl m i := by
  decide

theorem fin_E : ∀ m m' : Fin 5, E (tl m) (tl m') ≠ 5 := by
  decide

lemma code (X : Rep false) (hX : IsIndecomposable X) : ∃ k : Fin 6, ∀ i, X.dim i = iv k i := by
  rcases classify X hX with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2, -⟩ |
    ⟨h0, h1, h2, -⟩ | ⟨h0, h1, h2, -, -⟩
  · exact ⟨0, fun i => by fin_cases i <;> simp [iv, h0, h1, h2]⟩
  · exact ⟨1, fun i => by fin_cases i <;> simp [iv, h0, h1, h2]⟩
  · exact ⟨2, fun i => by fin_cases i <;> simp [iv, h0, h1, h2]⟩
  · exact ⟨3, fun i => by fin_cases i <;> simp [iv, h0, h1, h2]⟩
  · exact ⟨4, fun i => by fin_cases i <;> simp [iv, h0, h1, h2]⟩
  · exact ⟨5, fun i => by fin_cases i <;> simp [iv, h0, h1, h2]⟩

lemma total (T : BasicTilting false) : ∃ m : Fin 5,
    ∀ i, (∑ j : Fin 3, ((T.part j).dim i : ℤ)) = tl m i := by
  have hk : ∀ j, ∃ k : Fin 6, ∀ i, (T.part j).dim i = iv k i := fun j =>
    code (T.part j) (T.indecomposable j)
  choose k hk using hk
  have hne : ∀ j j', j ≠ j' → k j ≠ k j' := by
    intro j j' hjj' hkk
    apply T.distinct j j' hjj'
    apply iso_same _ _ (T.indecomposable j) (T.indecomposable j')
    funext i
    rw [hk, hk, hkk]
  have hR : ∀ j j', R (k j) (k j') := by
    intro j j'
    have := rigid_le (T.part j) (T.part j') (T.rigid j j')
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, hk] at this
    unfold R
    simpa [start, finish] using this
  obtain ⟨m, hm⟩ := tot (k 0) (k 1) (k 2) (hne 0 1 (by decide)) (hne 0 2 (by decide))
    (hne 1 2 (by decide)) (hR 0 1) (hR 1 0) (hR 0 2) (hR 2 0) (hR 1 2) (hR 2 1)
  refine ⟨m, fun i => ?_⟩
  rw [← hm i]
  simp [Fin.sum_univ_three, hk, tv]

theorem part2 : ∀ T U : BasicTilting false, euler T U ≠ 5 := by
  intro T U
  obtain ⟨m, hm⟩ := total T
  obtain ⟨m', hm'⟩ := total U
  have := fin_E m m'
  unfold euler
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, hm, hm']
  unfold E at this
  simpa [start, finish] using this


/-- thin arrow -/
def thinA (m n : ℕ) : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v := fun _ => if h : 0 < m then v ⟨0, h⟩ else 0
  map_add' v w := by
    funext j
    by_cases h : 0 < m <;> simp [h]
  map_smul' c v := by
    funext j
    by_cases h : 0 < m <;> simp [h]

/-- thin representation of the fork -/
def thin (d : Fin 3 → ℕ) : Rep true := ⟨d, fun _ => thinA _ _⟩

lemma thinA_one (v : Fin 1 → ℂ) : thinA 1 1 v = v := by
  funext j
  have : j = 0 := Subsingleton.elim _ _
  subst this
  simp [thinA]

lemma thinA_ne (m n : ℕ) (hm : m = 1) (hn : n = 1) : thinA m n ≠ 0 := by
  subst hm hn
  intro h
  have := congrArg (fun f : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) => f (fun _ => 1) 0) h
  simp [thinA_one] at this

lemma comp_T (m n : ℕ) {W : Type} [AddCommGroup W] [Module ℂ W] (hn : n ≤ 1)
    (hm : n = 1 → m = 1) (g : W →ₗ[ℂ] (Fin n → ℂ)) :
    (thinA m n).comp ((thinA n m).comp g) = g := by
  apply LinearMap.ext
  intro w
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · funext j; exact j.elim0
  · obtain rfl := hm rfl
    simp [thinA_one]

lemma idem_thin (m : ℕ) (hm : m ≤ 1) (g : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (hg : g.comp g = g) : g = 0 ∨ g = LinearMap.id := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · left
    apply LinearMap.ext
    intro v
    funext j
    exact j.elim0
  · set c := g (fun _ => 1) 0 with hc
    have hgv : ∀ v : Fin 1 → ℂ, g v = c • v := by
      intro v
      have hv : v = v 0 • (fun _ => (1 : ℂ)) := by
        funext j
        have : j = 0 := Subsingleton.elim _ _
        subst this
        simp
      rw [hv, map_smul]
      funext j
      have : j = 0 := Subsingleton.elim _ _
      subst this
      simp [hc, mul_comm]
    have hcc : c * c = c := by
      have := congrArg (fun f : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) => f (fun _ => 1) 0) hg
      simp only [LinearMap.comp_apply] at this
      rw [hgv (g _), hgv] at this
      simpa using this
    have : c = 0 ∨ c = 1 := by
      have : c * (c - 1) = 0 := by rw [mul_sub, hcc]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases this with h | h
    · left
      apply LinearMap.ext
      intro v
      rw [hgv, h, zero_smul]
      rfl
    · right
      apply LinearMap.ext
      intro v
      rw [hgv, h, one_smul]
      rfl

lemma zero_ne_id (m : ℕ) (hm : m = 1) :
    (0 : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)) ≠ LinearMap.id := by
  subst hm
  intro h
  have := congrArg (fun f : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) => f (fun _ => 1) 0) h
  simp at this

lemma both_of_zero (m : ℕ) (hm : m = 0) (g : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    g = 0 ∧ g = LinearMap.id := by
  subst hm
  constructor <;> (apply LinearMap.ext; intro v; funext j; exact j.elim0)

theorem indec_thin (d : Fin 3 → ℕ) (hd : ∀ i, d i ≤ 1) (hpos : ∃ i, 0 < d i)
    (hc : d 0 = 1 → d 2 = 1 → d 1 = 1) : IsIndecomposable (thin d) := by
  refine ⟨hpos, fun f hdiff hidem => ?_⟩
  have hv : ∀ i, f i = 0 ∨ f i = LinearMap.id := fun i => idem_thin _ (hd i) _ (hidem i)
  have hz : ∀ i, d i = 0 → f i = 0 ∧ f i = LinearMap.id := fun i h => both_of_zero _ h _
  have hx : ∀ i, d i = 1 → ¬ (f i = 0 ∧ f i = LinearMap.id) := fun i h ⟨h1, h2⟩ =>
    zero_ne_id _ h (h1 ▸ h2)
  have edge : ∀ e : Fin 2, d (start true e) = 1 → d (finish true e) = 1 →
      ¬ (f (start true e) = 0 ∧ f (finish true e) = LinearMap.id) ∧
      ¬ (f (start true e) = LinearMap.id ∧ f (finish true e) = 0) := by
    intro e hs hf
    have hp : ∀ v, (thin d).arrow e (f (start true e) v) -
        f (finish true e) ((thin d).arrow e v) = 0 := fun v => by
      have := LinearMap.congr_fun (congrFun hdiff e) v
      exact this
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : ∀ v, f (start true e) v = 0 := fun v => by rw [h1]; rfl
      have h2' : ∀ w, f (finish true e) w = w := fun w => by rw [h2]; rfl
      apply thinA_ne _ _ hs hf
      apply LinearMap.ext
      intro v
      have := hp v
      erw [h1', h2', map_zero, zero_sub, neg_eq_zero] at this
      exact this
    · rintro ⟨h1, h2⟩
      have h1' : ∀ v, f (start true e) v = v := fun v => by rw [h1]; rfl
      have h2' : ∀ w, f (finish true e) w = 0 := fun w => by rw [h2]; rfl
      apply thinA_ne _ _ hs hf
      apply LinearMap.ext
      intro v
      have := hp v
      erw [h1', h2', sub_zero] at this
      exact this
  have e0 : d 0 = 1 → d 1 = 1 → ¬ (f 0 = 0 ∧ f 1 = LinearMap.id) ∧
      ¬ (f 0 = LinearMap.id ∧ f 1 = 0) := edge 0
  have e1 : d 2 = 1 → d 1 = 1 → ¬ (f 2 = 0 ∧ f 1 = LinearMap.id) ∧
      ¬ (f 2 = LinearMap.id ∧ f 1 = 0) := edge 1
  suffices h : (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0) ∨
      (f 0 = LinearMap.id ∧ f 1 = LinearMap.id ∧ f 2 = LinearMap.id) by
    rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left; intro i; fin_cases i <;> assumption
    · right; intro i; fin_cases i <;> assumption
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd 1) with b1 | b1
  · -- middle vertex is zero
    have z1 := hz 1 b1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd 0) with b0 | b0
    · have z0 := hz 0 b0
      rcases hv 2 with h2 | h2
      · exact Or.inl ⟨z0.1, z1.1, h2⟩
      · exact Or.inr ⟨z0.2, z1.2, h2⟩
    · have b2 : d 2 = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd 2) with b2 | b2
        · exact b2
        · exact absurd (hc b0 b2) (by omega)
      have z2 := hz 2 b2
      rcases hv 0 with h0 | h0
      · exact Or.inl ⟨h0, z1.1, z2.1⟩
      · exact Or.inr ⟨h0, z1.2, z2.2⟩
  · have L0 : f 1 = 0 → f 0 = 0 := fun h1 => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd 0) with b0 | b0
      · exact (hz 0 b0).1
      · rcases hv 0 with h | h
        · exact h
        · exact absurd ⟨h, h1⟩ (e0 b0 b1).2
    have I0 : f 1 = LinearMap.id → f 0 = LinearMap.id := fun h1 => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd 0) with b0 | b0
      · exact (hz 0 b0).2
      · rcases hv 0 with h | h
        · exact absurd ⟨h, h1⟩ (e0 b0 b1).1
        · exact h
    have L2 : f 1 = 0 → f 2 = 0 := fun h1 => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd 2) with b2 | b2
      · exact (hz 2 b2).1
      · rcases hv 2 with h | h
        · exact h
        · exact absurd ⟨h, h1⟩ (e1 b2 b1).2
    have I2 : f 1 = LinearMap.id → f 2 = LinearMap.id := fun h1 => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd 2) with b2 | b2
      · exact (hz 2 b2).2
      · rcases hv 2 with h | h
        · exact absurd ⟨h, h1⟩ (e1 b2 b1).1
        · exact h
    rcases hv 1 with h1 | h1
    · exact Or.inl ⟨L0 h1, h1, L2 h1⟩
    · exact Or.inr ⟨I0 h1, h1, I2 h1⟩


/-- build a vertex hom from components -/
def vh (X Y : Rep true) (f0 : VertexSpace X.dim 0 →ₗ[ℂ] VertexSpace Y.dim 0)
    (f1 : VertexSpace X.dim 1 →ₗ[ℂ] VertexSpace Y.dim 1)
    (f2 : VertexSpace X.dim 2 →ₗ[ℂ] VertexSpace Y.dim 2) : VertexHom X Y
  | ⟨0, _⟩ => f0
  | ⟨1, _⟩ => f1
  | ⟨2, _⟩ => f2

lemma thin_tgt0 (m n : ℕ) (hn : n = 0) (v : Fin m → ℂ) : thinA m n v = 0 :=
  funext fun j => absurd j.2 (by omega)

lemma thin_rt (m n : ℕ) (hm : m = 1) (hn : n = 1) (v : Fin m → ℂ) :
    thinA n m (thinA m n v) = v := by
  subst hm hn
  simp [thinA_one]

theorem rigT (dX dY : Fin 3 → ℕ) (hY : ∀ i, dY i ≤ 1) (hY1 : dY 1 = 1 → dY 0 = 1 ∧ dY 2 = 1) :
    Function.Surjective (difference (thin dX) (thin dY)) := by
  intro g
  refine ⟨vh _ _ ((thinA (dY 1) (dY 0)).comp (g 0)) 0 ((thinA (dY 1) (dY 2)).comp (g 1)), ?_⟩
  funext e
  apply LinearMap.ext
  intro v
  match e with
  | ⟨0, _⟩ =>
    show thinA (dY 0) (dY 1) (thinA (dY 1) (dY 0) (g 0 v)) - 0 = g 0 v
    rw [sub_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hY 1) with h | h
    · exact funext fun j => absurd j.2 (by omega)
    · exact thin_rt _ _ h (hY1 h).1 _
  | ⟨1, _⟩ =>
    show thinA (dY 2) (dY 1) (thinA (dY 1) (dY 2) (g 1 v)) - 0 = g 1 v
    rw [sub_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hY 1) with h | h
    · exact funext fun j => absurd j.2 (by omega)
    · exact thin_rt _ _ h (hY1 h).2 _

theorem rigU (dX dY : Fin 3 → ℕ) (hX : ∀ i, dX i ≤ 1) (hX0 : dX 0 = 1 → dX 1 = 1 ∧ dX 2 = 0)
    (hX2 : dX 2 = 1 → dX 1 = 1 ∧ dX 0 = 0) :
    Function.Surjective (difference (thin dX) (thin dY)) := by
  intro g
  let g0 : (Fin (dX 0) → ℂ) →ₗ[ℂ] (Fin (dY 1) → ℂ) := g 0
  let g1 : (Fin (dX 2) → ℂ) →ₗ[ℂ] (Fin (dY 1) → ℂ) := g 1
  refine ⟨vh _ _ 0 (-(g0.comp (thinA (dX 1) (dX 0)) + g1.comp (thinA (dX 1) (dX 2)))) 0,
    ?_⟩
  funext e
  match e with
  | ⟨0, _⟩ =>
    apply LinearMap.ext
    intro (v : Fin (dX 0) → ℂ)
    show thinA (dY 0) (dY 1) 0 - -(g0 (thinA (dX 1) (dX 0) (thinA (dX 0) (dX 1) v)) +
      g1 (thinA (dX 1) (dX 2) (thinA (dX 0) (dX 1) v))) = g0 v
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hX 0) with h | h
    · have hv : v = 0 := funext fun j => absurd j.2 (by omega)
      subst hv
      simp
    · obtain ⟨h1, h2⟩ := hX0 h
      rw [thin_rt _ _ h h1, thin_tgt0 _ _ h2]
      simp
  | ⟨1, _⟩ =>
    apply LinearMap.ext
    intro (v : Fin (dX 2) → ℂ)
    show thinA (dY 2) (dY 1) 0 - -(g0 (thinA (dX 1) (dX 0) (thinA (dX 2) (dX 1) v)) +
      g1 (thinA (dX 1) (dX 2) (thinA (dX 2) (dX 1) v))) = g1 v
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hX 2) with h | h
    · have hv : v = 0 := funext fun j => absurd j.2 (by omega)
      subst hv
      simp
    · obtain ⟨h1, h0⟩ := hX2 h
      rw [thin_rt _ _ h h1, thin_tgt0 _ _ h0]
      simp

theorem not_iso {fork : Bool} (X Y : Rep fork) (i : Fin 3) (h : X.dim i ≠ Y.dim i) :
    ¬ IsIso X Y := by
  rintro ⟨f, -⟩
  apply h
  have := (f i).finrank_eq
  simpa using this


lemma not_iso_thin (d d' : Fin 3 → ℕ) (h : d ≠ d') : ¬ IsIso (thin d) (thin d') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact not_iso (thin d) (thin d') i hi

/-- tilting module T on the fork -/
def tiltT : BasicTilting true where
  part := ![thin ![1, 0, 0], thin ![1, 1, 1], thin ![0, 0, 1]]
  indecomposable := by
    intro i
    fin_cases i
    · exact indec_thin _ (by decide) ⟨0, by decide⟩ (by decide)
    · exact indec_thin _ (by decide) ⟨0, by decide⟩ (by decide)
    · exact indec_thin _ (by decide) ⟨2, by decide⟩ (by decide)
  distinct := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact not_iso_thin _ _ (by decide)
  rigid := by
    intro i j
    fin_cases i <;> fin_cases j <;> exact rigT _ _ (by decide) (by decide)

/-- tilting module U on the fork -/
def tiltU : BasicTilting true where
  part := ![thin ![1, 1, 0], thin ![0, 1, 0], thin ![0, 1, 1]]
  indecomposable := by
    intro i
    fin_cases i
    · exact indec_thin _ (by decide) ⟨0, by decide⟩ (by decide)
    · exact indec_thin _ (by decide) ⟨1, by decide⟩ (by decide)
    · exact indec_thin _ (by decide) ⟨1, by decide⟩ (by decide)
  distinct := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | exact not_iso_thin _ _ (by decide)
  rigid := by
    intro i j
    fin_cases i <;> fin_cases j <;> exact rigU _ _ (by decide) (by decide) (by decide)

theorem part1 : ∃ T U : BasicTilting true, euler T U = 5 := by
  refine ⟨tiltT, tiltU, ?_⟩
  unfold euler
  simp [Fin.sum_univ_two, Fin.sum_univ_three, tiltT, tiltU, thin, start, finish]

end X186w3C

theorem OMA.solution : type_of% @OMA.S_mo_275512.main := by
  refine ⟨X186w3C.part1, X186w3C.part2, ?_⟩
  rintro ⟨φ, -, hφ⟩
  obtain ⟨T, U, h⟩ := X186w3C.part1
  exact X186w3C.part2 (φ T) (φ U) ((hφ T U).trans h)

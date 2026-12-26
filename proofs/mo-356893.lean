import OMAStatements.S_mo_356893

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite
  OMA.S_mo_356893

namespace OMA.S_mo_356893_Proof

/-! ### Elementary `ZMod 2` and `SSet` helpers -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_fun_add_self (f : ℕ → ZMod 2) : f + f = 0 := by
  funext t
  exact zmod2_add_self (f t)

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rw [← add_zero a, ← zmod2_add_self b, ← add_assoc, h, zero_add]

private lemma zmod2_cancel5 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ZMod 2) :
    (x1 + x2 + x3 + x7) + (x1 + x4 + x5 + x8) + (x2 + x4 + x6 + x9) +
      (x3 + x5 + x6 + x10) + (x7 + x8 + x9 + x10) = 0 := by
  have h : (x1 + x2 + x3 + x7) + (x1 + x4 + x5 + x8) + (x2 + x4 + x6 + x9) +
      (x3 + x5 + x6 + x10) + (x7 + x8 + x9 + x10) =
      2 * (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10) := by ring
  rw [h]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma sset_hom_ext {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : ∀ (q : SimplexCategoryᵒᵖ) (x : X.obj q), f.app q x = g.app q x) : f = g := by
  apply SSet.hom_ext
  intro q
  exact TypeCat.Hom.ext (TypeCat.Fun.ext (funext (h q)))

private lemma lift_app_fst {T X Y : SSet.{u}} (f : T ⟶ X) (g : T ⟶ Y)
    (q : SimplexCategoryᵒᵖ) (x : T.obj q) :
    ((lift f g).app q x).1 = f.app q x :=
  congrArg (fun φ : T ⟶ X => φ.app q x) (lift_fst f g)

private lemma lift_app_snd {T X Y : SSet.{u}} (f : T ⟶ X) (g : T ⟶ Y)
    (q : SimplexCategoryᵒᵖ) (x : T.obj q) :
    ((lift f g).app q x).2 = g.app q x :=
  congrArg (fun φ : T ⟶ Y => φ.app q x) (lift_snd f g)

private lemma lift_app {T X Y : SSet.{u}} (f : T ⟶ X) (g : T ⟶ Y)
    (q : SimplexCategoryᵒᵖ) (x : T.obj q) :
    (lift f g).app q x = (f.app q x, g.app q x) :=
  Prod.ext (lift_app_fst f g q x) (lift_app_snd f g q x)

private lemma slice_app {X K : SSet.{u}} (v : K _⦋0⦌) (q : SimplexCategoryᵒᵖ) (x : X.obj q) :
    (slice X v).app q x = (x, (SSet.const v : X ⟶ K).app q x) :=
  lift_app (𝟙 X) (SSet.const v) q x

private lemma const_pt_app {X : SSet.{u}} (a : Fin 2) (q : SimplexCategoryᵒᵖ) (x : X.obj q) :
    (SSet.const (pt a) : X ⟶ Δ[1]).app q x = stdSimplex.const 1 a q := by
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  ext i
  rfl

private lemma objEquiv_const_apply (n : ℕ) (a : Fin (n + 1)) (q : SimplexCategoryᵒᵖ)
    (i : Fin (q.unop.len + 1)) :
    (stdSimplex.objEquiv.{u} (stdSimplex.const n a q)).toOrderHom i = a :=
  rfl

private lemma objEquiv_const_eq (n : ℕ) (a : Fin (n + 1)) (q : SimplexCategoryᵒᵖ) :
    stdSimplex.objEquiv.{u} (stdSimplex.const n a q) = q.unop.const ⦋n⦌ a := by
  apply SimplexCategory.Hom.ext
  ext i
  rfl

private lemma objEquiv_map_apply {n : ℕ} {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q')
    (x : (Δ[n] : SSet.{u}).obj q) (i : Fin (q'.unop.len + 1)) :
    (stdSimplex.objEquiv (Δ[n].map θ x)).toOrderHom i =
      (stdSimplex.objEquiv x).toOrderHom (θ.unop.toOrderHom i) := by
  rw [stdSimplex.map_apply, Equiv.apply_symm_apply, SimplexCategory.comp_toOrderHom]
  rfl

private lemma simplex_comp_mk {a b c : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (β : Fin (b + 1) →o Fin (c + 1)) :
    f ≫ SimplexCategory.Hom.mk β = SimplexCategory.Hom.mk (β.comp f.toOrderHom) := by
  apply SimplexCategory.Hom.ext
  ext x
  rfl

private lemma stdSimplex_δ_objMk {m n : ℕ} (i : Fin (n + 2))
    (β : Fin (m + 1) →o Fin (n + 1)) :
    (stdSimplex.{u}.δ i).app (op ⦋m⦌) (stdSimplex.objMk β) =
      stdSimplex.objMk ((Fin.succAboveOrderEmb i).toOrderHom.comp β) := by
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  ext x
  rfl

private lemma stdSimplex_map_objMk {m' m n : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (β : Fin (m + 1) →o Fin (n + 1)) :
    (Δ[n] : SSet.{u}).map θ.op (stdSimplex.objMk β) =
      stdSimplex.objMk (β.comp θ.toOrderHom) := by
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  ext x
  rfl

/-! ### Pushforward along morphisms in `Fin_*` on `ℕ → ZMod 2` -/

private def push {m n : FinStar.{u}} (α : m ⟶ n) (v : ℕ → ZMod 2) (t : ℕ) : ZMod 2 :=
  if ht : t < n.card then
    ∑ x : Fin m.card, if α.1 x.succ = (⟨t, ht⟩ : Fin n.card).succ then v x.val else 0
  else 0

private lemma push_zero {m n : FinStar.{u}} (α : m ⟶ n) : push α 0 = 0 := by
  funext t
  dsimp [push]
  split_ifs <;> simp

private lemma push_add {m n : FinStar.{u}} (α : m ⟶ n) (v w : ℕ → ZMod 2) :
    push α (v + w) = push α v + push α w := by
  funext t
  simp only [push, Pi.add_apply]
  split_ifs with ht
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  · simp

private lemma push_supp {m n : FinStar.{u}} (α : m ⟶ n) (v : ℕ → ZMod 2)
    (t : ℕ) (ht : n.card ≤ t) : push α v t = 0 := by
  simp [push, not_lt.mpr ht]

private lemma push_id_of_supp {m : FinStar.{u}} (v : ℕ → ZMod 2)
    (hv : ∀ t, m.card ≤ t → v t = 0) : push (𝟙 m) v = v := by
  funext t
  by_cases ht : t < m.card
  · simp only [push, dif_pos ht]
    change (∑ x : Fin m.card, if x.succ = (⟨t, ht⟩ : Fin m.card).succ then v x.val else 0) = v t
    rw [Finset.sum_eq_single ⟨t, ht⟩]
    · simp
    · intro b _ hb
      have hne : b.succ ≠ (⟨t, ht⟩ : Fin m.card).succ := fun h => hb (Fin.succ_inj.mp h)
      rw [if_neg (fun h => hne h)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [push, dif_neg ht]
    exact (hv t (not_lt.mp ht)).symm

private lemma push_comp {m n p : FinStar.{u}} (α : m ⟶ n) (β : n ⟶ p) (v : ℕ → ZMod 2) :
    push (α ≫ β) v = push β (push α v) := by
  funext t
  by_cases ht : t < p.card
  · simp only [push, dif_pos ht]
    have hstep : ∀ y : Fin n.card,
        (if β.1 y.succ = (⟨t, ht⟩ : Fin p.card).succ then
          if hy : y.val < n.card then
            ∑ x : Fin m.card, if α.1 x.succ = (⟨y.val, hy⟩ : Fin n.card).succ then v x.val else 0
          else 0
        else 0) =
        ∑ x : Fin m.card,
          if β.1 y.succ = (⟨t, ht⟩ : Fin p.card).succ ∧ α.1 x.succ = y.succ then v x.val else 0 := by
      intro y
      rw [dif_pos y.isLt]
      by_cases hb : β.1 y.succ = (⟨t, ht⟩ : Fin p.card).succ
      · simp only [hb, if_true, true_and]
      · simp only [hb, if_false, false_and, Finset.sum_const_zero]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    change (if β.1 (α.1 x.succ) = (⟨t, ht⟩ : Fin p.card).succ then v x.val else 0) = _
    by_cases h0 : α.1 x.succ = 0
    · have hb0 : β.1 (α.1 x.succ) = 0 := by rw [h0, β.2]
      have hne : β.1 (α.1 x.succ) ≠ (⟨t, ht⟩ : Fin p.card).succ := by
        rw [hb0]
        exact (Fin.succ_ne_zero _).symm
      rw [if_neg hne]
      symm
      apply Finset.sum_eq_zero
      intro y _
      have hyne : α.1 x.succ ≠ y.succ := by
        rw [h0]
        exact (Fin.succ_ne_zero y).symm
      simp [hyne]
    · let y₀ : Fin n.card := (α.1 x.succ).pred h0
      have hy₀ : y₀.succ = α.1 x.succ := Fin.succ_pred _ h0
      have hinner : ∀ y : Fin n.card,
          (if β.1 y.succ = (⟨t, ht⟩ : Fin p.card).succ ∧ α.1 x.succ = y.succ then v x.val else 0) =
          (if y = y₀ then
            (if β.1 (α.1 x.succ) = (⟨t, ht⟩ : Fin p.card).succ then v x.val else 0)
          else 0) := by
        intro y
        by_cases hy : y = y₀
        · subst hy
          simp [hy₀]
        · have hne : α.1 x.succ ≠ y.succ := by
            rw [← hy₀]
            intro heq
            exact hy (Fin.succ_injective _ heq).symm
          simp [hy, hne]
      simp_rw [hinner]
      simp
  · simp only [push, dif_neg ht]

private lemma push_rho (n : ℕ) (i : Fin n) (v : ℕ → ZMod 2) :
    push (FinStar.rho.{u} n i) v 0 = v i.val := by
  have h0 : 0 < (⟨1⟩ : FinStar.{u}).card := Nat.zero_lt_one
  simp only [push, dif_pos h0]
  have h1 : (⟨0, h0⟩ : Fin 1).succ = (1 : Fin 2) := rfl
  have hterm : ∀ x : Fin n,
      (if (FinStar.rho.{u} n i).1 x.succ = (⟨0, h0⟩ : Fin 1).succ then v x.val else 0) =
      if x = i then v x.val else 0 := by
    intro x
    rw [h1]
    dsimp [FinStar.rho]
    by_cases hx : x = i
    · subst hx
      simp
    · have hx' : x.succ ≠ i.succ := fun h => hx (Fin.succ_injective _ h)
      simp [hx, hx']
  simp_rw [hterm]
  simp

private def mul2 : (⟨2⟩ : FinStar.{u}) ⟶ ⟨1⟩ :=
  ⟨fun j => if j = 0 then 0 else 1, by simp⟩

private lemma push_mul2 (v : ℕ → ZMod 2) : push mul2.{u} v 0 = v 0 + v 1 := by
  have h0 : 0 < (⟨1⟩ : FinStar.{u}).card := Nat.zero_lt_one
  simp only [push, dif_pos h0]
  have hterm : ∀ x : Fin 2,
      (if mul2.{u}.1 x.succ = (⟨0, h0⟩ : Fin 1).succ then v x.val else 0) = v x.val := by
    intro x
    have hx : x.succ ≠ 0 := Fin.succ_ne_zero x
    have h1 : (⟨0, h0⟩ : Fin 1).succ = (1 : Fin 2) := rfl
    simp [mul2, hx, h1]
  simp_rw [hterm]
  rw [Fin.sum_univ_two]
  rfl

/-! ### Constant simplices in `NFin` and `mk₁` helpers -/

private def constNFin (n : ℕ) (q : SimplexCategoryᵒᵖ) : NFin.{u}.obj q :=
  NFin.{u}.map (q.unop.const ⦋0⦌ 0).op (NFin.vertex n)

private lemma nfin_map_map {d d' : ℕ} (f : ⦋d⦌ ⟶ ⦋d'⦌) (φ : NFin.{u} _⦋d'⦌)
    {k l : Fin (d + 1)} (hkl : k ≤ l) :
    (NFin.{u}.map f.op φ).map (homOfLE hkl) = φ.map (homOfLE (f.toOrderHom.monotone hkl)) :=
  congrArg φ.map (Subsingleton.elim _ _)

private lemma push_constNFin {n m : ℕ} {φ : ComposableArrows FinStar.{u} m}
    (hφ : φ = constNFin n (op ⦋m⦌)) {d e : Fin (m + 1)} (hde : d ≤ e)
    (v : ℕ → ZMod 2) (hv : ∀ t, (φ.obj d).card ≤ t → v t = 0) :
    push (φ.map (homOfLE hde)) v = v := by
  subst hφ
  exact push_id_of_supp v hv

private lemma push_mk₁_map {m n : FinStar.{u}} (g : m ⟶ n) {a b : Fin 2} (hab : a ≤ b)
    (v : ℕ → ZMod 2) :
    (a = 0 → b = 0 → (∀ t, m.card ≤ t → v t = 0) →
      push ((ComposableArrows.mk₁ g).map (homOfLE hab)) v = v) ∧
    (a = 1 → b = 1 → (∀ t, n.card ≤ t → v t = 0) →
      push ((ComposableArrows.mk₁ g).map (homOfLE hab)) v = v) ∧
    (a = 0 → b = 1 →
      push ((ComposableArrows.mk₁ g).map (homOfLE hab)) v = push g v) := by
  fin_cases a <;> fin_cases b
  · exact ⟨fun _ _ hv => push_id_of_supp v hv, fun h => by simp at h, fun _ h => by simp at h⟩
  · exact ⟨fun _ h => by simp at h, fun h => by simp at h, fun _ _ => rfl⟩
  · exact absurd hab (by decide)
  · exact ⟨fun h => by simp at h, fun _ _ hv => push_id_of_supp v hv, fun h => by simp at h⟩

private lemma nfin_map_const0_mk₁ {n₁ n₂ : ℕ} (g : (⟨n₁⟩ : FinStar.{u}) ⟶ ⟨n₂⟩)
    (q : SimplexCategoryᵒᵖ) :
    NFin.{u}.map (q.unop.const ⦋1⦌ 0).op (ComposableArrows.mk₁ g) = constNFin n₁ q := by
  refine ComposableArrows.ext (fun _ => rfl) (fun i hi => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private lemma nfin_map_const1_mk₁ {n₁ n₂ : ℕ} (g : (⟨n₁⟩ : FinStar.{u}) ⟶ ⟨n₂⟩)
    (q : SimplexCategoryᵒᵖ) :
    NFin.{u}.map (q.unop.const ⦋1⦌ 1).op (ComposableArrows.mk₁ g) = constNFin n₂ q := by
  refine ComposableArrows.ext (fun _ => rfl) (fun i hi => ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-! ### The total simplicial set `Vtensor` of twisted `ZMod 2` 2-cocycles -/

private structure VSimplex (m : ℕ) : Type u where
  φ : ComposableArrows FinStar.{u} m
  c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℕ → ZMod 2
  c_deg : ∀ i j k, ¬(i < j ∧ j < k) → c i j k = 0
  c_supp : ∀ i j k t, (φ.obj k).card ≤ t → c i j k t = 0
  cocycle : ∀ (i j k l : Fin (m + 1)) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l),
    c j k l + c i k l + c i j l + push (φ.map (homOfLE hkl)) (c i j k) = 0

private lemma VSimplex.ext {m : ℕ} {x y : VSimplex.{u} m}
    (hφ : x.φ = y.φ) (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  dsimp at hφ hc
  subst hφ
  subst hc
  rfl

private lemma cocycle_of_strict {m : ℕ} (φ : ComposableArrows FinStar.{u} m)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℕ → ZMod 2)
    (c_deg : ∀ i j k, ¬(i < j ∧ j < k) → c i j k = 0)
    (c_supp : ∀ i j k t, (φ.obj k).card ≤ t → c i j k t = 0)
    (hstrict : ∀ (i j k l : Fin (m + 1)) (hij : i < j) (hjk : j < k) (hkl : k < l),
      c j k l + c i k l + c i j l + push (φ.map (homOfLE hkl.le)) (c i j k) = 0) :
    ∀ (i j k l : Fin (m + 1)) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l),
      c j k l + c i k l + c i j l + push (φ.map (homOfLE hkl)) (c i j k) = 0 := by
  intro i j k l hij hjk hkl
  rcases hij.eq_or_lt with rfl | hij'
  · rw [c_deg i i l (by omega), c_deg i i k (by omega), push_zero, add_zero, add_zero]
    exact zmod2_fun_add_self _
  rcases hjk.eq_or_lt with rfl | hjk'
  · rw [c_deg j j l (by omega), c_deg i j j (by omega), push_zero, zero_add, add_zero]
    exact zmod2_fun_add_self _
  rcases hkl.eq_or_lt with rfl | hkl'
  · rw [c_deg j k k (by omega), c_deg i k k (by omega), zero_add, zero_add]
    have hid : φ.map (homOfLE (le_refl k)) = 𝟙 (φ.obj k) := φ.map_id k
    rw [hid, push_id_of_supp _ (c_supp i j k)]
    exact zmod2_fun_add_self _
  exact hstrict i j k l hij' hjk' hkl'

private lemma fibre_cocycle_apply {n m : ℕ} {x : VSimplex.{u} m}
    (hx : x.φ = constNFin n (op ⦋m⦌))
    {a b d e : Fin (m + 1)} (hab : a ≤ b) (hbd : b ≤ d) (hde : d ≤ e) (t : ℕ) :
    x.c b d e t + x.c a d e t + x.c a b e t + x.c a b d t = 0 := by
  have h := congrFun (x.cocycle a b d e hab hbd hde) t
  simp only [Pi.add_apply, Pi.zero_apply] at h
  rw [push_constNFin hx hde (x.c a b d) (x.c_supp a b d)] at h
  exact h

private def zeroSimplex {m : ℕ} (φ : ComposableArrows FinStar.{u} m) : VSimplex.{u} m where
  φ := φ
  c := 0
  c_deg := fun _ _ _ _ => rfl
  c_supp := fun _ _ _ _ _ => rfl
  cocycle := fun _ _ _ _ _ _ _ => by simp [push_zero]

private def Vtensor : SSet.{u} where
  obj q := VSimplex.{u} q.unop.len
  map {q q'} θ := TypeCat.ofHom (fun x =>
    { φ := NFin.{u}.map θ x.φ
      c := fun i j k => x.c (θ.unop.toOrderHom i) (θ.unop.toOrderHom j) (θ.unop.toOrderHom k)
      c_deg := fun i j k h =>
        x.c_deg _ _ _ (fun ⟨h1, h2⟩ => h
          ⟨lt_of_not_ge (fun hji => not_le_of_gt h1 (θ.unop.toOrderHom.monotone hji)),
           lt_of_not_ge (fun hkj => not_le_of_gt h2 (θ.unop.toOrderHom.monotone hkj))⟩)
      c_supp := fun i j k t ht => x.c_supp _ _ _ t ht
      cocycle := fun i j k l hij hjk hkl => by
        have hmap : (NFin.{u}.map θ x.φ).map (homOfLE hkl) =
            x.φ.map (homOfLE (θ.unop.toOrderHom.monotone hkl)) :=
          congrArg x.φ.map (Subsingleton.elim _ _)
        rw [hmap]
        exact x.cocycle _ _ _ _ (θ.unop.toOrderHom.monotone hij)
          (θ.unop.toOrderHom.monotone hjk) (θ.unop.toOrderHom.monotone hkl) })
  map_id q := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    exact VSimplex.ext rfl rfl
  map_comp _ _ := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    exact VSimplex.ext rfl rfl

private def proj : Vtensor.{u} ⟶ NFin.{u} where
  app _ := TypeCat.ofHom (fun x => x.φ)
  naturality _ _ _ := rfl

/-! ### Uniform horn filling for `r < m` (covers both inner fibrations and coCartesian edges) -/

private def mk4 {d : ℕ} (i j k l : Fin (d + 1)) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    ⦋3⦌ ⟶ ⦋d⦌ :=
  SimplexCategory.mkHom
    { toFun := fun x =>
        if x.1 = 0 then i else if x.1 = 1 then j else if x.1 = 2 then k else l
      monotone' := fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp_all
        · exact hij.trans hjk
        · exact (hij.trans hjk).trans hkl
        · exact hjk.trans hkl }

private lemma δ0_mk4 {d : ℕ} (i j k l : Fin (d + 1)) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    SimplexCategory.δ 0 ≫ mk4 i j k l hij hjk hkl = SimplexCategory.mkOfLeComp j k l hjk hkl := by
  apply SimplexCategory.Hom.ext; ext x
  match x with | 0 => rfl | 1 => rfl | 2 => rfl

private lemma δ1_mk4 {d : ℕ} (i j k l : Fin (d + 1)) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    SimplexCategory.δ 1 ≫ mk4 i j k l hij hjk hkl =
      SimplexCategory.mkOfLeComp i k l (hij.trans hjk) hkl := by
  apply SimplexCategory.Hom.ext; ext x
  match x with | 0 => rfl | 1 => rfl | 2 => rfl

private lemma δ2_mk4 {d : ℕ} (i j k l : Fin (d + 1)) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    SimplexCategory.δ 2 ≫ mk4 i j k l hij hjk hkl =
      SimplexCategory.mkOfLeComp i j l hij (hjk.trans hkl) := by
  apply SimplexCategory.Hom.ext; ext x
  match x with | 0 => rfl | 1 => rfl | 2 => rfl

private lemma δ3_mk4 {d : ℕ} (i j k l : Fin (d + 1)) (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    SimplexCategory.δ 3 ≫ mk4 i j k l hij hjk hkl = SimplexCategory.mkOfLeComp i j k hij hjk := by
  apply SimplexCategory.Hom.ext; ext x
  match x with | 0 => rfl | 1 => rfl | 2 => rfl

private lemma mem_horn_of_exists_ne {m d : ℕ} {r : Fin (m + 1)} (f : ⦋d⦌ ⟶ ⦋m⦌)
    (h : ∃ s : Fin (m + 1), s ≠ r ∧ ∀ a : Fin (d + 1), f.toOrderHom a ≠ s) :
    stdSimplex.objEquiv.{u}.symm f ∈ (SSet.horn.{u} m r).obj (op ⦋d⦌) := by
  rw [SSet.mem_horn_iff_notMem_range]
  obtain ⟨s, hsr, hs⟩ := h
  exact ⟨s, hsr, fun ⟨a, ha⟩ => hs a ha⟩

private lemma horn_face_val {m : ℕ} (r s : Fin (m + 2)) (hs : s ≠ r) :
    (horn.face.{u} r s hs).val = stdSimplex.objEquiv.symm (SimplexCategory.δ s) := by
  rw [horn.face, Subcomplex.yonedaEquiv_coe, Subfunctor.lift_ι]
  exact yonedaEquiv_map (SimplexCategory.δ s)

private lemma exists_ne_four {k : ℕ} (hk : 5 ≤ k) (r a b c : Fin k) :
    ∃ s : Fin k, s ≠ r ∧ s ≠ a ∧ s ≠ b ∧ s ≠ c := by
  let S : Finset (Fin k) := {r, a, b, c}
  have hS : S ≠ Finset.univ := fun h => by
    have hcard := Finset.card_le_card h.symm.le
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    have h4 : S.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have h3 : ({a, b, c} : Finset (Fin k)).card ≤ 3 := Finset.card_le_three
      omega
    omega
  have hne : ¬ ∀ s : Fin k, s ∈ S := fun hall => hS (Finset.eq_univ_iff_forall.mpr hall)
  rw [not_forall] at hne
  obtain ⟨s, hs⟩ := hne
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  exact ⟨s, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩

private def mkVSimplex3 (φ : ComposableArrows FinStar.{u} 3)
    (v123 v023 v013 v012 : ℕ → ZMod 2)
    (hs123 : ∀ t, (φ.obj 3).card ≤ t → v123 t = 0)
    (hs023 : ∀ t, (φ.obj 3).card ≤ t → v023 t = 0)
    (hs013 : ∀ t, (φ.obj 3).card ≤ t → v013 t = 0)
    (hs012 : ∀ t, (φ.obj 2).card ≤ t → v012 t = 0)
    (hcoc : v123 + v023 + v013 +
      push (φ.map (homOfLE (by decide : (2 : Fin 4) ≤ 3))) v012 = 0) :
    VSimplex.{u} 3 :=
  let c : Fin 4 → Fin 4 → Fin 4 → ℕ → ZMod 2 := fun i j k =>
    if i = 1 ∧ j = 2 ∧ k = 3 then v123
    else if i = 0 ∧ j = 2 ∧ k = 3 then v023
    else if i = 0 ∧ j = 1 ∧ k = 3 then v013
    else if i = 0 ∧ j = 1 ∧ k = 2 then v012
    else 0
  have hc_deg : ∀ i j k, ¬(i < j ∧ j < k) → c i j k = 0 := by
    intro i j k h
    dsimp only [c]
    split_ifs with h1 h2 h3 h4
    · rcases h1 with ⟨rfl, rfl, rfl⟩; exact absurd (by decide) h
    · rcases h2 with ⟨rfl, rfl, rfl⟩; exact absurd (by decide) h
    · rcases h3 with ⟨rfl, rfl, rfl⟩; exact absurd (by decide) h
    · rcases h4 with ⟨rfl, rfl, rfl⟩; exact absurd (by decide) h
    · rfl
  have hc_supp : ∀ i j k t, (φ.obj k).card ≤ t → c i j k t = 0 := by
    intro i j k t ht
    dsimp only [c]
    split_ifs with h1 h2 h3 h4
    · rcases h1 with ⟨_, _, rfl⟩; exact hs123 t ht
    · rcases h2 with ⟨_, _, rfl⟩; exact hs023 t ht
    · rcases h3 with ⟨_, _, rfl⟩; exact hs013 t ht
    · rcases h4 with ⟨_, _, rfl⟩; exact hs012 t ht
    · rfl
  { φ := φ
    c := c
    c_deg := hc_deg
    c_supp := hc_supp
    cocycle := cocycle_of_strict φ c hc_deg hc_supp (fun i j k l hij hjk hkl => by
      have hi : i = 0 := Fin.ext (by change i.1 = 0; omega)
      have hj : j = 1 := Fin.ext (by change j.1 = 1; omega)
      have hk : k = 2 := Fin.ext (by change k.1 = 2; omega)
      have hl : l = 3 := Fin.ext (by change l.1 = 3; omega)
      subst hi hj hk hl
      simpa [c] using hcoc) }

private lemma mkVSimplex3_c_123 (φ : ComposableArrows FinStar.{u} 3)
    (v123 v023 v013 v012 : ℕ → ZMod 2) (hs123 hs023 hs013 hs012 hcoc) :
    (mkVSimplex3 φ v123 v023 v013 v012 hs123 hs023 hs013 hs012 hcoc).c 1 2 3 = v123 := by
  simp [mkVSimplex3]

private lemma mkVSimplex3_c_023 (φ : ComposableArrows FinStar.{u} 3)
    (v123 v023 v013 v012 : ℕ → ZMod 2) (hs123 hs023 hs013 hs012 hcoc) :
    (mkVSimplex3 φ v123 v023 v013 v012 hs123 hs023 hs013 hs012 hcoc).c 0 2 3 = v023 := by
  simp [mkVSimplex3]

private lemma mkVSimplex3_c_013 (φ : ComposableArrows FinStar.{u} 3)
    (v123 v023 v013 v012 : ℕ → ZMod 2) (hs123 hs023 hs013 hs012 hcoc) :
    (mkVSimplex3 φ v123 v023 v013 v012 hs123 hs023 hs013 hs012 hcoc).c 0 1 3 = v013 := by
  simp [mkVSimplex3]

private lemma mkVSimplex3_c_012 (φ : ComposableArrows FinStar.{u} 3)
    (v123 v023 v013 v012 : ℕ → ZMod 2) (hs123 hs023 hs013 hs012 hcoc) :
    (mkVSimplex3 φ v123 v023 v013 v012 hs123 hs023 hs013 hs012 hcoc).c 0 1 2 = v012 := by
  simp [mkVSimplex3]

private lemma hornFill {n : ℕ} {r : Fin (n + 3)} (hr : r.val < n + 2)
    (σ : (Λ[n + 2, r] : SSet.{u}) ⟶ Vtensor.{u}) (τ : Δ[n + 2] ⟶ NFin.{u})
    (hw : σ ≫ proj = Λ[n + 2, r].ι ≫ τ) :
    ∃ τ' : Δ[n + 2] ⟶ Vtensor.{u}, Λ[n + 2, r].ι ≫ τ' = σ ∧ τ' ≫ proj = τ := by
  let φ : NFin.{u} _⦋n + 2⦌ := yonedaEquiv τ
  -- Helper: any simplex in the horn projects to the corresponding pullback of `φ`
  have hσ_φ : ∀ {d : ℕ} (f : ⦋d⦌ ⟶ ⦋n + 2⦌)
      (hf : stdSimplex.objEquiv.{u}.symm f ∈ (SSet.horn.{u} (n + 2) r).obj (op ⦋d⦌)),
      (σ.app (op ⦋d⦌) ⟨stdSimplex.objEquiv.symm f, hf⟩).φ = NFin.{u}.map f.op φ := by
    intro d f hf
    have h1 : (σ ≫ proj).app (op ⦋d⦌) ⟨stdSimplex.objEquiv.symm f, hf⟩ =
        (Λ[n + 2, r].ι ≫ τ).app (op ⦋d⦌) ⟨stdSimplex.objEquiv.symm f, hf⟩ :=
      congrArg (fun ψ => ψ.app (op ⦋d⦌) ⟨stdSimplex.objEquiv.symm f, hf⟩) hw
    change (σ.app (op ⦋d⦌) ⟨stdSimplex.objEquiv.symm f, hf⟩).φ =
      τ.app (op ⦋d⦌) (stdSimplex.objEquiv.symm f) at h1
    rw [h1, ← yonedaEquiv.symm_apply_apply τ]
    rfl
  -- Helper: given `x : VSimplex (n + 2)` with `x.φ = φ` agreeing on all faces `s ≠ r`, build `τ'`
  have mkLift : ∀ (x : VSimplex.{u} (n + 2)), x.φ = φ →
      (∀ (s : Fin (n + 3)) (hs : s ≠ r) (a b d : Fin (n + 2)),
        a < b → b < d →
        x.c (s.succAbove a) (s.succAbove b) (s.succAbove d) =
          (σ.app (op ⦋n + 1⦌) (horn.face r s hs)).c a b d) →
      ∃ τ' : Δ[n + 2] ⟶ Vtensor.{u}, Λ[n + 2, r].ι ≫ τ' = σ ∧ τ' ≫ proj = τ := by
    intro x hxφ hface
    let τ' : Δ[n + 2] ⟶ Vtensor.{u} := SSet.yonedaEquiv.symm x
    refine ⟨τ', ?_, ?_⟩
    · apply horn.hom_ext
      intro s hs
      have hLHS : (Λ[n + 2, r].ι ≫ τ').app (op ⦋n + 1⦌) (horn.face r s hs) =
          Vtensor.{u}.δ s x := by
        have h1 := SSet.yonedaEquiv_comp (horn.ι r s hs) (Λ[n + 2, r].ι ≫ τ')
        rw [horn.yonedaEquiv_ι] at h1
        rw [← h1, ← Category.assoc, horn.ι_ι]
        have hδ : stdSimplex.δ s ≫ τ' = SSet.yonedaEquiv.symm (Vtensor.{u}.δ s x) := by
          dsimp only [τ']
          exact stdSimplex.δ_comp_yonedaEquiv_symm ..
        exact (congrArg SSet.yonedaEquiv hδ).trans (Equiv.apply_symm_apply _ _)
      rw [hLHS]
      apply VSimplex.ext
      · have hfaceφ : (σ.app (op ⦋n + 1⦌) (horn.face r s hs)).φ = NFin.{u}.δ s φ := by
          have h1 := congrArg (fun ψ => ψ.app (op ⦋n + 1⦌) (horn.face r s hs)) hw
          change (σ.app (op ⦋n + 1⦌) (horn.face r s hs)).φ =
            τ.app (op ⦋n + 1⦌) (horn.face r s hs).val at h1
          rw [h1, horn_face_val, ← yonedaEquiv.symm_apply_apply τ]
          rfl
        change NFin.{u}.δ s x.φ = _
        rw [hxφ, hfaceφ]
      · funext a b d
        by_cases habd : a < b ∧ b < d
        · exact hface s hs a b d habd.1 habd.2
        · have hdeg1 : ¬(s.succAbove a < s.succAbove b ∧ s.succAbove b < s.succAbove d) := by
            rwa [Fin.succAbove_lt_succAbove_iff, Fin.succAbove_lt_succAbove_iff]
          change x.c (s.succAbove a) (s.succAbove b) (s.succAbove d) = _
          rw [x.c_deg _ _ _ hdeg1, (σ.app (op ⦋n + 1⦌) (horn.face r s hs)).c_deg _ _ _ habd]
    · apply SSet.yonedaEquiv.injective
      have hτx : SSet.yonedaEquiv τ' = x := by
        dsimp only [τ']
        exact Equiv.apply_symm_apply _ _
      exact (SSet.yonedaEquiv_comp τ' proj).trans
        ((congrArg (proj.app (op ⦋n + 2⦌)) hτx).trans hxφ)
  -- Helper: reading a 2-simplex from `σ` directly
  let cHorn : ∀ (i j k : Fin (n + 3)) (hij : i ≤ j) (hjk : j ≤ k)
      (_ : stdSimplex.objEquiv.{u}.symm (SimplexCategory.mkOfLeComp i j k hij hjk) ∈
        (SSet.horn.{u} (n + 2) r).obj (op ⦋2⦌)), ℕ → ZMod 2 :=
    fun i j k hij hjk hmem =>
      (σ.app (op ⦋2⦌) ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkOfLeComp i j k hij hjk),
        hmem⟩).c 0 1 2
  have hcHorn_supp : ∀ (i j k : Fin (n + 3)) (hij : i ≤ j) (hjk : j ≤ k) (hmem) (t : ℕ),
      (φ.obj k).card ≤ t → cHorn i j k hij hjk hmem t = 0 := by
    intro i j k hij hjk hmem t ht
    have hcard : ((σ.app (op ⦋2⦌)
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkOfLeComp i j k hij hjk), hmem⟩).φ.obj 2).card =
        (φ.obj k).card := by
      rw [hσ_φ]
      rfl
    exact (σ.app (op ⦋2⦌) _).c_supp 0 1 2 t (hcard.symm ▸ ht)
  have hcHorn_face : ∀ (s : Fin (n + 3)) (hs : s ≠ r) (a b d : Fin (n + 2))
      (hab : a ≤ b) (hbd : b ≤ d) (hmem),
      cHorn (s.succAbove a) (s.succAbove b) (s.succAbove d)
        (Fin.succAbove_le_succAbove_iff.mpr hab)
        (Fin.succAbove_le_succAbove_iff.mpr hbd) hmem =
      (σ.app (op ⦋n + 1⦌) (horn.face r s hs)).c a b d := by
    intro s hs a b d hab hbd hmem
    let θ₁ : ⦋2⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.mkOfLeComp a b d hab hbd
    have hcomp : θ₁ ≫ SimplexCategory.δ s =
        SimplexCategory.mkOfLeComp (s.succAbove a) (s.succAbove b) (s.succAbove d)
          (Fin.succAbove_le_succAbove_iff.mpr hab) (Fin.succAbove_le_succAbove_iff.mpr hbd) := by
      apply SimplexCategory.Hom.ext; ext x; fin_cases x <;> rfl
    have hpt : (Λ[n + 2, r] : SSet.{u}).map θ₁.op (horn.face r s hs) =
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkOfLeComp (s.succAbove a) (s.succAbove b)
          (s.succAbove d) (Fin.succAbove_le_succAbove_iff.mpr hab)
          (Fin.succAbove_le_succAbove_iff.mpr hbd)), hmem⟩ := by
      apply Subtype.ext
      change Δ[n + 2].map θ₁.op (horn.face r s hs).val = _
      rw [horn_face_val, stdSimplex.map_objEquiv_symm, Quiver.Hom.unop_op, hcomp]
    have hnat := NatTrans.naturality_apply σ θ₁.op (horn.face r s hs)
    rw [hpt] at hnat
    exact congrArg (fun v : VSimplex.{u} 2 => v.c 0 1 2) hnat
  -- Split by dimension `n = 0` (`m = 2`), `n = 1` (`m = 3`), `n ≥ 2` (`m ≥ 4`)
  cases n with
  | zero =>
    refine mkLift (zeroSimplex φ) rfl (fun s hs a b d hab hbd => by omega)
  | succ n =>
    cases n with
    | zero =>
      have h012 : stdSimplex.objEquiv.{u}.symm
          (SimplexCategory.mkOfLeComp (0 : Fin 4) 1 2 (by decide) (by decide)) ∈
          (SSet.horn.{u} 3 r).obj (op ⦋2⦌) :=
        mem_horn_of_exists_ne _ ⟨3, by intro h; have hv := congrArg Fin.val h; change 3 = r.val at hv; omega,
          fun a => by fin_cases a <;> decide⟩
      let v012 := cHorn 0 1 2 (by decide) (by decide) h012
      have hs012 : ∀ t, (φ.obj 2).card ≤ t → v012 t = 0 := hcHorn_supp 0 1 2 _ _ h012
      let p23 := push (φ.map (homOfLE (by decide : (2 : Fin 4) ≤ 3))) v012
      have hsp23 : ∀ t, (φ.obj 3).card ≤ t → p23 t = 0 := push_supp _ _
      rcases r with ⟨rv, hrv⟩
      have hrv3 : rv < 3 := hr
      interval_cases rv
      · -- r = 0: missing triple is (1, 2, 3)
        have h023 : stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.mkOfLeComp (0 : Fin 4) 2 3 (by decide) (by decide)) ∈
            (SSet.horn.{u} 3 0).obj (op ⦋2⦌) :=
          mem_horn_of_exists_ne _ ⟨1, by decide, fun a => by fin_cases a <;> decide⟩
        have h013 : stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.mkOfLeComp (0 : Fin 4) 1 3 (by decide) (by decide)) ∈
            (SSet.horn.{u} 3 0).obj (op ⦋2⦌) :=
          mem_horn_of_exists_ne _ ⟨2, by decide, fun a => by fin_cases a <;> decide⟩
        let v023 := cHorn 0 2 3 (by decide) (by decide) h023
        let v013 := cHorn 0 1 3 (by decide) (by decide) h013
        let v123 := v023 + v013 + p23
        let x := mkVSimplex3 φ v123 v023 v013 v012
          (fun t ht => by
            simp only [v123, v023, v013, Pi.add_apply, hcHorn_supp 0 2 3 _ _ h023 t ht,
              hcHorn_supp 0 1 3 _ _ h013 t ht, hsp23 t ht, add_zero])
          (hcHorn_supp 0 2 3 _ _ h023) (hcHorn_supp 0 1 3 _ _ h013) hs012
          (by
            funext t
            simp only [v123, p23, Pi.add_apply, Pi.zero_apply]
            have h2 : (v023 t + v013 t + p23 t) + v023 t + v013 t + p23 t =
                2 * (v023 t + v013 t + p23 t) := by ring
            rw [h2, (by decide : (2 : ZMod 2) = 0), zero_mul])
        refine mkLift x rfl (fun s hs a b d hab hbd => ?_)
        have ha : a = 0 := Fin.ext (by change a.1 = 0; omega)
        have hb : b = 1 := Fin.ext (by change b.1 = 1; omega)
        have hd : d = 2 := Fin.ext (by change d.1 = 2; omega)
        subst ha hb hd
        fin_cases s
        · exact absurd rfl hs
        · exact (mkVSimplex3_c_023 ..).trans (hcHorn_face 1 hs 0 1 2 (by decide) (by decide) h023)
        · exact (mkVSimplex3_c_013 ..).trans (hcHorn_face 2 hs 0 1 2 (by decide) (by decide) h013)
        · exact (mkVSimplex3_c_012 ..).trans (hcHorn_face 3 hs 0 1 2 (by decide) (by decide) h012)
      · -- r = 1: missing triple is (0, 2, 3)
        have h123 : stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.mkOfLeComp (1 : Fin 4) 2 3 (by decide) (by decide)) ∈
            (SSet.horn.{u} 3 1).obj (op ⦋2⦌) :=
          mem_horn_of_exists_ne _ ⟨0, by decide, fun a => by fin_cases a <;> decide⟩
        have h013 : stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.mkOfLeComp (0 : Fin 4) 1 3 (by decide) (by decide)) ∈
            (SSet.horn.{u} 3 1).obj (op ⦋2⦌) :=
          mem_horn_of_exists_ne _ ⟨2, by decide, fun a => by fin_cases a <;> decide⟩
        let v123 := cHorn 1 2 3 (by decide) (by decide) h123
        let v013 := cHorn 0 1 3 (by decide) (by decide) h013
        let v023 := v123 + v013 + p23
        let x := mkVSimplex3 φ v123 v023 v013 v012
          (hcHorn_supp 1 2 3 _ _ h123)
          (fun t ht => by
            simp only [v023, v123, v013, Pi.add_apply, hcHorn_supp 1 2 3 _ _ h123 t ht,
              hcHorn_supp 0 1 3 _ _ h013 t ht, hsp23 t ht, add_zero])
          (hcHorn_supp 0 1 3 _ _ h013) hs012
          (by
            funext t
            simp only [v023, p23, Pi.add_apply, Pi.zero_apply]
            have h2 : v123 t + (v123 t + v013 t + p23 t) + v013 t + p23 t =
                2 * (v123 t + v013 t + p23 t) := by ring
            rw [h2, (by decide : (2 : ZMod 2) = 0), zero_mul])
        refine mkLift x rfl (fun s hs a b d hab hbd => ?_)
        have ha : a = 0 := Fin.ext (by change a.1 = 0; omega)
        have hb : b = 1 := Fin.ext (by change b.1 = 1; omega)
        have hd : d = 2 := Fin.ext (by change d.1 = 2; omega)
        subst ha hb hd
        fin_cases s
        · exact (mkVSimplex3_c_123 ..).trans (hcHorn_face 0 hs 0 1 2 (by decide) (by decide) h123)
        · exact absurd rfl hs
        · exact (mkVSimplex3_c_013 ..).trans (hcHorn_face 2 hs 0 1 2 (by decide) (by decide) h013)
        · exact (mkVSimplex3_c_012 ..).trans (hcHorn_face 3 hs 0 1 2 (by decide) (by decide) h012)
      · -- r = 2: missing triple is (0, 1, 3)
        have h123 : stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.mkOfLeComp (1 : Fin 4) 2 3 (by decide) (by decide)) ∈
            (SSet.horn.{u} 3 2).obj (op ⦋2⦌) :=
          mem_horn_of_exists_ne _ ⟨0, by decide, fun a => by fin_cases a <;> decide⟩
        have h023 : stdSimplex.objEquiv.{u}.symm
            (SimplexCategory.mkOfLeComp (0 : Fin 4) 2 3 (by decide) (by decide)) ∈
            (SSet.horn.{u} 3 2).obj (op ⦋2⦌) :=
          mem_horn_of_exists_ne _ ⟨1, by decide, fun a => by fin_cases a <;> decide⟩
        let v123 := cHorn 1 2 3 (by decide) (by decide) h123
        let v023 := cHorn 0 2 3 (by decide) (by decide) h023
        let v013 := v123 + v023 + p23
        let x := mkVSimplex3 φ v123 v023 v013 v012
          (hcHorn_supp 1 2 3 _ _ h123) (hcHorn_supp 0 2 3 _ _ h023)
          (fun t ht => by
            simp only [v013, v123, v023, Pi.add_apply, hcHorn_supp 1 2 3 _ _ h123 t ht,
              hcHorn_supp 0 2 3 _ _ h023 t ht, hsp23 t ht, add_zero])
          hs012
          (by
            funext t
            simp only [v013, p23, Pi.add_apply, Pi.zero_apply]
            have h2 : v123 t + v023 t + (v123 t + v023 t + p23 t) + p23 t =
                2 * (v123 t + v023 t + p23 t) := by ring
            rw [h2, (by decide : (2 : ZMod 2) = 0), zero_mul])
        refine mkLift x rfl (fun s hs a b d hab hbd => ?_)
        have ha : a = 0 := Fin.ext (by change a.1 = 0; omega)
        have hb : b = 1 := Fin.ext (by change b.1 = 1; omega)
        have hd : d = 2 := Fin.ext (by change d.1 = 2; omega)
        subst ha hb hd
        fin_cases s
        · exact (mkVSimplex3_c_123 ..).trans (hcHorn_face 0 hs 0 1 2 (by decide) (by decide) h123)
        · exact (mkVSimplex3_c_023 ..).trans (hcHorn_face 1 hs 0 1 2 (by decide) (by decide) h023)
        · exact absurd rfl hs
        · exact (mkVSimplex3_c_012 ..).trans (hcHorn_face 3 hs 0 1 2 (by decide) (by decide) h012)
    | succ m =>
      have hmem3 : ∀ (i j k : Fin (m + 5)) (hij : i ≤ j) (hjk : j ≤ k),
          stdSimplex.objEquiv.{u}.symm (SimplexCategory.mkOfLeComp i j k hij hjk) ∈
            (SSet.horn.{u} (m + 4) r).obj (op ⦋2⦌) := by
        intro i j k hij hjk
        obtain ⟨s, hsr, hsi, hsj, hsk⟩ := exists_ne_four (by omega : 5 ≤ m + 5) r i j k
        exact mem_horn_of_exists_ne _ ⟨s, hsr, fun a => by
          fin_cases a
          · exact hsi.symm
          · exact hsj.symm
          · exact hsk.symm⟩
      let c : Fin (m + 5) → Fin (m + 5) → Fin (m + 5) → ℕ → ZMod 2 := fun i j k =>
        if h : i < j ∧ j < k then cHorn i j k h.1.le h.2.le (hmem3 i j k h.1.le h.2.le) else 0
      have hc_deg : ∀ i j k, ¬(i < j ∧ j < k) → c i j k = 0 := fun i j k h => dif_neg h
      have hc_supp : ∀ i j k t, (φ.obj k).card ≤ t → c i j k t = 0 := by
        intro i j k t ht
        dsimp only [c]
        split_ifs with h
        · exact hcHorn_supp i j k h.1.le h.2.le (hmem3 i j k h.1.le h.2.le) t ht
        · rfl
      -- Any quadruple missing some `s ≠ r` lies in `Λ[m + 4, r]`, so its cocycle sum vanishes
      have hcoc_in_horn : ∀ (i j k l : Fin (m + 5)) (hij : i < j) (hjk : j < k) (hkl : k < l),
          (∃ s : Fin (m + 5), s ≠ r ∧ s ≠ i ∧ s ≠ j ∧ s ≠ k ∧ s ≠ l) →
          c j k l + c i k l + c i j l + push (φ.map (homOfLE hkl.le)) (c i j k) = 0 := by
        intro i j k l hij hjk hkl ⟨s, hsr, hsi, hsj, hsk, hsl⟩
        have hmem4 : stdSimplex.objEquiv.{u}.symm (mk4 i j k l hij.le hjk.le hkl.le) ∈
            (SSet.horn.{u} (m + 4) r).obj (op ⦋3⦌) :=
          mem_horn_of_exists_ne _ ⟨s, hsr, fun a => by
            fin_cases a
            · exact hsi.symm
            · exact hsj.symm
            · exact hsk.symm
            · exact hsl.symm⟩
        let y := σ.app (op ⦋3⦌) ⟨stdSimplex.objEquiv.symm (mk4 i j k l hij.le hjk.le hkl.le), hmem4⟩
        have hface_y : ∀ (t : Fin 4) (a b d : Fin (m + 5)) (hab : a ≤ b) (hbd : b ≤ d),
            SimplexCategory.δ t ≫ mk4 i j k l hij.le hjk.le hkl.le =
              SimplexCategory.mkOfLeComp a b d hab hbd →
            y.c (t.succAbove 0) (t.succAbove 1) (t.succAbove 2) =
              cHorn a b d hab hbd (hmem3 a b d hab hbd) := by
          intro t a b d hab hbd hcomp
          have hpt : (Λ[m + 4, r] : SSet.{u}).map (SimplexCategory.δ t).op
              ⟨stdSimplex.objEquiv.symm (mk4 i j k l hij.le hjk.le hkl.le), hmem4⟩ =
              ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkOfLeComp a b d hab hbd),
                hmem3 a b d hab hbd⟩ := by
            apply Subtype.ext
            change Δ[m + 4].map (SimplexCategory.δ t).op _ = _
            rw [stdSimplex.map_objEquiv_symm, Quiver.Hom.unop_op, hcomp]
          have hnat := NatTrans.naturality_apply σ (SimplexCategory.δ t).op
            ⟨stdSimplex.objEquiv.symm (mk4 i j k l hij.le hjk.le hkl.le), hmem4⟩
          rw [hpt] at hnat
          exact (congrArg (fun v : VSimplex.{u} 2 => v.c 0 1 2) hnat).symm
        have hc_pos : ∀ (a b d : Fin (m + 5)) (hab : a < b) (hbd : b < d),
            c a b d = cHorn a b d hab.le hbd.le (hmem3 a b d hab.le hbd.le) :=
          fun a b d hab hbd => dif_pos ⟨hab, hbd⟩
        have hy0 : y.c 1 2 3 = c j k l :=
          (hface_y 0 j k l hjk.le hkl.le (δ0_mk4 i j k l hij.le hjk.le hkl.le)).trans
            (hc_pos j k l hjk hkl).symm
        have hy1 : y.c 0 2 3 = c i k l :=
          (hface_y 1 i k l (hij.trans hjk).le hkl.le (δ1_mk4 i j k l hij.le hjk.le hkl.le)).trans
            (hc_pos i k l (hij.trans hjk) hkl).symm
        have hy2 : y.c 0 1 3 = c i j l :=
          (hface_y 2 i j l hij.le (hjk.trans hkl).le (δ2_mk4 i j k l hij.le hjk.le hkl.le)).trans
            (hc_pos i j l hij (hjk.trans hkl)).symm
        have hy3 : y.c 0 1 2 = c i j k :=
          (hface_y 3 i j k hij.le hjk.le (δ3_mk4 i j k l hij.le hjk.le hkl.le)).trans
            (hc_pos i j k hij hjk).symm
        have hcoc_y := y.cocycle 0 1 2 3 (by decide) (by decide) (by decide)
        have hyφ : y.φ = NFin.{u}.map (mk4 i j k l hij.le hjk.le hkl.le).op φ := hσ_φ _ hmem4
        have hpush_y : push (y.φ.map (homOfLE (by decide : (2 : Fin 4) ≤ 3))) (y.c 0 1 2) =
            push (φ.map (homOfLE hkl.le)) (c i j k) := by
          rw [← hy3]
          have h23 : ∀ (ψ : NFin.{u} _⦋3⦌) (hψ : ψ = NFin.{u}.map (mk4 i j k l hij.le hjk.le hkl.le).op φ),
              push (ψ.map (homOfLE (by decide : (2 : Fin 4) ≤ 3))) (y.c 0 1 2) =
              push (φ.map (homOfLE hkl.le)) (y.c 0 1 2) := by
            intro ψ hψ
            subst hψ
            rw [nfin_map_map]
            rfl
          exact h23 y.φ hyφ
        rw [hy0, hy1, hy2, hpush_y] at hcoc_y
        exact hcoc_y
      -- Five-vertex cocycle boundary identity: for any v0 < v1 < v2 < v3 < v4, the 5 cocycle terms sum to 0
      have hfive : ∀ (v0 v1 v2 v3 v4 : Fin (m + 5))
          (h01 : v0 < v1) (h12 : v1 < v2) (h23 : v2 < v3) (h34 : v3 < v4),
          (c v2 v3 v4 + c v1 v3 v4 + c v1 v2 v4 + push (φ.map (homOfLE h34.le)) (c v1 v2 v3)) +
          (c v2 v3 v4 + c v0 v3 v4 + c v0 v2 v4 + push (φ.map (homOfLE h34.le)) (c v0 v2 v3)) +
          (c v1 v3 v4 + c v0 v3 v4 + c v0 v1 v4 + push (φ.map (homOfLE h34.le)) (c v0 v1 v3)) +
          (c v1 v2 v4 + c v0 v2 v4 + c v0 v1 v4 + push (φ.map (homOfLE (h23.trans h34).le)) (c v0 v1 v2)) +
          push (φ.map (homOfLE h34.le))
            (c v1 v2 v3 + c v0 v2 v3 + c v0 v1 v3 + push (φ.map (homOfLE h23.le)) (c v0 v1 v2)) = 0 := by
        intro v0 v1 v2 v3 v4 h01 h12 h23 h34
        rw [push_add, push_add, push_add, ← push_comp]
        have hcomp : φ.map (homOfLE h23.le) ≫ φ.map (homOfLE h34.le) =
            φ.map (homOfLE (h23.trans h34).le) := by
          rw [← φ.map_comp]
          exact congrArg φ.map (Subsingleton.elim _ _)
        rw [hcomp]
        funext t
        simp only [Pi.add_apply, Pi.zero_apply]
        exact zmod2_cancel5 _ _ _ _ _ _ _ _ _ _
      let x : VSimplex.{u} (m + 4) :=
        { φ := φ
          c := c
          c_deg := hc_deg
          c_supp := hc_supp
          cocycle := cocycle_of_strict φ c hc_deg hc_supp (fun i j k l hij hjk hkl => by
            by_cases hE : ∃ s : Fin (m + 5), s ≠ r ∧ s ≠ i ∧ s ≠ j ∧ s ≠ k ∧ s ≠ l
            · exact hcoc_in_horn i j k l hij hjk hkl hE
            · have hne : r ≠ i ∧ r ≠ j ∧ r ≠ k ∧ r ≠ l := by
                obtain ⟨s, hsi, hsj, hsk, hsl⟩ := exists_ne_four (by omega : 5 ≤ m + 5) i j k l
                refine ⟨fun h => hE ⟨s, h ▸ hsi, hsi, hsj, hsk, hsl⟩,
                  fun h => hE ⟨s, h ▸ hsj, hsi, hsj, hsk, hsl⟩,
                  fun h => hE ⟨s, h ▸ hsk, hsi, hsj, hsk, hsl⟩,
                  fun h => hE ⟨s, h ▸ hsl, hsi, hsj, hsk, hsl⟩⟩
              have hrl : r < l := by
                by_contra hlr
                have hlr' : l < r := lt_of_le_of_ne (not_lt.mp hlr) hne.2.2.2.symm
                let s : Fin (m + 5) := Fin.last (m + 4)
                have hrs : r < s := hr
                exact hE ⟨s, ne_of_gt hrs,
                  ne_of_gt (((hij.trans hjk).trans hkl).trans (hlr'.trans hrs)),
                  ne_of_gt ((hjk.trans hkl).trans (hlr'.trans hrs)),
                  ne_of_gt (hkl.trans (hlr'.trans hrs)),
                  ne_of_gt (hlr'.trans hrs)⟩
              rcases lt_or_gt_of_ne hne.1 with hri | hir
              · have hsum := hfive r i j k l hri hij hjk hkl
                rw [hcoc_in_horn r j k l (hri.trans hij) hjk hkl
                      ⟨i, hne.1.symm, ne_of_gt hri, ne_of_lt hij,
                        ne_of_lt (hij.trans hjk), ne_of_lt ((hij.trans hjk).trans hkl)⟩,
                    hcoc_in_horn r i k l hri (hij.trans hjk) hkl
                      ⟨j, hne.2.1.symm, ne_of_gt (hri.trans hij), ne_of_gt hij,
                        ne_of_lt hjk, ne_of_lt (hjk.trans hkl)⟩,
                    hcoc_in_horn r i j l hri hij (hjk.trans hkl)
                      ⟨k, hne.2.2.1.symm, ne_of_gt ((hri.trans hij).trans hjk),
                        ne_of_gt (hij.trans hjk), ne_of_gt hjk, ne_of_lt hkl⟩,
                    hcoc_in_horn r i j k hri hij hjk
                      ⟨l, hne.2.2.2.symm, ne_of_gt hrl,
                        ne_of_gt ((hij.trans hjk).trans hkl), ne_of_gt (hjk.trans hkl),
                        ne_of_gt hkl⟩,
                    push_zero] at hsum
                simpa using hsum
              · rcases lt_or_gt_of_ne hne.2.1 with hrj | hjr
                · have hsum := hfive i r j k l hir hrj hjk hkl
                  rw [hcoc_in_horn r j k l hrj hjk hkl
                        ⟨i, hne.1.symm, ne_of_lt hir, ne_of_lt hij,
                          ne_of_lt (hij.trans hjk), ne_of_lt ((hij.trans hjk).trans hkl)⟩,
                      hcoc_in_horn i r k l hir (hrj.trans hjk) hkl
                        ⟨j, hne.2.1.symm, ne_of_gt hij, ne_of_gt hrj,
                          ne_of_lt hjk, ne_of_lt (hjk.trans hkl)⟩,
                      hcoc_in_horn i r j l hir hrj (hjk.trans hkl)
                        ⟨k, hne.2.2.1.symm, ne_of_gt (hij.trans hjk),
                          ne_of_gt (hrj.trans hjk), ne_of_gt hjk, ne_of_lt hkl⟩,
                      hcoc_in_horn i r j k hir hrj hjk
                        ⟨l, hne.2.2.2.symm, ne_of_gt ((hij.trans hjk).trans hkl),
                          ne_of_gt hrl, ne_of_gt (hjk.trans hkl), ne_of_gt hkl⟩,
                      push_zero] at hsum
                  simpa using hsum
                · rcases lt_or_gt_of_ne hne.2.2.1 with hrk | hkr
                  · have hsum := hfive i j r k l hij hjr hrk hkl
                    rw [hcoc_in_horn j r k l hjr hrk hkl
                          ⟨i, hne.1.symm, ne_of_lt hij, ne_of_lt hir,
                            ne_of_lt (hij.trans hjk), ne_of_lt ((hij.trans hjk).trans hkl)⟩,
                        hcoc_in_horn i r k l hir hrk hkl
                          ⟨j, hne.2.1.symm, ne_of_gt hij, ne_of_lt hjr,
                            ne_of_lt hjk, ne_of_lt (hjk.trans hkl)⟩,
                        hcoc_in_horn i j r l hij hjr (hrk.trans hkl)
                          ⟨k, hne.2.2.1.symm, ne_of_gt (hij.trans hjk),
                            ne_of_gt hjk, ne_of_gt hrk, ne_of_lt hkl⟩,
                        hcoc_in_horn i j r k hij hjr hrk
                          ⟨l, hne.2.2.2.symm, ne_of_gt ((hij.trans hjk).trans hkl),
                            ne_of_gt (hjk.trans hkl), ne_of_gt hrl, ne_of_gt hkl⟩,
                        push_zero] at hsum
                    simpa using hsum
                  · have hsum := hfive i j k r l hij hjk hkr hrl
                    rw [hcoc_in_horn j k r l hjk hkr hrl
                          ⟨i, hne.1.symm, ne_of_lt hij, ne_of_lt (hij.trans hjk),
                            ne_of_lt hir, ne_of_lt ((hij.trans hjk).trans hkl)⟩,
                        hcoc_in_horn i k r l (hij.trans hjk) hkr hrl
                          ⟨j, hne.2.1.symm, ne_of_gt hij, ne_of_lt hjk,
                            ne_of_lt hjr, ne_of_lt (hjk.trans hkl)⟩,
                        hcoc_in_horn i j r l hij (hjk.trans hkr) hrl
                          ⟨k, hne.2.2.1.symm, ne_of_gt (hij.trans hjk),
                            ne_of_gt hjk, ne_of_lt hkr, ne_of_lt hkl⟩,
                        hcoc_in_horn i j k r hij hjk hkr
                          ⟨l, hne.2.2.2.symm, ne_of_gt ((hij.trans hjk).trans hkl),
                            ne_of_gt (hjk.trans hkl), ne_of_gt hkl, ne_of_gt hrl⟩,
                        push_zero] at hsum
                    simpa using hsum) }
      refine mkLift x rfl (fun s hs a b d hab hbd => ?_)
      have hlt1 : s.succAbove a < s.succAbove b := Fin.succAbove_lt_succAbove_iff.mpr hab
      have hlt2 : s.succAbove b < s.succAbove d := Fin.succAbove_lt_succAbove_iff.mpr hbd
      change (if h : s.succAbove a < s.succAbove b ∧ s.succAbove b < s.succAbove d then _ else 0) = _
      rw [dif_pos ⟨hlt1, hlt2⟩]
      exact hcHorn_face s hs a b d hab.le hbd.le _

private lemma all_edges_cocartesian (e : Vtensor.{u} _⦋1⦌) : IsCocartesianEdge proj.{u} e := by
  intro n σ τ hw _
  exact hornFill (by simp) σ τ hw

private lemma innerFibration_proj : InnerFibration proj.{u} := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, _, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨τ', h1, h2⟩ := hornFill hn σ τ sq.w
  exact CommSq.HasLift.mk' ⟨τ', h1, h2⟩

private lemma isCocartesianFibration_proj : IsCocartesianFibration proj.{u} := by
  refine ⟨innerFibration_proj, ?_⟩
  intro x e hxe
  refine ⟨zeroSimplex e, ?_, rfl, all_edges_cocartesian _⟩
  apply VSimplex.ext hxe
  funext i j k
  have h1 : ¬(i < j ∧ j < k) := by
    rintro ⟨h1, _⟩
    have hi : i.1 < 1 := i.isLt
    have hj : j.1 < 1 := j.isLt
    omega
  change (Vtensor.{u}.δ 1 (zeroSimplex e)).c i j k = x.c i j k
  rw [x.c_deg i j k h1]
  rfl

/-! ### Segal property and symmetric monoidal ∞-category `V` -/

private lemma constNFin_map_eq_id (k : ℕ) (q : SimplexCategoryᵒᵖ)
    {a b : Fin (q.unop.len + 1)} (h : a ≤ b) :
    (constNFin.{u} k q).map (homOfLE h) = 𝟙 (⟨k⟩ : FinStar.{u}) := rfl

private lemma fibre_val_φ {n : ℕ} {q : SimplexCategoryᵒᵖ}
    (x : (fibre proj.{u} (NFin.vertex n) : SSet.{u}).obj q) :
    x.1.φ = constNFin n q := x.2

private lemma fin2_eq_one_of_ne_zero {x : Fin (⦋1⦌.len + 1)} (hx : x ≠ 0) : x = 1 := by
  change Fin 2 at x
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma fin2_eq_one_of_one_le {x : Fin (⦋1⦌.len + 1)} (hx : (1 : Fin (⦋1⦌.len + 1)) ≤ x) :
    x = 1 := by
  change Fin 2 at x
  fin_cases x
  · exact absurd hx (by decide)
  · rfl

private def segalMap (n : ℕ) (i : Fin n) :
    (fibre proj.{u} (NFin.vertex n) : SSet.{u}) ⟶ (fibre proj.{u} (NFin.vertex 1) : SSet.{u}) where
  app q := TypeCat.ofHom (fun x =>
    ⟨{ φ := constNFin 1 q
       c := fun a b d t => if t = 0 then x.1.c a b d i.val else 0
       c_deg := fun a b d h => by
         funext t
         simp [x.1.c_deg a b d h]
       c_supp := fun a b d t ht => by
         have hne : t ≠ 0 := by
           have : (1 : ℕ) ≤ t := ht
           omega
         simp [hne]
       cocycle := fun a b d f hab hbd hdf => by
         funext t
         simp only [Pi.add_apply, Pi.zero_apply]
         have hsupp : ∀ s, (⟨1⟩ : FinStar.{u}).card ≤ s →
             (if s = 0 then x.1.c a b d i.val else 0) = 0 := by
           intro s hs
           have hne : s ≠ 0 := by
             have : (1 : ℕ) ≤ s := hs
             omega
           simp [hne]
         refine Eq.trans (congrArg (_ + ·) (congrFun (push_id_of_supp _ hsupp) t)) ?_
         by_cases ht : t = 0
         · subst ht
           simp only [if_true]
           exact fibre_cocycle_apply x.2 hab hbd hdf i.val
         · simp [ht] }, rfl⟩)
  naturality _ _ _ := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    apply Subtype.ext
    exact VSimplex.ext rfl rfl

private lemma segal_induced (n : ℕ) (i : Fin n) :
    IsInducedFunctor proj.{u} (ComposableArrows.mk₁ (FinStar.rho.{u} n i)) (segalMap n i) := by
  let e : NFin.{u} _⦋1⦌ := ComposableArrows.mk₁ (FinStar.rho.{u} n i)
  let H : (fibre proj.{u} (NFin.vertex n) : SSet.{u}) ⊗ Δ[1] ⟶ Vtensor.{u} :=
    { app := fun q => TypeCat.ofHom (fun p =>
        { φ := (yonedaEquiv.symm e).app q p.2
          c := fun a b d t =>
            if (stdSimplex.objEquiv p.2).toOrderHom d = 0 then p.1.1.c a b d t
            else if t = 0 then p.1.1.c a b d i.val else 0
          c_deg := fun a b d h => by
            funext t
            simp [p.1.1.c_deg a b d h]
          c_supp := fun a b d t ht => by
            have hobj : (((yonedaEquiv.symm e).app q p.2).obj d).card =
                (e.obj ((stdSimplex.objEquiv p.2).toOrderHom d)).card := rfl
            rw [hobj] at ht
            by_cases hd : (stdSimplex.objEquiv p.2).toOrderHom d = 0
            · rw [if_pos hd]
              rw [hd] at ht
              have hcard : (p.1.1.φ.obj d).card = n := by
                rw [fibre_val_φ p.1]
                rfl
              exact p.1.1.c_supp a b d t (hcard.symm ▸ ht)
            · rw [if_neg hd]
              have hd1 : (stdSimplex.objEquiv p.2).toOrderHom d = 1 :=
                fin2_eq_one_of_ne_zero hd
              rw [hd1] at ht
              have hne : t ≠ 0 := by
                have : (1 : ℕ) ≤ t := ht
                omega
              simp [hne]
          cocycle := fun a b d f hab hbd hdf => by
            funext t
            simp only [Pi.add_apply, Pi.zero_apply]
            have hmap : ((yonedaEquiv.symm e).app q p.2).map (homOfLE hdf) =
                e.map (homOfLE ((stdSimplex.objEquiv p.2).toOrderHom.monotone hdf)) :=
              nfin_map_map (stdSimplex.objEquiv p.2) e hdf
            rw [hmap]
            have hmk := push_mk₁_map (FinStar.rho.{u} n i)
              ((stdSimplex.objEquiv p.2).toOrderHom.monotone hdf)
              (fun t => if (stdSimplex.objEquiv p.2).toOrderHom d = 0 then p.1.1.c a b d t
                else if t = 0 then p.1.1.c a b d i.val else 0)
            by_cases hd : (stdSimplex.objEquiv p.2).toOrderHom d = 0
            · by_cases hf : (stdSimplex.objEquiv p.2).toOrderHom f = 0
              · have hsupp : ∀ s, (⟨n⟩ : FinStar.{u}).card ≤ s →
                    (if (stdSimplex.objEquiv p.2).toOrderHom d = 0 then p.1.1.c a b d s
                      else if s = 0 then p.1.1.c a b d i.val else 0) = 0 := by
                  intro s hs
                  rw [if_pos hd]
                  have hcard : (p.1.1.φ.obj d).card = n := by rw [fibre_val_φ p.1]; rfl
                  exact p.1.1.c_supp a b d s (hcard.symm ▸ hs)
                have hp := congrFun (hmk.1 hd hf hsupp) t
                change _ + push ((ComposableArrows.mk₁ (FinStar.rho.{u} n i)).map (homOfLE _)) _ t = 0
                rw [hp]
                simp only [hd, hf, if_true]
                exact fibre_cocycle_apply p.1.2 hab hbd hdf t
              · have hf1 : (stdSimplex.objEquiv p.2).toOrderHom f = 1 :=
                  fin2_eq_one_of_ne_zero hf
                have hp := congrFun (hmk.2.2 hd hf1) t
                change _ + push ((ComposableArrows.mk₁ (FinStar.rho.{u} n i)).map (homOfLE _)) _ t = 0
                rw [hp]
                simp only [hf, if_false]
                have hfn : (fun s => if (stdSimplex.objEquiv p.2).toOrderHom d = 0 then
                    p.1.1.c a b d s else if s = 0 then p.1.1.c a b d i.val else 0) =
                    p.1.1.c a b d := by
                  funext s
                  rw [if_pos hd]
                rw [hfn]
                by_cases ht : t = 0
                · subst ht
                  simp only [if_true, push_rho]
                  exact fibre_cocycle_apply p.1.2 hab hbd hdf i.val
                · simp only [ht, if_false, add_zero, zero_add]
                  exact push_supp (FinStar.rho.{u} n i) (p.1.1.c a b d) t (by
                    change 1 ≤ t; omega)
            · have hd1 : (stdSimplex.objEquiv p.2).toOrderHom d = 1 :=
                fin2_eq_one_of_ne_zero hd
              have hf1 : (stdSimplex.objEquiv p.2).toOrderHom f = 1 := by
                have hle := (stdSimplex.objEquiv p.2).toOrderHom.monotone hdf
                rw [hd1] at hle
                exact fin2_eq_one_of_one_le hle
              have hf0 : (stdSimplex.objEquiv p.2).toOrderHom f ≠ 0 := by rw [hf1]; decide
              have hsupp : ∀ s, (⟨1⟩ : FinStar.{u}).card ≤ s →
                  (if (stdSimplex.objEquiv p.2).toOrderHom d = 0 then p.1.1.c a b d s
                    else if s = 0 then p.1.1.c a b d i.val else 0) = 0 := by
                intro s hs
                rw [if_neg hd]
                have hne : s ≠ 0 := by
                  have : (1 : ℕ) ≤ s := hs
                  omega
                simp [hne]
              have hp := congrFun (hmk.2.1 hd1 hf1 hsupp) t
              change _ + push ((ComposableArrows.mk₁ (FinStar.rho.{u} n i)).map (homOfLE _)) _ t = 0
              rw [hp]
              simp only [hd, hf0, if_false]
              by_cases ht : t = 0
              · subst ht
                simp only [if_true]
                exact fibre_cocycle_apply p.1.2 hab hbd hdf i.val
              · simp [ht] })
      naturality := fun q q' θ => by
        apply TypeCat.Hom.ext
        apply TypeCat.Fun.ext
        funext p
        apply VSimplex.ext (NatTrans.naturality_apply (yonedaEquiv.symm e) θ p.2).symm
        funext a b d t
        change (if (stdSimplex.objEquiv (Δ[1].map θ p.2)).toOrderHom d = 0 then _ else _) = _
        rw [objEquiv_map_apply]
        rfl }
  refine ⟨H, rfl, ?_, ?_, fun _ => all_edges_cocartesian _⟩
  · apply sset_hom_ext
    intro q x
    change H.app q ((slice _ (pt 0)).app q x) = x.1
    rw [slice_app, const_pt_app]
    apply VSimplex.ext
    · change NFin.{u}.map (stdSimplex.objEquiv.{u} (stdSimplex.const.{u} 1 0 q)).op e = x.1.φ
      rw [objEquiv_const_eq.{u}, nfin_map_const0_mk₁, fibre_val_φ x]
    · funext a b d t
      change (if (stdSimplex.objEquiv.{u} (stdSimplex.const.{u} 1 0 q)).toOrderHom d = 0 then
        x.1.c a b d t else if t = 0 then x.1.c a b d i.val else 0) = x.1.c a b d t
      rw [objEquiv_const_apply.{u}]
      simp
  · apply sset_hom_ext
    intro q x
    change H.app q ((slice _ (pt 1)).app q x) = ((segalMap n i).app q x).1
    rw [slice_app, const_pt_app]
    apply VSimplex.ext
    · change NFin.{u}.map (stdSimplex.objEquiv.{u} (stdSimplex.const.{u} 1 1 q)).op e = constNFin 1 q
      rw [objEquiv_const_eq.{u}]
      exact nfin_map_const1_mk₁ (FinStar.rho.{u} n i) q
    · funext a b d t
      change (if (stdSimplex.objEquiv.{u} (stdSimplex.const.{u} 1 1 q)).toOrderHom d = 0 then
        x.1.c a b d t else if t = 0 then x.1.c a b d i.val else 0) =
        if t = 0 then x.1.c a b d i.val else 0
      rw [objEquiv_const_apply.{u}]
      simp

private lemma segal_equiv (n : ℕ) :
    IsCategoricalEquivalence (Limits.Pi.lift (segalMap.{u} n)) := by
  let F1 : SSet.{u} := (fibre proj.{u} (NFin.vertex 1) : SSet.{u})
  let Fn : SSet.{u} := (fibre proj.{u} (NFin.vertex n) : SSet.{u})
  let P : SSet.{u} := Limits.piObj (fun _ : Fin n => F1)
  let g : P ⟶ Fn :=
    { app := fun q => TypeCat.ofHom (fun y =>
        ⟨{ φ := constNFin n q
           c := fun a b d t =>
             if ht : t < n then
               ((Limits.Pi.π (fun _ : Fin n => F1) ⟨t, ht⟩).app q y).1.c a b d 0
             else 0
           c_deg := fun a b d h => by
             funext t
             dsimp only
             split_ifs with ht
             · simp [((Limits.Pi.π (fun _ : Fin n => F1) ⟨t, ht⟩).app q y).1.c_deg a b d h]
             · rfl
           c_supp := fun a b d t ht => by
             have hnot : ¬(t < n) := not_lt.mpr ht
             simp [hnot]
           cocycle := fun a b d f hab hbd hdf => by
             funext t
             simp only [Pi.add_apply, Pi.zero_apply]
             have hsupp : ∀ s, (⟨n⟩ : FinStar.{u}).card ≤ s →
                 (if hs : s < n then
                   ((Limits.Pi.π (fun _ : Fin n => F1) ⟨s, hs⟩).app q y).1.c a b d 0
                 else 0) = 0 := by
               intro s hs
               simp [not_lt.mpr hs]
             refine Eq.trans (congrArg (_ + ·) (congrFun (push_id_of_supp _ hsupp) t)) ?_
             by_cases ht : t < n
             · simp only [dif_pos ht]
               exact fibre_cocycle_apply
                 ((Limits.Pi.π (fun _ : Fin n => F1) ⟨t, ht⟩).app q y).2 hab hbd hdf 0
             · simp [dif_neg ht] }, rfl⟩)
      naturality := fun q q' θ => by
        apply TypeCat.Hom.ext
        apply TypeCat.Fun.ext
        funext y
        apply Subtype.ext
        refine VSimplex.ext rfl ?_
        funext a b d t
        change (if ht : t < n then
            ((Limits.Pi.π (fun _ : Fin n => F1) ⟨t, ht⟩).app q' (P.map θ y)).1.c a b d 0 else 0) =
          (if ht : t < n then
            ((Limits.Pi.π (fun _ : Fin n => F1) ⟨t, ht⟩).app q y).1.c
              (θ.unop.toOrderHom a) (θ.unop.toOrderHom b) (θ.unop.toOrderHom d) 0 else 0)
        split_ifs with ht
        · have hnat := NatTrans.naturality_apply
            (Limits.Pi.π (fun _ : Fin n => F1) ⟨t, ht⟩) θ y
          exact congrArg (fun v : F1.obj q' => v.1.c a b d 0) hnat
        · rfl }
  have hfg : Limits.Pi.lift (segalMap.{u} n) ≫ g = 𝟙 Fn := by
    apply sset_hom_ext
    intro q x
    apply Subtype.ext
    apply VSimplex.ext x.2.symm
    funext a b d t
    change (if ht : t < n then
      ((Limits.Pi.π (fun _ : Fin n => F1) ⟨t, ht⟩).app q
        ((Limits.Pi.lift (segalMap.{u} n)).app q x)).1.c a b d 0
      else 0) = x.1.c a b d t
    by_cases ht : t < n
    · rw [dif_pos ht]
      have hπ : (Limits.Pi.π (fun _ : Fin n => F1) ⟨t, ht⟩).app q
          ((Limits.Pi.lift (segalMap.{u} n)).app q x) =
          (segalMap.{u} n ⟨t, ht⟩).app q x :=
        congrArg (fun ψ => ψ.app q x) (Limits.Pi.lift_π (segalMap.{u} n) ⟨t, ht⟩)
      rw [hπ]
      rfl
    · rw [dif_neg ht]
      have hcard : (x.1.φ.obj d).card = n := by rw [fibre_val_φ x]; rfl
      exact (x.1.c_supp a b d t (hcard.symm ▸ not_lt.mp ht)).symm
  have hgf : g ≫ Limits.Pi.lift (segalMap.{u} n) = 𝟙 P := by
    apply Limits.Pi.hom_ext
    intro i
    rw [Category.assoc, Limits.Pi.lift_π, Category.id_comp]
    apply sset_hom_ext
    intro q y
    apply Subtype.ext
    apply VSimplex.ext ((Limits.Pi.π (fun _ : Fin n => F1) i).app q y).2.symm
    funext a b d t
    change (if t = 0 then (if ht : i.val < n then
      ((Limits.Pi.π (fun _ : Fin n => F1) ⟨i.val, ht⟩).app q y).1.c a b d 0 else 0) else 0) =
      ((Limits.Pi.π (fun _ : Fin n => F1) i).app q y).1.c a b d t
    by_cases ht : t = 0
    · subst ht
      simp [i.isLt]
    · rw [if_neg ht]
      have hcard : (((Limits.Pi.π (fun _ : Fin n => F1) i).app q y).1.φ.obj d).card = 1 := by
        rw [fibre_val_φ ((Limits.Pi.π (fun _ : Fin n => F1) i).app q y)]
        rfl
      exact (((Limits.Pi.π (fun _ : Fin n => F1) i).app q y).1.c_supp a b d t
        (hcard.symm ▸ (by omega : 1 ≤ t))).symm
  refine ⟨g, fst Fn coherentIso.{u}, fst P coherentIso.{u}, ?_, ?_, ?_, ?_⟩
  · rw [hfg, slice, lift_fst]
  · rw [slice, lift_fst]
  · rw [hgf, slice, lift_fst]
  · rw [slice, lift_fst]

private def V : SymMonInfCat.{u} where
  tensor := Vtensor.{u}
  p := proj.{u}
  cocartesian := isCocartesianFibration_proj.{u}
  segal := fun n => ⟨segalMap.{u} n, segal_induced.{u} n, segal_equiv.{u} n⟩

/-! ### The simplicial circle `S1 = Δ[1] / ∂Δ[1]` -/

private def thresh {m : ℕ} (k i : Fin (m + 1)) : Bool :=
  decide (k.val ≠ 0 ∧ k.val ≤ i.val)

private lemma thresh_mono {m : ℕ} (k : Fin (m + 1)) {i j : Fin (m + 1)} (hij : i ≤ j)
    (hi : thresh k i = true) : thresh k j = true := by
  simp only [thresh, decide_eq_true_eq] at hi ⊢
  exact ⟨hi.1, hi.2.trans hij⟩

private def threshOf {m : ℕ} (b : Fin (m + 1) → Bool) : Fin (m + 1) :=
  if h : b 0 = false ∧ ∃ j : Fin (m + 1), b j = true then
    (Finset.univ.filter (fun j : Fin (m + 1) => b j = true)).min'
      (by
        obtain ⟨j, hj⟩ := h.2
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  else 0

private lemma thresh_threshOf_eq {m : ℕ} {b : Fin (m + 1) → Bool}
    (hb : ∀ i j : Fin (m + 1), i ≤ j → b i = true → b j = true)
    (h : b 0 = false ∧ ∃ j : Fin (m + 1), b j = true) (i : Fin (m + 1)) :
    thresh (threshOf b) i = b i := by
  let S := Finset.univ.filter (fun j : Fin (m + 1) => b j = true)
  have hne : S.Nonempty := by
    obtain ⟨j, hj⟩ := h.2
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hdef : threshOf b = S.min' hne := dif_pos h
  rw [hdef]
  have hmem : b (S.min' hne) = true := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  have hne0 : (S.min' hne).val ≠ 0 := by
    intro h0
    have hz : S.min' hne = 0 := Fin.ext h0
    rw [hz] at hmem
    rw [h.1] at hmem
    exact absurd hmem (by decide)
  cases hbi : b i
  · simp only [thresh, decide_eq_false_iff_not, not_and]
    intro _ hle
    have htrue := hb (S.min' hne) i hle hmem
    rw [hbi] at htrue
    exact absurd htrue (by decide)
  · simp only [thresh, decide_eq_true_eq]
    refine ⟨hne0, ?_⟩
    exact Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩)

private lemma threshOf_thresh {m : ℕ} (k : Fin (m + 1)) : threshOf (thresh k) = k := by
  by_cases hk : k.val = 0
  · have hk0 : k = 0 := Fin.ext hk
    subst hk0
    have hnot : ¬(thresh (0 : Fin (m + 1)) 0 = false ∧
        ∃ j : Fin (m + 1), thresh (0 : Fin (m + 1)) j = true) := by
      rintro ⟨_, j, hj⟩
      simp [thresh] at hj
    exact dif_neg hnot
  · have h0 : thresh k 0 = false := by
      simp [thresh, hk]
    have hkk : thresh k k = true := by
      simp [thresh, hk]
    have hcond : thresh k 0 = false ∧ ∃ j : Fin (m + 1), thresh k j = true := ⟨h0, k, hkk⟩
    let S := Finset.univ.filter (fun j : Fin (m + 1) => thresh k j = true)
    have hne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkk⟩⟩
    have hdef : threshOf (thresh k) = S.min' hne := dif_pos hcond
    rw [hdef]
    apply le_antisymm
    · exact Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkk⟩)
    · have hm := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
      simp only [thresh, decide_eq_true_eq] at hm
      exact hm.2

private def s1Pull {m' m : ℕ} (θ : Fin (m' + 1) →o Fin (m + 1)) (k : Fin (m + 1)) :
    Fin (m' + 1) :=
  threshOf (fun j => thresh k (θ j))

private lemma s1Pull_id {m : ℕ} (k : Fin (m + 1)) : s1Pull OrderHom.id k = k :=
  threshOf_thresh k

private lemma s1Pull_comp {m'' m' m : ℕ}
    (θ₂ : Fin (m'' + 1) →o Fin (m' + 1)) (θ₁ : Fin (m' + 1) →o Fin (m + 1)) (k : Fin (m + 1)) :
    s1Pull θ₂ (s1Pull θ₁ k) = s1Pull (θ₁.comp θ₂) k := by
  let b₁ : Fin (m' + 1) → Bool := fun j => thresh k (θ₁ j)
  have hb₁ : ∀ i j, i ≤ j → b₁ i = true → b₁ j = true :=
    fun _ _ hij hi => thresh_mono k (θ₁.monotone hij) hi
  by_cases h1 : b₁ 0 = false ∧ ∃ j : Fin (m' + 1), b₁ j = true
  · change threshOf (fun i => thresh (threshOf b₁) (θ₂ i)) = threshOf (fun i => b₁ (θ₂ i))
    congr 1
    funext i
    exact thresh_threshOf_eq hb₁ h1 (θ₂ i)
  · have hzero : s1Pull θ₁ k = 0 := dif_neg h1
    rw [hzero]
    have hLHS : s1Pull θ₂ (0 : Fin (m' + 1)) = 0 := by
      dsimp only [s1Pull, threshOf]
      rw [dif_neg]
      rintro ⟨_, j, hj⟩
      simp [thresh] at hj
    have hRHS : s1Pull (θ₁.comp θ₂) k = 0 := by
      dsimp only [s1Pull, threshOf]
      rw [dif_neg]
      rintro ⟨h0, i, hi⟩
      have hb0 : b₁ 0 = false := by
        cases h0' : b₁ 0
        · rfl
        · have ht := hb₁ 0 (θ₂ 0) (Fin.zero_le _) h0'
          change b₁ (θ₂ 0) = false at h0
          rw [h0] at ht
          exact absurd ht (by decide)
      exact h1 ⟨hb0, θ₂ i, hi⟩
    rw [hLHS, hRHS]

private lemma thresh_s1Pull_jump {m' m : ℕ} (θ : Fin (m' + 1) →o Fin (m + 1))
    (k : Fin (m + 1)) (i j : Fin (m' + 1)) :
    (thresh (s1Pull θ k) i = false ∧ thresh (s1Pull θ k) j = true) ↔
      (thresh k (θ i) = false ∧ thresh k (θ j) = true) := by
  let b : Fin (m' + 1) → Bool := fun x => thresh k (θ x)
  have hb : ∀ x y, x ≤ y → b x = true → b y = true :=
    fun _ _ hxy hx => thresh_mono k (θ.monotone hxy) hx
  by_cases h1 : b 0 = false ∧ ∃ x : Fin (m' + 1), b x = true
  · have hs : s1Pull θ k = threshOf b := rfl
    rw [hs, thresh_threshOf_eq hb h1 i, thresh_threshOf_eq hb h1 j]
  · have hz : s1Pull θ k = 0 := dif_neg h1
    rw [hz]
    constructor
    · rintro ⟨_, hj⟩
      simp [thresh] at hj
    · rintro ⟨hi, hj⟩
      have hb0 : b 0 = false := by
        cases h0' : b 0
        · rfl
        · have ht := hb 0 i (Fin.zero_le _) h0'
          change b i = false at hi
          rw [hi] at ht
          exact absurd ht (by decide)
      exact absurd ⟨hb0, j, hj⟩ h1

private def S1 : SSet.{u} where
  obj q := ULift.{u} (Fin (q.unop.len + 1))
  map θ := TypeCat.ofHom (fun x => ULift.up (s1Pull θ.unop.toOrderHom x.down))
  map_id q := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    cases x with | up k =>
    exact congrArg ULift.up (s1Pull_id k)
  map_comp θ₁ θ₂ := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    cases x with | up k =>
    exact congrArg ULift.up (s1Pull_comp θ₂.unop.toOrderHom θ₁.unop.toOrderHom k).symm

/-! ### Zero algebra diagrams `A`, `B` and the map `f : S1 ⊗ Δ[1] ⟶ V.underlying` -/

private def zeroAlg (K : SSet.{u}) : V.{u}.AlgDiagram K where
  map :=
    { app := fun _ => TypeCat.ofHom (fun x => zeroSimplex x.2)
      naturality := fun _ _ _ => rfl }
  map_p := rfl
  inert := fun _ _ _ _ _ => all_edges_cocartesian _

private lemma algDiagram_ext {K : SSet.{u}} {D₁ D₂ : V.{u}.AlgDiagram K}
    (h : D₁.map = D₂.map) : D₁ = D₂ := by
  cases D₁
  cases D₂
  simp only at h
  subst h
  rfl

private def fTerm (a_i a_j : Bool) (b_i b_j b_k : Fin 2) : ZMod 2 :=
  if a_i = false ∧ a_j = true ∧ b_i = 0 ∧ b_j = 0 ∧ b_k = 1 then 1 else 0

private lemma f_cocycle_bool (a₀ a₁ a₂ a₃ : Bool) (b₀ b₁ b₂ b₃ : Fin 2)
    (ha01 : a₀ = true → a₁ = true) (ha12 : a₁ = true → a₂ = true) (ha23 : a₂ = true → a₃ = true)
    (hb01 : b₀ ≤ b₁) (hb12 : b₁ ≤ b₂) (hb23 : b₂ ≤ b₃) :
    fTerm a₁ a₂ b₁ b₂ b₃ + fTerm a₀ a₂ b₀ b₂ b₃ +
      fTerm a₀ a₁ b₀ b₁ b₃ + fTerm a₀ a₁ b₀ b₁ b₂ = 0 := by
  revert a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
  decide

private def fMap : S1.{u} ⊗ Δ[1] ⟶ V.{u}.underlying where
  app q := TypeCat.ofHom (fun p =>
    ⟨{ φ := constNFin 1 q
       c := fun i j k t =>
         if t = 0 then
           fTerm (thresh p.1.down i) (thresh p.1.down j)
             ((stdSimplex.objEquiv p.2).toOrderHom i)
             ((stdSimplex.objEquiv p.2).toOrderHom j)
             ((stdSimplex.objEquiv p.2).toOrderHom k)
         else 0
       c_deg := fun i j k h => by
         funext t
         simp only [Pi.zero_apply]
         split_ifs with ht
         · dsimp only [fTerm]
           rw [if_neg]
           rintro ⟨hi, hj, _, hbj, hbk⟩
           have hij : i < j := lt_of_not_ge (fun hji => by
             have ht' := thresh_mono p.1.down hji hj
             rw [hi] at ht'
             exact absurd ht' (by decide))
           have hjk : j < k := lt_of_not_ge (fun hkj => by
             have hle := (stdSimplex.objEquiv p.2).toOrderHom.monotone hkj
             rw [hbj, hbk] at hle
             exact absurd hle (by decide))
           exact h ⟨hij, hjk⟩
         · rfl
       c_supp := fun i j k t ht => by
         have hne : t ≠ 0 := by
           have : (1 : ℕ) ≤ t := ht
           omega
         simp [hne]
       cocycle := fun i j k l hij hjk hkl => by
         funext t
         simp only [Pi.add_apply, Pi.zero_apply]
         have hsupp : ∀ s, (⟨1⟩ : FinStar.{u}).card ≤ s →
             (if s = 0 then
               fTerm (thresh p.1.down i) (thresh p.1.down j)
                 ((stdSimplex.objEquiv p.2).toOrderHom i)
                 ((stdSimplex.objEquiv p.2).toOrderHom j)
                 ((stdSimplex.objEquiv p.2).toOrderHom k)
             else 0) = 0 := by
           intro s hs
           have hne : s ≠ 0 := by
             have : (1 : ℕ) ≤ s := hs
             omega
           simp [hne]
         refine Eq.trans (congrArg (_ + ·) (congrFun (push_id_of_supp _ hsupp) t)) ?_
         by_cases ht : t = 0
         · subst ht
           simp only [if_true]
           exact f_cocycle_bool
             (thresh p.1.down i) (thresh p.1.down j) (thresh p.1.down k) (thresh p.1.down l)
             ((stdSimplex.objEquiv p.2).toOrderHom i) ((stdSimplex.objEquiv p.2).toOrderHom j)
             ((stdSimplex.objEquiv p.2).toOrderHom k) ((stdSimplex.objEquiv p.2).toOrderHom l)
             (thresh_mono p.1.down hij) (thresh_mono p.1.down hjk) (thresh_mono p.1.down hkl)
             ((stdSimplex.objEquiv p.2).toOrderHom.monotone hij)
             ((stdSimplex.objEquiv p.2).toOrderHom.monotone hjk)
             ((stdSimplex.objEquiv p.2).toOrderHom.monotone hkl)
         · simp [ht] }, rfl⟩)
  naturality q q' θ := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext p
    apply Subtype.ext
    refine VSimplex.ext rfl ?_
    funext i j k t
    change (if t = 0 then
        fTerm (thresh (s1Pull θ.unop.toOrderHom p.1.down) i)
          (thresh (s1Pull θ.unop.toOrderHom p.1.down) j)
          ((stdSimplex.objEquiv (Δ[1].map θ p.2)).toOrderHom i)
          ((stdSimplex.objEquiv (Δ[1].map θ p.2)).toOrderHom j)
          ((stdSimplex.objEquiv (Δ[1].map θ p.2)).toOrderHom k)
      else 0) =
      (if t = 0 then
        fTerm (thresh p.1.down (θ.unop.toOrderHom i))
          (thresh p.1.down (θ.unop.toOrderHom j))
          ((stdSimplex.objEquiv p.2).toOrderHom (θ.unop.toOrderHom i))
          ((stdSimplex.objEquiv p.2).toOrderHom (θ.unop.toOrderHom j))
          ((stdSimplex.objEquiv p.2).toOrderHom (θ.unop.toOrderHom k))
      else 0)
    by_cases ht : t = 0
    · refine (if_pos ht).trans (Eq.trans ?_ (if_pos ht).symm)
      have hbi := objEquiv_map_apply θ p.2 i
      have hbj := objEquiv_map_apply θ p.2 j
      have hbk := objEquiv_map_apply θ p.2 k
      have hiff := thresh_s1Pull_jump θ.unop.toOrderHom p.1.down i j
      dsimp only [fTerm]
      by_cases hA : thresh (s1Pull θ.unop.toOrderHom p.1.down) i = false ∧
          thresh (s1Pull θ.unop.toOrderHom p.1.down) j = true
      · have hB := hiff.mp hA
        have hEq : (thresh (s1Pull θ.unop.toOrderHom p.1.down) i = false ∧
            thresh (s1Pull θ.unop.toOrderHom p.1.down) j = true ∧
            (stdSimplex.objEquiv (Δ[1].map θ p.2)).toOrderHom i = 0 ∧
            (stdSimplex.objEquiv (Δ[1].map θ p.2)).toOrderHom j = 0 ∧
            (stdSimplex.objEquiv (Δ[1].map θ p.2)).toOrderHom k = 1) ↔
          (thresh p.1.down (θ.unop.toOrderHom i) = false ∧
            thresh p.1.down (θ.unop.toOrderHom j) = true ∧
            (stdSimplex.objEquiv p.2).toOrderHom (θ.unop.toOrderHom i) = 0 ∧
            (stdSimplex.objEquiv p.2).toOrderHom (θ.unop.toOrderHom j) = 0 ∧
            (stdSimplex.objEquiv p.2).toOrderHom (θ.unop.toOrderHom k) = 1) :=
          ⟨fun h => ⟨hB.1, hB.2, hbi ▸ h.2.2.1, hbj ▸ h.2.2.2.1, hbk ▸ h.2.2.2.2⟩,
           fun h => ⟨hA.1, hA.2, hbi.symm ▸ h.2.2.1, hbj.symm ▸ h.2.2.2.1, hbk.symm ▸ h.2.2.2.2⟩⟩
        exact if_congr hEq rfl rfl
      · have hB : ¬(thresh p.1.down (θ.unop.toOrderHom i) = false ∧
            thresh p.1.down (θ.unop.toOrderHom j) = true) := fun h => hA (hiff.mpr h)
        exact (if_neg (fun h => hA ⟨h.1, h.2.1⟩)).trans (if_neg (fun h => hB ⟨h.1, h.2.1⟩)).symm
    · exact (if_neg ht).trans (if_neg ht).symm

private lemma slice0_fMap :
    slice S1.{u} (pt 0) ≫ fMap.{u} = (zeroAlg.{u} S1.{u}).forget := by
  apply sset_hom_ext
  intro q α
  apply Subtype.ext
  apply VSimplex.ext (((slice S1.{u} (pt 0) ≫ fMap.{u}).app q α).2.trans
    (((zeroAlg.{u} S1.{u}).forget.app q α).2.symm))
  funext i j k t
  have hpt : (slice S1.{u} (pt 0)).app q α = (α, stdSimplex.const 1 0 q) :=
    (slice_app (X := S1.{u}) (pt 0) q α).trans (congrArg (α, ·) (const_pt_app (X := S1.{u}) 0 q α))
  refine (congrArg (fun p => (fMap.{u}.app q p).1.c i j k t) hpt).trans ?_
  change (if t = 0 then fTerm (thresh α.down i) (thresh α.down j) 0 0 0 else 0) = 0
  by_cases ht : t = 0
  · exact (if_pos ht).trans (if_neg (fun h => absurd h.2.2.2.2 (by decide)))
  · exact if_neg ht

private lemma slice1_fMap :
    slice S1.{u} (pt 1) ≫ fMap.{u} = (zeroAlg.{u} S1.{u}).forget := by
  apply sset_hom_ext
  intro q α
  apply Subtype.ext
  apply VSimplex.ext (((slice S1.{u} (pt 1) ≫ fMap.{u}).app q α).2.trans
    (((zeroAlg.{u} S1.{u}).forget.app q α).2.symm))
  funext i j k t
  have hpt : (slice S1.{u} (pt 1)).app q α = (α, stdSimplex.const 1 1 q) :=
    (slice_app (X := S1.{u}) (pt 1) q α).trans (congrArg (α, ·) (const_pt_app (X := S1.{u}) 1 q α))
  refine (congrArg (fun p => (fMap.{u}.app q p).1.c i j k t) hpt).trans ?_
  change (if t = 0 then fTerm (thresh α.down i) (thresh α.down j) 1 1 1 else 0) = 0
  by_cases ht : t = 0
  · exact (if_pos ht).trans (if_neg (fun h => absurd h.2.2.1 (by decide)))
  · exact if_neg ht

private lemma liftsAt_fMap (i : S1.{u} _⦋0⦌) :
    SymMonInfCat.LiftsAt (zeroAlg.{u} S1.{u}) (zeroAlg.{u} S1.{u}) fMap.{u} i := by
  refine ⟨zeroAlg.{u} Δ[1], algDiagram_ext rfl, algDiagram_ext rfl, ?_⟩
  apply sset_hom_ext
  intro q β
  apply Subtype.ext
  apply VSimplex.ext (((zeroAlg.{u} Δ[1]).forget.app q β).2.trans
    (((lift (SSet.const i) (𝟙 Δ[1]) ≫ fMap.{u}).app q β).2.symm))
  funext a b d t
  have hi0 : ((SSet.const i : Δ[1] ⟶ S1.{u}).app q β).down = 0 := by
    have hi : i.down = 0 := Fin.ext (Nat.lt_one_iff.mp i.down.isLt)
    change s1Pull (q.unop.const ⦋0⦌ 0).toOrderHom i.down = 0
    rw [hi]
    dsimp only [s1Pull, threshOf]
    rw [dif_neg]
    rintro ⟨_, j, hj⟩
    simp [thresh] at hj
  have hpt : (lift (SSet.const i) (𝟙 Δ[1])).app q β =
      (ULift.up (0 : Fin (q.unop.len + 1)), β) :=
    (lift_app (SSet.const i) (𝟙 Δ[1]) q β).trans (congrArg (·, β) (congrArg ULift.up hi0))
  refine Eq.trans ?_ (congrArg (fun p => (fMap.{u}.app q p).1.c a b d t) hpt).symm
  change (0 : ZMod 2) = (if t = 0 then
    fTerm (thresh (0 : Fin (q.unop.len + 1)) a) (thresh (0 : Fin (q.unop.len + 1)) b)
      ((stdSimplex.objEquiv β).toOrderHom a)
      ((stdSimplex.objEquiv β).toOrderHom b)
      ((stdSimplex.objEquiv β).toOrderHom d) else 0)
  symm
  by_cases ht : t = 0
  · exact (if_pos ht).trans (if_neg (fun h => by simp [thresh] at h))
  · exact if_neg ht

/-! ### Monotone order-hom constructors for `Fin 3` and `Fin 4` -/

private def mkOrd2 {n : ℕ} (a b c : Fin n) (hab : a ≤ b) (hbc : b ≤ c) : Fin 3 →o Fin n where
  toFun := fun i => if i.1 = 0 then a else if i.1 = 1 then b else c
  monotone' := fun x y hxy => by
    fin_cases x <;> fin_cases y <;> simp_all
    exact hab.trans hbc

private def mkOrd3 {n : ℕ} (a b c d : Fin n) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    Fin 4 →o Fin n where
  toFun := fun i => if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else d
  monotone' := fun x y hxy => by
    fin_cases x <;> fin_cases y <;> simp_all
    · exact hab.trans hbc
    · exact (hab.trans hbc).trans hcd
    · exact hbc.trans hcd

private def ord2_000 : Fin 3 →o Fin 2 := mkOrd2 0 0 0 (by decide) (by decide)
private def ord2_001 : Fin 3 →o Fin 2 := mkOrd2 0 0 1 (by decide) (by decide)
private def ord2_011 : Fin 3 →o Fin 2 := mkOrd2 0 1 1 (by decide) (by decide)
private def ord2_111 : Fin 3 →o Fin 2 := mkOrd2 1 1 1 (by decide) (by decide)

private def ord3_0001 : Fin 4 →o Fin 2 := mkOrd3 0 0 0 1 (by decide) (by decide) (by decide)
private def ord3_0011 : Fin 4 →o Fin 2 := mkOrd3 0 0 1 1 (by decide) (by decide) (by decide)
private def ord3_0111 : Fin 4 →o Fin 2 := mkOrd3 0 1 1 1 (by decide) (by decide) (by decide)

private def ord3_0012 : Fin 4 →o Fin 3 := mkOrd3 0 0 1 2 (by decide) (by decide) (by decide)
private def ord3_0112 : Fin 4 →o Fin 3 := mkOrd3 0 1 1 2 (by decide) (by decide) (by decide)
private def ord3_0122 : Fin 4 →o Fin 3 := mkOrd3 0 1 2 2 (by decide) (by decide) (by decide)

private def ord2_012 : Fin 3 →o Fin 3 := mkOrd2 0 1 2 (by decide) (by decide)
private def ord2_002 : Fin 3 →o Fin 3 := mkOrd2 0 0 2 (by decide) (by decide)
private def ord2_022 : Fin 3 →o Fin 3 := mkOrd2 0 2 2 (by decide) (by decide)
private def ord2_001_3 : Fin 3 →o Fin 3 := mkOrd2 0 0 1 (by decide) (by decide)
private def ord2_011_3 : Fin 3 →o Fin 3 := mkOrd2 0 1 1 (by decide) (by decide)
private def ord2_112 : Fin 3 →o Fin 3 := mkOrd2 1 1 2 (by decide) (by decide)
private def ord2_122 : Fin 3 →o Fin 3 := mkOrd2 1 2 2 (by decide) (by decide)

/-! ### Contradiction: `fMap` does not lift to `CAlg(V)^{S1}` -/

private lemma not_lifts_fMap :
    ¬ SymMonInfCat.Lifts (zeroAlg.{u} S1.{u}) (zeroAlg.{u} S1.{u}) fMap.{u} := by
  rintro ⟨F, hF0, hF1, h, hh2, hh1, hh0⟩
  have hF0_map : (slice S1.{u} (pt 0) ▷ NFin.{u}) ≫ F.map = (zeroAlg.{u} S1.{u}).map :=
    congrArg SymMonInfCat.AlgDiagram.map hF0
  have hF1_map : (slice S1.{u} (pt 1) ▷ NFin.{u}) ≫ F.map = (zeroAlg.{u} S1.{u}).map :=
    congrArg SymMonInfCat.AlgDiagram.map hF1
  -- Evaluate `F.map` on a 2-simplex `(α, β, γ^* mk₁ g)`
  let face2 : ((⟨2⟩ : FinStar.{u}) ⟶ ⟨1⟩) → Fin 3 → (Fin 3 →o Fin 2) → (Fin 3 →o Fin 2) →
      ℕ → ZMod 2 :=
    fun g α β γ =>
      (F.map.app (op ⦋2⦌) ((ULift.up α, stdSimplex.objMk β),
        NFin.{u}.map (Quiver.Hom.op (SimplexCategory.Hom.mk γ)) (ComposableArrows.mk₁ g))).c 0 1 2
  have hface2_const0 : ∀ g α γ, face2 g α ord2_000 γ = 0 := by
    intro g α γ
    have hβ : stdSimplex.objMk.{u} ord2_000 = stdSimplex.const 1 0 (op ⦋2⦌) := by
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
      match i with | 0 => rfl | 1 => rfl | 2 => rfl
    have heq := congrArg (fun ψ => (ψ.app (op ⦋2⦌) (ULift.up α,
      NFin.{u}.map (Quiver.Hom.op (SimplexCategory.Hom.mk γ)) (ComposableArrows.mk₁ g))).c 0 1 2) hF0_map
    have hpt : ((slice S1.{u} (pt 0)).app (op ⦋2⦌) (ULift.up α)) =
        (ULift.up α, stdSimplex.objMk.{u} ord2_000) :=
      (slice_app (X := S1.{u}) (pt 0) (op ⦋2⦌) (ULift.up α)).trans
        (congrArg (ULift.up α, ·) ((const_pt_app (X := S1.{u}) 0 (op ⦋2⦌) (ULift.up α)).trans hβ.symm))
    exact (congrArg (fun p => (F.map.app (op ⦋2⦌) (p,
      NFin.{u}.map (Quiver.Hom.op (SimplexCategory.Hom.mk γ)) (ComposableArrows.mk₁ g))).c 0 1 2)
      hpt.symm).trans heq
  have hface2_const1 : ∀ g α γ, face2 g α ord2_111 γ = 0 := by
    intro g α γ
    have hβ : stdSimplex.objMk.{u} ord2_111 = stdSimplex.const 1 1 (op ⦋2⦌) := by
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i
      match i with | 0 => rfl | 1 => rfl | 2 => rfl
    have heq := congrArg (fun ψ => (ψ.app (op ⦋2⦌) (ULift.up α,
      NFin.{u}.map (Quiver.Hom.op (SimplexCategory.Hom.mk γ)) (ComposableArrows.mk₁ g))).c 0 1 2) hF1_map
    have hpt : ((slice S1.{u} (pt 1)).app (op ⦋2⦌) (ULift.up α)) =
        (ULift.up α, stdSimplex.objMk.{u} ord2_111) :=
      (slice_app (X := S1.{u}) (pt 1) (op ⦋2⦌) (ULift.up α)).trans
        (congrArg (ULift.up α, ·) ((const_pt_app (X := S1.{u}) 1 (op ⦋2⦌) (ULift.up α)).trans hβ.symm))
    exact (congrArg (fun p => (F.map.app (op ⦋2⦌) (p,
      NFin.{u}.map (Quiver.Hom.op (SimplexCategory.Hom.mk γ)) (ComposableArrows.mk₁ g))).c 0 1 2)
      hpt.symm).trans heq
  -- Cocycle equation of `F.map` on a 3-simplex `(α, β, γ^* mk₁ g)`
  have hprism : ∀ (g : (⟨2⟩ : FinStar.{u}) ⟶ ⟨1⟩) (α : Fin 4) (β γ : Fin 4 →o Fin 2),
      let d0 := face2 g (s1Pull (SimplexCategory.δ 0).toOrderHom α)
        (β.comp (SimplexCategory.δ 0).toOrderHom) (γ.comp (SimplexCategory.δ 0).toOrderHom)
      let d1 := face2 g (s1Pull (SimplexCategory.δ 1).toOrderHom α)
        (β.comp (SimplexCategory.δ 1).toOrderHom) (γ.comp (SimplexCategory.δ 1).toOrderHom)
      let d2 := face2 g (s1Pull (SimplexCategory.δ 2).toOrderHom α)
        (β.comp (SimplexCategory.δ 2).toOrderHom) (γ.comp (SimplexCategory.δ 2).toOrderHom)
      let d3 := face2 g (s1Pull (SimplexCategory.δ 3).toOrderHom α)
        (β.comp (SimplexCategory.δ 3).toOrderHom) (γ.comp (SimplexCategory.δ 3).toOrderHom)
      (γ 2 = 1 → γ 3 = 1 → d0 0 + d1 0 + d2 0 + d3 0 = 0) ∧
      (γ 2 = 0 → γ 3 = 1 → d0 0 + d1 0 + d2 0 + push g d3 0 = 0) := by
    intro g α β γ
    let φ3 : NFin.{u} _⦋3⦌ := NFin.{u}.map (Quiver.Hom.op (SimplexCategory.Hom.mk γ)) (ComposableArrows.mk₁ g)
    let x := F.map.app (op ⦋3⦌) ((ULift.up α, stdSimplex.objMk β), φ3)
    have hface : ∀ (s : Fin 4),
        x.c (s.succAbove 0) (s.succAbove 1) (s.succAbove 2) =
        face2 g (s1Pull (SimplexCategory.δ s).toOrderHom α)
          (β.comp (SimplexCategory.δ s).toOrderHom) (γ.comp (SimplexCategory.δ s).toOrderHom) := by
      intro s
      let δs : op ⦋3⦌ ⟶ op ⦋2⦌ := (SimplexCategory.δ s).op
      let pt3 : ((S1.{u} ⊗ Δ[1]) ⊗ NFin.{u}) _⦋3⦌ := ((ULift.up α, stdSimplex.objMk.{u} β), φ3)
      have hnat := congrArg (fun ψ => ψ pt3) (F.map.naturality δs)
      have hφ_eq : NFin.{u}.map δs φ3 =
          NFin.{u}.map (Quiver.Hom.op (SimplexCategory.Hom.mk (γ.comp (SimplexCategory.δ s).toOrderHom)))
            (ComposableArrows.mk₁ g) :=
        congrArg (fun ψ => ψ (ComposableArrows.mk₁ g : NFin.{u} _⦋1⦌))
          ((NFin.{u}.map_comp (Quiver.Hom.op (SimplexCategory.Hom.mk γ)) (SimplexCategory.δ s).op).symm.trans
            (congrArg NFin.{u}.map ((op_comp (f := SimplexCategory.δ s) (g := SimplexCategory.Hom.mk γ)).symm.trans
              (congrArg Quiver.Hom.op (simplex_comp_mk (SimplexCategory.δ s) γ)))))
      have harg : (((S1.{u} ⊗ Δ[1]) ⊗ NFin.{u}).map δs pt3) =
          ((ULift.up (s1Pull (SimplexCategory.δ s).toOrderHom α),
            stdSimplex.objMk.{u} (β.comp (SimplexCategory.δ s).toOrderHom)),
            NFin.{u}.map (Quiver.Hom.op (SimplexCategory.Hom.mk (γ.comp (SimplexCategory.δ s).toOrderHom)))
              (ComposableArrows.mk₁ g)) := by
        refine Prod.ext (Prod.ext rfl (stdSimplex_map_objMk _ _)) hφ_eq
      change F.map.app (op ⦋2⦌) (((S1.{u} ⊗ Δ[1]) ⊗ NFin.{u}).map δs pt3) = Vtensor.{u}.map δs x at hnat
      rw [harg] at hnat
      exact (congrArg (fun v : VSimplex.{u} 2 => v.c 0 1 2) hnat).symm
    have hxφ : x.φ = φ3 :=
      congrArg (fun ψ => ψ.app (op ⦋3⦌) ((ULift.up α, stdSimplex.objMk β), φ3)) F.map_p
    have hcoc := x.cocycle 0 1 2 3 (by decide) (by decide) (by decide)
    have hd0 : x.c 1 2 3 = face2 g (s1Pull (SimplexCategory.δ 0).toOrderHom α)
        (β.comp (SimplexCategory.δ 0).toOrderHom) (γ.comp (SimplexCategory.δ 0).toOrderHom) :=
      hface 0
    have hd1 : x.c 0 2 3 = face2 g (s1Pull (SimplexCategory.δ 1).toOrderHom α)
        (β.comp (SimplexCategory.δ 1).toOrderHom) (γ.comp (SimplexCategory.δ 1).toOrderHom) :=
      hface 1
    have hd2 : x.c 0 1 3 = face2 g (s1Pull (SimplexCategory.δ 2).toOrderHom α)
        (β.comp (SimplexCategory.δ 2).toOrderHom) (γ.comp (SimplexCategory.δ 2).toOrderHom) :=
      hface 2
    have hd3 : x.c 0 1 2 = face2 g (s1Pull (SimplexCategory.δ 3).toOrderHom α)
        (β.comp (SimplexCategory.δ 3).toOrderHom) (γ.comp (SimplexCategory.δ 3).toOrderHom) :=
      hface 3
    have hpush_eq : ∀ (ψ : NFin.{u} _⦋3⦌) (hψ : ψ = φ3),
        push (ψ.map (homOfLE (by decide : (2 : Fin 4) ≤ 3))) (x.c 0 1 2) =
        push ((ComposableArrows.mk₁ g).map
          (homOfLE (γ.monotone (by decide : (2 : Fin 4) ≤ 3)))) (x.c 0 1 2) := by
      intro ψ hψ
      subst hψ
      exact congrArg (fun m => push m (x.c 0 1 2))
        (nfin_map_map (SimplexCategory.Hom.mk γ) (ComposableArrows.mk₁ g : NFin.{u} _⦋1⦌)
          (by decide : (2 : Fin 4) ≤ 3))
    have hmk := push_mk₁_map g (γ.monotone (by decide : (2 : Fin 4) ≤ 3)) (x.c 0 1 2)
    have hcoc' := congrFun hcoc 0
    simp only [Pi.add_apply, Pi.zero_apply] at hcoc'
    rw [hpush_eq x.φ hxφ] at hcoc'
    refine ⟨fun h2 h3 => ?_, fun h2 h3 => ?_⟩
    · have hsupp : ∀ t, (⟨1⟩ : FinStar.{u}).card ≤ t → x.c 0 1 2 t = 0 := by
        intro t ht
        have hcard : (x.φ.obj 2).card = 1 := by
          rw [hxφ]
          change ((ComposableArrows.mk₁ g).obj (γ 2)).card = 1
          rw [h2]; rfl
        exact x.c_supp 0 1 2 t (hcard.symm ▸ ht)
      rw [hmk.2.1 h2 h3 hsupp, hd0, hd1, hd2, hd3] at hcoc'
      exact hcoc'
    · rw [hmk.2.2 h2 h3, hd0, hd1, hd2, hd3] at hcoc'
      exact hcoc'
  -- Step A: For any `g : ⟨2⟩ ⟶ ⟨1⟩`, sum the 6 prism equations
  have hStepA : ∀ g : (⟨2⟩ : FinStar.{u}) ⟶ ⟨1⟩,
      let c1T1 := face2 g 1 ord2_001 ord2_111
      let c1T2 := face2 g 2 ord2_011 ord2_111
      let c2T1 := face2 g 1 ord2_001 ord2_000
      let c2T2 := face2 g 2 ord2_011 ord2_000
      push g (c2T1 + c2T2) 0 = c1T1 0 + c1T2 0 := by
    intro g
    have eP1 := (hprism g 2 ord3_0001 ord3_0111).1 rfl rfl
    have eP2 := (hprism g 1 ord3_0001 ord3_0011).1 rfl rfl
    have eP3 := (hprism g 1 ord3_0011 ord3_0001).2 rfl rfl
    have eQ1 := (hprism g 3 ord3_0011 ord3_0111).1 rfl rfl
    have eQ2 := (hprism g 3 ord3_0111 ord3_0011).1 rfl rfl
    have eQ3 := (hprism g 2 ord3_0111 ord3_0001).2 rfl rfl
    -- Rewrite all concrete face compositions
    have hs1 : s1Pull (SimplexCategory.δ 0).toOrderHom (2 : Fin 4) = 1 := by decide
    have hs2 : s1Pull (SimplexCategory.δ 1).toOrderHom (2 : Fin 4) = 1 := by decide
    have hs3 : s1Pull (SimplexCategory.δ 2).toOrderHom (2 : Fin 4) = 2 := by decide
    have hs4 : s1Pull (SimplexCategory.δ 3).toOrderHom (2 : Fin 4) = 2 := by decide
    have hs5 : s1Pull (SimplexCategory.δ 0).toOrderHom (1 : Fin 4) = 0 := by decide
    have hs6 : s1Pull (SimplexCategory.δ 1).toOrderHom (1 : Fin 4) = 1 := by decide
    have hs7 : s1Pull (SimplexCategory.δ 2).toOrderHom (1 : Fin 4) = 1 := by decide
    have hs8 : s1Pull (SimplexCategory.δ 3).toOrderHom (1 : Fin 4) = 1 := by decide
    have hs9 : s1Pull (SimplexCategory.δ 0).toOrderHom (3 : Fin 4) = 2 := by decide
    have hs10 : s1Pull (SimplexCategory.δ 1).toOrderHom (3 : Fin 4) = 2 := by decide
    have hs11 : s1Pull (SimplexCategory.δ 2).toOrderHom (3 : Fin 4) = 2 := by decide
    have hs12 : s1Pull (SimplexCategory.δ 3).toOrderHom (3 : Fin 4) = 0 := by decide
    have hb1 : ord3_0001.comp (SimplexCategory.δ 0).toOrderHom = ord2_001 := by
      ext x; fin_cases x <;> decide
    have hb2 : ord3_0001.comp (SimplexCategory.δ 1).toOrderHom = ord2_001 := by
      ext x; fin_cases x <;> decide
    have hb3 : ord3_0001.comp (SimplexCategory.δ 2).toOrderHom = ord2_001 := by
      ext x; fin_cases x <;> decide
    have hb4 : ord3_0001.comp (SimplexCategory.δ 3).toOrderHom = ord2_000 := by
      ext x; fin_cases x <;> decide
    have hb5 : ord3_0011.comp (SimplexCategory.δ 0).toOrderHom = ord2_011 := by
      ext x; fin_cases x <;> decide
    have hb6 : ord3_0011.comp (SimplexCategory.δ 1).toOrderHom = ord2_011 := by
      ext x; fin_cases x <;> decide
    have hb7 : ord3_0011.comp (SimplexCategory.δ 2).toOrderHom = ord2_001 := by
      ext x; fin_cases x <;> decide
    have hb8 : ord3_0011.comp (SimplexCategory.δ 3).toOrderHom = ord2_001 := by
      ext x; fin_cases x <;> decide
    have hb9 : ord3_0111.comp (SimplexCategory.δ 0).toOrderHom = ord2_111 := by
      ext x; fin_cases x <;> decide
    have hb10 : ord3_0111.comp (SimplexCategory.δ 1).toOrderHom = ord2_011 := by
      ext x; fin_cases x <;> decide
    have hb11 : ord3_0111.comp (SimplexCategory.δ 2).toOrderHom = ord2_011 := by
      ext x; fin_cases x <;> decide
    have hb12 : ord3_0111.comp (SimplexCategory.δ 3).toOrderHom = ord2_011 := by
      ext x; fin_cases x <;> decide
    rw [hs1, hs2, hs3, hs4, hb1, hb2, hb3, hb4, hb9, hb10, hb11, hb12,
      hface2_const0 g 2 ord2_011] at eP1
    rw [hs5, hs6, hs7, hs8, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8,
      hface2_const0 g 1 ord2_001] at eP2
    rw [hs5, hs6, hs7, hs8, hb5, hb6, hb7, hb8, hb1, hb2, hb3, hb4] at eP3
    rw [hs9, hs10, hs11, hs12, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12] at eQ1
    rw [hs9, hs10, hs11, hs12, hb9, hb10, hb11, hb12, hb5, hb6, hb7, hb8,
      hface2_const1 g 2 ord2_011] at eQ2
    rw [hs1, hs2, hs3, hs4, hb9, hb10, hb11, hb12, hb1, hb2, hb3, hb4,
      hface2_const1 g 1 ord2_001] at eQ3
    simp only [Pi.zero_apply] at eP1 eP2 eQ2 eQ3
    have hsum : (face2 g 1 ord2_001 ord2_111 0 + face2 g 1 ord2_001 ord2_011 0 +
        face2 g 2 ord2_001 ord2_011 0 + 0) +
      (face2 g 0 ord2_001 ord2_011 0 + face2 g 1 ord2_001 ord2_011 0 +
        face2 g 1 ord2_001 ord2_001 0 + 0) +
      (face2 g 0 ord2_011 ord2_001 0 + face2 g 1 ord2_011 ord2_001 0 +
        face2 g 1 ord2_001 ord2_001 0 + push g (face2 g 1 ord2_001 ord2_000) 0) +
      (face2 g 2 ord2_011 ord2_111 0 + face2 g 2 ord2_011 ord2_011 0 +
        face2 g 2 ord2_001 ord2_011 0 + face2 g 0 ord2_001 ord2_011 0) +
      (0 + face2 g 2 ord2_011 ord2_011 0 + face2 g 2 ord2_011 ord2_001 0 +
        face2 g 0 ord2_011 ord2_001 0) +
      (0 + face2 g 1 ord2_011 ord2_001 0 + face2 g 2 ord2_011 ord2_001 0 +
        push g (face2 g 2 ord2_011 ord2_000) 0) = 0 := by
      rw [eP1, eP2, eP3, eQ1, eQ2, eQ3]; simp
    have hsimp : push g (face2 g 1 ord2_001 ord2_000 + face2 g 2 ord2_011 ord2_000) 0 +
        (face2 g 1 ord2_001 ord2_111 0 + face2 g 2 ord2_011 ord2_111 0) = 0 := by
      rw [push_add, Pi.add_apply]
      have hring :
          (face2 g 1 ord2_001 ord2_111 0 + face2 g 1 ord2_001 ord2_011 0 +
            face2 g 2 ord2_001 ord2_011 0 + 0) +
          (face2 g 0 ord2_001 ord2_011 0 + face2 g 1 ord2_001 ord2_011 0 +
            face2 g 1 ord2_001 ord2_001 0 + 0) +
          (face2 g 0 ord2_011 ord2_001 0 + face2 g 1 ord2_011 ord2_001 0 +
            face2 g 1 ord2_001 ord2_001 0 + push g (face2 g 1 ord2_001 ord2_000) 0) +
          (face2 g 2 ord2_011 ord2_111 0 + face2 g 2 ord2_011 ord2_011 0 +
            face2 g 2 ord2_001 ord2_011 0 + face2 g 0 ord2_001 ord2_011 0) +
          (0 + face2 g 2 ord2_011 ord2_011 0 + face2 g 2 ord2_011 ord2_001 0 +
            face2 g 0 ord2_011 ord2_001 0) +
          (0 + face2 g 1 ord2_011 ord2_001 0 + face2 g 2 ord2_011 ord2_001 0 +
            push g (face2 g 2 ord2_011 ord2_000) 0) =
          (push g (face2 g 1 ord2_001 ord2_000) 0 + push g (face2 g 2 ord2_011 ord2_000) 0) +
            (face2 g 1 ord2_001 ord2_111 0 + face2 g 2 ord2_011 ord2_111 0) +
          2 * (face2 g 1 ord2_001 ord2_011 0 + face2 g 2 ord2_001 ord2_011 0 +
            face2 g 0 ord2_001 ord2_011 0 + face2 g 1 ord2_001 ord2_001 0 +
            face2 g 0 ord2_011 ord2_001 0 + face2 g 1 ord2_011 ord2_001 0 +
            face2 g 2 ord2_011 ord2_011 0 + face2 g 2 ord2_011 ord2_001 0) := by ring
      rw [hring, (by decide : (2 : ZMod 2) = 0), zero_mul, add_zero] at hsum
      exact hsum
    exact zmod2_eq_of_add_eq_zero hsimp
  -- Note `face2 g α β ord2_000` and `face2 g α β ord2_111` are independent of `g`
  have hord2_000_eq : SimplexCategory.Hom.mk ord2_000 = ⦋2⦌.const ⦋1⦌ 0 := by
    apply SimplexCategory.Hom.ext; ext x; match x with | 0 => rfl | 1 => rfl | 2 => rfl
  have hord2_111_eq : SimplexCategory.Hom.mk ord2_111 = ⦋2⦌.const ⦋1⦌ 1 := by
    apply SimplexCategory.Hom.ext; ext x; match x with | 0 => rfl | 1 => rfl | 2 => rfl
  let c1 : Fin 3 → (Fin 3 →o Fin 2) → ℕ → ZMod 2 := fun α β =>
    (F.map.app (op ⦋2⦌) ((ULift.up α, stdSimplex.objMk β), constNFin 1 (op ⦋2⦌))).c 0 1 2
  let c2 : Fin 3 → (Fin 3 →o Fin 2) → ℕ → ZMod 2 := fun α β =>
    (F.map.app (op ⦋2⦌) ((ULift.up α, stdSimplex.objMk β), constNFin 2 (op ⦋2⦌))).c 0 1 2
  have hface2_c1 : ∀ g α β, face2 g α β ord2_111 = c1 α β := by
    intro g α β
    dsimp only [face2, c1]
    rw [hord2_111_eq, nfin_map_const1_mk₁]
  have hface2_c2 : ∀ g α β, face2 g α β ord2_000 = c2 α β := by
    intro g α β
    dsimp only [face2, c2]
    rw [hord2_000_eq, nfin_map_const0_mk₁]
  -- Step B: Plug in `rho 2 0`, `rho 2 1`, and `mul2` to get `c1 T1 + c1 T2 = 0`
  have hStepB : c1 1 ord2_001 0 + c1 2 ord2_011 0 = 0 := by
    let v : ℕ → ZMod 2 := c2 1 ord2_001 + c2 2 ord2_011
    let s : ZMod 2 := c1 1 ord2_001 0 + c1 2 ord2_011 0
    have hfor : ∀ g : (⟨2⟩ : FinStar.{u}) ⟶ ⟨1⟩, push g v 0 = s := by
      intro g
      have hA := hStepA g
      rw [hface2_c1, hface2_c1, hface2_c2, hface2_c2] at hA
      exact hA
    have h0 : v 0 = s := by
      have := hfor (FinStar.rho.{u} 2 0)
      rwa [push_rho] at this
    have h1 : v 1 = s := by
      have := hfor (FinStar.rho.{u} 2 1)
      rwa [push_rho] at this
    have hm : v 0 + v 1 = s := by
      have := hfor mul2.{u}
      rwa [push_mul2] at this
    rw [h0, h1, zmod2_add_self] at hm
    exact hm.symm
  -- Step C: Evaluate the homotopy `h : S1 ⊗ Δ[2] ⟶ V.underlying` on the 3 tetrahedra
  let hFace2 : Fin 3 → (Fin 3 →o Fin 3) → ZMod 2 := fun α γ =>
    (h.app (op ⦋2⦌) (ULift.up α, stdSimplex.objMk γ)).1.c 0 1 2 0
  have htet : ∀ (α : Fin 4) (γ : Fin 4 →o Fin 3),
      hFace2 (s1Pull (SimplexCategory.δ 0).toOrderHom α) (γ.comp (SimplexCategory.δ 0).toOrderHom) +
      hFace2 (s1Pull (SimplexCategory.δ 1).toOrderHom α) (γ.comp (SimplexCategory.δ 1).toOrderHom) +
      hFace2 (s1Pull (SimplexCategory.δ 2).toOrderHom α) (γ.comp (SimplexCategory.δ 2).toOrderHom) +
      hFace2 (s1Pull (SimplexCategory.δ 3).toOrderHom α) (γ.comp (SimplexCategory.δ 3).toOrderHom) =
      0 := by
    intro α γ
    let y := h.app (op ⦋3⦌) (ULift.up α, stdSimplex.objMk γ)
    have hface : ∀ (s : Fin 4),
        y.1.c (s.succAbove 0) (s.succAbove 1) (s.succAbove 2) 0 =
        hFace2 (s1Pull (SimplexCategory.δ s).toOrderHom α)
          (γ.comp (SimplexCategory.δ s).toOrderHom) := by
      intro s
      let δs : op ⦋3⦌ ⟶ op ⦋2⦌ := (SimplexCategory.δ s).op
      let pt3 : (S1.{u} ⊗ Δ[2]) _⦋3⦌ := (ULift.up α, stdSimplex.objMk.{u} γ)
      have hnat := congrArg (fun ψ => ψ pt3) (h.naturality δs)
      have harg : (S1.{u} ⊗ Δ[2]).map δs pt3 =
          (ULift.up (s1Pull (SimplexCategory.δ s).toOrderHom α),
            stdSimplex.objMk.{u} (γ.comp (SimplexCategory.δ s).toOrderHom)) :=
        Prod.ext rfl (stdSimplex_map_objMk _ _)
      change h.app (op ⦋2⦌) ((S1.{u} ⊗ Δ[2]).map δs pt3) = V.{u}.underlying.map δs y at hnat
      rw [harg] at hnat
      exact (congrArg (fun v : V.{u}.underlying _⦋2⦌ => v.1.c 0 1 2 0) hnat).symm
    have hcoc := fibre_cocycle_apply y.2
      (by decide : (0 : Fin 4) ≤ 1) (by decide : (1 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3) 0
    have hd0 : y.1.c 1 2 3 0 = _ := hface 0
    have hd1 : y.1.c 0 2 3 0 = _ := hface 1
    have hd2 : y.1.c 0 1 3 0 = _ := hface 2
    have hd3 : y.1.c 0 1 2 0 = _ := hface 3
    rw [hd0, hd1, hd2, hd3] at hcoc
    exact hcoc
  have hh2_eval : ∀ (α : Fin 3) (β : Fin 3 →o Fin 2),
      hFace2 α ((Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom.comp β) = c1 α β 0 := by
    intro α β
    have heq := congrArg (fun ψ => (ψ.app (op ⦋2⦌) (ULift.up α, stdSimplex.objMk.{u} β)).1.c 0 1 2 0) hh2
    change (h.app (op ⦋2⦌) (ULift.up α, (stdSimplex.δ 2).app (op ⦋2⦌) (stdSimplex.objMk.{u} β))).1.c 0 1 2 0 =
      (F.forget.app (op ⦋2⦌) (ULift.up α, stdSimplex.objMk.{u} β)).1.c 0 1 2 0 at heq
    rw [stdSimplex_δ_objMk] at heq
    have hF_eval : (F.forget.app (op ⦋2⦌) (ULift.up α, stdSimplex.objMk.{u} β)).1 =
        F.map.app (op ⦋2⦌) ((ULift.up α, stdSimplex.objMk.{u} β), constNFin 1 (op ⦋2⦌)) :=
      congrArg (F.map.app (op ⦋2⦌))
        (slice_app (X := S1.{u} ⊗ Δ[1]) (K := NFin.{u}) (NFin.vertex 1) (op ⦋2⦌)
          (ULift.up α, stdSimplex.objMk.{u} β))
    rw [hF_eval] at heq
    exact heq
  have hh1_eval : ∀ (α : Fin 3) (β : Fin 3 →o Fin 2),
      hFace2 α ((Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom.comp β) =
      (fMap.{u}.app (op ⦋2⦌) (ULift.up α, stdSimplex.objMk.{u} β)).1.c 0 1 2 0 := by
    intro α β
    have heq := congrArg (fun ψ => (ψ.app (op ⦋2⦌) (ULift.up α, stdSimplex.objMk.{u} β)).1.c 0 1 2 0) hh1
    change (h.app (op ⦋2⦌) (ULift.up α, (stdSimplex.δ 1).app (op ⦋2⦌) (stdSimplex.objMk.{u} β))).1.c 0 1 2 0 =
      (fMap.{u}.app (op ⦋2⦌) (ULift.up α, stdSimplex.objMk.{u} β)).1.c 0 1 2 0 at heq
    rw [stdSimplex_δ_objMk] at heq
    exact heq
  have hh0_eval : ∀ (α : Fin 3) (β : Fin 3 →o Fin 2),
      hFace2 α ((Fin.succAboveOrderEmb (0 : Fin 3)).toOrderHom.comp β) = 0 := by
    intro α β
    have hh0' : S1.{u} ◁ stdSimplex.δ 0 ≫ h =
        fst S1.{u} Δ[1] ≫ (zeroAlg.{u} S1.{u}).forget := by
      rw [hh0, slice1_fMap]
    have heq := congrArg (fun ψ => (ψ.app (op ⦋2⦌) (ULift.up α, stdSimplex.objMk.{u} β)).1.c 0 1 2 0) hh0'
    change (h.app (op ⦋2⦌) (ULift.up α, (stdSimplex.δ 0).app (op ⦋2⦌) (stdSimplex.objMk.{u} β))).1.c 0 1 2 0 = 0 at heq
    rw [stdSimplex_δ_objMk] at heq
    exact heq
  -- Evaluate on H1, H2, H3
  have eH1 := htet 1 ord3_0012
  have eH2 := htet 2 ord3_0112
  have eH3 := htet 3 ord3_0122
  have hs1 : s1Pull (SimplexCategory.δ 0).toOrderHom (1 : Fin 4) = 0 := by decide
  have hs2 : s1Pull (SimplexCategory.δ 1).toOrderHom (1 : Fin 4) = 1 := by decide
  have hs3 : s1Pull (SimplexCategory.δ 2).toOrderHom (1 : Fin 4) = 1 := by decide
  have hs4 : s1Pull (SimplexCategory.δ 3).toOrderHom (1 : Fin 4) = 1 := by decide
  have hs5 : s1Pull (SimplexCategory.δ 0).toOrderHom (2 : Fin 4) = 1 := by decide
  have hs6 : s1Pull (SimplexCategory.δ 1).toOrderHom (2 : Fin 4) = 1 := by decide
  have hs7 : s1Pull (SimplexCategory.δ 2).toOrderHom (2 : Fin 4) = 2 := by decide
  have hs8 : s1Pull (SimplexCategory.δ 3).toOrderHom (2 : Fin 4) = 2 := by decide
  have hs9 : s1Pull (SimplexCategory.δ 0).toOrderHom (3 : Fin 4) = 2 := by decide
  have hs10 : s1Pull (SimplexCategory.δ 1).toOrderHom (3 : Fin 4) = 2 := by decide
  have hs11 : s1Pull (SimplexCategory.δ 2).toOrderHom (3 : Fin 4) = 2 := by decide
  have hs12 : s1Pull (SimplexCategory.δ 3).toOrderHom (3 : Fin 4) = 0 := by decide
  have hg1 : ord3_0012.comp (SimplexCategory.δ 0).toOrderHom = ord2_012 := by
    ext x; fin_cases x <;> decide
  have hg2 : ord3_0012.comp (SimplexCategory.δ 1).toOrderHom = ord2_012 := by
    ext x; fin_cases x <;> decide
  have hg3 : ord3_0012.comp (SimplexCategory.δ 2).toOrderHom = ord2_002 := by
    ext x; fin_cases x <;> decide
  have hg4 : ord3_0012.comp (SimplexCategory.δ 3).toOrderHom = ord2_001_3 := by
    ext x; fin_cases x <;> decide
  have hg5 : ord3_0112.comp (SimplexCategory.δ 0).toOrderHom = ord2_112 := by
    ext x; fin_cases x <;> decide
  have hg6 : ord3_0112.comp (SimplexCategory.δ 1).toOrderHom = ord2_012 := by
    ext x; fin_cases x <;> decide
  have hg7 : ord3_0112.comp (SimplexCategory.δ 2).toOrderHom = ord2_012 := by
    ext x; fin_cases x <;> decide
  have hg8 : ord3_0112.comp (SimplexCategory.δ 3).toOrderHom = ord2_011_3 := by
    ext x; fin_cases x <;> decide
  have hg9 : ord3_0122.comp (SimplexCategory.δ 0).toOrderHom = ord2_122 := by
    ext x; fin_cases x <;> decide
  have hg10 : ord3_0122.comp (SimplexCategory.δ 1).toOrderHom = ord2_022 := by
    ext x; fin_cases x <;> decide
  have hg11 : ord3_0122.comp (SimplexCategory.δ 2).toOrderHom = ord2_012 := by
    ext x; fin_cases x <;> decide
  have hg12 : ord3_0122.comp (SimplexCategory.δ 3).toOrderHom = ord2_012 := by
    ext x; fin_cases x <;> decide
  rw [hs1, hs2, hs3, hs4, hg1, hg2, hg3, hg4] at eH1
  rw [hs5, hs6, hs7, hs8, hg5, hg6, hg7, hg8] at eH2
  rw [hs9, hs10, hs11, hs12, hg9, hg10, hg11, hg12] at eH3
  have hd_002 : ord2_002 = (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom.comp ord2_001 := by
    ext x; fin_cases x <;> decide
  have hd_022 : ord2_022 = (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom.comp ord2_011 := by
    ext x; fin_cases x <;> decide
  have hd_001 : ord2_001_3 = (Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom.comp ord2_001 := by
    ext x; fin_cases x <;> decide
  have hd_011 : ord2_011_3 = (Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom.comp ord2_011 := by
    ext x; fin_cases x <;> decide
  have hd_112 : ord2_112 = (Fin.succAboveOrderEmb (0 : Fin 3)).toOrderHom.comp ord2_001 := by
    ext x; fin_cases x <;> decide
  have hd_122 : ord2_122 = (Fin.succAboveOrderEmb (0 : Fin 3)).toOrderHom.comp ord2_011 := by
    ext x; fin_cases x <;> decide
  have hfT1 : hFace2 1 ord2_002 = 1 := by
    rw [hd_002, hh1_eval]
    change (if (0 : ℕ) = 0 then fTerm (thresh (1 : Fin 3) 0) (thresh (1 : Fin 3) 1)
      ((stdSimplex.objEquiv (stdSimplex.objMk.{u} (m := op ⦋2⦌) ord2_001)).toOrderHom 0)
      ((stdSimplex.objEquiv (stdSimplex.objMk.{u} (m := op ⦋2⦌) ord2_001)).toOrderHom 1)
      ((stdSimplex.objEquiv (stdSimplex.objMk.{u} (m := op ⦋2⦌) ord2_001)).toOrderHom 2) else 0) = 1
    simp only [stdSimplex.objMk, Equiv.apply_symm_apply, SimplexCategory.Hom.toOrderHom_mk]
    decide
  have hfT2 : hFace2 2 ord2_022 = 0 := by
    rw [hd_022, hh1_eval]
    change (if (0 : ℕ) = 0 then fTerm (thresh (2 : Fin 3) 0) (thresh (2 : Fin 3) 1)
      ((stdSimplex.objEquiv (stdSimplex.objMk.{u} (m := op ⦋2⦌) ord2_011)).toOrderHom 0)
      ((stdSimplex.objEquiv (stdSimplex.objMk.{u} (m := op ⦋2⦌) ord2_011)).toOrderHom 1)
      ((stdSimplex.objEquiv (stdSimplex.objMk.{u} (m := op ⦋2⦌) ord2_011)).toOrderHom 2) else 0) = 0
    simp only [stdSimplex.objMk, Equiv.apply_symm_apply, SimplexCategory.Hom.toOrderHom_mk]
    decide
  have hcT1 : hFace2 1 ord2_001_3 = c1 1 ord2_001 0 := by
    rw [hd_001, hh2_eval]
  have hcT2 : hFace2 2 ord2_011_3 = c1 2 ord2_011 0 := by
    rw [hd_011, hh2_eval]
  have hz1 : hFace2 1 ord2_112 = 0 := by
    rw [hd_112, hh0_eval]
  have hz2 : hFace2 2 ord2_122 = 0 := by
    rw [hd_122, hh0_eval]
  rw [hfT1, hcT1] at eH1
  rw [hz1, hcT2] at eH2
  rw [hz2, hfT2] at eH3
  have hfinal : (hFace2 0 ord2_012 + hFace2 1 ord2_012 + 1 + c1 1 ord2_001 0) +
      (0 + hFace2 1 ord2_012 + hFace2 2 ord2_012 + c1 2 ord2_011 0) +
      (0 + 0 + hFace2 2 ord2_012 + hFace2 0 ord2_012) = 0 := by
    rw [eH1, eH2, eH3]; simp
  have hring : (hFace2 0 ord2_012 + hFace2 1 ord2_012 + 1 + c1 1 ord2_001 0) +
      (0 + hFace2 1 ord2_012 + hFace2 2 ord2_012 + c1 2 ord2_011 0) +
      (0 + 0 + hFace2 2 ord2_012 + hFace2 0 ord2_012) =
      1 + (c1 1 ord2_001 0 + c1 2 ord2_011 0) +
      2 * (hFace2 0 ord2_012 + hFace2 1 ord2_012 + hFace2 2 ord2_012) := by ring
  rw [hring, hStepB, (by decide : (2 : ZMod 2) = 0), zero_mul, add_zero, add_zero] at hfinal
  exact absurd hfinal (by decide)

theorem main_proof : ¬ ∀ (V : SymMonInfCat.{u}) (I : SSet.{u}) (A B : V.AlgDiagram I)
    (f : I ⊗ Δ[1] ⟶ V.underlying),
    slice I (pt 0) ≫ f = A.forget → slice I (pt 1) ≫ f = B.forget →
    (∀ i : I _⦋0⦌, SymMonInfCat.LiftsAt A B f i) → SymMonInfCat.Lifts A B f := by
  intro hall
  exact not_lifts_fMap.{u} (hall V.{u} S1.{u} (zeroAlg.{u} S1.{u}) (zeroAlg.{u} S1.{u})
    fMap.{u} slice0_fMap.{u} slice1_fMap.{u} liftsAt_fMap.{u})

end OMA.S_mo_356893_Proof

theorem OMA.solution : type_of% @OMA.S_mo_356893.main :=
  OMA.S_mo_356893_Proof.main_proof

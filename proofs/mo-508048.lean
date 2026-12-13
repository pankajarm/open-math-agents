import OMAStatements.S_mo_508048
import Mathlib
-- Credit: @pankajarm

open CategoryTheory Simplicial OMA.S_mo_508048

universe u

namespace X216w7

noncomputable abbrev Xn : SSet.{u} := PosetNerve.{u} ℤᵒᵈ

/-- integer value of a vertex of a simplex -/
noncomputable def val {n : ℕ} (s : Xn.{u} _⦋n⦌) (i : Fin (n + 1)) : ℤ := OrderDual.ofDual (s.obj i).down

theorem val_anti {n : ℕ} (s : Xn.{u} _⦋n⦌) : Antitone (val s) := by
  intro i j hij
  exact (s.monotone hij : _)

theorem val_map {n m : ℕ} (s : Xn.{u} _⦋n⦌) (f : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m + 1)) :
    val (Xn.map f.op s) j = val s (f j) := rfl

/-- simplex from antitone sequence -/
noncomputable def mkS {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : Antitone f) : Xn.{u} _⦋n⦌ :=
  (show Monotone (fun i => (⟨OrderDual.toDual (f i)⟩ : ULift.{u} ℤᵒᵈ)) from
    fun _ _ h => hf h).functor

@[simp] theorem val_mkS {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : Antitone f) (i : Fin (n + 1)) :
    val (mkS.{u} f hf) i = f i := rfl

theorem ext_val {n : ℕ} {s t : Xn.{u} _⦋n⦌} (h : ∀ i, val s i = val t i) : s = t :=
  CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (h i)) (fun _ _ _ => Subsingleton.elim _ _)

theorem val_δ {n : ℕ} (s : Xn.{u} _⦋n + 1⦌) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    val (Xn.δ i s) j = val s (i.succAbove j) := rfl

/-- the inserted sequence -/
def gseq {d : ℕ} (f : Fin (d + 2) → ℤ) : Fin (d + 3) → ℤ :=
  Fin.cons (f 0) (Fin.cons (f 0 - 1) (Fin.tail f))

theorem gseq_succAbove {d : ℕ} (f : Fin (d + 2) → ℤ) (j : Fin (d + 2)) :
    gseq f ((1 : Fin (d + 3)).succAbove j) = f j := by
  cases j using Fin.cases with
  | zero => rfl
  | succ k => rfl

theorem gseq_strictAnti {d : ℕ} (f : Fin (d + 2) → ℤ) (hf : StrictAnti f) (h1 : f 1 + 1 < f 0) :
    StrictAnti (gseq f) := by
  rw [Fin.strictAnti_iff_succ_lt]
  intro i
  cases i using Fin.cases with
  | zero => show f 0 - 1 < f 0; omega
  | succ k =>
    cases k using Fin.cases with
    | zero => show f 1 < f 0 - 1; omega
    | succ m => exact hf (Fin.castSucc_lt_succ (i := m.succ))


theorem nonDeg_iff {n : ℕ} (s : Xn.{u} _⦋n⦌) : s ∈ Xn.nonDegenerate n ↔ StrictAnti (val s) := by
  rw [PartialOrder.mem_nerve_nonDegenerate_iff_strictMono]
  rfl

/-- the spine subcomplex -/
def spine : Xn.{u}.Subcomplex where
  obj _ := {s | ∀ i j, val s i ≤ val s j + 1}
  map f _s hs i j := hs _ _


/-- index type for the pairing -/
abbrev IotaT : Type := Σ d : ℕ, {f : Fin (d + 2) → ℤ // StrictAnti f ∧ f 1 + 1 < f 0}

theorem smk_eq {n m : ℕ} {x : Xn.{u} _⦋n⦌} {y : Xn.{u} _⦋m⦌} (h : SSet.S.mk x = SSet.S.mk y) :
    n = m ∧ ∀ (i : ℕ) (hi : i < n + 1) (hj : i < m + 1), val x ⟨i, hi⟩ = val y ⟨i, hj⟩ := by
  have hd := SSet.S.dim_eq_of_mk_eq h
  subst hd
  rw [SSet.S.ext_iff] at h
  subst h
  exact ⟨rfl, fun i hi hj => rfl⟩

/-- type I simplex -/
noncomputable def simp1 (s : IotaT) : Xn.{u} _⦋s.1 + 1 + 1⦌ :=
  mkS (gseq s.2.1) (gseq_strictAnti s.2.1 s.2.2.1 s.2.2.2).antitone

theorem val_simp1 (s : IotaT) (i : Fin (s.1 + 3)) : val (simp1.{u} s) i = gseq s.2.1 i := rfl

theorem val_simp2 (s : IotaT) (j : Fin (s.1 + 2)) :
    val (Xn.{u}.δ (1 : Fin (s.1 + 3)) (simp1.{u} s)) j = s.2.1 j := by
  rw [val_δ, val_simp1, gseq_succAbove]

theorem iota_ext {s t : IotaT} (hd : s.1 = t.1)
    (hv : ∀ (i : ℕ) (hi : i < s.1 + 2) (hj : i < t.1 + 2), s.2.1 ⟨i, hi⟩ = t.2.1 ⟨i, hj⟩) : s = t := by
  obtain ⟨d, f, hf⟩ := s
  obtain ⟨d', f', hf'⟩ := t
  simp only at hd
  subst hd
  have : f = f' := funext fun j => hv j.1 j.2 j.2
  subst this
  rfl

noncomputable def core : (spine.{u}).PairingCore where
  ι := IotaT
  dim s := s.1 + 1
  simplex s := simp1 s
  index _ := 1
  nonDegenerate₁ s := (nonDeg_iff _).2 (gseq_strictAnti s.2.1 s.2.2.1 s.2.2.2)
  nonDegenerate₂ s := by
    rw [nonDeg_iff]
    intro i j hij
    rw [val_simp2, val_simp2]
    exact s.2.2.1 hij
  notMem₁ s := by
    intro h
    have := h 0 2
    have h2 := s.2.2.2
    change gseq s.2.1 0 ≤ gseq s.2.1 2 + 1 at this
    change s.2.1 0 ≤ s.2.1 1 + 1 at this
    omega
  notMem₂ s := by
    intro h
    have := h 0 1
    rw [val_simp2, val_simp2] at this
    have h2 := s.2.2.2
    omega
  injective_type₁' {s t} h := by
    obtain ⟨d, f, hf⟩ := s
    obtain ⟨d', f', hf'⟩ := t
    obtain ⟨hd, -⟩ := smk_eq h
    have : d = d' := by simp only at hd; omega
    subst this
    rw [SSet.S.ext_iff] at h
    have hff : f = f' := funext fun j => by
      have := congrArg (fun x => val x ((1 : Fin (d + 3)).succAbove j)) h
      change gseq f ((1 : Fin (d + 3)).succAbove j) = gseq f' ((1 : Fin (d + 3)).succAbove j) at this
      rwa [gseq_succAbove, gseq_succAbove] at this
    subst hff
    rfl
  injective_type₂' {s t} h := by
    obtain ⟨d, f, hf⟩ := s
    obtain ⟨d', f', hf'⟩ := t
    obtain ⟨hd, -⟩ := smk_eq h
    have : d = d' := by simp only at hd; omega
    subst this
    rw [SSet.S.ext_iff] at h
    have hff : f = f' := funext fun j => by
      have := congrArg (fun x => val x j) h
      change gseq f ((1 : Fin (d + 3)).succAbove j) = gseq f' ((1 : Fin (d + 3)).succAbove j) at this
      rwa [gseq_succAbove, gseq_succAbove] at this
    subst hff
    rfl
  type₁_ne_type₂' s t h := by
    obtain ⟨hd, hv⟩ := smk_eq h
    have h0 := hv 0 (by omega) (by omega)
    have h1 := hv 1 (by omega) (by omega)
    have e0 : val (simp1.{u} s) ⟨0, by omega⟩ = s.2.1 0 := rfl
    have e1 : val (simp1.{u} s) ⟨1, by omega⟩ = s.2.1 0 - 1 := rfl
    have e0' := val_simp2.{u} t ⟨0, by omega⟩
    have e1' := val_simp2.{u} t ⟨1, by omega⟩
    have ht := t.2.2.2
    have : t.2.1 ⟨1, by omega⟩ + 1 = t.2.1 ⟨0, by omega⟩ := by
      rw [← e0', ← e1', ← h0, ← h1, e0, e1]; ring
    change t.2.1 ⟨1, by omega⟩ + 1 < t.2.1 ⟨0, by omega⟩ at ht
    omega
  surjective' x := by
    obtain ⟨n, y, hy, hy', rfl⟩ := SSet.Subcomplex.N.mk_surjective x
    show ∃ s, SSet.S.mk y = _ ∨ _
    have hs := (nonDeg_iff y).1 hy
    cases n with
    | zero =>
      exfalso
      apply hy'
      intro i j
      have hi : i = j := Fin.ext (by have h1 : (i : ℕ) < 1 := i.2; have h2 : (j : ℕ) < 1 := j.2; omega)
      subst hi
      omega
    | succ d =>
      by_cases h1 : val y 1 + 1 < val y 0
      · refine ⟨⟨d, val y, hs, h1⟩, Or.inr ?_⟩
        exact congrArg SSet.S.mk (ext_val fun j => (val_simp2 ⟨d, val y, hs, h1⟩ j).symm)
      · have h01 := hs (show (0 : Fin (d + 2)) < 1 from Fin.zero_lt_one)
        cases d with
        | zero =>
          exfalso
          apply hy'
          intro i j
          have hanti := val_anti y
          have hi0 : val y 0 ≤ val y 1 + 1 := by omega
          have hle : ∀ k : Fin 2, val y 1 ≤ val y k ∧ val y k ≤ val y 0 := fun k =>
            ⟨hanti (Fin.le_last k), hanti (Fin.zero_le k)⟩
          have := hle i
          have := hle j
          omega
        | succ e =>
          have h12 : val y 2 < val y 1 := hs (by rw [Fin.lt_def]; simp [Nat.mod_eq_of_lt])
          refine ⟨⟨e, fun j => val y ((1 : Fin (e + 3)).succAbove j),
            hs.comp_strictMono (Fin.strictMono_succAbove 1), ?_⟩, Or.inl ?_⟩
          · show val y 2 + 1 < val y 0
            omega
          · congr 1
            refine ext_val fun i => ?_
            change val y i = gseq _ i
            cases i using Fin.cases with
            | zero => rfl
            | succ k =>
              cases k using Fin.cases with
              | zero =>
                show val y 1 = val y 0 - 1
                omega
              | succ m =>
                show val y m.succ.succ = val y ((1 : Fin (e + 3)).succAbove m.succ)
                rw [show (1 : Fin (e + 3)) = Fin.succ 0 from rfl, Fin.succ_succAbove_succ,
                  Fin.succAbove_zero]

instance core_inner : (core.{u}).IsInner where
  ne_zero s := by
    show (1 : Fin (s.1 + 1 + 2)) ≠ 0
    rw [Ne, Fin.ext_iff]; simp
  ne_last s := by
    show (1 : Fin (s.1 + 1 + 2)) ≠ Fin.last _
    rw [Ne, Fin.ext_iff]; simp [Nat.mod_eq_of_lt]

/-- measure for well-foundedness -/
def mu (s : IotaT) : ℕ := s.1 + (s.2.1 0 - s.2.1 (Fin.last _)).toNat

theorem gseq_last {d : ℕ} (f : Fin (d + 2) → ℤ) : gseq f (Fin.last (d + 2)) = f (Fin.last (d + 1)) :=
  rfl

theorem anc_mu_lt (s t : IotaT) (hne : s ≠ t) (hlt : (core.{u}).type₂ s < (core.{u}).type₁ t) :
    mu s < mu t := by
  rw [SSet.Subcomplex.N.lt_iff] at hlt
  have hdim := SSet.N.dim_lt_of_lt hlt
  obtain ⟨φ, hφ, hmap⟩ := SSet.N.le_iff_exists_mono.1 hlt.le
  change s.1 + 1 < t.1 + 1 + 1 at hdim
  have hv : ∀ j : Fin (s.1 + 2), s.2.1 j = gseq t.2.1 (φ j) := by
    intro j
    have := congrArg (fun x => val x j) hmap
    exact (val_simp2.{u} s j).symm.trans this.symm
  have hmono : Monotone (fun j => φ j) := φ.toOrderHom.monotone
  have hg := gseq_strictAnti t.2.1 t.2.2.1 t.2.2.2
  have hs0 : s.2.1 0 ≤ t.2.1 0 := by
    rw [hv 0]; exact hg.antitone (Fin.zero_le _)
  have hsl : t.2.1 (Fin.last _) ≤ s.2.1 (Fin.last _) := by
    calc t.2.1 (Fin.last _) = gseq t.2.1 (Fin.last _) := (gseq_last _).symm
      _ ≤ gseq t.2.1 (φ (Fin.last _)) := hg.antitone (Fin.le_last _)
      _ = s.2.1 (Fin.last _) := (hv _).symm
  have hspos : s.2.1 (Fin.last _) < s.2.1 0 := s.2.2.1 (Fin.last_pos)
  have htpos : t.2.1 (Fin.last _) < t.2.1 0 := t.2.2.1 (Fin.last_pos)
  rcases Nat.lt_or_ge s.1 t.1 with hlt' | hge
  · unfold mu; omega
  · have hd : s.1 = t.1 := by omega
    obtain ⟨d, f, hf⟩ := s
    obtain ⟨d', f', hf'⟩ := t
    simp only at hd
    subst hd
    obtain ⟨i, rfl⟩ := @SimplexCategory.eq_δ_of_mono (d + 1) φ hφ
    have hv' : ∀ j : Fin (d + 2), f j = gseq f' (i.succAbove j) := hv
    clear hv hmap hmono hφ hs0 hsl
    obtain ⟨_ | _ | k, hk⟩ := i
    · -- i = 0
      have e0 := hv' 0
      have el := hv' (Fin.last _)
      have a0 : (⟨0, hk⟩ : Fin (d + 3)).succAbove 0 = 1 := by ext; simp [Fin.succAbove]
      have al : (⟨0, hk⟩ : Fin (d + 3)).succAbove (Fin.last _) = Fin.last _ := by
        ext; simp [Fin.succAbove]
      rw [a0] at e0
      rw [al, gseq_last] at el
      change f 0 = f' 0 - 1 at e0
      unfold mu
      simp only at hspos htpos ⊢
      omega
    · -- i = 1
      exfalso
      apply hne
      have : f = f' := funext fun j => (hv' j).trans (gseq_succAbove f' j)
      subst this
      rfl
    · -- i ≥ 2
      exfalso
      have e0 := hv' 0
      have e1 := hv' 1
      have a0 : (⟨k + 2, hk⟩ : Fin (d + 3)).succAbove 0 = 0 := by ext; simp [Fin.succAbove, Fin.lt_def]
      have a1 : (⟨k + 2, hk⟩ : Fin (d + 3)).succAbove 1 = 1 := by
        ext; simp [Fin.succAbove, Fin.lt_def, Nat.mod_eq_of_lt]
      rw [a0] at e0
      rw [a1] at e1
      change f 0 = f' 0 at e0
      change f 1 = f' 0 - 1 at e1
      have := hf.2
      omega

instance core_regular : (core.{u}).IsRegular where
  wf := Subrelation.wf (fun {s t} h => anc_mu_lt s t h.1 h.2) (InvImage.wf mu wellFounded_lt)

theorem spine_anodyne : SSet.innerAnodyneExtensions (spine.{u}).ι :=
  (core.{u}).pairing.innerAnodyneExtensions

theorem spine_lift (C : SSet.{u}) [SSet.Quasicategory C] :
    CategoryTheory.HasLiftingProperty (spine.{u}).ι (Limits.terminal.from C) :=
  spine_anodyne _ (SSet.mem_innerFibrations _)

theorem hom_ext' {a b : ℕ} (f g : ⦋a⦌ ⟶ ⦋b⦌) (h : ∀ j, f j = g j) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))

/-- the classifying map to the 1-simplex -/
noncomputable def theta {n : ℕ} (s : Xn.{u} _⦋n⦌) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom
    ⟨fun j => if val s j = val s (Fin.last n) then 1 else 0, by
      intro i j hij
      dsimp only
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso
        apply h2
        have a := val_anti s hij
        have b := val_anti s (Fin.le_last j)
        omega
      · exact Fin.zero_le _
      · exact le_rfl⟩

theorem theta_apply {n : ℕ} (s : Xn.{u} _⦋n⦌) (j : Fin (n + 1)) :
    (theta s) j = if val s j = val s (Fin.last n) then 1 else 0 := rfl

variable {C : SSet.{u}} (x : ℤ → C _⦋0⦌) (e : ∀ k : ℤ, C.Edge (x (k + 1)) (x k))

/-- the map on the spine -/
noncomputable def gapp {n : ℕ} (s : Xn.{u} _⦋n⦌) : C _⦋n⦌ :=
  C.map (theta s).op (e (val s (Fin.last n))).edge

theorem gapp_nat {n n' : ℕ} (s : Xn.{u} _⦋n⦌) (hs : s ∈ spine.{u}.obj _) (f : ⦋n'⦌ ⟶ ⦋n⦌) :
    gapp x e (Xn.map f.op s) = C.map f.op (gapp x e s) := by
  have hs' : ∀ i j, val s i ≤ val s j + 1 := hs
  have hmin : ∀ i, val s (Fin.last n) ≤ val s i := fun i => val_anti s (Fin.le_last i)
  have hv : ∀ j, val (Xn.map f.op s) j = val s (f j) := fun j => rfl
  have h1 := hmin (f (Fin.last n'))
  have h2 := hs' (f (Fin.last n')) (Fin.last n)
  unfold gapp
  rw [← FunctorToTypes.map_comp_apply, ← op_comp]
  rcases (show val (Xn.map f.op s) (Fin.last n') = val s (Fin.last n) ∨
      val (Xn.map f.op s) (Fin.last n') = val s (Fin.last n) + 1 by rw [hv]; omega) with h | h
  · have ht : theta (Xn.map f.op s) = f ≫ theta s := by
      apply hom_ext'
      intro j
      rw [theta_apply, h]
      rfl
    rw [h, ht]
  · have hall : ∀ j, val s (f j) = val s (Fin.last n) + 1 := by
      intro j
      have a : val s (f (Fin.last n')) ≤ val s (f j) := val_anti (Xn.map f.op s) (Fin.le_last j)
      have b := hs' (f j) (Fin.last n)
      rw [hv] at h
      omega
    have t1 : theta (Xn.map f.op s) =
        SimplexCategory.const ⦋n'⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 0 := by
      apply hom_ext'
      intro j
      rw [theta_apply, hv, hv, hall j, hall, if_pos rfl]
      rfl
    have t2 : f ≫ theta s = SimplexCategory.const ⦋n'⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ 1 := by
      apply hom_ext'
      intro j
      show theta s (f j) = _
      rw [theta_apply, if_neg (by rw [hall j]; omega)]
      rfl
    rw [h, t1, t2, op_comp, op_comp, FunctorToTypes.map_comp_apply, FunctorToTypes.map_comp_apply]
    congr 1
    exact ((e _).tgt_eq).trans ((e _).src_eq).symm

/-- the map from the spine -/
noncomputable def gmap : (spine.{u}).toSSet ⟶ C where
  app n := ↾fun s => gapp x e (n := n.unop.len) s.1
  naturality n n' f := by
    ext ⟨s, hs⟩
    exact gapp_nat x e s hs f.unop

theorem exists_ext [SSet.Quasicategory C] :
    ∃ D : PosetNerve.{u} ℤᵒᵈ ⟶ C, (spine.{u}).ι ≫ D = gmap x e := by
  have := spine_lift C
  have sq : CommSq (gmap x e) (spine.{u}).ι (Limits.terminal.from C)
      (Limits.terminal.from _) := ⟨Limits.terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

theorem vertex_eq (D : PosetNerve.{u} ℤᵒᵈ ⟶ C) (hD : (spine.{u}).ι ≫ D = gmap x e) (n : ℤ) :
    vertexAt D (OrderDual.toDual n) = x n := by
  let v : Xn.{u} _⦋0⦌ := nerveEquiv.symm ⟨OrderDual.toDual n⟩
  have hmem : v ∈ spine.{u}.obj (Opposite.op ⦋0⦌) := by
    intro i j
    have hi : i = j := Fin.ext (by have h1 : (i : ℕ) < 1 := i.2; have h2 : (j : ℕ) < 1 := j.2; omega)
    subst hi
    omega
  have := congrArg (fun φ => φ.app (Opposite.op ⦋0⦌) ⟨_, hmem⟩) hD
  change D.app _ _ = gapp x e (n := 0) _ at this
  unfold vertexAt
  refine Eq.trans this ?_
  show gapp x e v = x n
  unfold gapp
  have ht : theta v = SimplexCategory.δ 0 := by
    apply hom_ext'
    intro j
    obtain ⟨j, hj⟩ := j
    have : j = 0 := by change j < 1 at hj; omega
    subst this
    show (if val v 0 = val v 0 then (1 : Fin 2) else 0) = _
    rw [if_pos rfl]
    rfl
  rw [ht]
  exact (e _).tgt_eq

theorem edge_eq (D : PosetNerve.{u} ℤᵒᵈ ⟶ C) (hD : (spine.{u}).ι ≫ D = gmap x e) (n : ℤ) :
    (edgeAt D (p := OrderDual.toDual (n + 1)) (q := OrderDual.toDual n)
      (show n ≤ n + 1 by omega)).edge = (e n).edge := by
  let w : Xn.{u} _⦋1⦌ := ComposableArrows.mk₁ (homOfLE (show
    (⟨OrderDual.toDual (n + 1)⟩ : ULift.{u} ℤᵒᵈ) ≤ ⟨OrderDual.toDual n⟩ from
      (show n ≤ n + 1 by omega)))
  have w0 : val w 0 = n + 1 := rfl
  have w1 : val w 1 = n := rfl
  have hb : ∀ i, n ≤ val w i ∧ val w i ≤ n + 1 := fun i =>
    ⟨w1 ▸ val_anti w (Fin.le_last i), w0 ▸ val_anti w (Fin.zero_le i)⟩
  have hmem : w ∈ spine.{u}.obj (Opposite.op ⦋1⦌) := by
    intro i j
    have := hb i
    have := hb j
    omega
  have := congrArg (fun φ => φ.app (Opposite.op ⦋1⦌) ⟨_, hmem⟩) hD
  refine Eq.trans this ?_
  show gapp x e w = _
  unfold gapp
  have ht : theta w = 𝟙 _ := by
    apply hom_ext'
    intro j
    obtain ⟨_ | _ | j, hj⟩ := j
    · show (if val w 0 = val w 1 then (1 : Fin 2) else 0) = 0
      rw [w0, w1, if_neg (by omega)]
    · show (if val w 1 = val w 1 then (1 : Fin 2) else 0) = 1
      rw [if_pos rfl]
    · exfalso
      change j + 2 < 2 at hj
      omega
  rw [ht, op_id, FunctorToTypes.map_id_apply]
  rfl

end X216w7

theorem OMA.solution : type_of% @OMA.S_mo_508048.main := by
  intro C _ _ F _ L
  obtain ⟨D, hD⟩ := X216w7.exists_ext (fun n => L.shifted n (-n)) (fun n => differential L n)
  refine ⟨D, fun n => X216w7.vertex_eq _ _ D hD n, fun n => ?_⟩
  congr 1
  apply SSet.Edge.ext
  exact X216w7.edge_eq _ _ D hD n

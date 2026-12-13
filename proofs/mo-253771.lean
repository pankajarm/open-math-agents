import OMAStatements.S_mo_253771
import Mathlib.Tactic

namespace OMA.S_mo_253771

noncomputable section

section W27inf

variable {Γ : Type}

def w27toF {I : Type} (c : List (Int × Γ × I)) : Γ × I →₀ ℤ :=
  (c.map (fun t => Finsupp.single (t.2.1, t.2.2) t.1)).sum

lemma w27toF_nil {I : Type} : w27toF ([] : List (Int × Γ × I)) = 0 := by simp [w27toF]

lemma w27toF_cons {I : Type} (t : Int × Γ × I) (c : List (Int × Γ × I)) :
    w27toF (t :: c) = Finsupp.single (t.2.1, t.2.2) t.1 + w27toF c := by
  simp [w27toF]

lemma w27toF_append {I : Type} (c₁ c₂ : List (Int × Γ × I)) :
    w27toF (c₁ ++ c₂) = w27toF c₁ + w27toF c₂ := by
  simp [w27toF]

lemma w27_coeff {I : Type} [dG : DecidableEq Γ] [dI : DecidableEq I] (c : List (Int × Γ × I))
    (g : Γ) (i : I) : coeff c g i = w27toF c (g, i) := by
  unfold coeff
  have key : ∀ (l : List (Int × Γ × I)) (acc : ℤ),
      l.foldl (fun acc t => if t.2.1 = g ∧ t.2.2 = i then acc + t.1 else acc) acc =
        acc + w27toF l (g, i) := by
    intro l
    induction l with
    | nil => intro acc; simp [w27toF_nil]
    | cons t l ih =>
      intro acc
      rw [List.foldl_cons, ih, w27toF_cons, Finsupp.add_apply, Finsupp.single_apply]
      by_cases h : t.2.1 = g ∧ t.2.2 = i
      · rw [if_pos h, if_pos (by rw [h.1, h.2])]; ring
      · rw [if_neg h, if_neg (by intro h'; apply h; exact ⟨congrArg Prod.fst h',
          congrArg Prod.snd h'⟩)]; ring
  rw [key]; simp

lemma w27_chainEq {I : Type} [dG : DecidableEq Γ] [dI : DecidableEq I]
    (c₁ c₂ : List (Int × Γ × I)) : chainEq c₁ c₂ ↔ w27toF c₁ = w27toF c₂ := by
  unfold chainEq
  simp only [w27_coeff]
  constructor
  · intro h; ext ⟨g, i⟩; exact h g i
  · intro h g i; rw [h]

def w27aug {I : Type} : (Γ × I →₀ ℤ) →+ ℤ := Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ)

lemma w27aug_single {I : Type} (p : Γ × I) (k : ℤ) : w27aug (Finsupp.single p k) = k := by
  simp [w27aug]

lemma w27_augment {I : Type} (c : List (Int × Γ × I)) : augment c = w27aug (w27toF c) := by
  unfold augment
  have key : ∀ (l : List (Int × Γ × I)) (acc : ℤ),
      l.foldl (fun acc t => acc + t.1) acc = acc + w27aug (w27toF l) := by
    intro l
    induction l with
    | nil => intro acc; simp [w27toF_nil]
    | cons t l ih =>
      intro acc
      rw [List.foldl_cons, ih, w27toF_cons, map_add, w27aug_single]; ring
  rw [key]; simp

variable [Group Γ]

def w27gact {I : Type} (h : Γ) : (Γ × I →₀ ℤ) →+ (Γ × I →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (fun p : Γ × I => (h * p.1, p.2))

lemma w27gact_single {I : Type} (h : Γ) (p : Γ × I) (k : ℤ) :
    w27gact h (Finsupp.single p k) = Finsupp.single (h * p.1, p.2) k := by
  simp [w27gact]

lemma w27gact_mul {I : Type} (h₁ h₂ : Γ) (x : Γ × I →₀ ℤ) :
    w27gact h₁ (w27gact h₂ x) = w27gact (h₁ * h₂) x := by
  unfold w27gact
  simp only [Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext p
  simp [mul_assoc]

lemma w27gact_one {I : Type} (x : Γ × I →₀ ℤ) : w27gact (1 : Γ) x = x := by
  unfold w27gact
  simp only [Finsupp.mapDomain.addMonoidHom_apply, one_mul]
  exact Finsupp.mapDomain_id

lemma w27gact_apply {I : Type} (h : Γ) (x : Γ × I →₀ ℤ) (b : Γ) (i : I) :
    w27gact h x (b, i) = x (h⁻¹ * b, i) := by
  unfold w27gact
  simp only [Finsupp.mapDomain.addMonoidHom_apply]
  have hinj : Function.Injective (fun p : Γ × I => (h * p.1, p.2)) := by
    intro p q hpq
    simp only [Prod.mk.injEq, mul_right_inj] at hpq
    exact Prod.ext hpq.1 hpq.2
  have := Finsupp.mapDomain_apply hinj x (h⁻¹ * b, i)
  simp only [mul_inv_cancel_left] at this
  exact this

lemma w27aug_gact {I : Type} (h : Γ) (x : Γ × I →₀ ℤ) : w27aug (w27gact h x) = w27aug x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single p k => rw [w27gact_single, w27aug_single, w27aug_single]

def w27extG {I J : Type} (f : I → List (Int × Γ × J)) : (Γ × I →₀ ℤ) →+ (Γ × J →₀ ℤ) :=
  (Finsupp.linearCombination ℤ (fun p : Γ × I => w27gact p.1 (w27toF (f p.2)))).toAddMonoidHom

lemma w27extG_single {I J : Type} (f : I → List (Int × Γ × J)) (p : Γ × I) (k : ℤ) :
    w27extG f (Finsupp.single p k) = k • w27gact p.1 (w27toF (f p.2)) := by
  simp [w27extG]

def w27extZ {I J : Type} (f : Γ → I → List (Int × Γ × J)) : (Γ × I →₀ ℤ) →+ (Γ × J →₀ ℤ) :=
  (Finsupp.linearCombination ℤ (fun p : Γ × I => w27toF (f p.1 p.2))).toAddMonoidHom

lemma w27extZ_single {I J : Type} (f : Γ → I → List (Int × Γ × J)) (p : Γ × I) (k : ℤ) :
    w27extZ f (Finsupp.single p k) = k • w27toF (f p.1 p.2) := by
  simp [w27extZ]

lemma w27extG_gact {I J : Type} (f : I → List (Int × Γ × J)) (h : Γ) (x : Γ × I →₀ ℤ) :
    w27extG f (w27gact h x) = w27gact h (w27extG f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p k =>
    rw [w27gact_single, w27extG_single, w27extG_single, map_zsmul, w27gact_mul]

variable (G : Grp) [Group G.carrier] (hmul : ∀ a b, G.mul a b = a * b)
include hmul

lemma w27toF_gAct {I : Type} (h : G.carrier) (c : Chain G.carrier I) :
    w27toF (gAct G h c) = w27gact h (w27toF c) := by
  induction c with
  | nil => simp [gAct, w27toF_nil]
  | cons t c ih =>
    simp only [gAct, List.map_cons] at ih ⊢
    rw [w27toF_cons, w27toF_cons, ih, map_add, w27gact_single, hmul]

lemma w27toF_mapScale {I : Type} (k : ℤ) (h : G.carrier) (l : Chain G.carrier I) :
    w27toF (l.map (fun u => (k * u.1, G.mul h u.2.1, u.2.2))) = k • w27gact h (w27toF l) := by
  induction l with
  | nil => simp [w27toF_nil]
  | cons t l ih =>
    rw [List.map_cons, w27toF_cons, w27toF_cons, ih, map_add, w27gact_single, smul_add, hmul,
      Finsupp.smul_single, smul_eq_mul]

lemma w27toF_extendG {I J : Type} (f : I → Chain G.carrier J) (c : Chain G.carrier I) :
    w27toF (extendG G f c) = w27extG f (w27toF c) := by
  induction c with
  | nil => simp [extendG, w27toF_nil]
  | cons t c ih =>
    unfold extendG at ih ⊢
    rw [List.flatMap_cons, w27toF_append, ih, w27toF_cons, map_add, w27extG_single,
      w27toF_mapScale G hmul]

omit hmul in
lemma w27toF_scale {I : Type} (k : ℤ) (l : Chain G.carrier I) :
    w27toF (chainScale k l) = k • w27toF l := by
  induction l with
  | nil => simp [chainScale, w27toF_nil]
  | cons t l ih =>
    unfold chainScale at ih ⊢
    rw [List.map_cons, w27toF_cons, w27toF_cons, ih, smul_add, Finsupp.smul_single, smul_eq_mul]

omit hmul in
lemma w27toF_extendZ {I J : Type} (f : G.carrier → I → Chain G.carrier J)
    (c : Chain G.carrier I) : w27toF (extendZ f c) = w27extZ f (w27toF c) := by
  induction c with
  | nil => simp [extendZ, w27toF_nil]
  | cons t c ih =>
    unfold extendZ at ih ⊢
    rw [List.flatMap_cons, w27toF_append, ih, w27toF_cons, map_add, w27extZ_single,
      w27toF_scale]

end W27inf

def w27G (G : Grp) : Group G.carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv
  npow := fun m a => @npowRec _ ⟨G.one⟩ ⟨G.mul⟩ m a
  zpow := fun m a => @zpowRec _ ⟨G.one⟩ ⟨G.mul⟩ ⟨G.inv⟩ (@npowRec _ ⟨G.one⟩ ⟨G.mul⟩) m a

section W27E

variable (G : Grp) [Group G.carrier] (hmul : ∀ a b, G.mul a b = a * b) (E : FreeGCW G)
include hmul

lemma w27F1 (n : ℕ) (x : G.carrier × E.cells (n + 2) →₀ ℤ) :
    w27extG (E.bdry n) (w27extG (E.bdry (n + 1)) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single p k =>
    rw [w27extG_single, map_zsmul, w27extG_gact, ← w27toF_extendG G hmul,
      (@w27_chainEq _ _ G.decEq (E.cellDec n) _ _).1 (E.bdry_bdry n p.2), w27toF_nil]
    simp

lemma w27F2 (x : G.carrier × E.cells 0 →₀ ℤ) :
    w27extG (E.bdry 0) (w27extZ (E.homotopy 0) x) + w27aug x • w27toF E.eta = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, add_smul]
    calc _ = (w27extG (E.bdry 0) (w27extZ (E.homotopy 0) x) + w27aug x • w27toF E.eta) +
        (w27extG (E.bdry 0) (w27extZ (E.homotopy 0) y) + w27aug y • w27toF E.eta) := by abel
      _ = x + y := by rw [hx, hy]
  | single p k =>
    rw [w27extZ_single, map_zsmul, w27aug_single, ← w27toF_extendG G hmul, ← smul_add,
      ← w27toF_append]
    have h := (@w27_chainEq _ _ G.decEq (E.cellDec 0) _ _).1 (E.homotopy_zero p.1 p.2)
    unfold chainAdd at h
    rw [h, w27toF_cons, w27toF_nil, add_zero, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma w27F3 (n : ℕ) (x : G.carrier × E.cells (n + 1) →₀ ℤ) :
    w27extG (E.bdry (n + 1)) (w27extZ (E.homotopy (n + 1)) x) +
      w27extZ (E.homotopy n) (w27extG (E.bdry n) x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add]
    calc _ = (w27extG (E.bdry (n + 1)) (w27extZ (E.homotopy (n + 1)) x) +
          w27extZ (E.homotopy n) (w27extG (E.bdry n) x)) +
        (w27extG (E.bdry (n + 1)) (w27extZ (E.homotopy (n + 1)) y) +
          w27extZ (E.homotopy n) (w27extG (E.bdry n) y)) := by abel
      _ = x + y := by rw [hx, hy]
  | single p k =>
    rw [w27extZ_single, map_zsmul, w27extG_single, map_zsmul, ← w27toF_extendG G hmul,
      ← w27toF_gAct G hmul, ← w27toF_extendZ, ← smul_add, ← w27toF_append]
    have h := (@w27_chainEq _ _ G.decEq (E.cellDec (n + 1)) _ _).1 (E.homotopy_succ n p.1 p.2)
    unfold chainAdd at h
    rw [h, w27toF_cons, w27toF_nil, add_zero, Finsupp.smul_single, smul_eq_mul, mul_one]

omit hmul in
lemma w27F4 (x : G.carrier × E.cells 1 →₀ ℤ) : w27aug (w27extG (E.bdry 0) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single p k =>
    rw [w27extG_single, map_zsmul, w27aug_gact, ← w27_augment, E.aug_bdry0]; simp

omit hmul in
lemma w27F5 : w27aug (w27toF E.eta) = 1 := by
  rw [← w27_augment]; exact E.aug_eta

end W27E

section W27P2

variable {Γ : Type} [Group Γ]

def w27CT {I : Type} (g : Γ) (d : ℕ) (P : (Γ × I →₀ ℤ) → Prop) : Prop :=
  (∀ x, P x → x - w27gact g x = 0 → ∃ y, P y ∧ x = ∑ j ∈ Finset.range d, w27gact (g ^ j) y) ∧
  (∀ x, P x → ∑ j ∈ Finset.range d, w27gact (g ^ j) x = 0 → ∃ y, P y ∧ x = y - w27gact g y)

lemma w27_NmT {I : Type} (g : Γ) (d : ℕ) (hd : g ^ d = 1) (x : Γ × I →₀ ℤ) :
    ∑ j ∈ Finset.range d, w27gact (g ^ j) (x - w27gact g x) = 0 := by
  have : ∀ j, w27gact (g ^ j) (x - w27gact g x) =
      w27gact (g ^ j) x - w27gact (g ^ (j + 1)) x := by
    intro j; rw [map_sub, w27gact_mul, ← pow_succ]
  simp only [this]
  rw [Finset.sum_range_sub', pow_zero, hd, sub_self]

lemma w27_TNm {I : Type} (g : Γ) (d : ℕ) (hd : g ^ d = 1) (x : Γ × I →₀ ℤ) :
    (∑ j ∈ Finset.range d, w27gact (g ^ j) x) -
      w27gact g (∑ j ∈ Finset.range d, w27gact (g ^ j) x) = 0 := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  have : ∀ j, w27gact (g ^ j) x - w27gact g (w27gact (g ^ j) x) =
      w27gact (g ^ j) x - w27gact (g ^ (j + 1)) x := by
    intro j; rw [w27gact_mul, ← pow_succ']
  simp only [this]
  rw [Finset.sum_range_sub', pow_zero, hd, sub_self]

lemma w27_step {A B : Type} (g : Γ) (d : ℕ) (hd : g ^ d = 1)
    (D : (Γ × A →₀ ℤ) →+ (Γ × B →₀ ℤ)) (hD : ∀ h x, D (w27gact h x) = w27gact h (D x))
    (P : (Γ × B →₀ ℤ) → Prop) (hsurj : ∀ y, P y → ∃ x, D x = y) (hinto : ∀ x, P (D x))
    (hker : w27CT g d (fun x => D x = 0)) (hfree : w27CT g d (fun _ : Γ × A →₀ ℤ => True)) :
    w27CT g d P := by
  have hDN : ∀ x, D (∑ j ∈ Finset.range d, w27gact (g ^ j) x) =
      ∑ j ∈ Finset.range d, w27gact (g ^ j) (D x) := by
    intro x; rw [map_sum]; simp only [hD]
  constructor
  · intro y hy hTy
    obtain ⟨u, rfl⟩ := hsurj y hy
    have h1 : D (u - w27gact g u) = 0 := by rw [map_sub, hD]; exact hTy
    obtain ⟨w, hw, hw'⟩ := hker.2 (u - w27gact g u) h1 (w27_NmT g d hd u)
    have h3 : (u - w) - w27gact g (u - w) = 0 := by
      rw [map_sub]
      calc u - w - (w27gact g u - w27gact g w) = (u - w27gact g u) - (w - w27gact g w) := by abel
        _ = 0 := by rw [hw', sub_self]
    obtain ⟨v, -, hv⟩ := hfree.1 (u - w) trivial h3
    refine ⟨D v, hinto v, ?_⟩
    calc D u = D (u - w) := by rw [map_sub, hw, sub_zero]
      _ = _ := by rw [hv, hDN]
  · intro y hy hNy
    obtain ⟨u, rfl⟩ := hsurj y hy
    have h1 : D (∑ j ∈ Finset.range d, w27gact (g ^ j) u) = 0 := by rw [hDN]; exact hNy
    obtain ⟨w, hw, hw'⟩ := hker.1 _ h1 (w27_TNm g d hd u)
    have h3 : ∑ j ∈ Finset.range d, w27gact (g ^ j) (u - w) = 0 := by
      simp only [map_sub, Finset.sum_sub_distrib]
      rw [hw', sub_self]
    obtain ⟨v, -, hv⟩ := hfree.2 (u - w) trivial h3
    refine ⟨D v, hinto v, ?_⟩
    calc D u = D (u - w) := by rw [map_sub, hw, sub_zero]
      _ = _ := by rw [hv, map_sub, hD]

open Classical in
lemma w27_count (g : Γ) (hg : IsOfFinOrder g) (c : Γ) (hc : c ∈ Subgroup.zpowers g) (v : ℤ) :
    ∑ l ∈ Finset.range (orderOf g), (if g ^ l = c then v else 0) = v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc
  have hpos := hg.orderOf_pos
  set d := orderOf g with hd
  have hk0 : 0 ≤ k % (d : ℤ) := Int.emod_nonneg _ (by omega)
  have hkd : k % (d : ℤ) < d := Int.emod_lt_of_pos _ (by omega)
  set l₀ := (k % (d : ℤ)).toNat with hl₀
  have hl₀d : l₀ < d := by omega
  have hgl : g ^ l₀ = g ^ k := by
    rw [← zpow_mod_orderOf, ← hd, ← zpow_natCast, hl₀, Int.toNat_of_nonneg hk0]
  rw [Finset.sum_eq_single l₀]
  · rw [if_pos hgl]
  · intro l hl hne
    rw [if_neg]
    intro h
    apply hne
    exact pow_injOn_Iio_orderOf (Finset.mem_range.1 hl) hl₀d (by simp only; rw [h, hgl])
  · intro h; exact absurd (Finset.mem_range.2 hl₀d) h

lemma w27_freeCT {I : Type} (g : Γ) (hg : IsOfFinOrder g) :
    w27CT g (orderOf g) (fun _ : Γ × I →₀ ℤ => True) := by
  classical
  set d := orderOf g with hd
  have hgd : g ^ d = 1 := pow_orderOf_eq_one g
  set H := Subgroup.zpowers g with hH
  let rep : Γ → Γ := fun b => (Quotient.mk (QuotientGroup.rightRel H) b).out
  have rep_rel : ∀ b, b * (rep b)⁻¹ ∈ H := by
    intro b
    have : (QuotientGroup.rightRel H) (rep b) b := Quotient.exact (Quotient.out_eq _)
    exact QuotientGroup.rightRel_apply.1 this
  have rep_eq : ∀ b (h : Γ), h ∈ H → rep (h * b) = rep b := by
    intro b h hh
    show (Quotient.mk (QuotientGroup.rightRel H) (h * b)).out =
      (Quotient.mk (QuotientGroup.rightRel H) b).out
    congr 1
    apply Quotient.sound
    show (QuotientGroup.rightRel H) (h * b) b
    rw [QuotientGroup.rightRel_apply]
    simpa [mul_inv_rev] using H.inv_mem hh
  let filt : (Γ × I →₀ ℤ) →+ (Γ × I →₀ ℤ) := Finsupp.filterAddHom (fun p => rep p.1 = p.1)
  have filt_apply : ∀ x p, filt x p = if rep p.1 = p.1 then x p else 0 := by
    intro x p; rfl
  have decomp : ∀ x : Γ × I →₀ ℤ,
      x = ∑ l ∈ Finset.range d, w27gact (g ^ l) (filt (w27gact (g ^ l)⁻¹ x)) := by
    intro x
    ext ⟨b, i⟩
    rw [Finsupp.finset_sum_apply]
    simp only [w27gact_apply, filt_apply, inv_inv, mul_inv_cancel_left]
    have hcond : ∀ l, (rep ((g ^ l)⁻¹ * b) = (g ^ l)⁻¹ * b) ↔ g ^ l = b * (rep b)⁻¹ := by
      intro l
      rw [rep_eq b _ (H.inv_mem (Subgroup.npow_mem_zpowers g l))]
      constructor
      · intro h; rw [h]; group
      · intro h; rw [h]; group
    simp only [hcond]
    convert (w27_count g hg _ (rep_rel b) (x (b, i))).symm using 3
  have powfix : ∀ x : Γ × I →₀ ℤ, x - w27gact g x = 0 → ∀ l : ℕ, w27gact (g ^ l) x = x := by
    intro x hx l
    induction l with
    | zero => rw [pow_zero, w27gact_one]
    | succ l ih => rw [pow_succ, ← w27gact_mul, (sub_eq_zero.1 hx).symm, ih]
  constructor
  · intro x _ hx
    refine ⟨filt x, trivial, ?_⟩
    conv_lhs => rw [decomp x]
    apply Finset.sum_congr rfl
    intro l _
    congr 2
    have := powfix x hx l
    calc w27gact (g ^ l)⁻¹ x = w27gact (g ^ l)⁻¹ (w27gact (g ^ l) x) := by rw [this]
      _ = x := by rw [w27gact_mul, inv_mul_cancel, w27gact_one]
  · intro x _ hx
    let ρ : ℕ → Γ × I →₀ ℤ := fun l => filt (w27gact (g ^ l)⁻¹ x)
    refine ⟨∑ l ∈ Finset.range d, ∑ m ∈ Finset.range (d - l), w27gact (g ^ (l + m)) (ρ l),
      trivial, ?_⟩
    rw [map_sum, ← Finset.sum_sub_distrib]
    have inner : ∀ l ∈ Finset.range d, (∑ m ∈ Finset.range (d - l), w27gact (g ^ (l + m)) (ρ l)) -
        w27gact g (∑ m ∈ Finset.range (d - l), w27gact (g ^ (l + m)) (ρ l)) =
        w27gact (g ^ l) (ρ l) - ρ l := by
      intro l hl
      have hl' : l < d := Finset.mem_range.1 hl
      rw [map_sum, ← Finset.sum_sub_distrib]
      have : ∀ m, w27gact (g ^ (l + m)) (ρ l) - w27gact g (w27gact (g ^ (l + m)) (ρ l)) =
          w27gact (g ^ (l + m)) (ρ l) - w27gact (g ^ (l + (m + 1))) (ρ l) := by
        intro m; rw [w27gact_mul, ← pow_succ', ← add_assoc]
      simp only [this]
      rw [Finset.sum_range_sub' (fun m => w27gact (g ^ (l + m)) (ρ l)), add_zero,
        Nat.add_sub_cancel' hl'.le, hgd, w27gact_one]
    rw [Finset.sum_congr rfl inner, Finset.sum_sub_distrib, ← decomp x]
    have hsum0 : ∑ l ∈ Finset.range d, ρ l = 0 := by
      simp only [ρ]
      rw [← map_sum]
      have : ∑ l ∈ Finset.range d, w27gact (g ^ l)⁻¹ x =
          w27gact g (∑ j ∈ Finset.range d, w27gact (g ^ j) x) := by
        rw [map_sum]
        rw [← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro l hl
        have hl' : l < d := Finset.mem_range.1 hl
        have hinv : (g ^ (d - 1 - l))⁻¹ = g ^ (l + 1) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_add, show d - 1 - l + (l + 1) = d by omega, hgd]
        rw [hinv, w27gact_mul, ← pow_succ']
      rw [this, hx, map_zero, map_zero]
    rw [hsum0, sub_zero]

lemma w27_final {I : Type} (g : Γ) (hfo : IsOfFinOrder g) (hd1 : orderOf g ≠ 1)
    (u : Γ × I →₀ ℤ) (hau : w27aug u = 1)
    (hKa : w27CT g (orderOf g) (fun x : Γ × I →₀ ℤ => w27aug x = 0)) : False := by
  have hgd : g ^ orderOf g = 1 := pow_orderOf_eq_one g
  have hz1 : w27aug (u - w27gact g u) = 0 := by rw [map_sub, w27aug_gact, sub_self]
  obtain ⟨y, hy, hyz⟩ := hKa.2 _ hz1 (w27_NmT g _ hgd u)
  have hfix : (u - y) - w27gact g (u - y) = 0 := by
    rw [map_sub]
    calc u - y - (w27gact g u - w27gact g y) = (u - w27gact g u) - (y - w27gact g y) := by abel
      _ = 0 := by rw [hyz, sub_self]
  obtain ⟨v, -, hv⟩ := (w27_freeCT g hfo).1 (u - y) trivial hfix
  have h2 := congrArg w27aug hv
  rw [map_sub, hau, hy, map_sum] at h2
  simp only [w27aug_gact, Finset.sum_const, Finset.card_range] at h2
  rw [sub_zero, nsmul_eq_mul] at h2
  have h3 := Int.eq_one_of_mul_eq_one_right (by positivity) h2.symm
  exact hd1 (by exact_mod_cast h3)

end W27P2

theorem w27_part1 (G : Grp) (hG : HasFiniteTypeBG G) : IsFinGen G := by
  classical
  letI : Group G.carrier := w27G G
  have hmul : ∀ a b, G.mul a b = a * b := fun _ _ => rfl
  obtain ⟨E, hE⟩ := hG
  obtain ⟨l1, hl1⟩ := hE 1
  set S : List G.carrier := l1.flatMap (fun e => (E.bdry 0 e).map (fun t => t.2.1)) with hS
  refine ⟨S, fun g => ?_⟩
  set H : Set G.carrier := {a | InSubgrpGen G S a} with hH
  have Hmul : ∀ a b, a ∈ H → b ∈ H → a * b ∈ H := fun a b ha hb => InSubgrpGen.mul a b ha hb
  have Hinv : ∀ a, a ∈ H → a⁻¹ ∈ H := fun a ha => InSubgrpGen.inv a ha
  have Hone : (1 : G.carrier) ∈ H := InSubgrpGen.one
  have Hiff : ∀ a h, a ∈ H → (h * a ∈ H ↔ h ∈ H) := by
    intro a h ha; constructor
    · intro hha; have := Hmul _ _ hha (Hinv a ha); rwa [mul_inv_cancel_right] at this
    · intro hh; exact Hmul _ _ hh ha
  let lam : (G.carrier × E.cells 0 →₀ ℤ) →+ ℤ := (Finsupp.linearCombination ℤ
    (fun p : G.carrier × E.cells 0 => if p.1 ∈ H then (1 : ℤ) else 0)).toAddMonoidHom
  have lam_single : ∀ p k, lam (Finsupp.single p k) = k * (if p.1 ∈ H then 1 else 0) := by
    intro p k; simp [lam]
  have key : ∀ (h : G.carrier) (c : Chain G.carrier (E.cells 0)), (∀ t ∈ c, t.2.1 ∈ H) →
      lam (w27gact h (w27toF c)) = (if h ∈ H then 1 else 0) * w27aug (w27toF c) := by
    intro h c hc
    induction c with
    | nil => simp [w27toF_nil]
    | cons t c ih =>
      rw [w27toF_cons, map_add, map_add, w27gact_single, lam_single,
        ih (fun t' ht' => hc t' (List.mem_cons_of_mem _ ht')), map_add, w27aug_single]
      have ht : t.2.1 ∈ H := hc t List.mem_cons_self
      simp only [Hiff _ h ht]
      ring
  have lam_bd : ∀ x, lam (w27extG (E.bdry 0) x) = 0 := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | single p k =>
      rw [w27extG_single, map_zsmul, key]
      · rw [← w27_augment, E.aug_bdry0]; simp
      · intro t ht
        apply InSubgrpGen.gen
        rw [hS, List.mem_flatMap]
        exact ⟨p.2, hl1 p.2, List.mem_map.2 ⟨t, ht, rfl⟩⟩
  obtain ⟨t0, ht0⟩ : ∃ t, t ∈ E.eta := by
    by_contra hne
    push_neg at hne
    have h1 := E.aug_eta
    have : E.eta = [] := List.eq_nil_iff_forall_not_mem.2 hne
    rw [this] at h1
    simp [augment] at h1
  have F2 := fun g => w27F2 G hmul E (Finsupp.single (g, t0.2.2) 1)
  have e1 := congrArg lam (F2 g)
  have e2 := congrArg lam (F2 1)
  rw [map_add, lam_bd, map_zsmul, w27aug_single, lam_single] at e1 e2
  simp only [Hone, if_true] at e2
  by_contra hg
  have hg' : g ∉ H := hg
  simp only [hg', if_false] at e1
  simp at e1 e2
  omega

theorem w27_part2 (G : Grp) (hG : HasFiniteBG G) : IsTorsionFree G := by
  classical
  letI : Group G.carrier := w27G G
  have hmul : ∀ a b, G.mul a b = a * b := fun _ _ => rfl
  have hone : G.one = 1 := rfl
  have hpow : ∀ (g : G.carrier) (n : ℕ), gPow G g n = g ^ n := by
    intro g n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', ← ih]; rfl
  obtain ⟨E, _, N, hN⟩ := hG
  intro g m hm hgm
  rw [hpow, hone] at hgm
  rw [hone]
  by_contra hg1
  have hfo : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.2 ⟨m, by omega, hgm⟩
  have hd1 : orderOf g ≠ 1 := fun h => hg1 (orderOf_eq_one_iff.1 h)
  have hgd : g ^ orderOf g = 1 := pow_orderOf_eq_one g
  have hker : ∀ j n, N ≤ n + j → w27CT g (orderOf g)
      (fun x : G.carrier × E.cells (n + 1) →₀ ℤ => w27extG (E.bdry n) x = 0) := by
    intro j
    induction j with
    | zero =>
      intro n hn
      have hz : ∀ x : G.carrier × E.cells (n + 1) →₀ ℤ, x = 0 := by
        intro x; ext ⟨b, e⟩; exact (hN (n + 1) (by omega) e).elim
      constructor
      · intro x _ _; exact ⟨0, map_zero _, by rw [hz x]; simp⟩
      · intro x _ _; exact ⟨0, map_zero _, by rw [hz x]; simp⟩
    | succ j ih =>
      intro n hn
      exact w27_step g _ hgd (w27extG (E.bdry (n + 1))) (fun h x => w27extG_gact _ h x)
        (fun x => w27extG (E.bdry n) x = 0)
        (fun y hy => ⟨w27extZ (E.homotopy (n + 1)) y, by
          have := w27F3 G hmul E n y
          rw [hy, map_zero, add_zero] at this
          exact this⟩)
        (fun x => w27F1 G hmul E n x)
        (ih (n + 1) (by omega))
        (w27_freeCT g hfo)
  have hKa : w27CT g (orderOf g) (fun x : G.carrier × E.cells 0 →₀ ℤ => w27aug x = 0) :=
    w27_step g _ hgd (w27extG (E.bdry 0)) (fun h x => w27extG_gact _ h x)
      (fun x => w27aug x = 0)
      (fun y hy => ⟨w27extZ (E.homotopy 0) y, by
        have := w27F2 G hmul E y
        rw [hy, zero_smul, add_zero] at this
        exact this⟩)
      (fun x => w27F4 G E x)
      (hker N 0 (by omega))
      (w27_freeCT g hfo)
  exact w27_final g hfo hd1 _ (w27F5 G E) hKa

def w27triv (G : Grp) (hT : IsTrivialGrp G) : FreeGCW G where
  cells := fun n => match n with
    | 0 => Unit
    | _ + 1 => Empty
  cellDec := fun n => match n with
    | 0 => inferInstanceAs (DecidableEq Unit)
    | _ + 1 => inferInstanceAs (DecidableEq Empty)
  bdry := fun _ e => Empty.elim e
  eta := [(1, G.one, ())]
  homotopy := fun n => match n with
    | 0 => fun _ _ => []
    | _ + 1 => fun _ e => Empty.elim e
  aug_eta := by simp [augment]
  aug_bdry0 := fun e => Empty.elim e
  bdry_bdry := fun _ e => Empty.elim e
  homotopy_zero := by
    intro g e
    have hg : g = G.one := hT _ _
    subst hg
    intro _ _
    rfl
  homotopy_succ := fun _ _ e => Empty.elim e

lemma w27triv_fin (G : Grp) (hT : IsTrivialGrp G) : IsFiniteBG (w27triv G hT) := by
  refine ⟨fun n => ?_, 0, fun n hn => ?_⟩
  · cases n with
    | zero => exact show IsFiniteType Unit from ⟨[()], fun x => by cases x; simp⟩
    | succ n => exact show IsFiniteType Empty from ⟨[], fun x => Empty.elim x⟩
  · cases n with
    | zero => omega
    | succ n => exact fun x => Empty.elim x

lemma w27_trivial_of (G : Grp) (hf : IsFiniteType G.carrier) (hTF : IsTorsionFree G) :
    IsTrivialGrp G := by
  letI : Group G.carrier := w27G G
  have hpow : ∀ (g : G.carrier) (n : ℕ), gPow G g n = g ^ n := by
    intro g n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', ← ih]; rfl
  obtain ⟨l, hl⟩ := hf
  haveI : Finite G.carrier := Finite.of_surjective (fun i : Fin l.length => l.get i)
    (fun x => by obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hl x); exact ⟨i, hi⟩)
  have h1 : ∀ g : G.carrier, g = G.one := by
    intro g
    have hpos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
    apply hTF g (2 * orderOf g) (by omega)
    rw [hpow, pow_mul', pow_orderOf_eq_one, one_pow]
    rfl
  intro x y
  rw [h1 x, h1 y]

theorem w27_part3 (G : Grp) : HasFiniteEG G ↔ IsTrivialGrp G := by
  constructor
  · rintro ⟨E, hE, hf⟩
    exact w27_trivial_of G hf (w27_part2 G ⟨E, hE⟩)
  · intro hT
    refine ⟨w27triv G hT, w27triv_fin G hT, [G.one], fun x => ?_⟩
    rw [hT x G.one]
    exact List.mem_singleton_self _

theorem w27_part4b (G : Grp) (hf : IsFiniteType G.carrier) :
    HasFiniteBG G ↔ IsTrivialGrp G := by
  constructor
  · intro h
    exact w27_trivial_of G hf (w27_part2 G h)
  · intro hT
    exact ⟨w27triv G hT, w27triv_fin G hT⟩

def w27ofF {Γ I : Type} (x : Γ × I →₀ ℤ) : List (Int × Γ × I) :=
  x.support.toList.map (fun p => (x p, p.1, p.2))

lemma w27toF_ofF {Γ I : Type} (x : Γ × I →₀ ℤ) : w27toF (w27ofF x) = x := by
  unfold w27toF w27ofF
  rw [List.map_map, Finset.sum_map_toList]
  conv_rhs => rw [← Finsupp.sum_single x]
  rfl

section W27B

variable {G : Grp} [Group G.carrier] (cells : ℕ → Type)
  (bdry : (n : ℕ) → cells (n + 1) → Chain G.carrier (cells n)) (eta : Chain G.carrier (cells 0))

open Classical in
def w27H : (n : ℕ) → G.carrier → cells n → Chain G.carrier (cells (n + 1))
  | 0, g, e =>
    if h : ∃ y, w27extG (bdry 0) y = Finsupp.single (g, e) 1 - w27toF eta then
      w27ofF (Classical.choose h) else []
  | n + 1, g, e =>
    if h : ∃ y, w27extG (bdry (n + 1)) y = Finsupp.single (g, e) 1 -
        w27extZ (w27H n) (w27extG (bdry n) (Finsupp.single (g, e) 1)) then
      w27ofF (Classical.choose h) else []

lemma w27B_F4 (hbd0 : ∀ e, augment (bdry 0 e) = 0) (x : G.carrier × cells 1 →₀ ℤ) :
    w27aug (w27extG (bdry 0) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single p k =>
    rw [w27extG_single, map_zsmul, w27aug_gact, ← w27_augment, hbd0]; simp

lemma w27B_F1 (hbb : ∀ n e, w27extG (bdry n) (w27toF (bdry (n + 1) e)) = 0) (n : ℕ)
    (x : G.carrier × cells (n + 2) →₀ ℤ) :
    w27extG (bdry n) (w27extG (bdry (n + 1)) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single p k =>
    rw [w27extG_single, map_zsmul, w27extG_gact, hbb, map_zero, smul_zero]

lemma w27B0 (hau : augment eta = 1)
    (hex0 : ∀ x : G.carrier × cells 0 →₀ ℤ, w27aug x = 0 → ∃ y, w27extG (bdry 0) y = x)
    (x : G.carrier × cells 0 →₀ ℤ) :
    w27extG (bdry 0) (w27extZ (w27H cells bdry eta 0) x) + w27aug x • w27toF eta = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, map_add, add_smul]
    calc _ = (w27extG (bdry 0) (w27extZ (w27H cells bdry eta 0) x) + w27aug x • w27toF eta) +
        (w27extG (bdry 0) (w27extZ (w27H cells bdry eta 0) y) + w27aug y • w27toF eta) := by
          abel
      _ = x + y := by rw [hx, hy]
  | single p k =>
    obtain ⟨g, e⟩ := p
    rw [w27extZ_single, map_zsmul, w27aug_single]
    have ht : w27aug (Finsupp.single (g, e) 1 - w27toF eta) = 0 := by
      rw [map_sub, w27aug_single, ← w27_augment, hau, sub_self]
    have h := hex0 _ ht
    have hH : w27H cells bdry eta 0 g e = w27ofF (Classical.choose h) := by
      rw [w27H, dif_pos h]
    rw [hH, w27toF_ofF, Classical.choose_spec h, ← smul_add, sub_add_cancel,
      Finsupp.smul_single, smul_eq_mul, mul_one]

lemma w27BS (hau : augment eta = 1) (hbd0 : ∀ e, augment (bdry 0 e) = 0)
    (hbb : ∀ n e, w27extG (bdry n) (w27toF (bdry (n + 1) e)) = 0)
    (hex0 : ∀ x : G.carrier × cells 0 →₀ ℤ, w27aug x = 0 → ∃ y, w27extG (bdry 0) y = x)
    (hexS : ∀ n (x : G.carrier × cells (n + 1) →₀ ℤ), w27extG (bdry n) x = 0 →
      ∃ y, w27extG (bdry (n + 1)) y = x) (n : ℕ) (x : G.carrier × cells (n + 1) →₀ ℤ) :
    w27extG (bdry (n + 1)) (w27extZ (w27H cells bdry eta (n + 1)) x) +
      w27extZ (w27H cells bdry eta n) (w27extG (bdry n) x) = x := by
  have step : ∀ m, (∀ x : G.carrier × cells (m + 1) →₀ ℤ,
      w27extG (bdry m) (w27extZ (w27H cells bdry eta m) (w27extG (bdry m) x)) =
        w27extG (bdry m) x) → ∀ x : G.carrier × cells (m + 1) →₀ ℤ,
      w27extG (bdry (m + 1)) (w27extZ (w27H cells bdry eta (m + 1)) x) +
        w27extZ (w27H cells bdry eta m) (w27extG (bdry m) x) = x := by
    intro m K x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add]
      calc _ = (w27extG (bdry (m + 1)) (w27extZ (w27H cells bdry eta (m + 1)) x) +
            w27extZ (w27H cells bdry eta m) (w27extG (bdry m) x)) +
          (w27extG (bdry (m + 1)) (w27extZ (w27H cells bdry eta (m + 1)) y) +
            w27extZ (w27H cells bdry eta m) (w27extG (bdry m) y)) := by abel
        _ = x + y := by rw [hx, hy]
    | single p k =>
      obtain ⟨g, e⟩ := p
      rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_add]
      congr 1
      rw [w27extZ_single, one_smul]
      have ht : w27extG (bdry m) (Finsupp.single (g, e) 1 -
          w27extZ (w27H cells bdry eta m) (w27extG (bdry m) (Finsupp.single (g, e) 1))) = 0 := by
        rw [map_sub, K, sub_self]
      have h := hexS m _ ht
      have hH : w27H cells bdry eta (m + 1) g e = w27ofF (Classical.choose h) := by
        rw [w27H, dif_pos h]
      rw [hH, w27toF_ofF, Classical.choose_spec h, sub_add_cancel]
  induction n with
  | zero =>
    apply step 0
    intro x
    have := w27B0 cells bdry eta hau hex0 (w27extG (bdry 0) x)
    rw [w27B_F4 cells bdry hbd0 x, zero_smul, add_zero] at this
    exact this
  | succ m ih =>
    apply step (m + 1)
    intro x
    have := ih (w27extG (bdry (m + 1)) x)
    rw [w27B_F1 cells bdry hbb m x, map_zero, add_zero] at this
    exact this

def w27build (hmul : ∀ a b, G.mul a b = a * b) (cellDec : ∀ n, DecidableEq (cells n))
    (hau : augment eta = 1) (hbd0 : ∀ e, augment (bdry 0 e) = 0)
    (hbb : ∀ n e, w27extG (bdry n) (w27toF (bdry (n + 1) e)) = 0)
    (hex0 : ∀ x : G.carrier × cells 0 →₀ ℤ, w27aug x = 0 → ∃ y, w27extG (bdry 0) y = x)
    (hexS : ∀ n (x : G.carrier × cells (n + 1) →₀ ℤ), w27extG (bdry n) x = 0 →
      ∃ y, w27extG (bdry (n + 1)) y = x) : FreeGCW G where
  cells := cells
  cellDec := cellDec
  bdry := bdry
  eta := eta
  homotopy := w27H cells bdry eta
  aug_eta := hau
  aug_bdry0 := hbd0
  bdry_bdry := by
    intro n e
    apply (@w27_chainEq _ _ G.decEq (cellDec n) _ _).2
    rw [w27toF_extendG G hmul, w27toF_nil]
    exact hbb n e
  homotopy_zero := by
    intro g e
    apply (@w27_chainEq _ _ G.decEq (cellDec 0) _ _).2
    unfold chainAdd
    rw [w27toF_append, w27toF_extendG G hmul, w27toF_cons, w27toF_nil, add_zero]
    have := w27B0 cells bdry eta hau hex0 (Finsupp.single (g, e) 1)
    rw [w27extZ_single, one_smul, w27aug_single, one_smul] at this
    exact this
  homotopy_succ := by
    intro n g e
    apply (@w27_chainEq _ _ G.decEq (cellDec (n + 1)) _ _).2
    unfold chainAdd
    rw [w27toF_append, w27toF_extendG G hmul, w27toF_extendZ, w27toF_gAct G hmul, w27toF_cons,
      w27toF_nil, add_zero]
    have := w27BS cells bdry eta hau hbd0 hbb hex0 hexS n (Finsupp.single (g, e) 1)
    rw [w27extZ_single, one_smul, w27extG_single, one_smul] at this
    exact this

end W27B

structure W27St (Γ : Type) where
  a : ℕ
  b : ℕ
  bd : Fin a → List (Int × Γ × Fin b)

section W27Fin

variable {Γ : Type} [Finite Γ]

lemma w27_fg {I : Type} [Finite I] (K : Submodule ℤ (Γ × I →₀ ℤ)) :
    ∃ (k : ℕ) (v : Fin k → Γ × I →₀ ℤ), Submodule.span ℤ (Set.range v) = K :=
  Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian K)

def w27gk {I : Type} [Finite I] (K : Submodule ℤ (Γ × I →₀ ℤ)) : ℕ :=
  Classical.choose (w27_fg K)

def w27gv {I : Type} [Finite I] (K : Submodule ℤ (Γ × I →₀ ℤ)) :
    Fin (w27gk K) → Γ × I →₀ ℤ :=
  Classical.choose (Classical.choose_spec (w27_fg K))

lemma w27gv_span {I : Type} [Finite I] (K : Submodule ℤ (Γ × I →₀ ℤ)) :
    Submodule.span ℤ (Set.range (w27gv K)) = K :=
  Classical.choose_spec (Classical.choose_spec (w27_fg K))

lemma w27gv_mem {I : Type} [Finite I] (K : Submodule ℤ (Γ × I →₀ ℤ)) (i : Fin (w27gk K)) :
    w27gv K i ∈ K := by
  exact (w27gv_span K).le (Submodule.subset_span (Set.mem_range_self i))

def w27K0 : Submodule ℤ (Γ × Fin 1 →₀ ℤ) :=
  LinearMap.ker (w27aug : (Γ × Fin 1 →₀ ℤ) →+ ℤ).toIntLinearMap

variable [Group Γ]

lemma w27_gen_exact {I : Type} [Finite I] (K : Submodule ℤ (Γ × I →₀ ℤ)) (x : Γ × I →₀ ℤ)
    (hx : x ∈ K) :
    ∃ y : Γ × Fin (w27gk K) →₀ ℤ, w27extG (fun i => w27ofF (w27gv K i)) y = x := by
  rw [← w27gv_span K] at hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  refine ⟨∑ i, Finsupp.single (1, i) (c i), ?_⟩
  rw [map_sum]
  simp only [w27extG_single, w27gact_one, w27toF_ofF]
  exact hc

def w27next (s : W27St Γ) : W27St Γ :=
  ⟨w27gk (LinearMap.ker (w27extG s.bd).toIntLinearMap), s.a,
    fun i => w27ofF (w27gv (LinearMap.ker (w27extG s.bd).toIntLinearMap) i)⟩

def w27init : W27St Γ :=
  ⟨w27gk (w27K0 (Γ := Γ)), 1, fun i => w27ofF (w27gv (w27K0 (Γ := Γ)) i)⟩

def w27st : ℕ → W27St Γ
  | 0 => w27init
  | n + 1 => w27next (w27st n)

lemma w27next_bb (s : W27St Γ) (e : Fin (w27next s).a) :
    w27extG s.bd (w27toF ((w27next s).bd e)) = 0 := by
  have := w27gv_mem (LinearMap.ker (w27extG s.bd).toIntLinearMap) e
  rw [LinearMap.mem_ker] at this
  show w27extG s.bd (w27toF (w27ofF _)) = 0
  rw [w27toF_ofF]
  simpa using this

lemma w27next_ex (s : W27St Γ) (x : Γ × Fin s.a →₀ ℤ) (hx : w27extG s.bd x = 0) :
    ∃ y : Γ × Fin (w27next s).a →₀ ℤ, w27extG (w27next s).bd y = x :=
  w27_gen_exact _ x (LinearMap.mem_ker.2 (by simpa using hx))

lemma w27init_bd0 (e : Fin (w27init (Γ := Γ)).a) :
    w27aug (w27toF ((w27init (Γ := Γ)).bd e)) = 0 := by
  have h1 := LinearMap.mem_ker.1 (w27gv_mem (w27K0 (Γ := Γ)) e)
  have h2 : w27toF ((w27init (Γ := Γ)).bd e) = w27gv (w27K0 (Γ := Γ)) e := w27toF_ofF _
  rw [h2]
  simp only [AddMonoidHom.coe_toIntLinearMap] at h1
  exact h1

lemma w27init_ex (x : Γ × Fin 1 →₀ ℤ) (hx : w27aug x = 0) :
    ∃ y : Γ × Fin (w27init (Γ := Γ)).a →₀ ℤ, w27extG (w27init (Γ := Γ)).bd y = x :=
  w27_gen_exact _ x (LinearMap.mem_ker.2 (by simpa using hx))

end W27Fin

def w27fc (Γ : Type) [Finite Γ] [Group Γ] : ℕ → Type
  | 0 => Fin 1
  | n + 1 => Fin (w27st (Γ := Γ) n).a

def w27fb (Γ : Type) [Finite Γ] [Group Γ] :
    (n : ℕ) → w27fc Γ (n + 1) → List (Int × Γ × w27fc Γ n)
  | 0 => (w27st (Γ := Γ) 0).bd
  | n + 1 => (w27st (Γ := Γ) (n + 1)).bd

def w27fe (Γ : Type) [Finite Γ] [Group Γ] : List (Int × Γ × w27fc Γ 0) :=
  [(1, 1, (show w27fc Γ 0 from (0 : Fin 1)))]

theorem w27_part4a (G : Grp) (hf : IsFiniteType G.carrier) : HasFiniteTypeBG G := by
  letI : Group G.carrier := w27G G
  obtain ⟨l, hl⟩ := hf
  haveI : Finite G.carrier := Finite.of_surjective (fun i : Fin l.length => l.get i)
    (fun x => by obtain ⟨i, hi⟩ := List.mem_iff_get.1 (hl x); exact ⟨i, hi⟩)
  refine ⟨w27build (G := G) (w27fc G.carrier) (w27fb G.carrier) (w27fe G.carrier)
    (fun _ _ => rfl) (fun _ => Classical.decEq _) ?_ ?_ ?_ ?_ ?_, ?_⟩
  · simp [augment, w27fe]
  · intro e
    rw [w27_augment]
    exact w27init_bd0 e
  · intro n e
    cases n with
    | zero => exact w27next_bb (w27st 0) e
    | succ m => exact w27next_bb (w27st (m + 1)) e
  · intro x hx
    exact w27init_ex x hx
  · intro n x hx
    cases n with
    | zero => exact w27next_ex (w27st 0) x hx
    | succ m => exact w27next_ex (w27st (m + 1)) x hx
  · intro n
    cases n with
    | zero => exact show IsFiniteType (Fin 1) from ⟨List.finRange 1, List.mem_finRange⟩
    | succ m => exact show IsFiniteType (Fin (w27st (Γ := G.carrier) m).a) from
        ⟨List.finRange _, List.mem_finRange⟩

section W27Gen

variable {Γ B : Type}

def w27pi (deg : B → ℕ) (n : ℕ) : (Γ × B →₀ ℤ) →+ (Γ × B →₀ ℤ) :=
  Finsupp.filterAddHom (fun p => deg p.2 = n)

lemma w27pi_single (deg : B → ℕ) (n : ℕ) (p : Γ × B) (k : ℤ) :
    w27pi deg n (Finsupp.single p k) = if deg p.2 = n then Finsupp.single p k else 0 := by
  split_ifs with h
  · exact Finsupp.filter_single_of_pos _ h
  · exact Finsupp.filter_single_of_neg _ h

def w27sig (deg : B → ℕ) : (Γ × B →₀ ℤ) →+ (Γ × B →₀ ℤ) :=
  Finsupp.liftAddHom (fun p => zmultiplesHom _ (Finsupp.single p ((-1) ^ deg p.2)))

lemma w27sig_single (deg : B → ℕ) (p : Γ × B) (k : ℤ) :
    w27sig deg (Finsupp.single p k) = ((-1 : ℤ) ^ deg p.2) • Finsupp.single p k := by
  simp [w27sig, Finsupp.smul_single, mul_comm]

def w27eps (deg : B → ℕ) : (Γ × B →₀ ℤ) →+ ℤ := w27aug.comp (w27pi deg 0)

lemma w27eps_single (deg : B → ℕ) (p : Γ × B) (k : ℤ) :
    w27eps deg (Finsupp.single p k) = if deg p.2 = 0 then k else 0 := by
  simp only [w27eps, AddMonoidHom.comp_apply, w27pi_single]
  split_ifs <;> simp [w27aug_single]

variable [Group Γ]

lemma w27pi_gact (deg : B → ℕ) (n : ℕ) (h : Γ) (x : Γ × B →₀ ℤ) :
    w27pi deg n (w27gact h x) = w27gact h (w27pi deg n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p k =>
    simp only [w27gact_single, w27pi_single]
    split_ifs <;> simp [w27gact_single]

end W27Gen

section W27One

variable {G : Grp} [Group G.carrier] (E : FreeGCW G)

def w27dS : (Σ i, E.cells i) → Chain G.carrier (Σ i, E.cells i)
  | ⟨0, _⟩ => []
  | ⟨i + 1, a⟩ => (E.bdry i a).map (fun t => (t.1, t.2.1, ⟨i, t.2.2⟩))

def w27hS (g : G.carrier) (c : Σ i, E.cells i) : Chain G.carrier (Σ i, E.cells i) :=
  (E.homotopy c.1 g c.2).map (fun t => (t.1, t.2.1, ⟨c.1 + 1, t.2.2⟩))

def w27incl (i : ℕ) : (G.carrier × E.cells i →₀ ℤ) →+ (G.carrier × (Σ i, E.cells i) →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (fun p => (p.1, ⟨i, p.2⟩))

lemma w27incl_single (i : ℕ) (p : G.carrier × E.cells i) (k : ℤ) :
    w27incl E i (Finsupp.single p k) = Finsupp.single (p.1, ⟨i, p.2⟩) k := by
  simp [w27incl]

lemma w27toF_mapIncl (i : ℕ) (L : Chain G.carrier (E.cells i)) :
    w27toF (L.map (fun t => (t.1, t.2.1, (⟨i, t.2.2⟩ : Σ i, E.cells i)))) =
      w27incl E i (w27toF L) := by
  induction L with
  | nil => simp [w27toF_nil]
  | cons t L ih => rw [List.map_cons, w27toF_cons, w27toF_cons, ih, map_add, w27incl_single]

lemma w27incl_gact (i : ℕ) (h : G.carrier) (z : G.carrier × E.cells i →₀ ℤ) :
    w27gact h (w27incl E i z) = w27incl E i (w27gact h z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p k => simp only [w27incl_single, w27gact_single]

lemma w27incl_aug (i : ℕ) (z : G.carrier × E.cells i →₀ ℤ) : w27aug (w27incl E i z) = w27aug z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p k => simp only [w27incl_single, w27aug_single]

lemma w27DI0 (z : G.carrier × E.cells 0 →₀ ℤ) : w27extG (w27dS E) (w27incl E 0 z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single p k => rw [w27incl_single, w27extG_single]; simp [w27dS, w27toF_nil]

lemma w27DI (m : ℕ) (z : G.carrier × E.cells (m + 1) →₀ ℤ) :
    w27extG (w27dS E) (w27incl E (m + 1) z) = w27incl E m (w27extG (E.bdry m) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p k =>
    rw [w27incl_single, w27extG_single, w27extG_single, map_zsmul]
    simp only [w27dS]
    rw [w27toF_mapIncl, w27incl_gact]

lemma w27HI (i : ℕ) (z : G.carrier × E.cells i →₀ ℤ) :
    w27extZ (w27hS E) (w27incl E i z) = w27incl E (i + 1) (w27extZ (E.homotopy i) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p k =>
    rw [w27incl_single, w27extZ_single, w27extZ_single, map_zsmul]
    simp only [w27hS]
    rw [w27toF_mapIncl]

lemma w27sig_incl (i : ℕ) (z : G.carrier × E.cells i →₀ ℤ) :
    w27sig (fun c : Σ i, E.cells i => c.1) (w27incl E i z) = ((-1 : ℤ) ^ i) • w27incl E i z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | single p k => simp only [w27incl_single, w27sig_single]

lemma w27eps_incl0 (z : G.carrier × E.cells 0 →₀ ℤ) :
    w27eps (fun c : Σ i, E.cells i => c.1) (w27incl E 0 z) = w27aug z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p k => simp only [w27incl_single, w27eps_single, w27aug_single, if_true]

lemma w27eps_inclS (m : ℕ) (z : G.carrier × E.cells (m + 1) →₀ ℤ) :
    w27eps (fun c : Σ i, E.cells i => c.1) (w27incl E (m + 1) z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single p k => simp [w27incl_single, w27eps_single]

lemma w27_ind1 (P : (G.carrier × (Σ i, E.cells i) →₀ ℤ) → Prop) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hi : ∀ i z, P (w27incl E i z)) : ∀ x, P x := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => exact h0
  | add x y hx hy => exact hadd x y hx hy
  | single p k =>
    obtain ⟨g, ⟨i, a⟩⟩ := p
    have := hi i (Finsupp.single (g, a) k)
    rwa [w27incl_single] at this

variable (hmul : ∀ a b, G.mul a b = a * b)
include hmul

lemma w27U1 (x : G.carrier × (Σ i, E.cells i) →₀ ℤ) :
    w27extG (w27dS E) (w27extG (w27dS E) x) = 0 := by
  revert x
  refine w27_ind1 E _ (by simp) (fun x y hx hy => by rw [map_add, map_add, hx, hy, add_zero]) ?_
  intro i z
  cases i with
  | zero => rw [w27DI0, map_zero]
  | succ m =>
    rw [w27DI E m]
    cases m with
    | zero => rw [w27DI0]
    | succ m => rw [w27DI E m, w27F1 G hmul E m z, map_zero]

lemma w27U2 (x : G.carrier × (Σ i, E.cells i) →₀ ℤ) :
    w27extG (w27dS E) (w27extZ (w27hS E) x) + w27extZ (w27hS E) (w27extG (w27dS E) x) +
      w27eps (fun c : Σ i, E.cells i => c.1) x • w27incl E 0 (w27toF E.eta) = x := by
  revert x
  refine w27_ind1 E _ (by simp) ?_ ?_
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, map_add, add_smul]
    calc _ = (w27extG (w27dS E) (w27extZ (w27hS E) x) + w27extZ (w27hS E) (w27extG (w27dS E) x) +
          w27eps (fun c : Σ i, E.cells i => c.1) x • w27incl E 0 (w27toF E.eta)) +
        (w27extG (w27dS E) (w27extZ (w27hS E) y) + w27extZ (w27hS E) (w27extG (w27dS E) y) +
          w27eps (fun c : Σ i, E.cells i => c.1) y • w27incl E 0 (w27toF E.eta)) := by abel
      _ = x + y := by rw [hx, hy]
  · intro i z
    cases i with
    | zero =>
      rw [w27HI E 0, w27DI E 0, w27DI0, map_zero, add_zero, w27eps_incl0, ← map_zsmul,
        ← map_add, w27F2 G hmul E z]
    | succ m =>
      rw [w27HI E (m + 1), w27DI E (m + 1), w27DI E m, w27HI E m, w27eps_inclS, zero_smul,
        add_zero, ← map_add, w27F3 G hmul E m z]

omit hmul in
lemma w27U3 (x : G.carrier × (Σ i, E.cells i) →₀ ℤ) :
    w27eps (fun c : Σ i, E.cells i => c.1) (w27extG (w27dS E) x) = 0 := by
  revert x
  refine w27_ind1 E _ (by simp) (fun x y hx hy => by rw [map_add, map_add, hx, hy, add_zero]) ?_
  intro i z
  cases i with
  | zero => rw [w27DI0, map_zero]
  | succ m =>
    rw [w27DI E m]
    cases m with
    | zero => rw [w27eps_incl0, w27F4 G E z]
    | succ m => rw [w27eps_inclS]

omit hmul in
lemma w27U4 : w27extG (w27dS E) (w27incl E 0 (w27toF E.eta)) = 0 := w27DI0 E _

omit hmul in
lemma w27U5 : w27eps (fun c : Σ i, E.cells i => c.1) (w27incl E 0 (w27toF E.eta)) = 1 := by
  rw [w27eps_incl0, w27F5 G E]

omit hmul in
lemma w27U6 (x : G.carrier × (Σ i, E.cells i) →₀ ℤ) :
    w27sig (fun c : Σ i, E.cells i => c.1) (w27extG (w27dS E) x) =
      - w27extG (w27dS E) (w27sig (fun c : Σ i, E.cells i => c.1) x) := by
  revert x
  refine w27_ind1 E _ (by simp)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]) ?_
  intro i z
  cases i with
  | zero => rw [w27DI0, w27sig_incl, map_zsmul, w27DI0, map_zero, smul_zero, neg_zero]
  | succ m =>
    rw [w27DI E m, w27sig_incl, w27sig_incl, map_zsmul, w27DI E m, pow_succ, mul_neg_one, neg_smul,
      neg_neg]

omit hmul in
lemma w27U7 (x : G.carrier × (Σ i, E.cells i) →₀ ℤ) :
    w27sig (fun c : Σ i, E.cells i => c.1) (w27extZ (w27hS E) x) =
      - w27extZ (w27hS E) (w27sig (fun c : Σ i, E.cells i => c.1) x) := by
  revert x
  refine w27_ind1 E _ (by simp)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]) ?_
  intro i z
  rw [w27HI E i, w27sig_incl, w27sig_incl, map_zsmul, w27HI E i, pow_succ, mul_neg_one, neg_smul]

omit hmul in
lemma w27U8 (x : G.carrier × (Σ i, E.cells i) →₀ ℤ) :
    w27eps (fun c : Σ i, E.cells i => c.1) (w27sig (fun c : Σ i, E.cells i => c.1) x) =
      w27eps (fun c : Σ i, E.cells i => c.1) x := by
  revert x
  refine w27_ind1 E _ (by simp)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy, map_add]) ?_
  intro i z
  rw [w27sig_incl, map_zsmul]
  cases i with
  | zero => rw [pow_zero, one_smul]
  | succ m => rw [w27eps_inclS, smul_zero]

omit hmul in
lemma w27U9 : w27sig (fun c : Σ i, E.cells i => c.1) (w27incl E 0 (w27toF E.eta)) =
    w27incl E 0 (w27toF E.eta) := by
  rw [w27sig_incl, pow_zero, one_smul]

end W27One

section W27Ten

variable {Γ₁ Γ₂ B₁ B₂ : Type}

def w27T : (Γ₁ × B₁ →₀ ℤ) →+ (Γ₂ × B₂ →₀ ℤ) →+ ((Γ₁ × Γ₂) × (B₁ × B₂) →₀ ℤ) :=
  Finsupp.liftAddHom (fun p₁ => zmultiplesHom _
    (Finsupp.mapDomain.addMonoidHom (fun p₂ : Γ₂ × B₂ => ((p₁.1, p₂.1), (p₁.2, p₂.2)))))

lemma w27T_single (p₁ : Γ₁ × B₁) (k : ℤ) (p₂ : Γ₂ × B₂) (l : ℤ) :
    w27T (Finsupp.single p₁ k) (Finsupp.single p₂ l) =
      Finsupp.single ((p₁.1, p₂.1), (p₁.2, p₂.2)) (k * l) := by
  simp [w27T, Finsupp.smul_single]

lemma w27smul_apply {A C : Type} [AddCommGroup A] [AddCommGroup C] (k : ℤ) (f : A →+ C) (x : A) :
    (k • f) x = k • f x := rfl

lemma w27T_smul_left (k : ℤ) (x : Γ₁ × B₁ →₀ ℤ) (y : Γ₂ × B₂ →₀ ℤ) :
    w27T (k • x) y = k • w27T x y := by
  rw [map_zsmul]; rfl

lemma w27T_add_left (x x' : Γ₁ × B₁ →₀ ℤ) (y : Γ₂ × B₂ →₀ ℤ) :
    w27T (x + x') y = w27T x y + w27T x' y := by
  rw [map_add]; rfl

lemma w27T_neg_left (x : Γ₁ × B₁ →₀ ℤ) (y : Γ₂ × B₂ →₀ ℤ) :
    w27T (-x) y = - w27T x y := by
  rw [map_neg]; rfl

lemma w27T_sub_left (x x' : Γ₁ × B₁ →₀ ℤ) (y : Γ₂ × B₂ →₀ ℤ) :
    w27T (x - x') y = w27T x y - w27T x' y := by
  rw [map_sub]; rfl

lemma w27T_zero_left (y : Γ₂ × B₂ →₀ ℤ) : w27T (0 : Γ₁ × B₁ →₀ ℤ) y = 0 := by
  rw [map_zero]; rfl

variable [Group Γ₁] [Group Γ₂]

lemma w27T_gact (g₁ : Γ₁) (g₂ : Γ₂) (x : Γ₁ × B₁ →₀ ℤ) (y : Γ₂ × B₂ →₀ ℤ) :
    w27T (w27gact g₁ x) (w27gact g₂ y) = w27gact (g₁, g₂) (w27T x y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [w27T_zero_left]
  | add x x' hx hx' => rw [map_add, w27T_add_left, w27T_add_left, hx, hx', map_add]
  | single p₁ k =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]
    | single p₂ l =>
      simp only [w27gact_single, w27T_single, Prod.mk_mul_mk]

lemma w27TL1 (c₂ : B₂) (L : List (Int × Γ₁ × B₁)) :
    w27toF (L.map (fun t => (t.1, (t.2.1, (1 : Γ₂)), (t.2.2, c₂)))) =
      w27T (w27toF L) (Finsupp.single (1, c₂) 1) := by
  induction L with
  | nil => simp [w27toF_nil, w27T_zero_left]
  | cons t L ih =>
    rw [List.map_cons, w27toF_cons, w27toF_cons, ih, w27T_add_left, w27T_single, mul_one]

lemma w27TL2 (s : ℤ) (c₁ : B₁) (L : List (Int × Γ₂ × B₂)) :
    w27toF (L.map (fun t => (s * t.1, ((1 : Γ₁), t.2.1), (c₁, t.2.2)))) =
      s • w27T (Finsupp.single (1, c₁) 1) (w27toF L) := by
  induction L with
  | nil => simp [w27toF_nil]
  | cons t L ih =>
    rw [List.map_cons, w27toF_cons, w27toF_cons, ih, map_add, smul_add, w27T_single, one_mul,
      Finsupp.smul_single, smul_eq_mul]

end W27Ten

section W27PP

variable {G₁ G₂ : Grp} [Group G₁.carrier] [Group G₂.carrier] (E₁ : FreeGCW G₁) (E₂ : FreeGCW G₂)

def w27dP (c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i)) :
    List (Int × (G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i))) :=
  (w27dS E₁ c.1).map (fun t => (t.1, (t.2.1, 1), (t.2.2, c.2))) ++
  (w27dS E₂ c.2).map (fun t => ((-1) ^ c.1.1 * t.1, (1, t.2.1), (c.1, t.2.2)))

lemma w27T1 (x : G₁.carrier × (Σ i, E₁.cells i) →₀ ℤ) (y : G₂.carrier × (Σ i, E₂.cells i) →₀ ℤ) :
    w27extG (w27dP E₁ E₂) (w27T x y) = w27T (w27extG (w27dS E₁) x) y +
      w27T (w27sig (fun c : Σ i, E₁.cells i => c.1) x) (w27extG (w27dS E₂) y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, AddMonoidHom.add_apply]; rw [hx, hx']; abel
  | single p₁ k =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add, map_add]; abel
    | single p₂ l =>
      obtain ⟨g₁, c₁⟩ := p₁
      obtain ⟨g₂, c₂⟩ := p₂
      rw [w27T_single, w27extG_single, w27extG_single, w27extG_single, w27sig_single]
      simp only [w27dP]
      rw [w27toF_append, w27TL1, w27TL2, map_add, map_zsmul, ← w27T_gact, ← w27T_gact,
        w27gact_single, w27gact_single, mul_one, mul_one,
        ← Finsupp.smul_single_one (g₂, c₂) l, ← Finsupp.smul_single_one (g₁, c₁) k]
      simp only [map_zsmul, w27smul_apply, smul_add, smul_smul]
      module

def w27hP (g : G₁.carrier × G₂.carrier) (c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i)) :
    (G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)) →₀ ℤ :=
  w27T (w27extZ (w27hS E₁) (Finsupp.single (g.1, c.1) 1)) (Finsupp.single (g.2, c.2) 1) +
  w27eps (fun c : Σ i, E₁.cells i => c.1) (Finsupp.single (g.1, c.1) 1) •
    w27T (w27incl E₁ 0 (w27toF E₁.eta)) (w27extZ (w27hS E₂) (Finsupp.single (g.2, c.2) 1))

def w27SP : ((G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)) →₀ ℤ) →+
    ((G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)) →₀ ℤ) :=
  Finsupp.liftAddHom (fun p => zmultiplesHom _ (w27hP E₁ E₂ p.1 p.2))

lemma w27SP_single (p : (G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)))
    (k : ℤ) : w27SP E₁ E₂ (Finsupp.single p k) = k • w27hP E₁ E₂ p.1 p.2 := by
  simp [w27SP]

lemma w27T2 (x : G₁.carrier × (Σ i, E₁.cells i) →₀ ℤ) (y : G₂.carrier × (Σ i, E₂.cells i) →₀ ℤ) :
    w27SP E₁ E₂ (w27T x y) = w27T (w27extZ (w27hS E₁) x) y +
      w27eps (fun c : Σ i, E₁.cells i => c.1) x •
        w27T (w27incl E₁ 0 (w27toF E₁.eta)) (w27extZ (w27hS E₂) y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, AddMonoidHom.add_apply]; rw [hx, hx', add_smul]; abel
  | single p₁ k =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add]; rw [hy, hy']; simp only [smul_add]; abel
    | single p₂ l =>
      obtain ⟨g₁, c₁⟩ := p₁
      obtain ⟨g₂, c₂⟩ := p₂
      rw [w27T_single, w27SP_single]
      simp only [w27hP]
      rw [← Finsupp.smul_single_one (g₂, c₂) l, ← Finsupp.smul_single_one (g₁, c₁) k]
      simp only [map_zsmul, w27smul_apply, smul_add, smul_smul, smul_eq_mul]
      module

lemma w27T3 (x : G₁.carrier × (Σ i, E₁.cells i) →₀ ℤ) (y : G₂.carrier × (Σ i, E₂.cells i) →₀ ℤ) :
    w27eps (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) (w27T x y) =
      w27eps (fun c : Σ i, E₁.cells i => c.1) x * w27eps (fun c : Σ i, E₂.cells i => c.1) y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, AddMonoidHom.add_apply]; rw [hx, hx', add_mul]
  | single p₁ k =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add]; rw [hy, hy', mul_add]
    | single p₂ l =>
      obtain ⟨g₁, c₁⟩ := p₁
      obtain ⟨g₂, c₂⟩ := p₂
      rw [w27T_single, w27eps_single, w27eps_single, w27eps_single]
      simp only []
      split_ifs <;> first | (exfalso; omega) | ring1 | simp_all

variable (hmul₁ : ∀ a b, G₁.mul a b = a * b) (hmul₂ : ∀ a b, G₂.mul a b = a * b)

lemma w27_indP (P : ((G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)) →₀ ℤ) → Prop)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hT : ∀ x y, P (w27T x y)) : ∀ X, P X := by
  intro X
  induction X using Finsupp.induction_linear with
  | zero => exact h0
  | add x y hx hy => exact hadd x y hx hy
  | single p k =>
    obtain ⟨⟨g₁, g₂⟩, ⟨c₁, c₂⟩⟩ := p
    have := hT (Finsupp.single (g₁, c₁) k) (Finsupp.single (g₂, c₂) 1)
    rwa [w27T_single, mul_one] at this

include hmul₁ hmul₂ in
lemma w27P1 (X : (G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)) →₀ ℤ) :
    w27extG (w27dP E₁ E₂) (w27extG (w27dP E₁ E₂) X) = 0 := by
  revert X
  refine w27_indP E₁ E₂ _ (by simp) (fun x y hx hy => by rw [map_add, map_add, hx, hy, add_zero]) ?_
  intro x y
  rw [w27T1, map_add, w27T1, w27T1, w27U1 E₁ hmul₁, w27U1 E₂ hmul₂, w27U6 E₁, w27T_neg_left]
  simp [w27T_zero_left]

lemma w27P3 (X : (G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)) →₀ ℤ) :
    w27eps (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1)
      (w27extG (w27dP E₁ E₂) X) = 0 := by
  revert X
  refine w27_indP E₁ E₂ _ (by simp) (fun x y hx hy => by rw [map_add, map_add, hx, hy, add_zero]) ?_
  intro x y
  rw [w27T1, map_add, w27T3, w27T3, w27U3 E₁, w27U3 E₂]
  simp

include hmul₁ hmul₂ in
lemma w27P2 (X : (G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)) →₀ ℤ) :
    w27extG (w27dP E₁ E₂) (w27SP E₁ E₂ X) + w27SP E₁ E₂ (w27extG (w27dP E₁ E₂) X) +
      w27eps (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) X •
        w27T (w27incl E₁ 0 (w27toF E₁.eta)) (w27incl E₂ 0 (w27toF E₂.eta)) = X := by
  revert X
  refine w27_indP E₁ E₂ _ (by simp) ?_ ?_
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, map_add, add_smul]
    calc _ = (w27extG (w27dP E₁ E₂) (w27SP E₁ E₂ x) + w27SP E₁ E₂ (w27extG (w27dP E₁ E₂) x) +
          w27eps (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) x •
            w27T (w27incl E₁ 0 (w27toF E₁.eta)) (w27incl E₂ 0 (w27toF E₂.eta))) +
        (w27extG (w27dP E₁ E₂) (w27SP E₁ E₂ y) + w27SP E₁ E₂ (w27extG (w27dP E₁ E₂) y) +
          w27eps (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) y •
            w27T (w27incl E₁ 0 (w27toF E₁.eta)) (w27incl E₂ 0 (w27toF E₂.eta))) := by abel
      _ = x + y := by rw [hx, hy]
  · intro x y
    have e1 : w27extG (w27dS E₁) (w27extZ (w27hS E₁) x) = x -
        w27extZ (w27hS E₁) (w27extG (w27dS E₁) x) -
        w27eps (fun c : Σ i, E₁.cells i => c.1) x • w27incl E₁ 0 (w27toF E₁.eta) := by
      rw [sub_sub, eq_sub_iff_add_eq, ← add_assoc]; exact w27U2 E₁ hmul₁ x
    have e2 : w27extG (w27dS E₂) (w27extZ (w27hS E₂) y) = y -
        w27extZ (w27hS E₂) (w27extG (w27dS E₂) y) -
        w27eps (fun c : Σ i, E₂.cells i => c.1) y • w27incl E₂ 0 (w27toF E₂.eta) := by
      rw [sub_sub, eq_sub_iff_add_eq, ← add_assoc]; exact w27U2 E₂ hmul₂ y
    rw [w27T2, map_add, map_zsmul, w27T1, w27T1, w27T1, map_add, w27T2, w27T2, w27T3,
      w27U4 E₁, w27U9 E₁, w27U3 E₁, w27U8 E₁, w27U7 E₁, e1, e2]
    simp only [map_sub, map_neg, map_zsmul, map_zero, map_add, AddMonoidHom.sub_apply,
      AddMonoidHom.neg_apply, AddMonoidHom.add_apply, AddMonoidHom.zero_apply, w27smul_apply,
      smul_add, smul_sub, smul_neg, smul_zero, zero_smul, smul_smul, smul_eq_mul]
    module

omit [Group G₁.carrier] in
lemma w27dS_deg {G : Grp} (E : FreeGCW G) (c : Σ i, E.cells i) (t : Int × G.carrier × (Σ i, E.cells i))
    (ht : t ∈ w27dS E c) : t.2.2.1 + 1 = c.1 := by
  obtain ⟨i, a⟩ := c
  cases i with
  | zero => simp [w27dS] at ht
  | succ i =>
    simp only [w27dS, List.mem_map] at ht
    obtain ⟨t', _, rfl⟩ := ht
    rfl

lemma w27dP_deg (c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i))
    (t : Int × (G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)))
    (ht : t ∈ w27dP E₁ E₂ c) : t.2.2.1.1 + t.2.2.2.1 + 1 = c.1.1 + c.2.1 := by
  simp only [w27dP, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
  · have := w27dS_deg E₁ c.1 t' ht'
    simp only; omega
  · have := w27dS_deg E₂ c.2 t' ht'
    simp only; omega

lemma w27pi_list (L : List (Int × (G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i))))
    (m n : ℕ) (hL : ∀ t ∈ L, t.2.2.1.1 + t.2.2.2.1 + 1 = m) :
    w27pi (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) n (w27toF L) =
      if m = n + 1 then w27toF L else 0 := by
  induction L with
  | nil => simp [w27toF_nil]
  | cons t L ih =>
    have ht := hL t List.mem_cons_self
    rw [w27toF_cons, map_add, ih (fun t' h' => hL t' (List.mem_cons_of_mem _ h')), w27pi_single]
    simp only []
    by_cases hm : m = n + 1
    · rw [if_pos (by omega), if_pos hm, if_pos hm]
    · rw [if_neg (by omega), if_neg hm, if_neg hm, add_zero]

lemma w27piD (n : ℕ) (X : (G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)) →₀ ℤ) :
    w27pi (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) n
      (w27extG (w27dP E₁ E₂) X) =
    w27extG (w27dP E₁ E₂)
      (w27pi (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) (n + 1) X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p k =>
    rw [w27extG_single, map_zsmul, w27pi_gact, w27pi_list E₁ E₂ _ _ n (w27dP_deg E₁ E₂ p.2),
      w27pi_single]
    split_ifs with h1
    · rw [w27extG_single]
    · simp

lemma w27Dpi0 (X : (G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)) →₀ ℤ) :
    w27extG (w27dP E₁ E₂)
      (w27pi (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) 0 X) = 0 := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single p k =>
    rw [w27pi_single]
    split_ifs with h
    · rw [w27extG_single]
      have : w27dP E₁ E₂ p.2 = [] := by
        apply List.eq_nil_iff_forall_not_mem.2
        intro t ht
        have := w27dP_deg E₁ E₂ p.2 t ht
        omega
      rw [this, w27toF_nil, map_zero, smul_zero]
    · simp

abbrev w27cT (n : ℕ) : Type := {c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) // c.1.1 + c.2.1 = n}

def w27io (n : ℕ) : ((G₁.carrier × G₂.carrier) × w27cT E₁ E₂ n →₀ ℤ) →+
    ((G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)) →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (fun p => (p.1, p.2.1))

def w27lift (n : ℕ)
    (L : List (Int × (G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)))) :
    List (Int × (G₁.carrier × G₂.carrier) × w27cT E₁ E₂ n) :=
  L.filterMap (fun t => if h : t.2.2.1.1 + t.2.2.2.1 = n then some (t.1, t.2.1, ⟨t.2.2, h⟩)
    else none)

omit [Group G₁.carrier] [Group G₂.carrier] in
lemma w27io_single (n : ℕ) (p : (G₁.carrier × G₂.carrier) × w27cT E₁ E₂ n) (k : ℤ) :
    w27io E₁ E₂ n (Finsupp.single p k) = Finsupp.single (p.1, p.2.1) k := by
  simp [w27io]

omit [Group G₁.carrier] [Group G₂.carrier] in
lemma w27io_inj (n : ℕ) : Function.Injective (w27io E₁ E₂ n) := by
  show Function.Injective (Finsupp.mapDomain _)
  apply Finsupp.mapDomain_injective
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Subtype.ext h.2)

lemma w27io_gact (n : ℕ) (h : G₁.carrier × G₂.carrier)
    (z : (G₁.carrier × G₂.carrier) × w27cT E₁ E₂ n →₀ ℤ) :
    w27gact h (w27io E₁ E₂ n z) = w27io E₁ E₂ n (w27gact h z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p k => simp only [w27io_single, w27gact_single]

omit [Group G₁.carrier] [Group G₂.carrier] in
lemma w27io_aug (n : ℕ) (z : (G₁.carrier × G₂.carrier) × w27cT E₁ E₂ n →₀ ℤ) :
    w27aug (w27io E₁ E₂ n z) = w27aug z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p k => simp only [w27io_single, w27aug_single]

omit [Group G₁.carrier] [Group G₂.carrier] in
lemma w27pi_io (n m : ℕ) (z : (G₁.carrier × G₂.carrier) × w27cT E₁ E₂ n →₀ ℤ) :
    w27pi (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) m (w27io E₁ E₂ n z) =
      if n = m then w27io E₁ E₂ n z else 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]; split_ifs <;> simp
  | single p k =>
    rw [w27io_single, w27pi_single]
    have hp := p.2.2
    simp only [hp, w27io_single]

omit [Group G₁.carrier] [Group G₂.carrier] in
lemma w27toF_lift (n : ℕ)
    (L : List (Int × (G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)))) :
    w27io E₁ E₂ n (w27toF (w27lift E₁ E₂ n L)) =
      w27pi (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) n (w27toF L) := by
  induction L with
  | nil => simp [w27lift, w27toF_nil]
  | cons t L ih =>
    by_cases h : t.2.2.1.1 + t.2.2.2.1 = n
    · have e : w27lift E₁ E₂ n (t :: L) = (t.1, t.2.1, ⟨t.2.2, h⟩) :: w27lift E₁ E₂ n L := by
        simp [w27lift, List.filterMap_cons, h]
      rw [e, w27toF_cons, w27toF_cons, map_add, map_add, ih, w27io_single, w27pi_single]
      simp only [h, if_true]
    · have e : w27lift E₁ E₂ n (t :: L) = w27lift E₁ E₂ n L := by
        simp [w27lift, List.filterMap_cons, h]
      rw [e, w27toF_cons, map_add, ih, w27pi_single]
      simp only [h, if_false, zero_add]

omit [Group G₁.carrier] [Group G₂.carrier] in
lemma w27_exrho (m : ℕ)
    (Y : (G₁.carrier × G₂.carrier) × ((Σ i, E₁.cells i) × (Σ i, E₂.cells i)) →₀ ℤ) :
    ∃ y, w27io E₁ E₂ m y =
      w27pi (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) m Y := by
  induction Y using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  | single p k =>
    by_cases h : p.2.1.1 + p.2.2.1 = m
    · refine ⟨Finsupp.single (p.1, ⟨p.2, h⟩) k, ?_⟩
      rw [w27io_single, w27pi_single]
      simp only [h, if_true]
    · refine ⟨0, ?_⟩
      rw [map_zero, w27pi_single]
      simp only [h, if_false]

def w27bT (n : ℕ) (c : w27cT E₁ E₂ (n + 1)) :
    List (Int × (G₁.carrier × G₂.carrier) × w27cT E₁ E₂ n) :=
  w27lift E₁ E₂ n (w27dP E₁ E₂ c.1)

lemma w27C1 (n : ℕ) (z : (G₁.carrier × G₂.carrier) × w27cT E₁ E₂ (n + 1) →₀ ℤ) :
    w27io E₁ E₂ n (w27extG (w27bT E₁ E₂ n) z) = w27extG (w27dP E₁ E₂) (w27io E₁ E₂ (n + 1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p k =>
    rw [w27extG_single, w27io_single, w27extG_single, map_zsmul, ← w27io_gact]
    simp only [w27bT]
    rw [w27toF_lift, w27pi_list E₁ E₂ _ (n + 1) n (fun t ht => by
      have := w27dP_deg E₁ E₂ p.2.1 t ht; rw [this]; exact p.2.2), if_pos rfl]

lemma w27hauT : augment (w27lift E₁ E₂ 0 (w27ofF (w27T (w27incl E₁ 0 (w27toF E₁.eta))
    (w27incl E₂ 0 (w27toF E₂.eta))))) = 1 := by
  rw [w27_augment, ← w27io_aug, w27toF_lift, w27toF_ofF]
  show w27eps (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) (w27T _ _) = 1
  rw [w27T3, w27U5 E₁, w27U5 E₂, mul_one]

lemma w27dP_toF (c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i)) :
    w27toF (w27dP E₁ E₂ c) = w27extG (w27dP E₁ E₂) (Finsupp.single (1, c) 1) := by
  rw [w27extG_single, one_smul]
  exact (w27gact_one _).symm

lemma w27hbd0T (e : w27cT E₁ E₂ 1) : augment (w27bT E₁ E₂ 0 e) = 0 := by
  rw [w27_augment]
  simp only [w27bT]
  rw [← w27io_aug, w27toF_lift, w27dP_toF]
  exact w27P3 E₁ E₂ _

include hmul₁ hmul₂ in
lemma w27hbbT (n : ℕ) (e : w27cT E₁ E₂ (n + 2)) :
    w27extG (w27bT E₁ E₂ n) (w27toF (w27bT E₁ E₂ (n + 1) e)) = 0 := by
  apply w27io_inj E₁ E₂ n
  rw [w27C1, map_zero]
  simp only [w27bT]
  rw [w27toF_lift, w27dP_toF, w27piD, w27P1 E₁ E₂ hmul₁ hmul₂]

include hmul₁ hmul₂ in
lemma w27hex0T (x : (G₁.carrier × G₂.carrier) × w27cT E₁ E₂ 0 →₀ ℤ) (hx : w27aug x = 0) :
    ∃ y, w27extG (w27bT E₁ E₂ 0) y = x := by
  obtain ⟨X, hX⟩ : ∃ X, X = w27io E₁ E₂ 0 x := ⟨_, rfl⟩
  have hpX : w27pi (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) 0 X = X := by
    rw [hX, w27pi_io, if_pos rfl]
  have hDX : w27extG (w27dP E₁ E₂) X = 0 := by rw [← hpX, w27Dpi0]
  have heX : w27eps (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) X = 0 := by
    show w27aug (w27pi (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) 0 X) = 0
    rw [hpX, hX, w27io_aug, hx]
  have h2 := w27P2 E₁ E₂ hmul₁ hmul₂ X
  rw [hDX, map_zero, add_zero, heX, zero_smul, add_zero] at h2
  obtain ⟨y, hy⟩ := w27_exrho E₁ E₂ 1 (w27SP E₁ E₂ X)
  refine ⟨y, w27io_inj E₁ E₂ 0 ?_⟩
  rw [w27C1, hy, ← w27piD, h2, hpX, hX]

include hmul₁ hmul₂ in
lemma w27hexST (n : ℕ) (x : (G₁.carrier × G₂.carrier) × w27cT E₁ E₂ (n + 1) →₀ ℤ)
    (hx : w27extG (w27bT E₁ E₂ n) x = 0) : ∃ y, w27extG (w27bT E₁ E₂ (n + 1)) y = x := by
  obtain ⟨X, hX⟩ : ∃ X, X = w27io E₁ E₂ (n + 1) x := ⟨_, rfl⟩
  have hpX : w27pi (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) (n + 1) X =
      X := by
    rw [hX, w27pi_io, if_pos rfl]
  have hDX : w27extG (w27dP E₁ E₂) X = 0 := by rw [hX, ← w27C1, hx, map_zero]
  have heX : w27eps (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) X = 0 := by
    show w27aug (w27pi (fun c : (Σ i, E₁.cells i) × (Σ i, E₂.cells i) => c.1.1 + c.2.1) 0 X) = 0
    rw [hX, w27pi_io, if_neg (by omega), map_zero]
  have h2 := w27P2 E₁ E₂ hmul₁ hmul₂ X
  rw [hDX, map_zero, add_zero, heX, zero_smul, add_zero] at h2
  obtain ⟨y, hy⟩ := w27_exrho E₁ E₂ (n + 2) (w27SP E₁ E₂ X)
  refine ⟨y, w27io_inj E₁ E₂ (n + 1) ?_⟩
  rw [w27C1, hy, ← w27piD, h2, hpX, hX]

def w27prodE : FreeGCW (prodGrp G₁ G₂) :=
  @w27build (prodGrp G₁ G₂) (inferInstanceAs (Group (G₁.carrier × G₂.carrier))) (w27cT E₁ E₂)
    (w27bT E₁ E₂) (w27lift E₁ E₂ 0 (w27ofF (w27T (w27incl E₁ 0 (w27toF E₁.eta))
      (w27incl E₂ 0 (w27toF E₂.eta)))))
    (fun a b => by
      show (G₁.mul a.1 b.1, G₂.mul a.2 b.2) = _
      rw [hmul₁, hmul₂]; rfl)
    (fun _ => Classical.decEq _) (w27hauT E₁ E₂) (w27hbd0T E₁ E₂) (w27hbbT E₁ E₂ hmul₁ hmul₂)
    (w27hex0T E₁ E₂ hmul₁ hmul₂) (w27hexST E₁ E₂ hmul₁ hmul₂)

omit [Group G₁.carrier] [Group G₂.carrier] in
lemma w27cT_fin (hf₁ : ∀ i, IsFiniteType (E₁.cells i)) (hf₂ : ∀ j, IsFiniteType (E₂.cells j))
    (n : ℕ) : IsFiniteType (w27cT E₁ E₂ n) := by
  choose L₁ hL₁ using hf₁
  choose L₂ hL₂ using hf₂
  refine ⟨(List.range (n + 1)).flatMap (fun i => (List.range (n + 1)).flatMap (fun j =>
    (L₁ i).flatMap (fun a => (L₂ j).filterMap (fun b =>
      if h : i + j = n then some ⟨(⟨i, a⟩, ⟨j, b⟩), h⟩ else none)))), ?_⟩
  rintro ⟨⟨⟨i, a⟩, ⟨j, b⟩⟩, h⟩
  simp only at h
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
  refine ⟨i, by omega, j, by omega, a, hL₁ i a, b, hL₂ j b, ?_⟩
  rw [dif_pos h]

end W27PP

theorem w27_part5a (G₁ G₂ : Grp) (h₁ : HasFiniteTypeBG G₁) (h₂ : HasFiniteTypeBG G₂) :
    HasFiniteTypeBG (prodGrp G₁ G₂) := by
  letI : Group G₁.carrier := w27G G₁
  letI : Group G₂.carrier := w27G G₂
  obtain ⟨E₁, hE₁⟩ := h₁
  obtain ⟨E₂, hE₂⟩ := h₂
  exact ⟨w27prodE E₁ E₂ (fun _ _ => rfl) (fun _ _ => rfl), fun n => w27cT_fin E₁ E₂ hE₁ hE₂ n⟩

theorem w27_part5b (G₁ G₂ : Grp) (h₁ : HasFiniteBG G₁) (h₂ : HasFiniteBG G₂) :
    HasFiniteBG (prodGrp G₁ G₂) := by
  letI : Group G₁.carrier := w27G G₁
  letI : Group G₂.carrier := w27G G₂
  obtain ⟨E₁, hE₁, N₁, hN₁⟩ := h₁
  obtain ⟨E₂, hE₂, N₂, hN₂⟩ := h₂
  refine ⟨w27prodE E₁ E₂ (fun _ _ => rfl) (fun _ _ => rfl),
    fun n => w27cT_fin E₁ E₂ hE₁ hE₂ n, N₁ + N₂, fun n hn c => ?_⟩
  obtain ⟨⟨⟨i, a⟩, ⟨j, b⟩⟩, h⟩ := c
  simp only at h
  by_cases hi : N₁ < i
  · exact hN₁ i hi a
  · exact hN₂ j (by omega) b

abbrev w27t : grpZ.carrier := (1 : Int)
abbrev w27z0 : grpZ.carrier := (0 : Int)
abbrev w27zi (a : grpZ.carrier) : Int := a
abbrev w27zg (n : Int) : grpZ.carrier := n

def w27zL : List (Int × grpZ.carrier × Unit) := [(1, w27t, ()), (-1, w27z0, ())]

section W27Z

variable [Group grpZ.carrier] (hmul : ∀ a b, grpZ.mul a b = a * b)
include hmul

lemma w27z_mul (a b : grpZ.carrier) : a * b = w27zg (w27zi a + w27zi b) := (hmul a b).symm

lemma w27zD_eq (y : grpZ.carrier × Unit →₀ ℤ) :
    w27extG (fun _ : Unit => w27zL) y = w27gact w27t y - y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add]; abel
  | single p k =>
    obtain ⟨h, u⟩ := p
    cases u
    have e1 : h * w27t = w27t * h := by
      rw [w27z_mul hmul, w27z_mul hmul, add_comm]
    have e2 : h * w27z0 = h := by
      rw [w27z_mul hmul]
      show w27zg (w27zi h + 0) = h
      rw [add_zero]
    rw [w27extG_single, w27gact_single]
    simp only [w27zL, w27toF_cons, w27toF_nil, add_zero, map_add, w27gact_single, smul_add,
      Finsupp.smul_single, smul_eq_mul, mul_one, mul_neg_one]
    rw [e1, e2, Finsupp.single_neg, ← sub_eq_add_neg]

lemma w27z_ex1 (g : Int) : ∃ y : grpZ.carrier × Unit →₀ ℤ,
    w27extG (fun _ : Unit => w27zL) y =
      Finsupp.single (w27zg g, ()) 1 - Finsupp.single (w27z0, ()) 1 := by
  induction g with
  | zero => exact ⟨0, by rw [map_zero]; exact (sub_self _).symm⟩
  | succ i ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y + Finsupp.single (w27zg (i : Int), ()) 1, ?_⟩
    have e : w27t * w27zg (i : Int) = w27zg ((i : Int) + 1) := by
      rw [w27z_mul hmul]
      show w27zg (1 + (i : Int)) = w27zg ((i : Int) + 1)
      rw [add_comm]
    rw [map_add, hy, w27zD_eq hmul]
    simp only [w27gact_single]
    rw [e]
    abel
  | pred i ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y - Finsupp.single (w27zg (-(i : Int) - 1), ()) 1, ?_⟩
    have e : w27t * w27zg (-(i : Int) - 1) = w27zg (-(i : Int)) := by
      rw [w27z_mul hmul]
      show w27zg (1 + (-(i : Int) - 1)) = w27zg (-(i : Int))
      congr 1
      ring
    rw [map_sub, hy, w27zD_eq hmul]
    simp only [w27gact_single]
    rw [e]
    abel

lemma w27z_ex (x : grpZ.carrier × Unit →₀ ℤ) (hx : w27aug x = 0) :
    ∃ y, w27extG (fun _ : Unit => w27zL) y = x := by
  have key : ∀ x : grpZ.carrier × Unit →₀ ℤ, ∃ y, w27extG (fun _ : Unit => w27zL) y =
      x - w27aug x • Finsupp.single (w27z0, ()) 1 := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, map_add, add_smul]; abel⟩
    | single p k =>
      obtain ⟨g, u⟩ := p
      cases u
      obtain ⟨y, hy⟩ := w27z_ex1 hmul g
      refine ⟨k • y, ?_⟩
      rw [map_zsmul, hy, w27aug_single, smul_sub, Finsupp.smul_single_one]
  obtain ⟨y, hy⟩ := key x
  exact ⟨y, by rw [hy, hx, zero_smul, sub_zero]⟩

lemma w27z_inj (y : grpZ.carrier × Unit →₀ ℤ) (hy : w27extG (fun _ : Unit => w27zL) y = 0) :
    y = 0 := by
  classical
  rw [w27zD_eq hmul, sub_eq_zero] at hy
  have step : ∀ b : grpZ.carrier, y (w27t * b, ()) = y (b, ()) := by
    intro b
    have := congrArg (fun z : grpZ.carrier × Unit →₀ ℤ => z (w27t * b, ())) hy
    simp only [w27gact_apply, inv_mul_cancel_left] at this
    exact this.symm
  have hconst : ∀ c : Int, y (w27zg c, ()) = y (w27z0, ()) := by
    intro c
    induction c with
    | zero => rfl
    | succ i ih =>
      have e : w27t * w27zg (i : Int) = w27zg ((i : Int) + 1) := by
        rw [w27z_mul hmul]
        show w27zg (1 + (i : Int)) = w27zg ((i : Int) + 1)
        rw [add_comm]
      rw [← ih, ← step (w27zg (i : Int)), e]
    | pred i ih =>
      have e : w27t * w27zg (-(i : Int) - 1) = w27zg (-(i : Int)) := by
        rw [w27z_mul hmul]
        show w27zg (1 + (-(i : Int) - 1)) = w27zg (-(i : Int))
        congr 1
        ring
      rw [← step (w27zg (-(i : Int) - 1)), e, ih]
  have hconst' : ∀ b : grpZ.carrier, y (b, ()) = y (w27z0, ()) := fun b => hconst b
  haveI : Infinite grpZ.carrier := (inferInstance : Infinite Int)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (y.support.image Prod.fst)
  have h0 : y (c, ()) = 0 := by
    by_contra hne
    exact hc (Finset.mem_image.2 ⟨(c, ()), Finsupp.mem_support_iff.2 hne, rfl⟩)
  ext ⟨b, u⟩
  cases u
  rw [Finsupp.coe_zero, Pi.zero_apply, hconst' b, ← hconst' c, h0]

end W27Z

def w27zc : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => Empty

def w27zb : (n : ℕ) → w27zc (n + 1) → List (Int × grpZ.carrier × w27zc n)
  | 0 => fun _ => w27zL
  | _ + 1 => fun e => Empty.elim e

def w27zu : w27zc 0 := ()

theorem w27_grpZ : HasFiniteBG grpZ := by
  letI : Group grpZ.carrier := w27G grpZ
  have hmul : ∀ a b, grpZ.mul a b = a * b := fun _ _ => rfl
  refine ⟨w27build (G := grpZ) w27zc w27zb [(1, w27z0, w27zu)] hmul
    (fun _ => Classical.decEq _) ?_ ?_ ?_ ?_ ?_, ?_, 1, ?_⟩
  · simp [augment]
  · intro e
    show augment w27zL = 0
    rfl
  · intro n e
    exact Empty.elim e
  · intro x hx
    exact w27z_ex hmul x hx
  · intro n x hx
    cases n with
    | zero => exact ⟨0, by rw [map_zero]; exact (w27z_inj hmul x hx).symm⟩
    | succ m =>
      refine ⟨0, ?_⟩
      rw [map_zero]
      ext ⟨b, e⟩
      exact Empty.elim e
  · intro n
    match n with
    | 0 => exact show IsFiniteType Unit from ⟨[()], fun x => by cases x; simp⟩
    | 1 => exact show IsFiniteType Unit from ⟨[()], fun x => by cases x; simp⟩
    | n + 2 => exact show IsFiniteType Empty from ⟨[], fun x => Empty.elim x⟩
  · intro n hn e
    match n, hn, e with
    | n + 2, _, e => exact Empty.elim e

end

end OMA.S_mo_253771

theorem OMA.solution : type_of% @OMA.S_mo_253771.main := by
  refine ⟨OMA.S_mo_253771.w27_part1, OMA.S_mo_253771.w27_part2, OMA.S_mo_253771.w27_part3,
    OMA.S_mo_253771.w27_part4a, OMA.S_mo_253771.w27_part4b, OMA.S_mo_253771.w27_part5a,
    OMA.S_mo_253771.w27_part5b, ?_, ?_, OMA.S_mo_253771.w27_grpZ,
    OMA.S_mo_253771.w27_part5b _ _ OMA.S_mo_253771.w27_grpZ OMA.S_mo_253771.w27_grpZ⟩
  · exact OMA.S_mo_253771.w27_part4a _
      (show OMA.S_mo_253771.IsFiniteType Bool from ⟨[false, true], fun x => by cases x <;> simp⟩)
  · intro h
    have h2 : (true : Bool) = false := OMA.S_mo_253771.w27_part2 _ h true 2 (le_refl 2) rfl
    exact absurd h2 (by decide)

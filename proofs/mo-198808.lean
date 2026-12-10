import OMAStatements.S_mo_198808
import Mathlib

namespace W290
open OMA.S_mo_198808 Equiv Finset

theorem sameCycle_iff_nat {n : ℕ} (σ : Perm (Fin n)) (i j : Fin n) :
    σ.SameCycle i j ↔ ∃ k : ℕ, (σ ^ k) i = j :=
  ⟨fun h => h.exists_nat_pow_eq, fun ⟨k, hk⟩ => ⟨k, by simpa [zpow_natCast] using hk⟩⟩

theorem oL_supp {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) (hi : i ∈ σ.support) :
    orbitLength σ i = (σ.cycleOf i).support.card := by
  unfold orbitLength
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Perm.mem_support_cycleOf_iff, hi,
    and_true]
  exact (sameCycle_iff_nat σ i j).symm

theorem oL_fix {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) (hi : i ∉ σ.support) :
    orbitLength σ i = 1 := by
  rw [Perm.notMem_support] at hi
  unfold orbitLength
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk⟩
    rw [← hk, Perm.pow_apply_eq_self_of_apply_eq_self hi]
  · rintro rfl
    exact ⟨0, rfl⟩

theorem oL_conj {n : ℕ} (σ τ : Perm (Fin n)) (i : Fin n) :
    orbitLength (τ * σ * τ⁻¹) i = orbitLength σ (τ⁻¹ i) := by
  classical
  unfold orbitLength
  refine Finset.card_bij' (fun a _ => τ⁻¹ a) (fun a _ => τ a) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨k, hk⟩ := ha
    exact ⟨k, by rw [← hk, conj_pow]; simp [Perm.mul_apply]⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨k, hk⟩ := ha
    exact ⟨k, by rw [conj_pow, ← hk]; simp [Perm.mul_apply]⟩
  · intro a _
    simp
  · intro a _
    simp

theorem oL_le {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : orbitLength σ i ≤ n := by
  classical
  unfold orbitLength
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem col_le {n : ℕ} (colors : ℕ → ℕ) (k : ℕ) (hk : k ≤ n) : colors k ≤ palette n colors :=
  Finset.le_sup (f := colors) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

noncomputable def act (n : ℕ) (F : Type*) [MulAction (Permutation n) F] (colors : ℕ → ℕ)
    (τ : Permutation n) (u : Objects n F colors) : Objects n F colors :=
  ⟨τ * u.1 * τ⁻¹, ⟨(τ • u.2.1.1, fun i => u.2.1.2 (τ⁻¹ i)), by
    refine ⟨?_, ?_⟩
    · simp only [mul_smul, inv_smul_smul, u.2.2.1]
    · intro i
      refine ⟨?_, ?_⟩
      · have := (u.2.2.2 (τ⁻¹ i)).1
        simpa [Perm.mul_apply] using this
      · simp only
        rw [oL_conj]
        exact (u.2.2.2 _).2⟩⟩

noncomputable def theAction (n : ℕ) (F : Type*) [MulAction (Permutation n) F]
    (colors : ℕ → ℕ) : MulAction (Permutation n) (Objects n F colors) where
  smul := act n F colors
  one_smul u := by
    apply Sigma.subtype_ext
    · show 1 * u.1 * 1⁻¹ = u.1
      simp
    · show ((1 : Permutation n) • u.2.1.1, fun i => u.2.1.2 ((1 : Permutation n)⁻¹ i)) = u.2.1
      ext
      · simp
      · simp
  mul_smul a b u := by
    apply Sigma.subtype_ext
    · show a * b * u.1 * (a * b)⁻¹ = a * (b * u.1 * b⁻¹) * a⁻¹
      group
    · show ((a * b) • u.2.1.1, fun i => u.2.1.2 ((a * b)⁻¹ i)) =
        (a • b • u.2.1.1, fun i => u.2.1.2 (b⁻¹ (a⁻¹ i)))
      ext
      · simp [mul_smul]
      · simp [Perm.mul_apply]

theorem groupoid_eq (G X : Type*) [Group G] [Fintype G] [Finite X] [MulAction G X] :
    groupoidCardinality G X = (Nat.card X : ℚ) / (Nat.card G : ℚ) := by
  classical
  unfold groupoidCardinality
  let _ := Fintype.ofFinite (Quotient (MulAction.orbitRel G X))
  have hX : (Nat.card X : ℚ) =
      ∑ q : Quotient (MulAction.orbitRel G X), (Nat.card (MulAction.orbit G q.out) : ℚ) := by
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_sigma]
    push_cast
    rfl
  rw [hX, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  have h := Subgroup.card_mul_index (MulAction.stabilizer G q.out)
  rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq] at h
  have hpos : (Nat.card (MulAction.stabilizer G q.out) : ℚ) ≠ 0 := by
    have : 0 < Nat.card (MulAction.stabilizer G q.out) := Nat.card_pos
    exact_mod_cast this.ne'
  have : Nonempty (MulAction.orbit G q.out) := ⟨⟨q.out, MulAction.mem_orbit_self _⟩⟩
  have hpos2 : (Nat.card (MulAction.orbit G q.out) : ℚ) ≠ 0 := by
    have : 0 < Nat.card (MulAction.orbit G q.out) := Nat.card_pos
    exact_mod_cast this.ne'
  rw [← h]
  push_cast
  field_simp

abbrev Col (n : ℕ) (colors : ℕ → ℕ) (σ : Permutation n) :=
  {c : Fin n → Fin (palette n colors) //
    ∀ i : Fin n, c (σ i) = c i ∧ (c i).val < colors (orbitLength σ i)}

abbrev Dom (n : ℕ) (colors : ℕ → ℕ) (σ : Permutation n) :=
  (∀ c : σ.cycleFactorsFinset, Fin (colors c.1.support.card)) ×
    (∀ i : {i : Fin n // i ∉ σ.support}, Fin (colors 1))

noncomputable def vfun {n : ℕ} {colors : ℕ → ℕ} {σ : Permutation n} (x : Dom n colors σ)
    (i : Fin n) : ℕ :=
  if h : i ∈ σ.support then (x.1 ⟨σ.cycleOf i, Perm.cycleOf_mem_cycleFactorsFinset_iff.2 h⟩).val
  else (x.2 ⟨i, h⟩).val

theorem d_congr {n : ℕ} {colors : ℕ → ℕ} {σ : Permutation n}
    (d : ∀ c : σ.cycleFactorsFinset, Fin (colors c.1.support.card)) (a b : Permutation n)
    (ha : a ∈ σ.cycleFactorsFinset) (hb : b ∈ σ.cycleFactorsFinset) (h : a = b) :
    (d ⟨a, ha⟩).val = (d ⟨b, hb⟩).val := by
  subst h; rfl

theorem e_congr {n : ℕ} {colors : ℕ → ℕ} {σ : Permutation n}
    (e : ∀ i : {i : Fin n // i ∉ σ.support}, Fin (colors 1)) (a b : Fin n)
    (ha : a ∉ σ.support) (hb : b ∉ σ.support) (h : a = b) :
    (e ⟨a, ha⟩).val = (e ⟨b, hb⟩).val := by
  subst h; rfl

theorem vfun_lt {n : ℕ} {colors : ℕ → ℕ} {σ : Permutation n} (x : Dom n colors σ) (i : Fin n) :
    vfun x i < colors (orbitLength σ i) := by
  unfold vfun
  split_ifs with h
  · rw [oL_supp σ i h]; exact Fin.isLt _
  · rw [oL_fix σ i h]; exact Fin.isLt _

theorem vfun_inv {n : ℕ} {colors : ℕ → ℕ} {σ : Permutation n} (x : Dom n colors σ) (i : Fin n) :
    vfun x (σ i) = vfun x i := by
  unfold vfun
  by_cases h : i ∈ σ.support
  · have h' : σ i ∈ σ.support := Perm.apply_mem_support.2 h
    rw [dif_pos h', dif_pos h]
    exact d_congr _ _ _ _ _ (Perm.cycleOf_self_apply σ i)
  · have h' : σ i ∉ σ.support := fun hh => h (Perm.apply_mem_support.1 hh)
    rw [dif_neg h', dif_neg h]
    exact e_congr _ _ _ _ _ (Perm.notMem_support.1 h)

noncomputable def Phi {n : ℕ} {colors : ℕ → ℕ} {σ : Permutation n} (x : Dom n colors σ) :
    Col n colors σ :=
  ⟨fun i => ⟨vfun x i, lt_of_lt_of_le (vfun_lt x i) (col_le colors _ (oL_le σ i))⟩,
    fun i => ⟨Fin.ext (vfun_inv x i), vfun_lt x i⟩⟩

theorem inv_const {n : ℕ} {β : Type*} (σ : Permutation n) (g : Fin n → β)
    (hg : ∀ i, g (σ i) = g i) (i j : Fin n) (h : σ.SameCycle i j) : g j = g i := by
  obtain ⟨k, rfl⟩ := (sameCycle_iff_nat σ i j).1 h
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, hg, ih]

theorem rep_spec {n : ℕ} {σ : Permutation n} (c : σ.cycleFactorsFinset) :
    ∃ x, x ∈ c.1.support :=
  (Perm.mem_cycleFactorsFinset_iff.1 c.2).1.nonempty_support

theorem Phi_bij {n : ℕ} {colors : ℕ → ℕ} {σ : Permutation n} :
    Function.Bijective (Phi (n := n) (colors := colors) (σ := σ)) := by
  constructor
  · rintro ⟨d, e⟩ ⟨d', e'⟩ hde
    have hv : ∀ i, vfun (d, e) i = vfun (d', e') i := fun i =>
      congrArg Fin.val (congrFun (congrArg Subtype.val hde) i)
    refine Prod.ext ?_ ?_
    · funext c
      obtain ⟨c, hc⟩ := c
      obtain ⟨x, hx⟩ := rep_spec ⟨c, hc⟩
      have hceq : c = σ.cycleOf x := (Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hc x).2 hx
      have hxs : x ∈ σ.support := Perm.mem_cycleFactorsFinset_support_le hc hx
      have := hv x
      unfold vfun at this
      rw [dif_pos hxs, dif_pos hxs] at this
      subst hceq
      exact Fin.ext this
    · funext i
      obtain ⟨i, hi⟩ := i
      have := hv i
      unfold vfun at this
      rw [dif_neg hi, dif_neg hi] at this
      exact Fin.ext this
  · rintro ⟨g, hg⟩
    have hinv : ∀ i, g (σ i) = g i := fun i => (hg i).1
    let rep : σ.cycleFactorsFinset → Fin n := fun c => (rep_spec c).choose
    have hrep : ∀ c, rep c ∈ c.1.support := fun c => (rep_spec c).choose_spec
    have hrep2 : ∀ c : σ.cycleFactorsFinset, σ.cycleOf (rep c) = c.1 := fun c =>
      ((Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c.1 c.2 (rep c)).2 (hrep c)).symm
    have hrep3 : ∀ c : σ.cycleFactorsFinset, rep c ∈ σ.support := fun c =>
      Perm.mem_cycleFactorsFinset_support_le c.2 (hrep c)
    let d : ∀ c : σ.cycleFactorsFinset, Fin (colors c.1.support.card) := fun c =>
      ⟨(g (rep c)).val, by
        have := (hg (rep c)).2
        rw [oL_supp σ _ (hrep3 c), hrep2 c] at this
        exact this⟩
    let e : ∀ i : {i : Fin n // i ∉ σ.support}, Fin (colors 1) := fun i =>
      ⟨(g i.1).val, by
        have := (hg i.1).2
        rw [oL_fix σ _ i.2] at this
        exact this⟩
    refine ⟨(d, e), ?_⟩
    apply Subtype.ext
    funext i
    apply Fin.ext
    show vfun (d, e) i = (g i).val
    unfold vfun
    by_cases h : i ∈ σ.support
    · rw [dif_pos h]
      show (g (rep _)).val = (g i).val
      have hm := hrep ⟨σ.cycleOf i, Perm.cycleOf_mem_cycleFactorsFinset_iff.2 h⟩
      have hsc : σ.SameCycle i (rep ⟨σ.cycleOf i, Perm.cycleOf_mem_cycleFactorsFinset_iff.2 h⟩) :=
        (Perm.mem_support_cycleOf_iff.1 hm).1
      rw [inv_const σ g hinv i _ hsc]
    · rw [dif_neg h]

theorem card_col {n : ℕ} (colors : ℕ → ℕ) (σ : Permutation n) :
    Nat.card (Col n colors σ) = (σ.cycleType.map colors).prod * colors 1 ^ (n - σ.support.card) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (Phi_bij (n := n) (colors := colors) (σ := σ))),
    Nat.card_prod, Nat.card_pi, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  congr 1
  · rw [Finset.prod_coe_sort σ.cycleFactorsFinset (fun c => colors c.support.card),
      Perm.cycleType_def, Multiset.map_map]
    rfl
  · have hc : Fintype.card {i : Fin n // i ∉ σ.support} = n - σ.support.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    rw [Finset.prod_const, Finset.card_univ, hc]

end W290

open W290 in
theorem OMA.solution : type_of% @OMA.S_mo_198808.main := by
  intro n F _ _ colors
  have hfin : Finite (OMA.S_mo_198808.Objects n F colors) := by
    unfold OMA.S_mo_198808.Objects; infer_instance
  refine ⟨hfin, theAction n F colors, ?_, ?_⟩
  · intro τ u
    refine ⟨rfl, rfl, fun i => ?_⟩
    show u.2.1.2 (τ⁻¹ (τ i)) = u.2.1.2 i
    simp
  · let _ := theAction n F colors
    rw [groupoid_eq]
    unfold OMA.S_mo_198808.cycleContribution
    have hX : Nat.card (OMA.S_mo_198808.Objects n F colors) =
        ∑ σ : OMA.S_mo_198808.Permutation n, Nat.card {x : F // σ • x = x} *
          Nat.card (Col n colors σ) := by
      unfold OMA.S_mo_198808.Objects
      rw [Nat.card_sigma]
      apply Finset.sum_congr rfl
      intro σ _
      exact (Nat.card_congr (Equiv.subtypeProdEquivProd (p := fun x : F => σ • x = x)
        (q := fun c : Fin n → Fin (OMA.S_mo_198808.palette n colors) =>
          ∀ i, c (σ i) = c i ∧ (c i).val < colors (OMA.S_mo_198808.orbitLength σ i)))).trans
        (Nat.card_prod _ _)
    rw [hX, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
    congr 1
    push_cast
    apply Finset.sum_congr rfl
    intro σ _
    rw [card_col]
    push_cast
    ring

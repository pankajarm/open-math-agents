import OMAStatements.S_mo_337658_c2
import Mathlib.Tactic

namespace MO337658G

open OMA.S_mo_337658_c2

lemma polar (k : ℕ) (y : Fin k → ℝ) :
    ∑ S : Finset (Fin k), (-1:ℝ)^(S.card) * (∑ s ∈ S, y s)^k
      = (-1:ℝ)^k * (k.factorial : ℝ) * ∏ s, y s := by
  classical
  have h1 : ∀ S : Finset (Fin k), (∑ s ∈ S, y s)^k
      = ∑ f : Fin k → Fin k, if (∀ j, f j ∈ S) then ∏ j, y (f j) else 0 := by
    intro S
    rw [← Fin.prod_const, Finset.prod_univ_sum, ← Finset.sum_filter]
    congr 1
    ext f
    simp [Fintype.mem_piFinset]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ f : Fin k → Fin k, ∑ S : Finset (Fin k),
      (-1:ℝ)^S.card * (if (∀ j, f j ∈ S) then ∏ j, y (f j) else 0)
      = if Function.Bijective f then (-1:ℝ)^k * ∏ s, y s else 0 := by
    intro f
    by_cases hs : Function.Surjective f
    · have hb : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
      rw [if_pos hb, Finset.sum_eq_single Finset.univ]
      · rw [if_pos (fun j => Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        congr 1
        exact (Equiv.ofBijective f hb).prod_comp y
      · intro S _ hS
        rw [if_neg, mul_zero]
        intro hall
        apply hS
        rw [Finset.eq_univ_iff_forall]
        intro t
        obtain ⟨j, rfl⟩ := hs t
        exact hall j
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg (fun hb => hs hb.2)]
      simp only [Function.Surjective] at hs
      push Not at hs
      obtain ⟨t, ht⟩ := hs
      have hu : (Finset.univ : Finset (Finset (Fin k)))
          = (insert t (Finset.univ.erase t)).powerset := by
        rw [Finset.insert_erase (Finset.mem_univ t), Finset.powerset_univ]
      rw [hu, Finset.sum_powerset_insert (Finset.notMem_erase t _), ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro S hS
      have htS : t ∉ S := fun h => Finset.notMem_erase t _ (Finset.mem_powerset.mp hS h)
      have hiff : (∀ j, f j ∈ insert t S) ↔ (∀ j, f j ∈ S) := by
        constructor
        · intro h j
          exact (Finset.mem_insert.mp (h j)).resolve_left (ht j)
        · intro h j
          exact Finset.mem_insert_of_mem (h j)
      rw [Finset.card_insert_of_notMem htS, pow_succ]
      simp only [hiff]
      split_ifs <;> ring
  simp_rw [h2]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun f : Fin k → Fin k => Function.Bijective f)).card
      = k.factorial := by
    have h3 : Fintype.card {f : Fin k → Fin k // Function.Bijective f}
        = Fintype.card (Equiv.Perm (Fin k)) :=
      Fintype.card_congr ⟨fun f => Equiv.ofBijective f.1 f.2, fun e => ⟨e, e.bijective⟩,
        fun f => rfl, fun e => by ext; rfl⟩
    rw [← Fintype.card_subtype, h3, Fintype.card_perm, Fintype.card_fin]
  rw [hc]
  ring

lemma part2 (n k : ℕ) (A : (Fin k → Fin n) → ℝ) :
    ∃ (N : ℕ) (a : Fin N → ℝ) (L : Matrix (Fin N) (Fin n) ℝ), IsPowerSum A N k a L := by
  classical
  obtain ⟨e⟩ : Nonempty (((Fin k → Fin n) × Finset (Fin k)) ≃
      Fin (Fintype.card ((Fin k → Fin n) × Finset (Fin k)))) := ⟨Fintype.equivFin _⟩
  refine ⟨_, fun j => A (e.symm j).1 * ((-1:ℝ)^k * (k.factorial:ℝ))⁻¹ * (-1:ℝ)^(e.symm j).2.card,
    Matrix.of fun j t => (((e.symm j).2.filter (fun s => (e.symm j).1 s = t)).card : ℝ),
    fun x => ?_⟩
  have hL : ∀ j, (Matrix.mulVec (Matrix.of fun j t =>
      (((e.symm j).2.filter (fun s => (e.symm j).1 s = t)).card : ℝ)) x) j
      = ∑ s ∈ (e.symm j).2, x ((e.symm j).1 s) := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← Finset.sum_fiberwise (e.symm j).2 (e.symm j).1 (fun s => x ((e.symm j).1 s))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2]),
      Finset.sum_const, nsmul_eq_mul]
  simp only [hL]
  rw [Equiv.sum_comp e.symm (fun p : (Fin k → Fin n) × Finset (Fin k) =>
    A p.1 * ((-1:ℝ)^k * (k.factorial:ℝ))⁻¹ * (-1:ℝ)^p.2.card * (∑ s ∈ p.2, x (p.1 s))^k),
    Fintype.sum_prod_type]
  unfold Q
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := polar k (fun s => x (i s))
  have hne : (-1:ℝ)^k * (k.factorial:ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  have e2 : ∑ S : Finset (Fin k), A i * ((-1:ℝ)^k * (k.factorial:ℝ))⁻¹ * (-1:ℝ)^S.card
      * (∑ s ∈ S, x (i s))^k
      = A i * ((-1:ℝ)^k * (k.factorial:ℝ))⁻¹
        * ∑ S : Finset (Fin k), (-1:ℝ)^S.card * (∑ s ∈ S, x (i s))^k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  simp only
  rw [e2, hp, mul_assoc (A i), inv_mul_cancel_left₀ hne]

lemma back_lt (n k : ℕ) (h : n < k) (A : (Fin k → Fin n) → ℝ) (hA : IsSymmZeroDiag A) :
    ∃ (m : ℕ) (a : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ), IsPowerSum A n m a L := by
  refine ⟨0, 0, 0, fun x => ?_⟩
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  unfold Q
  apply Finset.sum_eq_zero
  intro i _
  have hni : ¬ Function.Injective i := fun hi => by
    have := Fintype.card_le_of_injective i hi
    simp at this
    omega
  simp only [Function.Injective] at hni
  push Not at hni
  obtain ⟨s, t, hst, hne⟩ := hni
  rcases lt_or_gt_of_ne hne with hl | hl
  · rw [hA.2 i s t hl hst, zero_mul]
  · rw [hA.2 i t s hl hst.symm, zero_mul]

def eqv1 (n : ℕ) : (Fin 1 → Fin n) ≃ Fin n :=
  ⟨fun i => i 0, fun j _ => j, fun i => by ext s; rw [Subsingleton.elim s 0], fun j => rfl⟩

lemma back1 (n : ℕ) (A : (Fin 1 → Fin n) → ℝ) :
    ∃ (m : ℕ) (a : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ), IsPowerSum A n m a L := by
  refine ⟨1, fun j => A (fun _ => j), 1, fun x => ?_⟩
  unfold Q
  exact (Fintype.sum_equiv (eqv1 n).symm _ _ (fun j => by simp [eqv1])).symm

lemma back2 (n : ℕ) (A : (Fin 2 → Fin n) → ℝ) :
    ∃ (m : ℕ) (a : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ), IsPowerSum A n m a L := by
  have hQ : ∀ x, Q A x = Matrix.toQuadraticForm' (Matrix.of fun j l => A ![j, l]) x := by
    intro x
    unfold Q
    rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply, Matrix.of_apply, Fin.prod_univ_two, finTwoArrowEquiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have key : ∀ (N : ℕ) (_ : N = n) (w : Fin N → ℝ)
      (_ : (Matrix.toQuadraticForm' (Matrix.of fun j l => A ![j, l])).IsometryEquiv
        (QuadraticMap.weightedSumSquares ℝ w)),
      ∃ (m : ℕ) (a : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ), IsPowerSum A n m a L := by
    intro N hN
    subst hN
    intro w e
    refine ⟨2, w, LinearMap.toMatrix' (e.toLinearEquiv : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)),
      fun x => ?_⟩
    rw [hQ, ← e.map_app, QuadraticMap.weightedSumSquares_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.toMatrix'_mulVec]
    simp [sq]
  obtain ⟨w, ⟨e⟩⟩ := QuadraticForm.equivalent_weightedSumSquares
    (Matrix.toQuadraticForm' (Matrix.of fun j l => A ![j, l]))
  exact key _ (Module.finrank_fin_fun ℝ) w e

noncomputable def A0 (n k : ℕ) : (Fin k → Fin n) → ℝ :=
  fun i => @ite ℝ (Function.Injective i) (Classical.dec _) 1 0

lemma A0_pos {n k : ℕ} {i : Fin k → Fin n} (h : Function.Injective i) : A0 n k i = 1 := by
  simp only [A0, if_pos h]

lemma A0_neg {n k : ℕ} {i : Fin k → Fin n} (h : ¬ Function.Injective i) : A0 n k i = 0 := by
  simp only [A0, if_neg h]

lemma A0_congr {n k : ℕ} {i i' : Fin k → Fin n}
    (h : Function.Injective i ↔ Function.Injective i') : A0 n k i = A0 n k i' := by
  by_cases hi : Function.Injective i
  · rw [A0_pos hi, A0_pos (h.mp hi)]
  · rw [A0_neg hi, A0_neg (fun h' => hi (h.mpr h'))]

lemma A0_symm (n k : ℕ) : IsSymmZeroDiag (A0 n k) := by
  refine ⟨fun i π => ?_, fun i s t hst h => ?_⟩
  · exact A0_congr (Function.Injective.of_comp_iff' i π.bijective)
  · have : ¬ Function.Injective i := fun hi => hst.ne (hi h)
    simp only [A0, if_neg this]

lemma Qpos {n k : ℕ} (U : Finset (Fin n)) (hU : U.card = k) (x : Fin n → ℝ)
    (h0 : ∀ j, 0 ≤ x j) (hp : ∀ j ∈ U, 0 < x j) : 0 < Q (A0 n k) x := by
  unfold Q
  apply Finset.sum_pos'
  · intro i _
    simp only [A0]
    split_ifs
    · exact mul_nonneg zero_le_one (Finset.prod_nonneg fun s _ => h0 _)
    · simp
  · refine ⟨fun s => (U.orderIsoOfFin hU s : Fin n), Finset.mem_univ _, ?_⟩
    have hinj : Function.Injective (fun s => (U.orderIsoOfFin hU s : Fin n)) :=
      fun s t hst => (U.orderIsoOfFin hU).injective (Subtype.ext hst)
    simp only [A0]
    rw [if_pos hinj, one_mul]
    exact Finset.prod_pos fun s _ => hp _ (U.orderIsoOfFin hU s).2

lemma Qzero {n k : ℕ} (T : Finset (Fin n)) (hT : T.card < k) (x : Fin n → ℝ)
    (hx : ∀ j, j ∉ T → x j = 0) : Q (A0 n k) x = 0 := by
  unfold Q
  apply Finset.sum_eq_zero
  intro i _
  simp only [A0]
  split_ifs with hi
  · have hex : ∃ s, i s ∉ T := by
      by_contra hc
      push Not at hc
      have := Finset.card_le_card_of_injOn i (s := Finset.univ) (t := T) (fun s _ => hc s)
        (hi.injOn)
      simp at this
      omega
    obtain ⟨s, hs⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (hx _ hs), mul_zero]
  · simp

lemma Qperm {n k : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    Q (A0 n k) (x ∘ σ) = Q (A0 n k) x := by
  unfold Q
  refine Fintype.sum_equiv ⟨fun i => σ ∘ i, fun i => σ.symm ∘ i, fun i => by ext; simp,
    fun i => by ext; simp⟩ _ _ ?_
  intro i
  have : Function.Injective (σ ∘ i) ↔ Function.Injective i :=
    Function.Injective.of_comp_iff σ.injective i
  simp only [Equiv.coe_fn_mk, Function.comp_apply]
  rw [A0_congr this]

lemma Qhom {n k : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    Q (A0 n k) (t • x) = t^k * Q (A0 n k) x := by
  unfold Q
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

lemma secdiff {n k : ℕ} (x : Fin n → ℝ) (i0 : Fin n) (c : ℝ) :
    Q (A0 n k) (x + Pi.single i0 c) + Q (A0 n k) (x - Pi.single i0 c) = 2 * Q (A0 n k) x := by
  classical
  unfold Q
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [A0]
  split_ifs with hi
  · by_cases hex : ∃ s0, i s0 = i0
    · obtain ⟨s0, hs0⟩ := hex
      have hne : ∀ s ∈ Finset.univ.erase s0, i s ≠ i0 := fun s hs h =>
        (Finset.ne_of_mem_erase hs) (hi (h.trans hs0.symm))
      have p1 : ∀ y : Fin n → ℝ, ∏ s, y (i s) = y i0 * ∏ s ∈ Finset.univ.erase s0, y (i s) := by
        intro y
        rw [← hs0]
        exact (Finset.mul_prod_erase _ (fun s => y (i s)) (Finset.mem_univ s0)).symm
      have e1 : ∏ s ∈ Finset.univ.erase s0, (x + Pi.single i0 c : Fin n → ℝ) (i s)
          = ∏ s ∈ Finset.univ.erase s0, x (i s) :=
        Finset.prod_congr rfl fun s hs => by simp [hne s hs]
      have e2 : ∏ s ∈ Finset.univ.erase s0, (x - Pi.single i0 c : Fin n → ℝ) (i s)
          = ∏ s ∈ Finset.univ.erase s0, x (i s) :=
        Finset.prod_congr rfl fun s hs => by simp [hne s hs]
      rw [p1 (x + (Pi.single i0 c : Fin n → ℝ)), p1 (x - (Pi.single i0 c : Fin n → ℝ)), p1 x, e1, e2]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      ring
    · push Not at hex
      have e1 : ∀ s, (x + Pi.single i0 c : Fin n → ℝ) (i s) = x (i s) := fun s => by simp [hex s]
      have e2 : ∀ s, (x - Pi.single i0 c : Fin n → ℝ) (i s) = x (i s) := fun s => by simp [hex s]
      simp only [e1, e2]
      ring
  · simp

lemma forward (n k : ℕ) (h3 : 2 < k) (hkn : k ≤ n)
    (hex : ∃ (m : ℕ) (a : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℝ),
      IsPowerSum (A0 n k) n m a L) : False := by
  classical
  obtain ⟨m, a, L, h⟩ := hex
  unfold IsPowerSum at h
  obtain ⟨U0, -, hU0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := k) (by simpa using hkn)
  have hone : 0 < Q (A0 n k) (fun _ => 1) :=
    Qpos U0 hU0 _ (fun _ => zero_le_one) (fun _ _ => zero_lt_one)
  have hzero : Q (A0 n k) 0 = 0 :=
    Qzero ∅ (by simp only [Finset.card_empty]; omega) 0 (fun _ _ => rfl)
  have hmk : m = k := by
    have e1 := Qhom (n := n) (k := k) 2 (fun _ => 1)
    rw [h, h, Matrix.mulVec_smul] at e1
    have e2 : ∑ j, a j * ((2:ℝ) • (Matrix.mulVec L fun _ => (1:ℝ))) j ^ m
        = 2^m * ∑ j, a j * (Matrix.mulVec L fun _ => (1:ℝ)) j ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e2, ← h] at e1
    have e3 : (2:ℝ)^m = 2^k := mul_right_cancel₀ hone.ne' e1
    exact pow_right_injective₀ (by norm_num) (by norm_num) e3
  rw [hmk] at h
  clear hmk
  by_cases hdet : L.det = 0
  · obtain ⟨v, hv0, hLv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hinv : ∀ (x : Fin n → ℝ) (t : ℝ), Q (A0 n k) (x + t • v) = Q (A0 n k) x := by
      intro x t
      rw [h, h, Matrix.mulVec_add, Matrix.mulVec_smul, hLv, smul_zero, add_zero]
    by_cases hc : ∃ p q, v p ≠ v q
    · obtain ⟨p, q, hpq⟩ := hc
      have hpq' : p ≠ q := fun e => hpq (by rw [e])
      have hsw : ∀ (x : Fin n → ℝ) (t : ℝ),
          Q (A0 n k) (x + t • (v - v ∘ Equiv.swap p q)) = Q (A0 n k) x := by
        intro x t
        have e1 : x + t • (v - v ∘ Equiv.swap p q)
            = (x - t • (v ∘ Equiv.swap p q)) + t • v := by
          ext j
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
          ring
        have e2 : x - t • (v ∘ Equiv.swap p q)
            = (x ∘ Equiv.swap p q + (-t) • v) ∘ Equiv.swap p q := by
          ext j
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
            Equiv.swap_apply_self]
          ring
        rw [e1, hinv, e2, Qperm, hinv, Qperm]
      obtain ⟨U, hU1, -, hU⟩ := Finset.exists_subsuperset_card_eq (s := {p, q})
        (t := Finset.univ) (n := k) (Finset.subset_univ _)
        (by rw [Finset.card_pair hpq']; omega) (by simpa using hkn)
      have hpU : p ∈ U := hU1 (by simp)
      have hqU : q ∈ U := hU1 (by simp)
      have hpos := Qpos U hU (fun j => if j ∈ U then (1:ℝ) else 0)
        (fun j => by split_ifs <;> norm_num) (fun j hj => by rw [if_pos hj]; norm_num)
      have hd : v p - v q ≠ 0 := sub_ne_zero.mpr hpq
      have hz := Qzero (k := k) (U.erase q) (by rw [Finset.card_erase_of_mem hqU]; omega)
        ((fun j => if j ∈ U then (1:ℝ) else 0) + (1 / (v p - v q)) • (v - v ∘ Equiv.swap p q))
        (by
          intro j hj
          by_cases hjq : j = q
          · rw [hjq]
            simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Function.comp_apply, Equiv.swap_apply_right, if_pos hqU]
            field_simp
            ring
          · have hjU : j ∉ U := fun hh => hj (Finset.mem_erase.mpr ⟨hjq, hh⟩)
            have hjp : j ≠ p := fun e => hjU (e ▸ hpU)
            simp [hjU, Equiv.swap_apply_of_ne_of_ne hjp hjq])
      rw [hsw] at hz
      linarith
    · push Not at hc
      obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
        by_contra hh
        push Not at hh
        exact hv0 (funext hh)
      have e : (0 : Fin n → ℝ) + (1 / v j0) • v = fun _ => 1 := by
        ext j
        simp [hc j j0, hj0]
      have := hinv 0 (1 / v j0)
      rw [e, hzero] at this
      linarith
  · have hLinv : ∀ y : Fin n → ℝ, Matrix.mulVec L (Matrix.mulVec L⁻¹ y) = y := by
      intro y
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    have hF : ∀ (i : Fin n) (x : Fin n → ℝ),
        ∑ j, a j * (((Matrix.mulVec L x) j + L j i)^k + ((Matrix.mulVec L x) j - L j i)^k
          - 2 * (Matrix.mulVec L x) j ^ k) = 0 := by
      intro i x
      have e := secdiff (k := k) x i 1
      rw [h, h, h, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_single_one] at e
      have e' : ∑ j, a j * (((Matrix.mulVec L x) j + L j i)^k + ((Matrix.mulVec L x) j - L j i)^k
          - 2 * (Matrix.mulVec L x) j ^ k)
          = (∑ j, a j * (Matrix.mulVec L x + L.col i) j ^ k)
            + (∑ j, a j * (Matrix.mulVec L x - L.col i) j ^ k)
            - 2 * ∑ j, a j * (Matrix.mulVec L x) j ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.add_apply, Pi.sub_apply, Matrix.col_apply]
        ring
      rw [e', e]
      ring
    have hkey : ∀ j0 i, a j0 = 0 ∨ L j0 i = 0 := by
      intro j0 i
      have e1 := hF i (Matrix.mulVec L⁻¹ (Pi.single j0 (L j0 i)))
      have e0 := hF i 0
      rw [hLinv] at e1
      rw [Matrix.mulVec_zero] at e0
      have e2 := sub_eq_zero.mpr (e1.trans e0.symm)
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j0] at e2
      · simp only [Pi.single_eq_same, Pi.zero_apply] at e2
        have hk0 : (0:ℝ)^k = 0 := zero_pow (by omega)
        have f1 : (L j0 i + L j0 i)^k = 2^k * (L j0 i)^k := by rw [← two_mul, mul_pow]
        have f2 : (L j0 i - L j0 i)^k = 0 := by rw [sub_self, hk0]
        have f3 : (0 + L j0 i)^k = (L j0 i)^k := by rw [zero_add]
        have f4 : (0 - L j0 i)^k = (-1)^k * (L j0 i)^k := by rw [zero_sub, neg_pow]
        rw [f1, f2, f3, f4, hk0] at e2
        have e3 : a j0 * ((L j0 i)^k * (2^k - 3 - (-1)^k)) = 0 := by linear_combination e2
        have h8 : (2:ℝ)^3 ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hfac : (2:ℝ)^k - 3 - (-1)^k ≠ 0 := by
          rcases neg_one_pow_eq_or ℝ k with hh | hh <;> rw [hh] <;> intro hc <;> linarith
        rcases mul_eq_zero.mp e3 with h1 | h1
        · exact Or.inl h1
        · rcases mul_eq_zero.mp h1 with h2 | h2
          · exact Or.inr ((pow_eq_zero_iff (by omega)).mp h2)
          · exact absurd h2 hfac
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    have hfin : Q (A0 n k) (fun _ => 1) = 0 := by
      rw [h]
      apply Finset.sum_eq_zero
      intro j _
      rcases Classical.em (a j = 0) with ha | ha
      · rw [ha, zero_mul]
      · have hz : (Matrix.mulVec L fun _ => (1:ℝ)) j = 0 := by
          simp only [Matrix.mulVec, dotProduct]
          apply Finset.sum_eq_zero
          intro i _
          rw [(hkey j i).resolve_left ha, zero_mul]
        rw [hz, zero_pow (by omega), mul_zero]
    linarith

end MO337658G

theorem OMA.solution : type_of% @OMA.S_mo_337658_c2.main := by
  refine ⟨fun n k hk => ⟨fun h => ?_, fun h => ?_⟩, fun n k A _ => MO337658G.part2 n k A⟩
  · by_contra hcon
    push Not at hcon
    exact MO337658G.forward n k hcon.1 hcon.2 (h _ (MO337658G.A0_symm n k))
  · intro A hA
    rcases h with h | h
    · have hk2 : k = 1 ∨ k = 2 := by omega
      rcases hk2 with rfl | rfl
      · exact MO337658G.back1 n A
      · exact MO337658G.back2 n A
    · exact MO337658G.back_lt n k h A hA

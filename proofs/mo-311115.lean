import OMAStatements.S_mo_311115
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic

namespace OMAW4D311115

section general

variable {E : Type*} [Ring E] {ι : Type*} [DecidableEq ι]

lemma binom1 (x X : E) (hc : Commute x X) (hx : x * x = 0) :
    ∀ m : ℕ, (x + X) ^ (m + 1) = X ^ (m + 1) + (m + 1) • (x * X ^ m) := by
  intro m
  induction m with
  | zero => simp [add_comm]
  | succ m ih =>
    rw [pow_succ, ih]
    have e1 : X ^ (m + 1) * x = x * X ^ (m + 1) := ((hc.pow_right (m + 1)).eq).symm
    have e2 : x * X ^ m * x = 0 := by
      rw [mul_assoc, ← (hc.pow_right m).eq, ← mul_assoc, hx, zero_mul]
    have e3 : x * X ^ m * X = x * X ^ (m + 1) := by rw [mul_assoc, ← pow_succ]
    rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, e1, e2, e3, ← pow_succ,
      smul_zero, zero_add, succ_nsmul (x * X ^ (m + 1)) (m + 1)]
    generalize (m + 1) • (x * X ^ (m + 1)) = W
    abel

variable (p : ι → E) (hpc : ∀ i j, Commute (p i) (p j)) (hps : ∀ i, p i * p i = 0)
include hpc hps

lemma comm_sum (a : ι) (L : List ι) : Commute (p a) (L.map p).sum := by
  apply Commute.list_sum_right
  intro y hy
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hy
  exact hpc a j

lemma vanish : ∀ (L : List ι) (m : ℕ), L.length < m → (L.map p).sum ^ m = 0 := by
  intro L
  induction L with
  | nil =>
    intro m hm
    simp only [List.length_nil] at hm
    simp only [List.map_nil, List.sum_nil]
    exact zero_pow (by omega)
  | cons a L ih =>
    intro m hm
    simp only [List.length_cons] at hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [List.map_cons, List.sum_cons]
    rw [binom1 (p a) _ (comm_sum p hpc hps a L) (hps a) k, ih (k + 1) (by omega), ih k (by omega)]
    simp

lemma top : ∀ (L : List ι), (L.map p).sum ^ L.length = L.length.factorial • (L.map p).prod := by
  intro L
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons]
    rw [binom1 (p a) _ (comm_sum p hpc hps a L) (hps a) L.length,
      vanish p hpc hps L _ (by omega), ih, zero_add, mul_smul_comm, smul_smul,
      Nat.factorial_succ]

omit hpc hps in
lemma HH_cons (a : ι) (L : List ι) (ha : a ∉ L) :
    ((a :: L).map (fun i => (((a :: L).filter (· ≠ i)).map p).prod)).sum =
      (L.map p).prod + p a * (L.map (fun i => ((L.filter (· ≠ i)).map p).prod)).sum := by
  rw [List.map_cons, List.sum_cons, ← List.sum_map_mul_left]
  congr 1
  · rw [List.filter_cons_of_neg (by simp)]
    congr 2
    apply List.filter_eq_self.2
    intro x hx
    have : x ≠ a := fun h => ha (h ▸ hx)
    simpa using this
  · congr 1
    apply List.map_congr_left
    intro i hi
    have : a ≠ i := fun h => ha (h ▸ hi)
    rw [List.filter_cons_of_pos (by simpa using this)]
    simp

lemma hstar : ∀ (L : List ι), L.Nodup → L ≠ [] →
    (L.map p).sum ^ (L.length - 1) = (L.length - 1).factorial •
      (L.map (fun i => ((L.filter (· ≠ i)).map p).prod)).sum := by
  intro L
  induction L with
  | nil => intro _ h; exact absurd rfl h
  | cons a L ih =>
    intro hnd _
    have ha : a ∉ L := (List.nodup_cons.1 hnd).1
    have hL : L.Nodup := (List.nodup_cons.1 hnd).2
    rw [HH_cons p a L ha]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
    by_cases h0 : L = []
    · subst h0
      simp
    · obtain ⟨k, hk⟩ : ∃ k, L.length = k + 1 := ⟨L.length - 1, by
        have := List.length_pos_of_ne_nil h0; omega⟩
      have ih' := ih hL h0
      have top' := top p hpc hps L
      rw [hk, Nat.add_sub_cancel] at ih'
      rw [hk] at top'
      rw [hk, binom1 (p a) _ (comm_sum p hpc hps a L) (hps a) k, top', ih', mul_smul_comm,
        smul_smul, ← Nat.factorial_succ, smul_add]

lemma killP (x : E) (hx : ∀ j, Commute x (p j)) :
    ∀ (L : List ι) (i : ι), i ∈ L → x * p i = 0 → x * (L.map p).prod = 0 := by
  intro L
  induction L with
  | nil => intro i h; simp at h
  | cons a L ih =>
    intro i hi hxi
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 hi with rfl | hi'
    · rw [← mul_assoc, hxi, zero_mul]
    · rw [← mul_assoc, (hx a).eq, mul_assoc, ih i hi' hxi, mul_zero]

lemma pairH : ∀ (L : List ι), L.Nodup → ∀ i ∈ L,
    p i * (L.map (fun i => ((L.filter (· ≠ i)).map p).prod)).sum = (L.map p).prod := by
  intro L
  induction L with
  | nil => intro _ i h; simp at h
  | cons a L ih =>
    intro hnd i hi
    have ha : a ∉ L := (List.nodup_cons.1 hnd).1
    have hL : L.Nodup := (List.nodup_cons.1 hnd).2
    rw [HH_cons p a L ha, List.map_cons, List.prod_cons, mul_add]
    rcases List.mem_cons.1 hi with rfl | hi'
    · rw [← mul_assoc, hps, zero_mul, add_zero]
    · rw [killP p hpc hps (p i) (hpc i) L i hi' (hps i), zero_add, ← mul_assoc, (hpc i a).eq,
        mul_assoc, ih hL i hi']

lemma killH (x : E) (hx : ∀ j, Commute x (p j)) (L : List ι)
    (h : ∀ k, ∃ i ∈ L, i ≠ k ∧ x * p i = 0) :
    x * (L.map (fun i => ((L.filter (· ≠ i)).map p).prod)).sum = 0 := by
  rw [← List.sum_map_mul_left]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, hi, hik, hxi⟩ := h k
  exact killP p hpc hps x hx _ i (by simp [hi, hik]) hxi

end general

open OMA.S_mo_311115

lemma anti {n : ℕ} (x y : DarbouxSpace n) :
    ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ y = -(ExteriorAlgebra.ι ℝ y * ExteriorAlgebra.ι ℝ x) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y)

lemma ιcomm {n : ℕ} (a b v : DarbouxSpace n) :
    Commute (ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b) (ExteriorAlgebra.ι ℝ v) := by
  have h1 := anti b v
  have h2 := anti a v
  show _ = _
  calc ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b * ExteriorAlgebra.ι ℝ v
      = ExteriorAlgebra.ι ℝ a * (ExteriorAlgebra.ι ℝ b * ExteriorAlgebra.ι ℝ v) := mul_assoc _ _ _
    _ = ExteriorAlgebra.ι ℝ a * (-(ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ b)) := by rw [h1]
    _ = -((ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ v) * ExteriorAlgebra.ι ℝ b) := by
      rw [mul_neg, mul_assoc]
    _ = -((-(ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ a)) * ExteriorAlgebra.ι ℝ b) := by rw [h2]
    _ = ExteriorAlgebra.ι ℝ v * (ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b) := by
      rw [neg_mul, neg_neg, mul_assoc]

lemma ιcomm2 {n : ℕ} (a b c d : DarbouxSpace n) :
    Commute (ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b)
      (ExteriorAlgebra.ι ℝ c * ExteriorAlgebra.ι ℝ d) :=
  (ιcomm a b c).mul_right (ιcomm a b d)

-- ι a ι b (ι a ι c) = 0
lemma X1 {n : ℕ} (a b c : DarbouxSpace n) :
    ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b *
      (ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ c) = 0 := by
  rw [mul_assoc, ← mul_assoc (ExteriorAlgebra.ι ℝ b), anti b a, neg_mul, mul_neg, mul_assoc,
    ← mul_assoc (ExteriorAlgebra.ι ℝ a) (ExteriorAlgebra.ι ℝ a), ExteriorAlgebra.ι_sq_zero,
    zero_mul, neg_zero]

-- ι a ι b (ι b ι c) = 0
lemma X2 {n : ℕ} (a b c : DarbouxSpace n) :
    ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b *
      (ExteriorAlgebra.ι ℝ b * ExteriorAlgebra.ι ℝ c) = 0 := by
  rw [mul_assoc, ← mul_assoc (ExteriorAlgebra.ι ℝ b), ExteriorAlgebra.ι_sq_zero, zero_mul,
    mul_zero]

-- ι a ι b (ι c ι b) = 0
lemma X3 {n : ℕ} (a b c : DarbouxSpace n) :
    ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b *
      (ExteriorAlgebra.ι ℝ c * ExteriorAlgebra.ι ℝ b) = 0 := by
  rw [anti c b, mul_neg, X2, neg_zero]

-- ι a ι b (ι c ι a) = 0
lemma X4 {n : ℕ} (a b c : DarbouxSpace n) :
    ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b *
      (ExteriorAlgebra.ι ℝ c * ExteriorAlgebra.ι ℝ a) = 0 := by
  rw [anti c a, mul_neg, X1, neg_zero]

end OMAW4D311115

theorem OMA.solution : type_of% @OMA.S_mo_311115.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    have hpc : ∀ i j : Fin n, Commute (OMA.S_mo_311115.pairForm i) (OMA.S_mo_311115.pairForm j) :=
      fun i j => OMAW4D311115.ιcomm2 _ _ _ _
    have hps : ∀ i : Fin n, OMA.S_mo_311115.pairForm i * OMA.S_mo_311115.pairForm i = 0 :=
      fun i => OMAW4D311115.X1 _ _ _
    have hx : ∀ (a b : OMA.S_mo_311115.DarbouxSpace n) (j : Fin n),
        Commute (ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b) (OMA.S_mo_311115.pairForm j) :=
      fun a b j => OMAW4D311115.ιcomm2 _ _ _ _
    have hlen : (List.finRange n).length = n := List.length_finRange
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    have hne : List.finRange n ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [hlen] at this
      simp at this
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := OMAW4D311115.top _ hpc hps (List.finRange n)
      rw [hlen] at this
      unfold OMA.S_mo_311115.sympForm OMA.S_mo_311115.volForm
      rw [this, Nat.cast_smul_eq_nsmul]
    · have := OMAW4D311115.hstar _ hpc hps (List.finRange n) hnd hne
      rw [hlen] at this
      unfold OMA.S_mo_311115.sympForm OMA.S_mo_311115.hodgeStarSymp
      rw [this, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]
      rfl
    · intro i
      exact OMAW4D311115.pairH _ hpc hps (List.finRange n) hnd i (List.mem_finRange i)
    · intro i j
      by_cases hij : i = j
      · subst hij
        show ExteriorAlgebra.ι ℝ _ * ExteriorAlgebra.ι ℝ _ * _ = 0
        rw [ExteriorAlgebra.ι_sq_zero, zero_mul]
      · apply OMAW4D311115.killH _ hpc hps _ (hx _ _) (List.finRange n)
        intro k
        by_cases hki : i = k
        · exact ⟨j, List.mem_finRange j, fun h => hij (hki.trans h.symm), OMAW4D311115.X2 _ _ _⟩
        · exact ⟨i, List.mem_finRange i, hki, OMAW4D311115.X1 _ _ _⟩
    · intro i j
      by_cases hij : i = j
      · subst hij
        show ExteriorAlgebra.ι ℝ _ * ExteriorAlgebra.ι ℝ _ * _ = 0
        rw [ExteriorAlgebra.ι_sq_zero, zero_mul]
      · apply OMAW4D311115.killH _ hpc hps _ (hx _ _) (List.finRange n)
        intro k
        by_cases hki : i = k
        · exact ⟨j, List.mem_finRange j, fun h => hij (hki.trans h.symm), OMAW4D311115.X3 _ _ _⟩
        · exact ⟨i, List.mem_finRange i, hki, OMAW4D311115.X4 _ _ _⟩
    · intro i j hij
      apply OMAW4D311115.killH _ hpc hps _ (hx _ _) (List.finRange n)
      intro k
      by_cases hki : i = k
      · exact ⟨j, List.mem_finRange j, fun h => hij (hki.trans h.symm), OMAW4D311115.X3 _ _ _⟩
      · exact ⟨i, List.mem_finRange i, hki, OMAW4D311115.X1 _ _ _⟩
  · intro A _ _ d star s c n ω hd hd1 hdω hst
    intro δ
    have hpow : ∀ k : ℕ, d (ω ^ k) = 0 := by
      intro k
      induction k with
      | zero => simpa using hd1
      | succ k ih => rw [pow_succ, hd, ih, hdω]; simp
    have h1 : d (star ω) = 0 := by rw [hst, map_smul, hpow, smul_zero]
    refine ⟨h1, ?_, ?_⟩
    · show s • star (d (star ω)) = 0
      rw [h1, map_zero, smul_zero]
    · show d (s • star (d (star ω))) + s • star (d (star (d ω))) = 0
      rw [h1, hdω]
      simp

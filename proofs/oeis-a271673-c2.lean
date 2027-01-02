import OMAStatements.S_oeis_a271673_c2
import Mathlib

namespace A271673C2Proof

open OMA.S_oeis_a271673_c2

lemma card_steps : steps.card = 180 := by decide +kernel

lemma mem_steps {v : Fin 10 → ℤ} :
    v ∈ steps ↔ ∃ i j : Fin 10, ∃ a b : Bool, i < j ∧ fccStep i j a b = v := by
  unfold steps
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]

lemma neg_sgn (c : Prop) [Decidable c] (a : Bool) :
    -(if c then (if a then (1 : ℤ) else -1) else 0) = if c then (if (!a) then 1 else -1) else 0 := by
  cases a <;> by_cases hc : c <;> simp [hc]

lemma neg_step (i j : Fin 10) (a b : Bool) : -fccStep i j a b = fccStep i j (!a) (!b) := by
  funext k
  simp only [fccStep, Pi.neg_apply, neg_add]
  rw [neg_sgn, neg_sgn]

lemma neg_mem : ∀ v ∈ steps, -v ∈ steps := by
  intro v h
  obtain ⟨i, j, a, b, hij, rfl⟩ := mem_steps.mp h
  rw [neg_step]
  exact mem_steps.mpr ⟨i, j, !a, !b, hij, rfl⟩

lemma ne_zero_of_mem : ∀ v ∈ steps, v ≠ 0 := by
  intro v h
  obtain ⟨i, j, a, b, hij, rfl⟩ := mem_steps.mp h
  intro h0
  have := congrFun h0 i
  have hne : i ≠ j := ne_of_lt hij
  simp only [fccStep, Pi.zero_apply, if_pos rfl, if_neg hne] at this
  cases a <;> simp at this

/-- Walks of length `n` with steps in a general finite set `S`. -/
def Wg (S : Finset (Fin 10 → ℤ)) (n : ℕ) : Finset (Fin n → Fin 10 → ℤ) :=
  (Fintype.piFinset fun _ : Fin n => S).filter (fun w => ∑ i, w i = 0)

lemma a_eq (n : ℕ) : a n = (Wg steps n).card := rfl

lemma mem_Wg {S : Finset (Fin 10 → ℤ)} {n : ℕ} {w : Fin n → Fin 10 → ℤ} :
    w ∈ Wg S n ↔ (∀ i, w i ∈ S) ∧ ∑ i, w i = 0 := by
  unfold Wg
  rw [Finset.mem_filter, Fintype.mem_piFinset]

lemma g_zero (S : Finset (Fin 10 → ℤ)) : (Wg S 0).card = 1 := by
  have : Wg S 0 = Fintype.piFinset fun _ : Fin 0 => S := by
    unfold Wg
    apply Finset.filter_true_of_mem
    intro w _
    simp
  rw [this, Fintype.card_piFinset]
  simp

lemma g_one (S : Finset (Fin 10 → ℤ)) (hS : ∀ v ∈ S, v ≠ 0) : (Wg S 1).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨h1, h2⟩ := mem_Wg.mp hw
  rw [Fin.sum_univ_one] at h2
  exact hS _ (h1 0) h2

lemma g_two (S : Finset (Fin 10 → ℤ)) (hS : ∀ v ∈ S, -v ∈ S) : (Wg S 2).card = S.card := by
  refine Finset.card_nbij' (fun w => w 0) (fun s => ![s, -s]) ?_ ?_ ?_ ?_
  · intro w hw
    exact (mem_Wg.mp hw).1 0
  · intro s hs
    refine mem_Wg.mpr ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact hs
      · exact hS s hs
    · rw [Fin.sum_univ_two]
      simp
  · intro w hw
    have h2 := (mem_Wg.mp hw).2
    rw [Fin.sum_univ_two] at h2
    funext i
    fin_cases i
    · rfl
    · show -w 0 = w 1
      rw [eq_comm, ← add_eq_zero_iff_eq_neg', h2]
  · intro s _
    rfl

lemma g_supermul (S : Finset (Fin 10 → ℤ)) (m n : ℕ) :
    (Wg S m).card * (Wg S n).card ≤ (Wg S (m + n)).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => Fin.append p.1 p.2) ?_ ?_
  · intro p hp
    rw [Finset.coe_product, Set.mem_prod] at hp
    obtain ⟨hu, hv⟩ := hp
    obtain ⟨hu1, hu2⟩ := mem_Wg.mp hu
    obtain ⟨hv1, hv2⟩ := mem_Wg.mp hv
    refine mem_Wg.mpr ⟨?_, ?_⟩
    · intro i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · show Fin.append p.1 p.2 (Fin.castAdd n k) ∈ S
        rw [Fin.append_left]; exact hu1 k
      · show Fin.append p.1 p.2 (Fin.natAdd m k) ∈ S
        rw [Fin.append_right]; exact hv1 k
    · show ∑ i, Fin.append p.1 p.2 i = 0
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [hu2, hv2, add_zero]
  · intro p _ q _ h
    have h' : Fin.append p.1 p.2 = Fin.append q.1 q.2 := h
    have e1 : p.1 = q.1 := by
      funext k
      have := congrFun h' (Fin.castAdd n k)
      rwa [Fin.append_left, Fin.append_left] at this
    have e2 : p.2 = q.2 := by
      funext k
      have := congrFun h' (Fin.natAdd m k)
      rwa [Fin.append_right, Fin.append_right] at this
    exact Prod.ext e1 e2

lemma g_upper (S : Finset (Fin 10 → ℤ)) (n : ℕ) : (Wg S n).card ≤ S.card ^ n := by
  calc (Wg S n).card ≤ (Fintype.piFinset fun _ : Fin n => S).card := Finset.card_filter_le _ _
    _ = S.card ^ n := by rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

lemma a_two : a 2 = 180 := by rw [a_eq, g_two steps neg_mem, card_steps]

lemma lower (n : ℕ) : 180 ^ n ≤ a (2 * n) := by
  induction n with
  | zero => rw [a_eq, g_zero]; simp
  | succ n ih =>
    calc 180 ^ (n + 1) = 180 ^ n * a 2 := by rw [a_two, pow_succ]
      _ ≤ a (2 * n) * a 2 := Nat.mul_le_mul_right _ ih
      _ ≤ a (2 * n + 2) := g_supermul steps _ _
      _ = a (2 * (n + 1)) := by ring_nf

end A271673C2Proof

open A271673C2Proof OMA.S_oeis_a271673_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a271673_c2.main := by
  refine ⟨card_steps, ?_, ?_, a_two, ?_, ?_, lower⟩
  · rw [a_eq]; exact g_zero steps
  · rw [a_eq]; exact g_one steps ne_zero_of_mem
  · intro m n
    rw [a_eq, a_eq, a_eq]
    exact g_supermul steps m n
  · intro n
    rw [a_eq, ← card_steps]
    exact g_upper steps n

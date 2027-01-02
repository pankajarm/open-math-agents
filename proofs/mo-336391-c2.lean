import OMAStatements.S_mo_336391_c2
import Mathlib.Tactic.Linarith

open Polynomial OMA.S_mo_336391_c2
variable {K I : Type} [Field K]

private lemma linearFactor (f : K[X]) (x : K) : X - C x ∣ f - C (f.eval x) := by
  induction f using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [eval_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, eval_mul_X, map_mul]
    generalize C a * X ^ n = p at *
    rw [show p * X - C (p.eval x) * C x =
      (p - C (p.eval x)) * X + C (p.eval x) * (X - C x) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_left _ _)

private lemma facts (S : Finset K) :
    nodes S ≠ 0 ∧ (nodes S).natDegree = S.card ∧
    ∀ x : K, (nodes S).eval x = 0 ↔ x ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [nodes]
  | @insert a S ha ih =>
    rw [show nodes (insert a S) = (X - C a) * nodes S by simp [nodes, ha]]
    refine ⟨mul_ne_zero (X_sub_C_ne_zero _) ih.1, ?_, ?_⟩
    · rw [natDegree_mul (X_sub_C_ne_zero _) ih.1, natDegree_X_sub_C,
        ih.2.1, Finset.card_insert_of_notMem ha, add_comm]
    · intro x
      rw [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero, ih.2.2,
        Finset.mem_insert]

private lemma divide (S : Finset K) (f : K[X]) (h : ∀ x ∈ S, f.eval x = 0) :
    nodes S ∣ f := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp [nodes]
  | @insert a S ha ih =>
    have hf := linearFactor f a
    rw [h a (by simp), map_zero, sub_zero] at hf
    obtain ⟨g, rfl⟩ := hf
    rw [show nodes (insert a S) = (X - C a) * nodes S by simp [nodes, ha]]
    apply mul_dvd_mul_left
    apply ih
    intro x hx
    have hxa : x ≠ a := fun e => ha (e ▸ hx)
    have hg := h x (Finset.mem_insert_of_mem hx)
    rw [eval_mul, eval_sub, eval_X, eval_C] at hg
    exact (mul_eq_zero.mp hg).resolve_left (sub_ne_zero.mpr hxa)

private lemma interpolate (S : Finset K) (t : ℕ) (h : S.card ≤ t+1) (v : K → K) :
    ∃ b : K[X], b.natDegree ≤ t ∧ ∀ x ∈ S, b.eval x = v x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    obtain ⟨b, hb, hv⟩ := ih (by omega)
    have ne : (nodes S).eval a ≠ 0 := mt ((facts S).2.2 a).mp ha
    refine ⟨b + C ((v a - b.eval a) / (nodes S).eval a) * nodes S, ?_, ?_⟩
    · apply natDegree_add_le_of_degree_le hb
      apply (natDegree_mul_le).trans
      rw [natDegree_C, (facts S).2.1, zero_add]
      omega
    · intro x hx
      rw [eval_add, eval_mul, eval_C]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [div_mul_cancel₀ _ ne, add_sub_cancel]
      · rw [hv x hx, ((facts S).2.2 x).mpr hx, mul_zero, add_zero]

private lemma splitAll (Z : I → Finset K) : SplitStar Z := by
  constructor
  · intro t p b
    constructor
    · rintro ⟨hp, hb, he⟩
      have d (i : I) : nodes (Z i) ∣ b i - p := by
        apply divide
        intro x hx
        rw [eval_sub, he i x hx, sub_self]
      choose q hq using d
      refine ⟨q, ⟨hp, fun i => ⟨?_, ?_⟩⟩, ?_⟩
      · rw [← hq i, add_sub_cancel]
      · by_cases h : q i = 0
        · exact Or.inl h
        right
        have hd := (natDegree_sub_le (b i) p).trans (max_le (hb i) hp)
        rw [hq i, natDegree_mul (facts _).1 h, (facts _).2.1] at hd
        exact hd
      · intro r hr
        funext i
        apply mul_left_cancel₀ (facts (Z i)).1
        rw [← hq i, (hr.2 i).1, add_sub_cancel_left]
    · rintro ⟨q, ⟨hp, hq⟩, _⟩
      refine ⟨hp, ?_, ?_⟩
      · intro i
        rw [(hq i).1]
        apply natDegree_add_le_of_degree_le hp
        rcases (hq i).2 with hi | hi
        · simp [hi]
        · apply natDegree_mul_le.trans
          rw [(facts _).2.1]
          exact hi
      · intro i x hx
        rw [(hq i).1, eval_add, eval_mul, ((facts _).2.2 x).mpr hx, zero_mul, add_zero]
  · intro t ht v
    choose b hb hval using fun i => interpolate (Z i) t (ht i) (v i)
    exact ⟨b, hb, hval⟩

theorem OMA.solution : type_of% @OMA.S_mo_336391_c2.main := by
  classical
  refine ⟨fun _ _ _ => splitAll, ?_⟩
  intro K _ _ c
  let m := 2*c + 1
  let A := (Finset.range m).image (fun a : ℕ => (a : K))
  let Z : Option (Fin m) → Finset K
    | none => A
    | some i => {((m + i.val : ℕ) : K)}
  have hA : (Z none).card = m := by
    change A.card = m
    unfold A
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hS : ∀ i, (Z (some i)).card = 1 := fun _ => Finset.card_singleton _
  have hd (i : Fin m) : Disjoint (Z none) (Z (some i)) := by
    rw [Finset.disjoint_left]
    rintro x hx hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have e : j = m + i.val := Nat.cast_injective (Finset.mem_singleton.mp hy : (j : K) = _)
    rw [Finset.mem_range] at hj
    omega
  have hsum : ∑ i, (Z i).card = m + m := by
    rw [Fintype.sum_option]
    simp [hA, hS]
  refine ⟨m, m, Z, by unfold m; omega, by unfold m; omega, hA, hS, ?_, splitAll _, hsum, ?_⟩
  · rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact hd j
    · exact (hd i).symm
    · rw [Finset.disjoint_left]
      intro x hx hy
      have e : m + i.val = m + j.val :=
        Nat.cast_injective ((Finset.mem_singleton.mp hx).symm.trans (Finset.mem_singleton.mp hy) :
          ((m+i.val : ℕ) : K) = ((m+j.val : ℕ) : K))
      exact h (congrArg some (Fin.ext (Nat.add_left_cancel e)))
  · rw [hsum, hA]
    unfold m
    nlinarith




import OMAStatements.S_arxiv_2503_11988_c2
open OMA.S_arxiv_2503_11988_c2

namespace LocalChart

variable {K R : Type} [Field K] [CharZero K] [CommRing R] {q d : ℕ}

private theorem coding (n : ℕ) (hn : n < depth d) (y : Digits q (depth d)) :
    ((∀ i : Fin (depth d), i.val < n → y i = 0) ∧ y ⟨n,hn⟩ ≠ 0) ↔
      ∃! a : Code q d n, pad n a = y := by
  let pos (j : Fin (depth d - (n+1))) : Fin (depth d) := ⟨j.val+n+1, by omega⟩
  have lead (c : Code q d n) : pad n c ⟨n,hn⟩ = c.1.succ := by simp [pad]
  have rest (c : Code q d n) (j) : pad n c (pos j) = c.2 j := by
    have lt : ¬ (pos j).val < n := by dsimp [pos]; omega
    have ne : (pos j).val ≠ n := by dsimp [pos]; omega
    rw [pad, dif_neg lt, dif_neg ne]
    apply congrArg c.2
    apply Fin.ext
    dsimp [pos]
    omega
  constructor
  · rintro ⟨zeroes,nz⟩
    let a : Fin (q+1) := ⟨(y ⟨n,hn⟩).val-1, by omega⟩
    have ha : a.succ = y ⟨n,hn⟩ := by
      have neu : (y ⟨n,hn⟩).val ≠ 0 := fun hs => nz (Fin.ext hs)
      apply Fin.ext
      simp only [a, Fin.val_succ]
      omega
    refine ⟨(a,fun j => y (pos j)), ?_, ?_⟩
    · funext i
      by_cases lo : i.val < n
      · rw [pad, dif_pos lo, zeroes i lo]
      by_cases eq : i.val = n
      · have h : i = ⟨n,hn⟩ := Fin.ext eq
        rw [h, lead]
        exact ha
      rw [pad, dif_neg lo, dif_neg eq]
      apply congrArg y
      apply Fin.ext
      dsimp [pos]
      omega
    · intro c eq
      apply Prod.ext
      · have e := lead c
        rw [eq, ← ha] at e
        exact Fin.succ_injective _ e.symm
      · funext j
        rw [← rest, eq]
  · rintro ⟨c,rfl,_⟩
    constructor
    · intro i hi
      rw [pad, dif_pos hi]
    · rw [lead]
      exact Fin.succ_ne_zero _

private theorem mean {I : Type} [Fintype I] [Nonempty I] (x : K) :
    avg (fun _ : I => x) = x := by
  have h : (Fintype.card I : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ h]

private theorem tailAvg (f : Test K q d) (n : ℕ) (h : depth d ≤ n) :
    shell f n = boundary f := by
  have pad0 (c : Code q d n) : pad n c = fun _ => 0 := by
    funext i
    simp [pad, lt_of_lt_of_le i.isLt h]
  unfold shell boundary
  simp_rw [pad0, mean]

private theorem unitAvg (n : ℕ) :
    shell (unitsTest : Test K q d) n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [shell, unitsTest, pad, mean]
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    simp [shell, unitsTest, pad, hp, hn, mean]

variable (c : K →+* R) (ev : R →+* K) (T : R)

omit [CharZero K] in
private theorem residue (hc : ∀ x, ev (c x) = x) (ht : ev T = 1)
    (i : Fin 2) (f : Test K q d) :
    ev (numerator c T i f) = boundary f := by
  simp [numerator, ht, hc]

private theorem scalar [IsDomain R] (hc : ∀ x, ev (c x) = x) (ht : ev T = 1)
    (hn : 1-T^2 ≠ 0) (L : Test K q d → K) (h : individual c ev T L) :
    ∃ r, ∀ f, L f = r * boundary f := by
  rcases h with ⟨i,a,b,hb,g,e⟩|h
  · let p : Test K q d := fun _ _ => 1
    have bp : boundary p = 1 := by simp [boundary,p,mean]
    refine ⟨L p, fun f => ?_⟩
    have rel : g f * numerator c T i p = g p * numerator c T i f := by
      apply mul_left_cancel₀ (mul_ne_zero hb hn)
      rw [← mul_assoc, ← mul_assoc _ (g p), (e f).1, (e p).1]
      ring
    have eq := congrArg ev rel
    rw [map_mul, map_mul, residue c ev T hc ht, residue c ev T hc ht, bp, mul_one] at eq
    rw [(e f).2, (e p).2, eq]
  · exact h

omit [CharZero K] in
private theorem difference (f : Test K q d) :
    numerator c T 0 f - numerator c T 1 f = (1-T)*combined c T f := by
  simp only [numerator, combined, Fin.val_zero, Fin.val_one, add_zero, pow_succ]
  ring

private theorem unitTest (ht : ev T = 1) :
    boundary (unitsTest : Test K q d) = 0 ∧
      ev (combined c T (unitsTest : Test K q d)) / 2 = 1 := by
  have b : boundary (unitsTest : Test K q d) = 0 := by simp [boundary,unitsTest,mean]
  have even : initial c T 0 (unitsTest : Test K q d) = 1 := by
    unfold initial
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
    · simp [unitAvg]
    · intro j _ hj
      simp [unitAvg, hj]
  have odd : initial c T 1 (unitsTest : Test K q d) = 0 := by
    unfold initial
    apply Finset.sum_eq_zero
    intro j _
    simp [unitAvg]
  refine ⟨b, ?_⟩
  rw [combined, even, odd, b]
  norm_num [ht]

end LocalChart

open LocalChart in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11988_c2.main := by
  intro K R _ _ _ _ c ev T hc ht hn q d
  have one := unitTest (q := q) (d := d) c ev T ht
  have line := scalar (q := q) (d := d) c ev T hc ht hn
  refine ⟨coding, ?_, tailAvg, residue c ev T hc ht, line, difference c T,
    by rw [map_add, map_one, ht, one_add_one_eq_two], one, ?_⟩
  · intro n _
    simp [Code, Digits]
  · intro m L a H span
    have z := span unitsTest
    have vanish (i : Fin m) : L i unitsTest = 0 := by
      obtain ⟨r,e⟩ := line _ (H i)
      rw [e,one.1,mul_zero]
    rw [one.2] at z
    simp [vanish] at z

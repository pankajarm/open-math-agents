import OMAStatements.S_mo_423477

open OMA.S_mo_423477

namespace MO423477Proof

private def wordsOfLen (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (List.finRange n).flatMap (fun i => (wordsOfLen n k).map (fun w => i :: w))

private lemma mem_wordsOfLen {n : Nat} : ∀ (k : Nat) (w : List (Fin n)),
    w ∈ wordsOfLen n k ↔ w.length = k
  | 0, [] => by simp [wordsOfLen]
  | 0, _ :: _ => by simp [wordsOfLen]
  | k + 1, [] => by simp [wordsOfLen]
  | k + 1, i :: rest => by
      simp [wordsOfLen, mem_wordsOfLen k rest]

private lemma wordDeg_ge_length {n : Nat} (deg : Fin n → Nat) (hdeg : ∀ i, deg i ≥ 1) :
    ∀ w : List (Fin n), w.length ≤ wordDeg deg w
  | [] => by simp [wordDeg]
  | i :: rest => by
      have hi := hdeg i
      have ih := wordDeg_ge_length deg hdeg rest
      simp only [List.length_cons, wordDeg]
      omega

private lemma wordDeg_eq_zero_iff {n : Nat} (deg : Fin n → Nat) (hdeg : ∀ i, deg i ≥ 1)
    (w : List (Fin n)) : wordDeg deg w = 0 ↔ w = [] := by
  cases w with
  | nil => simp [wordDeg]
  | cons i rest =>
      have hi := hdeg i
      simp only [wordDeg, reduceCtorEq, iff_false]
      omega

private lemma parityIn_nil_eq_false {n : Nat} : ∀ (q : FreeAlg n),
    (∀ v ∈ q, v ≠ []) → parityIn ([] : List (Fin n)) q = false
  | [], _ => rfl
  | u :: rest, h => by
      have hu : u ≠ [] := h u (List.Mem.head _)
      have hrest : ∀ v ∈ rest, v ≠ [] := fun v hv => h v (List.Mem.tail _ hv)
      have hbeq : (u == ([] : List (Fin n))) = false := by
        cases u with
        | nil => exact absurd rfl hu
        | cons _ _ => rfl
      simp [parityIn, hbeq, parityIn_nil_eq_false rest hrest]

private lemma dWord_mem_ne_nil {n : Nat} (deg : Fin n → Nat) (genDiff : Fin n → FreeAlg n)
    (hdeg : ∀ i, deg i ≥ 2)
    (hdiff : ∀ (i : Fin n) (u : List (Fin n)), u ∈ genDiff i → wordDeg deg u + 1 = deg i) :
    ∀ (w v : List (Fin n)), v ∈ dWord genDiff w → v ≠ []
  | [], v, hv => by simp [dWord] at hv
  | i :: rest, v, hv => by
      simp only [dWord, freeMul, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_singleton] at hv
      rcases hv with ⟨u, hu, _, rfl, rfl⟩ | ⟨a, ha, x, _, rfl⟩
      · have h1 := hdiff i u hu
        have h2 := hdeg i
        intro hnil
        have hu_nil : u = [] := (List.append_eq_nil_iff.mp hnil).1
        rw [hu_nil] at h1
        simp [wordDeg] at h1
        omega
      · rw [ha]
        simp

private lemma dWord_unknot_eq_nil : ∀ w : List (Fin 1),
    dWord (fun _ : Fin 1 => ([] : FreeAlg 1)) w = []
  | [] => rfl
  | i :: rest => by
      simp [dWord, freeMul, dWord_unknot_eq_nil rest]

end MO423477Proof

theorem OMA.solution : type_of% @OMA.S_mo_423477.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A D
    refine ⟨?_, ?_⟩
    · constructor
      · intro hcyc
        exact hcyc D.one D.d_one
      · rintro ⟨e, he⟩ z hz
        refine ⟨D.mul e z, ?_⟩
        rw [D.d_leibniz, he, hz, D.one_mul, D.mul_zero, D.add_comm, D.zero_add]
    · rintro ⟨e, he⟩ ⟨ε⟩
      have h1 := ε.eval_one
      have h2 := ε.eval_d e
      rw [he] at h2
      rw [h1] at h2
      exact Bool.noConfusion h2
  · intro n deg hdeg
    refine ⟨MO423477Proof.wordDeg_ge_length deg hdeg,
            MO423477Proof.wordDeg_eq_zero_iff deg hdeg, ?_⟩
    intro N
    refine ⟨((List.range (N + 1)).flatMap (MO423477Proof.wordsOfLen n)).filter
      (fun w => wordDeg deg w == N), ?_⟩
    intro w
    simp only [List.mem_filter, List.mem_flatMap, List.mem_range, beq_iff_eq]
    constructor
    · intro h
      exact h.2
    · intro h
      refine ⟨⟨w.length, ?_, (MO423477Proof.mem_wordsOfLen w.length w).mpr rfl⟩, h⟩
      have hle := MO423477Proof.wordDeg_ge_length deg hdeg w
      omega
  · intro n deg genDiff hdeg hdiff
    have hpar : ∀ p : FreeAlg n, parityIn ([] : List (Fin n)) (dAlg genDiff p) = false := by
      intro p
      apply MO423477Proof.parityIn_nil_eq_false
      intro v hv
      simp only [dAlg, List.mem_flatMap] at hv
      rcases hv with ⟨w, _, hvw⟩
      exact MO423477Proof.dWord_mem_ne_nil deg genDiff hdeg hdiff w v hvw
    refine ⟨hpar, ?_⟩
    rintro ⟨p, hp⟩
    have h1 := hp []
    rw [hpar p] at h1
    simp [parityIn] at h1
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _; exact Nat.le_refl 1
    · intro _ u hu; simp at hu
    · rintro ⟨p, hp⟩
      have h1 := hp []
      have hd : dAlg (fun _ : Fin 1 => ([] : FreeAlg 1)) p = [] := by
        simp only [dAlg, List.flatMap_eq_nil_iff]
        intro w _
        exact MO423477Proof.dWord_unknot_eq_nil w
      rw [hd] at h1
      simp [parityIn] at h1
    · intro _ u hu
      simp only [List.mem_singleton] at hu
      rw [hu]
      rfl
    · refine ⟨[[⟨0, by decide⟩]], ?_⟩
      intro w
      rfl

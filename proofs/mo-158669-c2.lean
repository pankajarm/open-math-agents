import OMAStatements.S_mo_158669_c2
import Mathlib

namespace GapAux158669

open OMA.S_mo_158669_c2 Matrix

noncomputable def dvec (k : ℕ) (e : ℝ) (i : Fin (k + 1)) : ℝ :=
  if (i : ℕ) < k then (i : ℝ) + 1 else (k : ℝ) + e

theorem mem_range_dvec (k : ℕ) (e : ℝ) (x : ℝ) :
    x ∈ Set.range (dvec k e) ↔ (∃ j : ℕ, j < k ∧ x = (j : ℝ) + 1) ∨ x = (k : ℝ) + e := by
  constructor
  · rintro ⟨i, rfl⟩
    unfold dvec
    split_ifs with h
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · refine ⟨⟨j, by omega⟩, ?_⟩
      simp [dvec, hj]
    · refine ⟨⟨k, by omega⟩, ?_⟩
      simp [dvec]

theorem posEig_diag (k : ℕ) (e : ℝ) (he : 0 < e) :
    posEig (diagonal (dvec k e)) = Set.range (dvec k e) := by
  unfold posEig
  rw [spectrum_diagonal]
  apply Set.inter_eq_left.mpr
  intro x hx
  rcases (mem_range_dvec k e x).1 hx with ⟨j, _, rfl⟩ | rfl
  · show (0 : ℝ) < (j : ℝ) + 1
    positivity
  · show (0 : ℝ) < (k : ℝ) + e
    positivity

theorem low_part (k : ℕ) (e : ℝ) (he : 0 < e) :
    posEig (diagonal (dvec k e)) ∩ Set.Iic (k : ℝ) =
      Set.range (fun j : Fin k => (j : ℝ) + 1) := by
  rw [posEig_diag k e he]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_range]
  constructor
  · rintro ⟨hx, hxk⟩
    rcases (mem_range_dvec k e x).1 hx with ⟨j, hj, rfl⟩ | rfl
    · exact ⟨⟨j, hj⟩, rfl⟩
    · linarith
  · rintro ⟨j, rfl⟩
    refine ⟨(mem_range_dvec k e _).2 (Or.inl ⟨j, j.2, rfl⟩), ?_⟩
    have : (j : ℕ) + 1 ≤ k := j.2
    have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
    simpa using this

/-- Every consecutive pair is either a unit step below `k` or the top step from `k`. -/
theorem consec_cases (k : ℕ) (_hk : 1 ≤ k) (e : ℝ) (he : 0 < e) (c d : ℝ)
    (h : ConsecPair (Set.range (dvec k e)) c d) :
    (d - c ≤ 1 ∧ d ≤ k) ∨ (c = k ∧ d = k + e) := by
  obtain ⟨hc, hd, hcd, hbtw⟩ := h
  rcases (mem_range_dvec k e c).1 hc with ⟨j, hj, rfl⟩ | rfl
  · by_cases hj2 : j + 1 < k
    · left
      have hmem : ((j + 1 : ℕ) : ℝ) + 1 ∈ Set.range (dvec k e) :=
        (mem_range_dvec k e _).2 (Or.inl ⟨j + 1, hj2, rfl⟩)
      have hle : d ≤ ((j + 1 : ℕ) : ℝ) + 1 := by
        by_contra hlt
        rw [not_le] at hlt
        exact hbtw _ hmem ⟨by push_cast; linarith, hlt⟩
      have hk' : ((j + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ k)
      push_cast at hle hk'
      constructor <;> linarith
    · right
      have hjk : j + 1 = k := by omega
      have hjk' : (j : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hjk
      refine ⟨hjk', ?_⟩
      rcases (mem_range_dvec k e d).1 hd with ⟨j', hj', rfl⟩ | rfl
      · exfalso
        have : ((j' + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j' + 1 ≤ k)
        push_cast at this
        linarith
      · rfl
  · exfalso
    rcases (mem_range_dvec k e d).1 hd with ⟨j', hj', rfl⟩ | rfl
    · have : ((j' + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j' + 1 ≤ k)
      push_cast at this
      linarith
    · linarith

theorem consec_top (k : ℕ) (hk : 1 ≤ k) (e : ℝ) (he : 0 < e) :
    ConsecPair (Set.range (dvec k e)) k (k + e) := by
  refine ⟨?_, (mem_range_dvec k e _).2 (Or.inr rfl), by linarith, ?_⟩
  · refine (mem_range_dvec k e _).2 (Or.inl ⟨k - 1, by omega, ?_⟩)
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]; simp
    rw [this]; ring
  · intro c hc ⟨h1, h2⟩
    rcases (mem_range_dvec k e c).1 hc with ⟨j', hj', rfl⟩ | rfl
    · have : ((j' + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j' + 1 ≤ k)
      push_cast at this
      linarith
    · linarith

theorem consec_unit (k : ℕ) (e : ℝ) (he : 0 < e) (j : ℕ) (hj : j + 1 < k) :
    ConsecPair (Set.range (dvec k e)) ((j : ℝ) + 1) ((j : ℝ) + 2) := by
  refine ⟨(mem_range_dvec k e _).2 (Or.inl ⟨j, by omega, rfl⟩), ?_, by linarith, ?_⟩
  · refine (mem_range_dvec k e _).2 (Or.inl ⟨j + 1, hj, ?_⟩)
    push_cast; ring
  · intro c hc ⟨h1, h2⟩
    rcases (mem_range_dvec k e c).1 hc with ⟨j', hj', rfl⟩ | rfl
    · have a1 : (j : ℝ) < (j' : ℝ) := by linarith
      have a2 : (j' : ℝ) < (j : ℝ) + 1 := by linarith
      have b1 : j < j' := by exact_mod_cast a1
      have b2 : j' < j + 1 := by exact_mod_cast a2
      omega
    · have : ((j + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ k)
      push_cast at this
      linarith

theorem part_one (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (posEig A).Finite ∧
      ∀ a ∈ posEig A, ∀ b ∈ posEig A, a < b → ∃ c d, LargestGap (posEig A) c d := by
  have hfin : (posEig A).Finite := (Matrix.finite_spectrum A).inter_of_left _
  refine ⟨hfin, ?_⟩
  intro a ha b hb hab
  set S := posEig A with hS
  -- a consecutive pair starting at `a`
  have hTfin : (S ∩ Set.Ioi a).Finite := hfin.inter_of_left _
  obtain ⟨b', hb', hmin⟩ :=
    Set.exists_min_image (S ∩ Set.Ioi a) id hTfin ⟨b, hb, hab⟩
  have hcons : ConsecPair S a b' := by
    refine ⟨ha, hb'.1, hb'.2, ?_⟩
    intro c hc ⟨h1, h2⟩
    have := hmin c ⟨hc, h1⟩
    simp only [id] at this
    linarith
  let P : Set (ℝ × ℝ) := {p | ConsecPair S p.1 p.2}
  have hPfin : P.Finite := by
    apply (hfin.prod hfin).subset
    intro p hp
    exact ⟨hp.1, hp.2.1⟩
  obtain ⟨q, hq, hqmax⟩ :=
    Set.exists_max_image P (fun p => p.2 - p.1) hPfin ⟨(a, b'), hcons⟩
  exact ⟨q.1, q.2, hq, fun c d hcd => hqmax (c, d) hcd⟩

end GapAux158669

open OMA.S_mo_158669_c2 Matrix GapAux158669 in
theorem OMA.solution : type_of% @OMA.S_mo_158669_c2.main := by
  refine ⟨fun n A _ => part_one n A, ?_⟩
  intro k hk
  have hk1 : 1 ≤ k := by omega
  have hA := posEig_diag k (1 / 2) (by norm_num)
  have hB := posEig_diag k 2 (by norm_num)
  have hkpos : (1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨diagonal (dvec k (1 / 2)), diagonal (dvec k 2), isSymm_diagonal _, isSymm_diagonal _,
    low_part k _ (by norm_num), low_part k _ (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(k : ℝ) + 1 / 2, ?_, by linarith⟩
    rw [hA]; exact (mem_range_dvec k _ _).2 (Or.inr rfl)
  · refine ⟨(k : ℝ) + 2, ?_, by linarith⟩
    rw [hB]; exact (mem_range_dvec k _ _).2 (Or.inr rfl)
  · -- the gap between 1 and 2 is largest for `A`
    refine ⟨(0 : ℕ) + 1, (0 : ℕ) + 2, ?_⟩
    rw [hA]
    refine ⟨consec_unit k _ (by norm_num) 0 (by omega), ?_⟩
    intro c d hcd
    rcases consec_cases k hk1 _ (by norm_num) c d hcd with ⟨h1, _⟩ | ⟨rfl, rfl⟩
    · push_cast; linarith
    · push_cast; linarith
  · intro c d hcd
    rw [hA] at hcd
    have hge := hcd.2 _ _ (consec_unit k (1 / 2) (by norm_num) 0 (by omega))
    rcases consec_cases k hk1 _ (by norm_num) c d hcd.1 with ⟨_, h2⟩ | ⟨rfl, rfl⟩
    · exact h2
    · push_cast at hge; linarith
  · refine ⟨(k : ℝ), (k : ℝ) + 2, ?_⟩
    rw [hB]
    refine ⟨consec_top k hk1 _ (by norm_num), ?_⟩
    intro c d hcd
    rcases consec_cases k hk1 _ (by norm_num) c d hcd with ⟨h1, _⟩ | ⟨rfl, rfl⟩
    · linarith
    · linarith
  · intro c d hcd
    rw [hB] at hcd
    have hge := hcd.2 _ _ (consec_top k hk1 2 (by norm_num))
    rcases consec_cases k hk1 _ (by norm_num) c d hcd.1 with ⟨h1, _⟩ | ⟨rfl, rfl⟩
    · linarith
    · linarith

import OMAStatements.S_mo_371827_c2
import Mathlib

namespace Pmo_371827_c2
open OMA.S_mo_371827_c2
universe u

def seqL {J : Type u} (j : ℕ → J) : ℕ → List J
  | 0 => []
  | n + 1 => j n :: seqL j n

lemma mem_seqL {J : Type u} (j : ℕ → J) (n : ℕ) (x : J) : x ∈ seqL j n ↔ ∃ i < n, j i = x := by
  induction n with
  | zero => simp [seqL]
  | succ n ih =>
    simp only [seqL, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n, by omega, h.symm⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · exact Or.inr ⟨i, h', h⟩
      · exact Or.inl h.symm

lemma ranked_of {D J : Type u} (b : J → D → ℝ) (r s : ℚ)
    (h : ¬ ∃ j : ℕ → J, Function.Injective j ∧ ∀ (I : Set ℕ) (n : ℕ) (ε : ℚ), 0 < ε →
      ∃ x : D, ∀ i < n, (i ∈ I → b (j i) x < r + ε) ∧ (i ∉ I → s - ε < b (j i) x)) :
    Ranked b r s := by
  let R : List J → List J → Prop := fun m l => ∃ j, m = j :: l ∧ Node b r s m
  have wf : WellFounded R := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨f, hf⟩ => h ?_⟩
    choose j hj hn using hf
    have key : ∀ n k, j n ∈ f (n + 1 + k) := by
      intro n k
      induction k with
      | zero => rw [Nat.add_zero, hj n]; exact List.mem_cons_self
      | succ k ih => rw [← Nat.add_assoc, hj]; exact List.mem_cons_of_mem _ ih
    have key' : ∀ n m, n < m → j n ∈ f m := by
      intro n m hnm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ m from hnm)
      exact key n k
    have inj : Function.Injective j := by
      have : ∀ n m, n < m → j n ≠ j m := by
        intro n m hnm he
        have h1 := (hn m).1
        rw [hj m, List.nodup_cons] at h1
        exact h1.1 (he ▸ key' n m hnm)
      intro n m he
      rcases lt_trichotomy n m with h1 | h1 | h1
      · exact absurd he (this _ _ h1)
      · exact h1
      · exact absurd he.symm (this _ _ h1)
    refine ⟨j, inj, fun I n ε hε => ?_⟩
    obtain ⟨x, hx⟩ := (hn n).2 (j '' I) ε hε
    refine ⟨x, fun i hi => ?_⟩
    have := hx (j i) (key' i (n + 1) (by omega))
    refine ⟨fun h1 => this.1 ⟨i, h1, rfl⟩, fun h1 => this.2 ?_⟩
    rintro ⟨i', h2, h3⟩
    exact h1 (inj h3 ▸ h2)
  have : IsWellFounded (List J) R := ⟨wf⟩
  exact ⟨fun l => IsWellFounded.rank R l, fun l j hl => IsWellFounded.rank_lt_of_rel ⟨j, rfl, hl⟩⟩

theorem sol : ∀ (D X J : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (e : D → X) (a : J → C(X, ℝ)), DenseRange e →
    (Separated a ↔ ∀ r s : ℚ, r < s → Ranked (fun j d => a j (e d)) r s) := by
  intro D X J _ _ _ e a he
  constructor
  · intro H r s hrs
    apply ranked_of
    rintro ⟨j, -, hj⟩
    obtain ⟨I, hI⟩ := H r s (by exact_mod_cast hrs) j
    apply hI
    let K : ℕ → Set X := fun n => {x | ∀ i < n, (i ∈ I → a (j i) x ≤ r + 1 / ((n : ℝ) + 1)) ∧
      (i ∉ I → s - 1 / ((n : ℝ) + 1) ≤ a (j i) x)}
    have hclosed : ∀ n, IsClosed (K n) := by
      intro n
      have : K n = ⋂ i, ⋂ (_ : i < n), ({x | i ∈ I → a (j i) x ≤ r + 1 / ((n : ℝ) + 1)} ∩
          {x | i ∉ I → s - 1 / ((n : ℝ) + 1) ≤ a (j i) x}) := by
        ext x; simp [K]
      rw [this]
      refine isClosed_iInter fun i => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
      · by_cases h : i ∈ I
        · simpa [h] using isClosed_le (a (j i)).continuous continuous_const
        · simp [h]
      · by_cases h : i ∈ I
        · simp [h]
        · simp only [h, not_false_eq_true, forall_const]
          exact isClosed_le continuous_const (a (j i)).continuous
    have hne : (⋂ n, K n).Nonempty := by
      refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K ?_ ?_
        (hclosed 0).isCompact hclosed
      · intro n x hx i hi
        have h1 := hx i (by omega)
        have h2 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
        exact ⟨fun h => (h1.1 h).trans (by linarith), fun h => le_trans (by linarith) (h1.2 h)⟩
      · intro n
        obtain ⟨x, hx⟩ := hj I n (1 / ((n : ℚ) + 1)) (by positivity)
        refine ⟨e x, fun i hi => ⟨fun h => ?_, fun h => ?_⟩⟩
        · have := (hx i hi).1 h; push_cast at this; exact this.le
        · have := (hx i hi).2 h; push_cast at this; exact this.le
    obtain ⟨x, hx⟩ := hne
    have hx' : ∀ n, x ∈ K n := Set.mem_iInter.1 hx
    refine ⟨x, fun i hi => ?_, fun i hi => ?_⟩
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have h1 := (hx' (max n (i + 1)) i (by omega)).1 hi
      have h2 : 1 / (((max n (i + 1) : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (n : ℝ) ≤ (max n (i + 1) : ℕ) := by exact_mod_cast le_max_left _ _
        linarith
      linarith
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have h1 := (hx' (max n (i + 1)) i (by omega)).2 hi
      have h2 : 1 / (((max n (i + 1) : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (n : ℝ) ≤ (max n (i + 1) : ℕ) := by exact_mod_cast le_max_left _ _
        linarith
      linarith
  · intro H r s hrs j
    by_contra hcon
    push Not at hcon
    obtain ⟨r', h1, h2⟩ := exists_rat_btwn hrs
    obtain ⟨s', h3, h4⟩ := exists_rat_btwn h2
    obtain ⟨ρ, hρ⟩ := H r' s' (by exact_mod_cast h3)
    have inj : Function.Injective j := by
      intro n m he
      by_contra hne
      obtain ⟨x, hx, hx'⟩ := hcon {n}
      have e1 := hx n rfl
      have e2 := hx' m (fun h => hne h.symm)
      rw [← he] at e2
      linarith
    have node : ∀ n, Node (fun j d => a j (e d)) r' s' (seqL j n) := by
      intro n
      refine ⟨?_, fun S ε hε => ?_⟩
      · induction n with
        | zero => simp [seqL]
        | succ n ih =>
          refine List.nodup_cons.2 ⟨fun h => ?_, ih⟩
          obtain ⟨i, hi, h⟩ := (mem_seqL j n _).1 h
          exact absurd (inj h) (by omega)
      · obtain ⟨x, hx, hx'⟩ := hcon {i | j i ∈ S}
        have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
        let U : Set X := ⋂ i ∈ Set.Iio n, ({y | j i ∈ S → a (j i) y < r' + ε} ∩
          {y | j i ∉ S → s' - ε < a (j i) y})
        have hU : IsOpen U := by
          refine (Set.finite_Iio n).isOpen_biInter fun i _ => IsOpen.inter ?_ ?_
          · by_cases h : j i ∈ S
            · simpa [h] using isOpen_lt (a (j i)).continuous continuous_const
            · simp [h]
          · by_cases h : j i ∈ S
            · simp [h]
            · simpa [h] using isOpen_lt continuous_const (a (j i)).continuous
        have hxU : x ∈ U := by
          refine Set.mem_iInter₂.2 fun i _ => ⟨fun h => ?_, fun h => ?_⟩
          · have := hx i h; linarith
          · have := hx' i h; linarith
        obtain ⟨d, hd⟩ := he.exists_mem_open hU ⟨x, hxU⟩
        refine ⟨d, fun k hk => ?_⟩
        obtain ⟨i, hi, rfl⟩ := (mem_seqL j n _).1 hk
        exact Set.mem_iInter₂.1 hd i hi
    have dec : ∀ n, ρ (seqL j (n + 1)) < ρ (seqL j n) := fun n => hρ _ _ (node (n + 1))
    exact (RelEmbedding.natGT _ dec).not_wellFounded Ordinal.lt_wf
end Pmo_371827_c2


theorem OMA.solution : type_of% @OMA.S_mo_371827_c2.main := Pmo_371827_c2.sol

import OMAStatements.S_oeis_a187165_c2
import Mathlib

namespace OMA.P_oeis_a187165_c2
open OMA.S_oeis_a187165_c2 Finset

/-- The six unit lattice steps. -/
def dir : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

abbrev Steps := Fin 6 × Fin 6 × Fin 6

/-- Positions, relative to the start, of the walk with the given three steps. -/
def pos (s : Steps) : Fin 4 → Fin 3 → ℤ :=
  ![0, dir s.1, dir s.1 + dir s.2.1, dir s.1 + dir s.2.1 + dir s.2.2]

/-- Self-avoiding step triples. -/
def SA : Finset Steps := univ.filter fun s => Function.Injective (pos s)

def lo (s : Steps) (i : Fin 3) : ℤ :=
  min (min (pos s 0 i) (pos s 1 i)) (min (pos s 2 i) (pos s 3 i))

def hi (s : Steps) (i : Fin 3) : ℤ :=
  max (max (pos s 0 i) (pos s 1 i)) (max (pos s 2 i) (pos s 3 i))

def ext (s : Steps) (i : Fin 3) : ℕ := (hi s i - lo s i).toNat

def span (s : Steps) : Span := (ext s 0, ext s 1, ext s 2)

def srt (e : Span) : Span :=
  if e.1 ≤ e.2.1 then
    (if e.2.1 ≤ e.2.2 then e else if e.1 ≤ e.2.2 then (e.1, e.2.2, e.2.1) else (e.2.2, e.1, e.2.1))
  else
    (if e.1 ≤ e.2.2 then (e.2.1, e.1, e.2.2) else if e.2.1 ≤ e.2.2 then (e.2.1, e.2.2, e.1)
      else (e.2.2, e.2.1, e.1))

def g (n : ℕ) (e : Span) : ℤ :=
  ((n - e.1 : ℕ) : ℤ) * ((n - e.2.1 : ℕ) : ℤ) * ((n - e.2.2 : ℕ) : ℤ)

lemma g_srt (n : ℕ) (e : Span) : g n (srt e) = g n e := by
  obtain ⟨a, b, c⟩ := e
  unfold srt g
  split_ifs <;> simp only <;> ring

/-- The finite check: the multiset of sorted bounding boxes of the 150 self-avoiding step
triples equals the one listed (with multiplicities) by the parent's `shapes`. -/
lemma key : SA.val.map (fun s => srt (span s)) =
    ((shapes.flatMap fun w => List.replicate w.1 (srt w.2) : List Span) : Multiset Span) := by
  decide +kernel

lemma dir_inj : Function.Injective dir := by decide

lemma unit_step (v : Fin 3 → ℤ) : ∑ i, |v i| = 1 ↔ ∃ d, v = dir d := by
  rw [Fin.sum_univ_three]
  constructor
  · intro h
    have H : (v 0 = 1 ∧ v 1 = 0 ∧ v 2 = 0) ∨ (v 0 = -1 ∧ v 1 = 0 ∧ v 2 = 0) ∨
        (v 0 = 0 ∧ v 1 = 1 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 1 = -1 ∧ v 2 = 0) ∨
        (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = -1) := by
      rcases abs_cases (v 0) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      rcases abs_cases (v 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (v 2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h0, h1, h2] at h <;> omega
    rcases H with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact ⟨0, by ext i; fin_cases i <;> simp [dir, a, b, c]⟩
    · exact ⟨1, by ext i; fin_cases i <;> simp [dir, a, b, c]⟩
    · exact ⟨2, by ext i; fin_cases i <;> simp [dir, a, b, c]⟩
    · exact ⟨3, by ext i; fin_cases i <;> simp [dir, a, b, c]⟩
    · exact ⟨4, by ext i; fin_cases i <;> simp [dir, a, b, c]⟩
    · exact ⟨5, by ext i; fin_cases i <;> simp [dir, a, b, c]⟩
  · rintro ⟨d, rfl⟩
    fin_cases d <;> simp [dir]

lemma nbr (p q : Fin 3 → ℤ) : ∑ i, |q i - p i| = 1 ↔ ∃ d, q = p + dir d := by
  rw [show (∑ i, |q i - p i|) = ∑ i, |(q - p) i| from rfl, unit_step]
  constructor
  · rintro ⟨d, hd⟩; exact ⟨d, by rw [← hd]; abel⟩
  · rintro ⟨d, hd⟩; exact ⟨d, by rw [hd]; abel⟩

/-- Start cell plus step triple gives the walk. -/
def walkOf (sx : Steps × (Fin 3 → ℤ)) : Fin 4 → Fin 3 → ℤ := fun k => sx.2 + pos sx.1 k

/-- Pairs (self-avoiding steps, start cell) whose walk stays in the cube. -/
noncomputable def T (n : ℕ) : Finset (Steps × (Fin 3 → ℤ)) :=
  (SA ×ˢ cube n).filter fun sx => ∀ k, sx.2 + pos sx.1 k ∈ cube n

lemma walkOf_inj : Function.Injective walkOf := by
  rintro ⟨s, x⟩ ⟨t, y⟩ h
  have h0 := congrFun h 0
  simp only [walkOf, pos, Matrix.cons_val_zero, add_zero] at h0
  subst h0
  have hp : ∀ k, pos s k = pos t k := fun k => by
    have := congrFun h k
    simpa [walkOf] using this
  have h1 : dir s.1 = dir t.1 := hp 1
  have h2 : dir s.1 + dir s.2.1 = dir t.1 + dir t.2.1 := hp 2
  have h3 : dir s.1 + dir s.2.1 + dir s.2.2 = dir t.1 + dir t.2.1 + dir t.2.2 := hp 3
  rw [h1] at h2
  have h2' := add_left_cancel h2
  rw [h1, h2'] at h3
  have h3' := add_left_cancel h3
  have e1 := dir_inj h1
  have e2 := dir_inj h2'
  have e3 := dir_inj h3'
  obtain ⟨a, b, c⟩ := s
  obtain ⟨a', b', c'⟩ := t
  simp only at e1 e2 e3
  subst e1 e2 e3
  rfl

lemma walks_eq (n : ℕ) : walks n = (T n).image walkOf := by
  ext w
  simp only [walks, T, mem_filter, mem_image, Fintype.mem_piFinset, mem_product, SA,
    mem_univ, true_and]
  constructor
  · rintro ⟨hc, hinj, hadj⟩
    have hd : ∀ k : Fin 3, ∃ d, w k.succ = w k.castSucc + dir d :=
      fun k => (nbr _ _).1 (hadj k)
    choose d hd using hd
    have hw : walkOf ((d 0, d 1, d 2), w 0) = w := by
      have e1 := hd 0
      have e2 := hd 1
      have e3 := hd 2
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_one_eq_two,
        Fin.castSucc_one] at e1 e2
      have e3' : w 3 = w 2 + dir (d 2) := e3
      funext k
      fin_cases k
      · simp [walkOf, pos]
      · simp [walkOf, pos, e1]
      · simp [walkOf, pos, e2, e1]; abel
      · simp [walkOf, pos, e3', e2, e1]; abel
    refine ⟨((d 0, d 1, d 2), w 0), ⟨⟨?_, hc 0⟩, ?_⟩, hw⟩
    · intro a b hab
      apply hinj
      rw [← hw]
      simp [walkOf, hab]
    · intro k
      rw [show w 0 + pos (d 0, d 1, d 2) k = walkOf ((d 0, d 1, d 2), w 0) k from rfl, hw]
      exact hc k
  · rintro ⟨⟨s, x⟩, ⟨⟨hs, hx⟩, hk⟩, rfl⟩
    refine ⟨hk, ?_, ?_⟩
    · intro a b hab
      apply hs
      simpa [walkOf] using hab
    · intro k
      rw [nbr]
      obtain ⟨a, b, c⟩ := s
      fin_cases k
      · exact ⟨a, by ext i; simp [walkOf, pos]⟩
      · exact ⟨b, by ext i; simp [walkOf, pos]; ring⟩
      · exact ⟨c, by ext i; simp [walkOf, pos]; ring⟩

/-- Start cells of one coordinate for a fixed step triple. -/
noncomputable def C (n : ℕ) (s : Steps) (i : Fin 3) : Finset ℤ :=
  (Ico (0 : ℤ) n).filter fun t => ∀ k, 0 ≤ t + pos s k i ∧ t + pos s k i < n

lemma C_eq (n : ℕ) (s : Steps) (i : Fin 3) : C n s i = Ico (-lo s i) (n - hi s i) := by
  ext t
  have p0 : pos s 0 i = 0 := by simp [pos]
  simp only [C, mem_filter, mem_Ico, Fin.forall_fin_succ,
    IsEmpty.forall_iff, and_true, lo, hi]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have p3 : pos s (Fin.succ 2) i = pos s 3 i := rfl
  rw [p3, p0]
  omega

lemma card_C (n : ℕ) (s : Steps) (i : Fin 3) : (C n s i).card = n - ext s i := by
  rw [C_eq, Int.card_Ico]
  have p0 : pos s 0 i = 0 := by simp [pos]
  have hl : lo s i ≤ 0 := by unfold lo; rw [p0]; omega
  have hh : 0 ≤ hi s i := by unfold hi; rw [p0]; omega
  unfold ext
  omega

lemma card_fiber (n : ℕ) (s : Steps) :
    ((cube n).filter fun x => ∀ k, x + pos s k ∈ cube n).card = ∏ i, (n - ext s i) := by
  have : ((cube n).filter fun x => ∀ k, x + pos s k ∈ cube n) =
      Fintype.piFinset fun i => C n s i := by
    ext x
    simp only [cube, mem_filter, Fintype.mem_piFinset, mem_Ico, C, Pi.add_apply]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1 i, fun k => h2 k i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun k i => (h i).2 k⟩
  rw [this, Fintype.card_piFinset]
  exact prod_congr rfl fun i _ => card_C n s i

lemma count_eq (n : ℕ) : (walkCount n : ℤ) = sequence n := by
  have h1 : walkCount n = ∑ s ∈ SA, ∏ i, (n - ext s i) := by
    unfold walkCount
    rw [walks_eq, card_image_of_injective _ walkOf_inj, T, card_filter, sum_product]
    refine sum_congr rfl fun s _ => ?_
    rw [← card_fiber, card_filter]
  have h2 : (walkCount n : ℤ) = ∑ s ∈ SA, g n (srt (span s)) := by
    rw [h1]
    push_cast
    refine sum_congr rfl fun s _ => ?_
    rw [g_srt, Fin.prod_univ_three]
    simp [g, span]
  rw [h2, Finset.sum_eq_multiset_sum]
  change (Multiset.map (g n ∘ fun s => srt (span s)) SA.val).sum = _
  rw [← Multiset.map_map (g n) (fun s => srt (span s)), key, Multiset.map_coe, Multiset.sum_coe]
  unfold OMA.S_oeis_a187165_c2.sequence
  generalize shapes = L
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.map_replicate, List.sum_replicate, nsmul_eq_mul, g_srt, ih]
    simp [placed, g, mul_assoc]

/-- Part 2 is the parent proof by @KoaOkano, unchanged apart from the namespace. -/
lemma parent_part :
    (∀ n : ℕ, lag 0 n - 4*lag 1 n + 6*lag 2 n - 4*lag 3 n + lag 4 n = numerator n) ∧
    (∀ k : ℕ, OMA.S_oeis_a187165_c2.sequence (k+7) =
      4*OMA.S_oeis_a187165_c2.sequence (k+6) - 6*OMA.S_oeis_a187165_c2.sequence (k+5) +
      4*OMA.S_oeis_a187165_c2.sequence (k+4) - OMA.S_oeis_a187165_c2.sequence (k+3)) := by
  have h : shapes.all fun w => w.2.1 ≤ 3 ∧ w.2.2.1 ≤ 3 ∧ w.2.2.2 ≤ 3 := by decide +kernel
  constructor <;> intro n
  case' left =>
    rcases n with _|_|_|_|_|_|_|k <;> try decide +kernel
    simp [lag,numerator]
  all_goals
    unfold OMA.S_oeis_a187165_c2.sequence
    generalize shapes = L at *
    induction L with
    | nil => simp
    | cons w L ih =>
      simp at *
      simp (disch := omega) [placed,Nat.cast_sub]
      linarith [ih h.2]

end OMA.P_oeis_a187165_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a187165_c2.main :=
  ⟨OMA.P_oeis_a187165_c2.count_eq, OMA.P_oeis_a187165_c2.parent_part⟩

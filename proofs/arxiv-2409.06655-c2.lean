import OMAStatements.S_arxiv_2409_06655_c2
import Mathlib

namespace PfC06655
open OMA.S_arxiv_2409_06655_c2 Finset

abbrev Pt := Fin 6 × Fin 6

/-! ### counting monotone sequences -/

def SA (A : Pt → Prop) [DecidablePred A] (r j : ℕ) : Finset (Fin r → Pt) :=
  univ.filter fun t => (∀ i, A (t i)) ∧ Monotone (fun i => (t i).2) ∧ ∀ i, j ≤ ((t i).2 : ℕ)

def W (A : Pt → Prop) [DecidablePred A] (r j : ℕ) : ℕ := (SA A r j).card

lemma W_zero (A : Pt → Prop) [DecidablePred A] (j : ℕ) : W A 0 j = 1 := by
  have : SA A 0 j = univ := by
    ext t; simp [SA, Monotone]
  simp [W, this]

lemma mono_cons {r : ℕ} (x : Pt) (t : Fin r → Pt) :
    Monotone (fun i => ((Fin.cons x t : Fin (r+1) → Pt) i).2) ↔ (∀ i, x.2 ≤ (t i).2) ∧ Monotone fun i => (t i).2 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simpa using h (Fin.zero_le (Fin.succ i))
    · simpa using h (Fin.succ_le_succ_iff.2 hij)
  · rintro ⟨h1, h2⟩ i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp
      | succ j => simpa using h1 j
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j => simpa using h2 (Fin.succ_le_succ_iff.1 hij)

lemma W_succ (A : Pt → Prop) [DecidablePred A] (r j : ℕ) :
    W A (r + 1) j = ∑ x ∈ univ.filter (fun x : Pt => A x ∧ j ≤ (x.2 : ℕ)), W A r x.2 := by
  simp only [W]
  rw [← card_sigma]
  symm
  refine card_bij (fun y _ => (Fin.cons y.1 y.2 : Fin (r+1) → Pt)) ?_ ?_ ?_
  · rintro ⟨x, t⟩ h
    simp only [mem_sigma, mem_filter, mem_univ, true_and, SA] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
    refine ⟨fun i => ?_, (mono_cons x t).2 ⟨fun i => h5 i, h4⟩, fun i => ?_⟩
    · induction i using Fin.cases with
      | zero => simpa using h1
      | succ i => simpa using h3 i
    · induction i using Fin.cases with
      | zero => simpa using h2
      | succ i => simpa using h2.trans (h5 i)
  · rintro ⟨x, t⟩ _ ⟨y, s⟩ _ h
    obtain ⟨h1, h2⟩ := Fin.cons_injective2 h
    simp only at h1 h2
    subst h1; subst h2; rfl
  · intro t h
    simp only [mem_filter, mem_univ, true_and, SA] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e : (Fin.cons (t 0) (Fin.tail t) : Fin (r+1) → Pt) = t := Fin.cons_self_tail t
    refine ⟨⟨t 0, Fin.tail t⟩, ?_, e⟩
    rw [← e] at h2
    obtain ⟨h4, h5⟩ := (mono_cons _ _).1 h2
    simp only [mem_sigma, mem_filter, mem_univ, true_and, SA]
    exact ⟨⟨h1 0, h3 0⟩, fun i => h1 _, h5, fun i => h4 i⟩

/-- number of allowed first entries for the second entry `b` -/
def cc (A : Pt → Prop) [DecidablePred A] (b : Fin 6) : ℕ := (univ.filter fun a => A (a, b)).card

lemma W_succ' (A : Pt → Prop) [DecidablePred A] (r j : ℕ) :
    W A (r + 1) j = ∑ b : Fin 6, if j ≤ (b : ℕ) then cc A b * W A r b else 0 := by
  rw [W_succ, sum_filter, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : j ≤ (b : ℕ)
  · simp only [h, and_true, if_true, cc, ← sum_filter, sum_const, smul_eq_mul]
  · simp [h]

def step : List ℕ → List ℕ → List ℕ
  | c :: cs, x :: xs => match step cs xs with
    | [] => [c * x]
    | h :: s => (c * x + h) :: h :: s
  | _, _ => []

def row (c : List ℕ) : ℕ → List ℕ
  | 0 => [1, 1, 1, 1, 1]
  | n + 1 => step c (row c n)

lemma row_eq (A : Pt → Prop) [DecidablePred A] (r : ℕ) :
    row [cc A 1, cc A 2, cc A 3, cc A 4, cc A 5] r = [W A r 1, W A r 2, W A r 3, W A r 4, W A r 5] := by
  induction r with
  | zero => simp [row, W_zero]
  | succ r ih =>
    rw [row, ih]
    simp only [step, W_succ', Fin.sum_univ_six]
    simp
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ### set partitions -/

/-- candidates: lists `q` with `q_i ≤ i`, `q (q i) = q i` -/
def cand : List (List ℕ) :=
  ((List.range 2).flatMap fun a => (List.range 3).flatMap fun b => (List.range 4).flatMap fun c =>
    (List.range 5).flatMap fun d => (List.range 6).map fun e => [0, a, b, c, d, e]).filter
    fun q => q.all fun x => q.getD x 9 == x

def nb (q : List ℕ) : ℕ := ([0, 1, 2, 3, 4, 5].filter fun i => q.getD i 9 == i).length

def mob (q : List ℕ) : ℤ := match nb q with
  | 1 => 1 | 2 => -1 | 3 => 2 | 4 => -6 | 5 => 24 | 6 => -120 | _ => 0

/-- `q` is constant on the blocks of `p` -/
def coarse (q p : List ℕ) : Bool :=
  (q.zip p).all fun x => Nat.beq (q.getD x.2 9) x.1

lemma mobius : ∀ p ∈ cand, ((cand.filter fun q => coarse q p).map mob).sum = if p = [0,0,0,0,0,0] then 1 else 0 := by
  decide +kernel

def qv (q : List ℕ) (i : Fin 6) : ℕ := q.getD i 9

lemma coarse_iff (q : List ℕ) (hq : q ∈ cand) (p : Fin 6 → Fin 6) :
    coarse q (List.ofFn fun i => (p i : ℕ)) = true ↔ ∀ i, qv q (p i) = qv q i := by
  obtain ⟨a, b, c, d, e, rfl⟩ : ∃ a b c d e, q = [0, a, b, c, d, e] := by
    simp only [cand, List.mem_filter, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨⟨a, _, b, _, c, _, d, _, e, _, h⟩, _⟩ := hq
    exact ⟨a, b, c, d, e, h.symm⟩
  simp [coarse, List.ofFn_succ, Fin.forall_fin_succ, qv]

lemma canon_mem (p : Fin 6 → Fin 6) (h1 : ∀ i, p i ≤ i) (h2 : ∀ i, p (p i) = p i) :
    (List.ofFn fun i => (p i : ℕ)) ∈ cand := by
  rw [cand, List.mem_filter]
  constructor
  · have a0 := h1 0
    have a1 := h1 1
    have a2 := h1 2
    have a3 := h1 3
    have a4 := h1 4
    have a5 := h1 5
    rw [Fin.le_def] at a0 a1 a2 a3 a4 a5
    simp only [List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨p 1, ?_, p 2, ?_, p 3, ?_, p 4, ?_, p 5, ?_, ?_⟩
    · exact Nat.lt_succ_of_le a1
    · exact Nat.lt_succ_of_le a2
    · exact Nat.lt_succ_of_le a3
    · exact Nat.lt_succ_of_le a4
    · exact Nat.lt_succ_of_le a5
    · have : (p 0 : ℕ) = 0 := Nat.le_zero.1 a0
      simp [List.ofFn_succ, this]
  · rw [List.all_eq_true]
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [beq_iff_eq, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    simp [h2]

def Al (q : List ℕ) (x : Pt) : Prop := x.1 < x.2 ∧ qv q x.1 = qv q x.2

instance (q : List ℕ) : DecidablePred (Al q) := fun x => by unfold Al; infer_instance

def eqn (a b : ℕ) : ℕ := bif Nat.beq a b then 1 else 0

def cl (q : List ℕ) : List ℕ :=
  [eqn (q.getD 0 9) (q.getD 1 9),
   eqn (q.getD 0 9) (q.getD 2 9) + eqn (q.getD 1 9) (q.getD 2 9),
   eqn (q.getD 0 9) (q.getD 3 9) + eqn (q.getD 1 9) (q.getD 3 9) + eqn (q.getD 2 9) (q.getD 3 9),
   eqn (q.getD 0 9) (q.getD 4 9) + eqn (q.getD 1 9) (q.getD 4 9) + eqn (q.getD 2 9) (q.getD 4 9)
    + eqn (q.getD 3 9) (q.getD 4 9),
   eqn (q.getD 0 9) (q.getD 5 9) + eqn (q.getD 1 9) (q.getD 5 9) + eqn (q.getD 2 9) (q.getD 5 9)
    + eqn (q.getD 3 9) (q.getD 5 9) + eqn (q.getD 4 9) (q.getD 5 9)]

lemma eqn_eq (a b : ℕ) : eqn a b = if a = b then 1 else 0 := by
  unfold eqn
  by_cases h : a = b
  · simp [h]
  · have : Nat.beq a b = false := by
      rw [Bool.eq_false_iff]; exact fun h' => h (Nat.eq_of_beq_eq_true h')
    simp [this, h]

lemma cl_eq (q : List ℕ) : cl q = [cc (Al q) 1, cc (Al q) 2, cc (Al q) 3, cc (Al q) 4, cc (Al q) 5] := by
  have h : ∀ b, cc (Al q) b = ∑ a, if Al q (a, b) then 1 else 0 := fun b => card_filter _ _
  simp only [cl, h, Fin.sum_univ_six, Al, qv, eqn_eq]
  simp [Fin.lt_def]

def Tc (k : ℕ) : ℤ := (cand.map fun q => mob q * ((row (cl q) k).headD 0 : ℤ)).sum

lemma Tc_eq (k : ℕ) : Tc k = (cand.map fun q => mob q * (W (Al q) k 1 : ℤ)).sum := by
  unfold Tc
  congr 1
  refine List.map_congr_left fun q _ => ?_
  rw [cl_eq, row_eq]; rfl

lemma final : 14400 * Tc 10 - 35476 * Tc 12 + 28721 * Tc 14 - 8668 * Tc 16 + 1078 * Tc 18 - 56 * Tc 20 + Tc 22
    = 3716928000 := by
  decide +kernel

/-! ### orbits -/

section orb
variable {k : ℕ} (t : Fin k → Pt)

abbrev G : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.closure (Set.range fun i => tr (t i))

open Classical in
noncomputable def mn (i : Fin 6) : Fin 6 :=
  (univ.filter fun j => j ∈ MulAction.orbit (G t) i).min' ⟨i, by simp⟩

lemma mn_mem (i : Fin 6) : mn t i ∈ MulAction.orbit (G t) i := by
  classical
  have := min'_mem (univ.filter fun j => j ∈ MulAction.orbit (G t) i) ⟨i, by simp⟩
  exact (mem_filter.1 this).2

lemma mn_le (i j : Fin 6) (h : j ∈ MulAction.orbit (G t) i) : mn t i ≤ j := by
  classical
  exact min'_le _ _ (by simpa using h)

lemma mn_congr (i j : Fin 6) (h : j ∈ MulAction.orbit (G t) i) : mn t j = mn t i := by
  have e : MulAction.orbit (G t) j = MulAction.orbit (G t) i := MulAction.orbit_eq_iff.2 h
  apply le_antisymm
  · exact mn_le t _ _ (e ▸ mn_mem t i)
  · exact mn_le t _ _ (e ▸ mn_mem t j)

lemma mn_trans : IsTransitive t ↔ ∀ i, mn t i = 0 := by
  constructor
  · intro h i
    have h : MulAction.IsPretransitive (G t) (Fin 6) := h
    have := mn_le t i 0 (by rw [MulAction.orbit_eq_univ]; trivial)
    exact Fin.le_zero_iff.1 this
  · intro h
    have key : ∀ i : Fin 6, MulAction.orbit (G t) i = MulAction.orbit (G t) 0 := fun i => by
      have := mn_mem t i
      rw [h i] at this
      exact (MulAction.orbit_eq_iff.2 this).symm
    show MulAction.IsPretransitive (G t) (Fin 6)
    refine ⟨fun x y => ?_⟩
    have : y ∈ MulAction.orbit (G t) x := by
      rw [key x, ← key y]; exact MulAction.mem_orbit_self y
    exact this

lemma const_iff (f : Fin 6 → ℕ) : (∀ i, f (mn t i) = f i) ↔ ∀ i, f (t i).1 = f (t i).2 := by
  constructor
  · intro h i
    rw [← h (t i).1, ← h (t i).2]
    congr 1
    symm
    apply mn_congr
    exact ⟨⟨tr (t i), Subgroup.subset_closure ⟨i, rfl⟩⟩, by simp [tr, Subgroup.smul_def]⟩
  · intro h i
    have key : ∀ g ∈ G t, ∀ x, f (g x) = f x := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        obtain ⟨i, rfl⟩ := hg
        intro x
        show f (Equiv.swap _ _ x) = f x
        rw [Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1, h i]
        · rw [h2, h i]
        · rfl
      | one => intro x; rfl
      | mul a b _ _ ha hb => intro x; rw [Equiv.Perm.mul_apply, ha, hb]
      | inv a _ ha => intro x; rw [← ha (a⁻¹ x)]; simp
    obtain ⟨g, hg⟩ := mn_mem t i
    rw [← hg]
    exact key g g.2 i

end orb

open Classical in
noncomputable def TT (k : ℕ) : Finset (Fin k → Pt) := univ.filter fun t => IsMonotone t ∧ IsTransitive t

lemma sum_filt (l : List (List ℕ)) (f : List ℕ → ℤ) (P : List ℕ → Bool) :
    ((l.filter P).map f).sum = (l.map fun q => if P q = true then f q else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : P a = true <;> simp [h, ih]

open Classical in
lemma TT_card (k : ℕ) : ((TT k).card : ℤ) = Tc k := by
  have h1 : ∀ t : Fin k → Pt, (if IsTransitive t then (1 : ℤ) else 0) =
      (cand.map fun q => if ∀ i, qv q (t i).1 = qv q (t i).2 then mob q else 0).sum := by
    intro t
    have hm := mobius _ (canon_mem (mn t) (fun i => mn_le t i i (MulAction.mem_orbit_self i))
      (fun i => mn_congr t _ _ (mn_mem t i)))
    have e1 : ((List.ofFn fun i => (mn t i : ℕ)) = [0,0,0,0,0,0]) ↔ IsTransitive t := by
      rw [mn_trans, show [0,0,0,0,0,0] = List.ofFn (fun _ : Fin 6 => 0) from rfl, List.ofFn_injective.eq_iff, funext_iff]
      exact forall_congr' fun i => (Fin.ext_iff (a := mn t i) (b := 0)).symm
    simp only [e1] at hm
    rw [← hm, sum_filt]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    simp only [coarse_iff q hq, const_iff]
  have h2 : ((TT k).card : ℤ) = ∑ t : Fin k → Pt, if IsMonotone t then (if IsTransitive t then (1 : ℤ) else 0) else 0 := by
    rw [TT, card_filter]; push_cast
    exact sum_congr rfl fun t _ => by by_cases a : IsMonotone t <;> by_cases b : IsTransitive t <;> simp [a, b]
  rw [h2, Tc_eq]
  simp only [h1]
  have h3 : ∀ l : List (List ℕ), (∑ t : Fin k → Pt, if IsMonotone t then
      (l.map fun q => if ∀ i, qv q (t i).1 = qv q (t i).2 then mob q else 0).sum else 0)
      = (l.map fun q => mob q * (W (Al q) k 1 : ℤ)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih, W, SA, card_filter]
      push_cast
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have : ((∀ i, Al q (t i)) ∧ Monotone (fun i => (t i).2) ∧ ∀ i, 1 ≤ ((t i).2 : ℕ)) ↔
          IsMonotone t ∧ ∀ i, qv q (t i).1 = qv q (t i).2 := by
        simp only [Al, IsMonotone]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨fun i => (h1 i).1, h2⟩, fun i => (h1 i).2⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨fun i => ⟨h1 i, h3 i⟩, h2, fun i => ?_⟩
          have := Fin.lt_def.1 (h1 i); omega
      simp only [this]
      by_cases a : IsMonotone t <;> by_cases b : ∀ i, qv q (t i).1 = qv q (t i).2 <;> simp [a, b]
  exact h3 cand

/-! ### summing over the cycle types -/

noncomputable def prd {k : ℕ} (t : Fin k → Pt) : Equiv.Perm (Fin 6) := (List.ofFn fun i => tr (t i)).prod

noncomputable def ty {k : ℕ} (t : Fin k → Pt) : Nat.Partition 6 :=
  ⟨(prd t).partition.parts, (prd t).partition.parts_pos, by rw [(prd t).partition.parts_sum]; simp⟩

noncomputable def mu (p : Nat.Partition 6) : Fin p.parts.toList.length → ℕ := p.parts.toList.get

lemma mu_parts (p : Nat.Partition 6) : Finset.univ.val.map (mu p) = p.parts := by
  have : Finset.univ.val.map (mu p) = (List.ofFn (mu p) : Multiset ℕ) := by
    rw [Fin.univ_val_map]
  rw [this, mu, List.ofFn_get, Multiset.coe_toList]

lemma mu_sum (p : Nat.Partition 6) : ∑ i, mu p i = 6 := by
  rw [Finset.sum, mu_parts, p.parts_sum]

lemma mu_pos (p : Nat.Partition 6) (i) : 0 < mu p i :=
  p.parts_pos (Multiset.mem_toList.1 (List.get_mem _ _))

open Classical in
lemma tc_eq (k : ℕ) (p : Nat.Partition 6) :
    tupleCount 6 k (mu p) = ((TT k).filter fun t => ty t = p).card := by
  rw [tupleCount, Nat.card_eq_fintype_card, Fintype.card_subtype, TT, filter_filter]
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and, HasCycleType, mu_parts, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Nat.Partition.ext_iff]; rfl

lemma sum_tc (k : ℕ) : ∑ p : Nat.Partition 6, tupleCount 6 k (mu p) = (TT k).card := by
  classical
  simp only [tc_eq]
  exact (card_eq_sum_card_fiberwise (f := ty) (t := univ) (fun _ _ => by simp)).symm

lemma sign_prd {k : ℕ} (t : Fin k → Pt) (h : IsMonotone t) : Equiv.Perm.sign (prd t) = (-1) ^ k := by
  rw [prd, map_list_prod, List.map_ofFn, List.prod_ofFn]
  have : ∀ i, (Equiv.Perm.sign ∘ fun i => tr (t i)) i = -1 := fun i => Equiv.Perm.sign_swap (h.1 i).ne
  rw [Finset.prod_congr rfl fun i _ => this i]; simp

lemma card_parts (s : Equiv.Perm (Fin 6)) (h : Equiv.Perm.sign s = 1) : Even (Multiset.card s.partition.parts) := by
  rw [Equiv.Perm.parts_partition, Multiset.card_add, Multiset.card_replicate, ← Equiv.Perm.sum_cycleType]
  rw [Equiv.Perm.sign_of_cycleType] at h
  have h1 : s.cycleType.sum ≤ 6 := by
    rw [Equiv.Perm.sum_cycleType]; simpa using Finset.card_le_univ s.support
  have h2 : Even (s.cycleType.sum + Multiset.card s.cycleType) := by
    by_contra h3
    rw [Nat.not_even_iff_odd] at h3
    rw [h3.neg_one_pow] at h
    exact absurd h (by decide)
  simp only [Fintype.card_fin]
  rw [Nat.even_iff] at h2 ⊢
  omega

lemma tc_odd (k : ℕ) (hk : Even k) (p : Nat.Partition 6) (hp : ¬ Even p.parts.toList.length) :
    tupleCount 6 k (mu p) = 0 := by
  classical
  rw [tc_eq, card_eq_zero, filter_eq_empty_iff]
  intro t ht h
  rw [TT, mem_filter] at ht
  apply hp
  rw [Multiset.length_toList, ← h]
  exact card_parts _ (by rw [sign_prd t ht.2.1, hk.neg_one_pow])

lemma aut_pos {n : ℕ} (μ : Fin n → ℕ) : 0 < autCard μ := by
  rw [autCard, Nat.card_pos_iff]
  exact ⟨⟨⟨1, rfl⟩⟩, inferInstance⟩

lemma kill (p : Nat.Partition 6) (hp : Even p.parts.toList.length)
    (h : ∃ C : ℕ → ℝ, ∀ g ≤ 8, (monotoneHurwitz g (mu p) : ℝ) =
      C 0 * len g (mu p) + ∑ m ∈ Finset.Icc 1 (∑ i, mu p i - 1), C m * (m : ℝ) ^ len g (mu p)) :
    ∃ D : ℕ → ℝ, ∀ i ≤ 6, (tupleCount 6 (10 + 2 * i) (mu p) : ℝ) =
      D 0 * (10 + 2 * i) + (D 1 + D 2 * 2 ^ (10 + 2 * i) + D 3 * 3 ^ (10 + 2 * i) + D 4 * 4 ^ (10 + 2 * i)
        + D 5 * 5 ^ (10 + 2 * i)) := by
  obtain ⟨C, hC⟩ := h
  have ha : (0 : ℝ) < autCard (mu p) := by exact_mod_cast aut_pos _
  refine ⟨fun j => 720 / autCard (mu p) * C j, fun i hi => ?_⟩
  have hn : p.parts.toList.length ≤ 6 := by
    have h1 : p.parts.toList.length = ∑ i : Fin p.parts.toList.length, 1 := by simp
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Nat.succ_le_of_lt (mu_pos p i)
    rw [mu_sum p] at h2
    rw [h1]; exact h2
  have hn0 : 0 < p.parts.toList.length := by
    by_contra h0
    have h0 : p.parts.toList.length = 0 := by omega
    have := mu_sum p
    have e : IsEmpty (Fin p.parts.toList.length) := by rw [h0]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    omega
  obtain ⟨m, hm⟩ := hp
  have hg := hC (i + 3 - m) (by omega)
  have hl : len (i + 3 - m) (mu p) = 10 + 2 * i := by
    rw [len, mu_sum]; omega
  rw [monotoneHurwitz, hl, mu_sum] at hg
  rw [show Finset.Icc 1 (6 - 1) = {1, 2, 3, 4, 5} by rfl] at hg
  simp [Nat.factorial] at hg
  field_simp at hg ⊢
  linarith

end PfC06655

open PfC06655 OMA.S_arxiv_2409_06655_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655_c2.main := by
  by_contra hcon
  have h : ∀ p : Nat.Partition 6, Even p.parts.toList.length → _ := fun p hp => kill p hp (by
    by_contra h'
    exact hcon ⟨_, mu p, mu_pos p, mu_sum p, h'⟩)
  let L : (ℕ → ℝ) → ℝ := fun u =>
    14400 * u 0 - 35476 * u 1 + 28721 * u 2 - 8668 * u 3 + 1078 * u 4 - 56 * u 5 + u 6
  have h1 : ∀ p : Nat.Partition 6, L (fun i => (tupleCount 6 (10 + 2 * i) (mu p) : ℝ)) = 0 := by
    intro p
    by_cases hp : Even p.parts.toList.length
    · obtain ⟨D, hD⟩ := h p hp
      simp only [L]
      rw [hD 0 (by norm_num), hD 1 (by norm_num), hD 2 (by norm_num), hD 3 (by norm_num), hD 4 (by norm_num),
        hD 5 (by norm_num), hD 6 (by norm_num)]
      norm_num
      ring
    · simp only [L]
      have hz : ∀ i : ℕ, tupleCount 6 (10 + 2 * i) (mu p) = 0 := fun i =>
        tc_odd _ (by rw [Nat.even_iff]; omega) p hp
      rw [hz 0, hz 1, hz 2, hz 3, hz 4, hz 5, hz 6]; simp
  have h2 : L (fun i => ((Tc (10 + 2 * i) : ℤ) : ℝ)) = 0 := by
    have e : ∀ i, ((Tc (10 + 2 * i) : ℤ) : ℝ) = ∑ p : Nat.Partition 6, (tupleCount 6 (10 + 2 * i) (mu p) : ℝ) := by
      intro i
      rw [← TT_card, ← sum_tc]; push_cast; rfl
    have e2 := Finset.sum_eq_zero fun p (_ : p ∈ (Finset.univ : Finset (Nat.Partition 6))) => h1 p
    simp only [L] at e2 ⊢
    simp only [e]
    rw [← e2]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have h3 := congrArg (Int.cast : ℤ → ℝ) final
  push_cast at h3
  simp only [L] at h2
  norm_num at h2 h3
  linarith

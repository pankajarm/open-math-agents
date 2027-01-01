import OMAStatements.S_arxiv_2504_16663_c2
import Mathlib

namespace P2504
open OMA.S_arxiv_2504_16663_c2 Nat.Partrec Nat.Partrec.Code

/-- A bijection with primitive recursive order on a chain gives a punctual copy. -/
lemma punctual_of_le {A : Type} [DistribLattice A] (ht : ∀ x y : A, x ≤ y ∨ y ≤ x)
    (F : ℕ → A) (hF : Function.Bijective F) (h : PrimrecRel fun m n => F m ≤ F n) :
    HasPunctualCopy A := by
  classical
  refine ⟨Equiv.ofBijective F hF, ?_, ?_⟩
  · refine (Primrec.ite h Primrec.snd Primrec.fst).of_eq ?_
    rintro ⟨m, n⟩
    rw [eq_comm, Equiv.symm_apply_eq]
    simp only [Equiv.ofBijective_apply]
    split_ifs with h1
    · exact sup_eq_right.mpr h1
    · exact sup_eq_left.mpr ((ht _ _).resolve_left h1)
  · refine (Primrec.ite h Primrec.fst Primrec.snd).of_eq ?_
    rintro ⟨m, n⟩
    rw [eq_comm, Equiv.symm_apply_eq]
    simp only [Equiv.ofBijective_apply]
    split_ifs with h1
    · exact inf_eq_left.mpr h1
    · exact inf_eq_right.mpr ((ht _ _).resolve_left h1)

/-- After `k` steps all comparisons of `n` with the numbers up to `n + b` have halted. -/
def Tst (c : Code) (b k n : ℕ) : Prop :=
  ∀ x < n + b + 1, (evaln k c (Nat.pair x n)).isSome = true ∧
    (evaln k c (Nat.pair n x)).isSome = true

lemma tst_prim (c : Code) (b : ℕ) : PrimrecRel fun k n => Tst c b k n := by
  have hR : PrimrecRel fun (x : ℕ) (y : ℕ × ℕ) =>
      (evaln y.1 c (Nat.pair x y.2)).isSome = true ∧
      (evaln y.1 c (Nat.pair y.2 x)).isSome = true := by
    have h1 : Primrec fun p : ℕ × (ℕ × ℕ) => (evaln p.2.1 c (Nat.pair p.1 p.2.2)).isSome :=
      Primrec.option_isSome.comp (primrec_evaln.comp
        (((Primrec.fst.comp Primrec.snd).pair (Primrec.const c)).pair
          (Primrec₂.natPair.comp Primrec.fst (Primrec.snd.comp Primrec.snd))))
    have h2 : Primrec fun p : ℕ × (ℕ × ℕ) => (evaln p.2.1 c (Nat.pair p.2.2 p.1)).isSome :=
      Primrec.option_isSome.comp (primrec_evaln.comp
        (((Primrec.fst.comp Primrec.snd).pair (Primrec.const c)).pair
          (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)))
    exact (Primrec.eq.comp h1 (Primrec.const true)).and (Primrec.eq.comp h2 (Primrec.const true))
  have h3 := (PrimrecRel.forall_mem_list hR).comp (f := fun p : ℕ × ℕ => List.range (p.2 + b + 1))
    (g := fun p : ℕ × ℕ => p) (Primrec.list_range.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const b)) (Primrec.const 1)))
    Primrec.id
  exact h3.of_eq fun p => by simp only [List.mem_range]; rfl

lemma tst_mono {c : Code} {b k k' n : ℕ} (h : k ≤ k') (ht : Tst c b k n) : Tst c b k' n := by
  intro x hx
  obtain ⟨h1, h2⟩ := ht x hx
  rw [Option.isSome_iff_exists] at h1 h2 ⊢
  rw [Option.isSome_iff_exists]
  exact ⟨h1.imp fun _ h3 => evaln_mono h h3, h2.imp fun _ h3 => evaln_mono h h3⟩

lemma tst_zero (c : Code) (b n : ℕ) : ¬ Tst c b 0 n := by
  intro h
  have := (h 0 (by omega)).1
  simp [evaln] at this

lemma tst_ex {c : Code} (hc : ∀ p, ∃ y, y ∈ eval c p) (b n : ℕ) : ∃ k, Tst c b k n := by
  have h1 : ∀ p, ∃ k, ∀ k' ≥ k, (evaln k' c p).isSome = true := by
    intro p
    obtain ⟨y, hy⟩ := hc p
    obtain ⟨k, hk⟩ := evaln_complete.mp hy
    exact ⟨k, fun k' hk' => Option.isSome_iff_exists.mpr ⟨y, evaln_mono hk' hk⟩⟩
  choose K hK using h1
  refine ⟨(Finset.range (n + b + 1)).sup fun x => max (K (Nat.pair x n)) (K (Nat.pair n x)), ?_⟩
  intro x hx
  have h2 := Finset.le_sup (f := fun x => max (K (Nat.pair x n)) (K (Nat.pair n x)))
    (Finset.mem_range.mpr hx)
  exact ⟨hK _ _ ((le_max_left _ _).trans h2), hK _ _ ((le_max_right _ _).trans h2)⟩

/-- `s` codes a pair (element `n` below the block, exact halting time). -/
def Low (c : Code) (b s : ℕ) : Prop :=
  Tst c b s.unpair.2 s.unpair.1 ∧ ¬ Tst c b (s.unpair.2 - 1) s.unpair.1 ∧
    evaln s.unpair.2 c (Nat.pair b s.unpair.1) = some 0

lemma low_prim (c : Code) (b : ℕ) : PrimrecPred fun s => Low c b s := by
  have h1 : Primrec fun s : ℕ => s.unpair.1 := Primrec.fst.comp Primrec.unpair
  have h2 : Primrec fun s : ℕ => s.unpair.2 := Primrec.snd.comp Primrec.unpair
  refine ((tst_prim c b).comp h2 h1).and (((tst_prim c b).comp
    (Primrec.nat_sub.comp h2 (Primrec.const 1)) h1).not.and ?_)
  exact Primrec.eq.comp (primrec_evaln.comp ((h2.pair (Primrec.const c)).pair
    (Primrec₂.natPair.comp (Primrec.const b) h1))) (Primrec.const (some 0))

theorem key {A : Type} [DistribLattice A] (ht : ∀ x y : A, x ≤ y ∨ y ≤ x) (a : A)
    (g : Set.Ici a ≃o ℕ) (hA : HasComputableCopy A) : HasPunctualCopy A := by
  classical
  obtain ⟨ν, hs, -⟩ := hA
  let f : ℕ → ℕ := fun p => if ν p.unpair.1 ≤ ν p.unpair.2 then 1 else 0
  have hf : Computable f := by
    have h1 : Computable fun p : ℕ => ν.symm (ν p.unpair.1 ⊔ ν p.unpair.2) :=
      hs.comp (Primrec.fst.comp Primrec.unpair).to_comp (Primrec.snd.comp Primrec.unpair).to_comp
    have h2 : Primrec₂ fun (p y : ℕ) => if y = p.unpair.2 then 1 else 0 :=
      Primrec.ite (Primrec.eq.comp Primrec.snd
        ((Primrec.snd.comp Primrec.unpair).comp Primrec.fst)) (Primrec.const 1) (Primrec.const 0)
    refine (h2.to_comp.comp Computable.id h1).of_eq fun p => ?_
    simp only [f, id, Equiv.symm_apply_eq, sup_eq_right]
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  have hev : ∀ p y, y ∈ eval c p ↔ y = f p := by
    intro p y; rw [hc]; simp [PFun.coe_val]
  have hen : ∀ {k p y}, evaln k c p = some y → y = f p := fun h =>
    (hev _ _).mp (evaln_sound h)
  have hfp : ∀ m n, f (Nat.pair m n) = if ν m ≤ ν n then 1 else 0 := by
    intro m n; simp [f]
  have hsome : ∀ {k p}, (evaln k c p).isSome = true → evaln k c p = some (f p) := by
    intro k p h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
    rw [hy, hen hy]
  obtain ⟨b, hb⟩ := ν.surjective a
  have hlow : ∀ s, Low c b s → ¬ a ≤ ν s.unpair.1 := by
    intro s h h1
    have := hen h.2.2
    rw [hfp, hb, if_pos h1] at this
    exact absurd this (by norm_num)
  have hinf : {s | ¬ Low c b s}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n => Nat.pair n 0) ?_ ?_
    · intro m n h; simpa using h
    · intro n h
      have := h.1
      simp only [Nat.unpair_pair] at this
      exact tst_zero c b n this
  let F : ℕ → A := fun s => if Low c b s then ν s.unpair.1
    else (g.symm (Nat.count (fun s => ¬ Low c b s) s) : A)
  have hFl : ∀ s, Low c b s → F s = ν s.unpair.1 := fun s h => if_pos h
  have hFh : ∀ s, ¬ Low c b s → F s = (g.symm (Nat.count (fun s => ¬ Low c b s) s) : A) :=
    fun s h => if_neg h
  have hhigh : ∀ s, ¬ Low c b s → a ≤ F s := fun s h => by rw [hFh s h]; exact (g.symm _).2
  have hcnt : ∀ s s', ¬ Low c b s → ¬ Low c b s' → (F s ≤ F s' ↔ s ≤ s') := by
    intro s s' h h'
    rw [hFh s h, hFh s' h', Subtype.coe_le_coe, OrderIso.le_iff_le]
    refine ⟨fun h1 => ?_, fun h1 => Nat.count_monotone _ h1⟩
    by_contra h2
    exact absurd (Nat.count_strict_mono (p := fun s => ¬ Low c b s) h' (not_le.mp h2))
      (not_lt.mpr h1)
  refine punctual_of_le ht F ⟨?_, ?_⟩ ?_
  · intro s s' h
    by_cases hl : Low c b s <;> by_cases hl' : Low c b s'
    · rw [hFl s hl, hFl s' hl'] at h
      have h1 : s.unpair.1 = s'.unpair.1 := ν.injective h
      have h2 : s.unpair.2 = s'.unpair.2 := by
        rcases lt_trichotomy s.unpair.2 s'.unpair.2 with h3 | h3 | h3
        · exact absurd (tst_mono (by omega) (h1 ▸ hl.1)) hl'.2.1
        · exact h3
        · exact absurd (tst_mono (by omega) (h1 ▸ hl'.1)) hl.2.1
      rw [← Nat.pair_unpair s, ← Nat.pair_unpair s', h1, h2]
    · exact absurd (by rw [← hFl s hl, h]; exact hhigh s' hl') (hlow s hl)
    · exact absurd (by rw [← hFl s' hl', ← h]; exact hhigh s hl) (hlow s' hl')
    · exact le_antisymm ((hcnt s s' hl hl').mp h.le) ((hcnt s' s hl' hl).mp h.ge)
  · intro x
    by_cases hx : a ≤ x
    · refine ⟨Nat.nth (fun s => ¬ Low c b s) (g ⟨x, hx⟩), ?_⟩
      rw [hFh _ (Nat.nth_mem_of_infinite hinf _), Nat.count_nth_of_infinite hinf]
      simp
    · obtain ⟨n, rfl⟩ := ν.surjective x
      have hex := tst_ex (c := c) (fun p => ⟨f p, (hev _ _).mpr rfl⟩) b n
      have h0 : Nat.find hex ≠ 0 := fun h => tst_zero c b n (h ▸ Nat.find_spec hex)
      have hl : Low c b (Nat.pair n (Nat.find hex)) := by
        simp only [Low, Nat.unpair_pair]
        refine ⟨Nat.find_spec hex, Nat.find_min hex (by omega), ?_⟩
        rw [hsome (Nat.find_spec hex b (by omega)).1, hfp, hb, if_neg hx]
      exact ⟨_, by rw [hFl _ hl, Nat.unpair_pair]⟩
  · have hU1 : Primrec fun p : ℕ × ℕ => p.1.unpair := Primrec.unpair.comp Primrec.fst
    have hU2 : Primrec fun p : ℕ × ℕ => p.2.unpair := Primrec.unpair.comp Primrec.snd
    have hL := low_prim c b
    have hp : PrimrecRel fun s s' : ℕ =>
        (Low c b s ∧ Low c b s' ∧ evaln (s.unpair.2 + s'.unpair.2) c
          (Nat.pair s.unpair.1 s'.unpair.1) = some 1) ∨
        (Low c b s ∧ ¬ Low c b s') ∨ (¬ Low c b s ∧ ¬ Low c b s' ∧ s ≤ s') := by
      refine ((hL.comp Primrec.fst).and ((hL.comp Primrec.snd).and ?_)).or
        (((hL.comp Primrec.fst).and (hL.comp Primrec.snd).not).or
          ((hL.comp Primrec.fst).not.and ((hL.comp Primrec.snd).not.and Primrec.nat_le)))
      exact Primrec.eq.comp (primrec_evaln.comp (((Primrec.nat_add.comp (Primrec.snd.comp hU1)
        (Primrec.snd.comp hU2)).pair (Primrec.const c)).pair
        (Primrec₂.natPair.comp (Primrec.fst.comp hU1) (Primrec.fst.comp hU2))))
        (Primrec.const (some 1))
    refine hp.of_eq fun s s' => ?_
    by_cases hl : Low c b s <;> by_cases hl' : Low c b s'
    · have h1 : evaln (s.unpair.2 + s'.unpair.2) c (Nat.pair s.unpair.1 s'.unpair.1)
          = some (f (Nat.pair s.unpair.1 s'.unpair.1)) := by
        apply hsome
        rcases le_total s.unpair.1 s'.unpair.1 with h | h
        · exact (tst_mono (Nat.le_add_left _ _) hl'.1 _ (by omega)).1
        · exact (tst_mono (Nat.le_add_right _ _) hl.1 _ (by omega)).2
      rw [h1, hfp, hFl s hl, hFl s' hl']
      by_cases h2 : ν s.unpair.1 ≤ ν s'.unpair.1 <;> simp [hl, hl', h2]
    · have : F s ≤ F s' := by
        rw [hFl s hl]
        exact ((ht _ _).resolve_left (hlow s hl)).trans (hhigh s' hl')
      simp [hl, hl', this]
    · have : ¬ F s ≤ F s' := by
        rw [hFl s' hl']
        exact fun h => hlow s' hl' ((hhigh s hl).trans h)
      simp [hl, hl', this]
    · simp [hl, hl', hcnt s s' hl hl']

end P2504

open P2504 OMA.S_arxiv_2504_16663_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16663_c2.main := by
  intro A _ ht h hA
  rcases h with ⟨a, ⟨g⟩⟩ | ⟨a, ⟨g⟩⟩
  · exact key ht a g hA
  · obtain ⟨ν, h1, h2⟩ := hA
    have hd : HasComputableCopy Aᵒᵈ := ⟨ν.trans OrderDual.toDual, h2, h1⟩
    have g' : Set.Ici (OrderDual.toDual a) ≃o ℕ :=
      { toFun := fun x => OrderDual.ofDual (g ⟨OrderDual.ofDual x.1, x.2⟩)
        invFun := fun n => ⟨OrderDual.toDual (g.symm (OrderDual.toDual n)).1,
          (g.symm (OrderDual.toDual n)).2⟩
        left_inv := fun x => by simp; rfl
        right_inv := fun n => by simp
        map_rel_iff' := by
          intro x y
          exact g.le_iff_le (x := ⟨OrderDual.ofDual y.1, y.2⟩) (y := ⟨OrderDual.ofDual x.1, x.2⟩) }
    obtain ⟨μ, h3, h4⟩ := key (A := Aᵒᵈ) (fun x y => (ht (OrderDual.ofDual y) (OrderDual.ofDual x)))
      (OrderDual.toDual a) g' hd
    exact ⟨μ.trans OrderDual.ofDual, h4, h3⟩

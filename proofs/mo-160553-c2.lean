import OMAStatements.S_mo_160553_c2
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Choose

open OMA.S_mo_160553_c2

private def thin (k : ℕ) (f : RealCode) : ℕ → ℕ
  | 0 => if 0 < k then 0 else f 0 + 1
  | i+1 => if i+1 < k then i+1 else thin k f i + f (i+1) + 1

private lemma early (k : ℕ) (f : RealCode) (i : ℕ) (h : i < k) :
    thin k f i = i := by cases i <;> simp [thin, h]

private lemma growing (k : ℕ) (f : RealCode) : StrictMono (thin k f) := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases h : i+1 < k
  · rw [early _ _ _ h, early k f i (by omega)]
    exact Nat.lt_succ_self i
  · simp only [thin, if_neg h]
    omega

private lemma lower {u : RealCode} (hu : StrictMono u) (i : ℕ) : i ≤ u i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hu (Nat.lt_succ_self i)))

theorem OMA.solution : type_of% @OMA.S_mo_160553_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n p
    refine ⟨⟨max (n+1) p.k, p.x, p.inc⟩,
      ⟨le_max_right _ _, fun _ _ => rfl, fun i _ => ⟨i, le_rfl, rfl⟩⟩, ?_⟩
    exact lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)
  · intro f p
    refine ⟨⟨p.k, p.x ∘ thin p.k f, p.inc.comp (growing p.k f)⟩,
      ⟨le_rfl, fun i hi => congrArg p.x (early p.k f i hi),
       fun i _ => ⟨_, lower (growing p.k f) i, rfl⟩⟩, ?_⟩
    intro i hi
    apply lt_of_lt_of_le _ (lower p.inc (thin p.k f i))
    change p.k ≤ i at hi
    cases i <;> rw [thin, if_neg (not_lt.mpr hi)] <;> omega
  · intro G F hd hl hs
    choose P hP hp using hl
    let r := fun i => (P i).x i
    have hr : branch G r := by
      intro p h i hi
      obtain ⟨t, _, ht, ht'⟩ := hd (P i) (hP i) p h
      exact (ht.2.1 i (hp i)).symm.trans (ht'.2.1 i hi)
    have great (u : RealCode) (hu : branch G u) (f : RealCode) (hf : f ∈ F) :
        ∃ N, ∀ i ≥ N, f i < u i := by
      obtain ⟨p, hg, hsparse⟩ := hs f hf
      refine ⟨p.k, ?_⟩
      intro i hi
      obtain ⟨t, ht, ht1, ht2⟩ := hd p hg (P i) (hP i)
      obtain ⟨j, hj, hj'⟩ := ht1.2.2 i hi
      rw [hu t ht i (lt_of_lt_of_le (hp i) ht2.1), hj']
      exact lt_of_lt_of_le (hsparse i hi) (p.inc.monotone hj)
    refine ⟨⟨r, hr, fun u hu => funext fun i => hu (P i) (hP i) i (hp i)⟩,
      fun u hu => ⟨?_, great u hu⟩, ?_⟩
    · intro i j hij
      rw [hu (P j) (hP j) i (hij.trans (hp j)), hu (P j) (hP j) j (hp j)]
      exact (P j).inc hij
    · intro hdom
      obtain ⟨f, hf, m, hm⟩ := hdom r
      obtain ⟨n, hn⟩ := great r hr f hf
      exact (hn _ (le_max_right m n)).not_ge (hm _ (le_max_left m n))

import OMAStatements.S_mo_469975_c2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open OMA.S_mo_469975_c2

private theorem count (q a k X : ℕ) (h : terms q a (3*k) X) :
    k^2 ≤ (triples q a X).card := by
  obtain ⟨p,d,hd,hpd⟩ := h
  let f : ℕ → ℕ := fun i => p+i*d
  have lt : ∀ {i j}, i < j → f i < f j := by
    intro i j h
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hd) p
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact ((lt h).ne e).elim
    · exact h
    · exact ((lt h).ne e.symm).elim
  have mem : ∀ i, i < 3*k → f i ∈
      (Finset.range (X+1)).filter (fun x => x.Prime ∧ x%q = a) := by
    intro i hi
    obtain ⟨hp,hx,he⟩ := hpd i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hx), hp, he⟩
  let g : ℕ × ℕ → ℕ × ℕ × ℕ :=
    fun u => (f u.1, f (u.1+u.2+1), f (u.1+2*(u.2+1)))
  have hh : ((Finset.range k) ×ˢ (Finset.range k)).card ≤ (triples q a X).card := by
    apply Finset.card_le_card_of_injOn g
    · rintro ⟨i,j⟩ hij
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      dsimp at hi' hj'
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem i (by omega),
        Finset.mem_product.mpr ⟨mem (i+j+1) (by omega),mem (i+2*(j+1)) (by omega)⟩⟩,
        lt (show i < i+j+1 by omega), lt (show i+j+1 < i+2*(j+1) by omega), ?_⟩
      dsimp [g,f]
      ring
    · rintro ⟨i,j⟩ _ ⟨l,m⟩ _ e
      have e₁ : i = l := inj (congrArg Prod.fst e)
      have e₂ : i+j+1 = l+m+1 := inj (congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) e)
      exact Prod.ext e₁ (show j = m by omega)
  simpa [Finset.card_product, pow_two] using hh

theorem OMA.solution : type_of% @OMA.S_mo_469975_c2.main := by
  refine ⟨count, ?_⟩
  intro F hf
  have aux : ∀ X, threshold F (bound F X) ≤ X := by
    intro X
    unfold bound
    apply Nat.findGreatest_spec (P := fun k => threshold F k ≤ X) (Nat.zero_le X)
    simp [threshold]
  refine ⟨?_, ?_, ?_⟩
  · intro K
    refine ⟨max K (threshold F K), ?_⟩
    intro X hX
    exact Nat.le_findGreatest ((max_le_iff.mp hX).1) ((max_le_iff.mp hX).2)
  · intro X Y h
    have le : bound F X ≤ X := Nat.findGreatest_le _
    exact Nat.le_findGreatest (le.trans h) ((aux X).trans h)
  · intro X q a hq hq' ha hc
    let k := bound F X
    have hk : 0 < k := lt_of_lt_of_le hq hq'
    have hle : F q a (3*k) ≤ X := by
      apply le_trans _ (aux X)
      apply le_trans _ (Finset.single_le_sum (f:=fun r => ∑ b ∈ Finset.range r, F r b (3*k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hq')))
      exact Finset.single_le_sum (f:=fun b => F q b (3*k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ha)
    apply count
    obtain ⟨p,d,hd,hpd⟩ := hf q a (3*k) hq ha hc (by omega)
    refine ⟨p,d,hd,?_⟩
    intro i hi
    obtain ⟨hp,hx,he⟩ := hpd i hi
    exact ⟨hp, hx.trans hle, he⟩

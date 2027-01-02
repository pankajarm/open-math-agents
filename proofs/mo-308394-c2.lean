import OMAStatements.S_mo_308394_c2
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Data.Rat.Lemmas

open OMA.S_mo_308394_c2 TensorProduct

private lemma rationalZero (A : Type) [AddCommGroup A] [Finite A]
    (x : TensorProduct ℤ A ℚ) : x = 0 := by
  let := Fintype.ofFinite A
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | add a b ha hb => rw [ha,hb,zero_add]
  | tmul a b =>
    have hn : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    have h : Fintype.card A • (b / Fintype.card A) = b := by
      rw [nsmul_eq_mul,mul_div_cancel₀ _ hn]
    calc
      _ = a ⊗ₜ[ℤ] (Fintype.card A • (b / Fintype.card A)) := by rw [h]
      _ = 0 := by rw [← TensorProduct.smul_tmul,card_nsmul_eq_zero,TensorProduct.zero_tmul]

private lemma noBoundary {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Finite A] (hB : torsionFree B) (f : A →+ B) : f = 0 := by
  let := Fintype.ofFinite A
  ext a
  apply hB (f a) (Fintype.card A) Fintype.card_pos
  rw [← map_nsmul,card_nsmul_eq_zero,map_zero]

private lemma freeMiddle {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (e : g.ker = f.range)
    (a : torsionFree A) (c : torsionFree C) : torsionFree B := by
  intro b n hn h
  have hb : b ∈ g.ker := by
    apply AddMonoidHom.mem_ker.mpr
    apply c _ n hn
    rw [← map_nsmul,h,map_zero]
  rw [e] at hb
  obtain ⟨u,rfl⟩ := hb
  have hu := a u n hn (hf (by rw [map_nsmul,h,map_zero]))
  rw [hu,map_zero]

private lemma middleCard {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (e : g.ker = f.range)
    (hg : Function.Surjective g) : Nat.card B = Nat.card C * Nat.card A := by
  have h := g.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv,
      e,← Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_308394_c2.main := by
  intro q N hq G P _ _ T h₀ he ho
  have pos (k : ℕ) : q^(k+1)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hq (by omega))
  have step (m : ℕ) (hm : m ≤ N) :
      torsionFree (G m 0) ∧ (∀ k, Subsingleton (G m (2*k+2))) ∧
      ∀ k, Nat.card (G m (2*k+1)) = (q^(k+1)-1)^m := by
    induction m with
    | zero =>
      refine ⟨fun x _ _ _ => (T.empty 0).elim x 0,fun _ => T.empty _,fun k => ?_⟩
      rw [pow_zero,Nat.card_eq_one_iff_unique]
      exact ⟨T.empty _,inferInstance⟩
    | succ m ih =>
      have lt : m < N := hm
      obtain ⟨fr,ev,od⟩ := ih lt.le
      have bd : T.boundary m 0 = 0 := by
        have : Finite (P (2*0+1)) := Nat.finite_of_card_ne_zero (by rw [ho]; exact pos 0)
        exact noBoundary fr _
      have inj (i : ℕ) (hi : T.boundary m i = 0) : Function.Injective (T.push m i) :=
        (T.push m i).ker_eq_bot_iff.mp ((T.atClosed m lt i).trans
          (AddMonoidHom.range_eq_bot_iff.mpr hi))
      refine ⟨freeMiddle _ _ (inj 0 bd) (T.atTotal m lt 0) fr h₀,?_,?_⟩
      · intro k
        have ez (x : G (m+1) (2*k+2)) : x = 0 := by
          have h : x ∈ (T.res m (2*k+2)).ker :=
            AddMonoidHom.mem_ker.mpr ((he k).elim _ _)
          rw [T.atTotal m lt] at h
          obtain ⟨u,rfl⟩ := h
          rw [(ev k).elim u 0,map_zero]
        exact ⟨fun a b => (ez a).trans (ez b).symm⟩
      · intro k
        have hz : T.boundary m (2*k+1) = 0 := by
          ext x
          rw [(he k).elim x 0,map_zero]
          rfl
        have hb : T.boundary m (2*k) = 0 := by
          cases k with
          | zero => exact bd
          | succ k =>
            rw [Nat.mul_succ]
            ext
            exact (ev k).elim _ _
        have sur : Function.Surjective (T.res m (2*k+1)) :=
          AddMonoidHom.range_eq_top.mp ((T.atCell m lt (2*k)).symm.trans
            (AddMonoidHom.ker_eq_top_iff.mpr hb))
        rw [middleCard _ _ (inj _ hz) (T.atTotal m lt _) sur,ho,od,pow_succ' _ m]
  obtain ⟨a,b,c⟩ := step N le_rfl
  refine ⟨a,b,c,?_⟩
  intro i hi
  have : Finite (G N i) := by
    rcases Nat.even_or_odd i with ⟨k,hk⟩|⟨k,hk⟩
    · cases k with
      | zero => omega
      | succ k =>
        rw [show i = 2*k+2 by omega]
        have := b k
        infer_instance
    · rw [hk]
      exact Nat.finite_of_card_ne_zero (by rw [c]; exact pow_ne_zero _ (pos k))
  exact rationalZero _

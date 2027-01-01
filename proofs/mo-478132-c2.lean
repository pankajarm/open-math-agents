import OMAStatements.S_mo_478132_c2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_478132_c2

theorem OMA.solution : type_of% @OMA.S_mo_478132_c2.main := by
  classical
  intro d
  have bounds (P : Presentation d) (v : Fin d → ℤ) (hv : v ∈ P.val) (i : Fin d) :
      0 ≤ v i + 3*(d:ℤ) ∧ v i + 3*(d:ℤ) ≤ 1 + 3*(d:ℤ)*d := by
    obtain ⟨_,hc,ht,hs,ha⟩ := P.property
    have low : 1 - 3 * (d:ℤ) ≤ height v := by
      have h := (P.val.erase v).sum_le_card_nsmul height 1
        (fun w hw => hs w (Finset.mem_of_mem_erase hw))
      rw [Finset.card_erase_of_mem hv, nsmul_eq_mul, mul_one] at h
      have eq := P.val.sum_erase_add height hv
      change (P.val.erase v).sum height + height v = ∑ w ∈ P.val, height w at eq
      have hp := Finset.card_pos.mpr (show P.val.Nonempty from ⟨v,hv⟩)
      omega
    have nn (j : Fin d) : 0 ≤ v j + 3*(d:ℤ) := by
      obtain ⟨m, hm, h⟩ := ha j
      by_cases hn : v j ≤ 0
      · have le := mul_le_mul_of_nonpos_right hm hn
        rw [one_mul] at le
        linarith [h v hv]
      · omega
    refine ⟨nn i, ?_⟩
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => v j + 3*(d:ℤ)) (fun j _ => nn j) (Finset.mem_univ i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h
    have hv1 := hs v hv
    unfold height at hv1
    linarith
  refine ⟨bounds, ?_⟩
  have enums (P : Presentation d) : ∃ e : Fin (3*d) → P.val, Function.Surjective e := by
    have : Nonempty P.val := P.property.1.to_subtype
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
      (α := P.val) (β := Fin (3*d)) (by simpa using P.property.2.1)
    exact ⟨Function.invFun j, Function.invFun_surjective j.injective⟩
  let e := fun P => (enums P).choose
  let enc : Presentation d → Fin (3*d) → Fin d → Fin (3*d*d+2) :=
    fun P k i => ⟨((e P k).val i + 3*(d:ℤ)).toNat, by
      have h := (bounds P _ (e P k).property i).2
      have he : ((3*d*d+2 : ℕ) : ℤ) = 3*(d:ℤ)*d+2 := by push_cast; rfl
      omega⟩
  have inj : Function.Injective enc := by
    intro P Q heq
    have same (k : Fin (3*d)) : (e P k).val = (e Q k).val := by
      funext i
      have hh : ((e P k).val i + 3*(d:ℤ)).toNat = ((e Q k).val i + 3*(d:ℤ)).toNat :=
        congrArg Fin.val (congrFun (congrFun heq k) i)
      have := (bounds P _ (e P k).property i).1
      have := (bounds Q _ (e Q k).property i).1
      omega
    apply Subtype.ext
    ext v
    constructor
    · intro hv
      obtain ⟨k,hk⟩ := (enums P).choose_spec ⟨v,hv⟩
      have h : (e P k).val = v := congrArg Subtype.val hk
      rw [← h, same]
      exact (e Q k).property
    · intro hv
      obtain ⟨k,hk⟩ := (enums Q).choose_spec ⟨v,hv⟩
      have h : (e Q k).val = v := congrArg Subtype.val hk
      rw [← h, ← same]
      exact (e P k).property
  refine ⟨Finite.of_injective enc inj, ?_⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
    Nat.card_le_card_of_injective enc inj

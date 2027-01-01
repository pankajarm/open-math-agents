import OMAStatements.S_mo_513073_c2
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Ring

open OMA.S_mo_513073_c2

theorem OMA.solution : type_of% @OMA.S_mo_513073_c2.main := by
  classical
  intro K V _ _ _ _ ψ N T prim iden law scale cusp
  have q : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have transport (a : K) (ha : a ≠ 0) (v : V) : T a (P ψ N a v) = P ψ N 1 (T a v) := by
    rw [P,map_smul,map_sum,P]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulRight₀ a ha)
    intro x
    change T a _ = ψ ((x*a)*(-1)) • N (x*a) (T a v)
    rw [map_smul,scale a ha,mul_neg_one,mul_neg]
  have generic (v : V) (y : K) : N y (P ψ N 1 v) = ψ y • P ψ N 1 v := by
    rw [P,map_smul,map_sum,smul_comm (ψ y)]
    congr 1
    rw [Finset.smul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft y)
    intro x
    change N y _ = ψ y • ψ ((y+x)*(-1)) • N (y+x) v
    rw [map_smul,law,smul_smul,← AddChar.map_add_eq_mul]
    rw [show y + (y+x)*(-1) = x*(-1) by ring]
  have total (v : V) : (∑ a, P ψ N a v) = v := by
    unfold P
    rw [← Finset.smul_sum,Finset.sum_comm]
    have collapse (x : K) : (∑ a, ψ (x * -a) • N x v) =
        (if x = 0 then (Fintype.card K : ℂ) else 0) • N x v := by
      rw [← Finset.sum_smul]
      simp_rw [show ∀ a : K, x * -a = a * -x from fun a => by ring,
        AddChar.sum_mulShift (-x) prim,neg_eq_zero]
      split <;> simp
    simp_rw [collapse,ite_smul,zero_smul]
    rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ 0),iden,inv_smul_smul₀ q]
  have zero (v : V) : P ψ N 0 v = 0 := by simp [P,cusp]
  have reconstruct (v : V) : recover T (data ψ N T v) = v := by
    refine Eq.trans ?_ (total v)
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a = 0
    · simp [data,ha,zero]
    rw [data,if_neg ha,← transport a ha,LinearEquiv.symm_apply_apply]
  have isolate (a b : K) (v : V) (h : ∀ x, N x v = ψ (x*b) • v) :
      P ψ N a v = if b = a then v else 0 := by
    unfold P
    simp_rw [h,smul_smul,← AddChar.map_add_eq_mul,
      show ∀ x : K, x * -a + x*b = x*(b-a) from fun x => by ring]
    rw [← Finset.sum_smul,AddChar.sum_mulShift _ prim,sub_eq_zero]
    split
    · exact inv_smul_smul₀ q v
    · simp
  refine ⟨transport,reconstruct,?_⟩
  intro w
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨by simp [data],?_⟩
    intro a x
    by_cases h : a = 0
    · simp [data,h]
    · rw [data,if_neg h,generic]
  rintro ⟨hz,hw⟩
  let u (b : K) := (T b).symm (w b)
  have eigen (b x : K) : N x (u b) = ψ (x*b) • u b := by
    by_cases hb : b = 0
    · simp [u,hb,hz]
    apply (T b).injective
    rw [scale b hb,map_smul]
    simp only [u,LinearEquiv.apply_symm_apply,hw]
  have project (a : K) : P ψ N a (recover T w) = u a := by
    have expand : P ψ N a (recover T w) = ∑ b, P ψ N a (u b) := by
      change P ψ N a (∑ b, u b) = _
      simp only [P,map_sum,Finset.smul_sum]
      rw [Finset.sum_comm]
    rw [expand]
    simp_rw [fun b => isolate a b _ (eigen b)]
    simp
  refine ⟨recover T w,?_⟩
  funext a
  by_cases ha : a = 0
  · simp [data,ha,hz]
  rw [data,if_neg ha,← transport a ha,project]
  exact (T a).apply_symm_apply _

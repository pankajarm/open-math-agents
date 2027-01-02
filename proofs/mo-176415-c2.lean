import OMAStatements.S_mo_176415_c2
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open OMA.S_mo_176415_c2

private theorem ann (S : Finset ℕ) (n : ℕ) (x : residues S n) :
    factor S n • x = 0 := by
  funext p
  let f := fun q => cyclicOrder q n
  have h : f p * ∏ q ∈ S.erase p.val, f q = factor S n :=
    Finset.mul_prod_erase S f p.property
  change factor S n • x p = 0
  rw [← h,nsmul_eq_mul,Nat.cast_mul]
  change ((cyclicOrder p n : ZMod (cyclicOrder p n)) * _) * _ = _
  rw [ZMod.natCast_self,zero_mul,zero_mul]

theorem OMA.solution : type_of% @OMA.S_mo_176415_c2.main := by
  intro A B _ _ S n _ hp i r δ hi hd
  have pos (k : ℕ) : 0 < factor S k := by
    apply Finset.prod_pos
    intro p hm
    unfold cyclicOrder
    split
    · exact Nat.zero_lt_one
    · have gt := one_lt_pow₀ (hp p hm).one_lt (Nat.succ_ne_zero (k/2))
      exact Nat.sub_pos_of_lt gt
  have ker (a : A) (ha : r a = 0) : factor S n • a = 0 := by
    obtain ⟨u,rfl⟩ := (hi a).mp ha
    rw [← map_nsmul,ann,map_zero]
  have lift (b : B) : ∃ a, r a = factor S (n-1) • b := by
    apply (hd _).mp
    rw [map_nsmul,ann]
  have detect (a : A) : tors (r a) ↔ tors a := by
    constructor
    · rintro ⟨m,hm,he⟩
      refine ⟨factor S n * m,Nat.mul_pos (pos _) hm,?_⟩
      rw [mul_smul]
      exact ker _ (by rw [map_nsmul,he])
    · rintro ⟨m,hm,he⟩
      exact ⟨m,hm,by rw [← map_nsmul,he,map_zero]⟩
  refine ⟨pos _,pos _,ker,lift,detect,?_⟩
  intro ψ φ he w
  have eq (a : A) : weight ψ w a ↔ weight φ w (r a) := by
    unfold weight
    apply forall_congr'
    intro k
    have h := detect (ψ k a - k^w • a)
    rw [map_sub,he,map_nsmul] at h
    exact imp_congr_right (fun _ => h.symm)
  refine ⟨eq,?_⟩
  intro b hb
  obtain ⟨a,ha⟩ := lift b
  refine ⟨a,(eq a).mpr ?_,ha⟩
  rw [ha]
  intro k hk
  obtain ⟨m,hm,hz⟩ := hb k hk
  let d := factor S (n-1)
  refine ⟨m,hm,?_⟩
  rw [map_nsmul,smul_comm (k^w) d,← smul_sub,smul_comm m d,hz,smul_zero]

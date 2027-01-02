import OMAStatements.S_mo_433846_c2
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_433846_c2

private theorem normalForms (M : Mat) :
    preserves M ↔ ∃! p : Bool × ℤ, M = normal p.1 p.2 := by
  constructor
  · rcases M with ⟨a,b,c,d⟩
    simp only [preserves]
    rintro ⟨h,rfl,rfl|rfl⟩
    · simp at h
      subst d
      refine ⟨(false,b),rfl,?_⟩
      rintro ⟨e,n⟩ he
      cases e <;> simp [normal] at he ⊢ <;> omega
    · simp at h
      have hd : d = -1 := by omega
      subst d
      refine ⟨(true,-b),by simp [normal],?_⟩
      rintro ⟨e,n⟩ he
      cases e <;> simp [normal] at he ⊢ <;> omega
  rintro ⟨⟨e,n⟩,rfl,_⟩
  cases e <;> norm_num [normal,preserves]

private theorem powers {G : Type} [Group G] {t s : G} {f : Bool → ℤ → G}
    (hf : extendsPair t s f) (n : ℤ) : f false n = t^n := by
  obtain ⟨h0,h1,_,h⟩ := hf
  induction n using Int.induction_on with
  | zero => simpa using h0
  | succ i ih =>
    exact (h false false i 1).trans (by rw [ih,h1,zpow_add,zpow_one])
  | pred i ih =>
    apply mul_right_cancel (b := t)
    have z := h false false (-(i:ℤ)-1) 1
    simp [h1] at z
    rw [← z,ih,← zpow_add_one,sub_add_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_433846_c2.main := by
  refine ⟨normalForms,?_,?_⟩
  · intro e d m n
    cases e <;> cases d <;> simp [product,normal] <;> ring
  intro G _ t s
  constructor
  · rintro ⟨f,⟨h0,ht,hs,h⟩,_⟩
    constructor
    · simpa [hs,h0] using (h true true 0 0).symm
    · simpa [hs,ht] using (h true false 0 1).symm.trans
        (by simpa [ht,hs] using h false true 1 0)
  rintro ⟨hs,ht⟩
  let φ : Bool → ℤ → G := fun e n => if e then s*t^n else t^n
  refine ⟨φ,⟨by simp [φ],by simp [φ],by simp [φ],?_⟩,?_⟩
  · intro e d m n
    have hc : t^m * s = s * t^m := (Commute.zpow_right (show Commute s t from ht) m).eq.symm
    cases e <;> cases d <;> simp [φ,zpow_add,← mul_assoc,hc]
    rw [mul_assoc s _ s,hc,← mul_assoc,hs,one_mul]
  intro f hf
  funext e n
  cases e
  · exact powers hf n
  · simpa [φ,hf.2.2.1,powers hf] using hf.2.2.2 true false 0 n

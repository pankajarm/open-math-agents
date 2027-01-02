import OMAStatements.S_mo_118156_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Int

open OMA.S_mo_118156_c2

private theorem normMul (x y : E) : norm (mul x y) = norm x * norm y := by
  simp only [norm,mul]
  ring

private theorem normBar (x : E) : norm (bar x) = norm x := by
  simp only [norm,bar]
  ring

private theorem normZero (x : E) (h : norm x = 0) : x = z := by
  unfold norm at h
  have hx : x.1^2 = 0 := by
    nlinarith [sq_nonneg (x.1-2*x.2),sq_nonneg x.1]
  have hy : x.2^2 = 0 := by
    nlinarith [sq_nonneg (x.2-2*x.1),sq_nonneg x.2]
  exact Prod.ext (by change x.1 = 0; nlinarith) (by change x.2 = 0; nlinarith)

private theorem unitLaw (x : E) : norm x = 1 ↔ x ∈ units := by
  obtain ⟨a,b⟩ := x
  constructor
  · intro h
    change a^2-a*b+b^2 = 1 at h
    have ha : a^2 ≤ 1 := by
      have h1 : 3*a^2 ≤ 4 := by nlinarith [sq_nonneg (a-2*b)]
      omega
    have hb : b^2 ≤ 1 := by
      have h2 : 3*b^2 ≤ 4 := by nlinarith [sq_nonneg (b-2*a)]
      omega
    have bounds (t : Int) (e : t^2 ≤ 1) : t = -1 ∨ t = 0 ∨ t = 1 := by
      have lo : -1 ≤ t := by nlinarith [sq_nonneg (t+1)]
      have hi : t ≤ 1 := by nlinarith [sq_nonneg (t-1)]
      omega
    rcases bounds a ha with rfl|rfl|rfl <;>
      rcases bounds b hb with rfl|rfl|rfl <;> (revert h; decide)
  · intro h
    simp only [units,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h <;> rw [h] <;> decide

private theorem inverseUnique (x y : E) (h : norm x = 1) (e : mul x y = one) :
    y = bar x := by
  have eq : mul (bar x) (mul x y) = (norm x*y.1,norm x*y.2) := by
    apply Prod.ext <;> simp only [mul,bar,norm] <;> ring
  rw [e,h] at eq
  simpa [one,mul] using eq.symm

private theorem diagValid (n : Int) (x : E) (hx : norm x = 1) :
    belongs n (diag x) := by
  constructor
  · have det : mul x (bar x) = (norm x,0) := by
      apply Prod.ext <;> simp only [mul,bar,norm] <;> ring
    change mul x (bar x) = add one (mul z z)
    rw [det,hx]
    rfl
  · intro a b
    have e (s t : E) : add s (mul z t) = s := by simp [z,mul,add]
    have g (s t : E) : add (mul z t) s = s := by simp [z,mul,add]
    simp only [diag,e,g,normMul,normBar,hx,one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_118156_c2.main := by
  intro n hn
  constructor
  · rintro ⟨a,b,c,d⟩
    constructor
    · rintro ⟨⟨det,h⟩,hc⟩
      change c = z at hc
      subst c
      have ha : norm a = 1 := by
        have e := h one z
        simpa [mul,add,norm,one,z] using e
      have ed : d = bar a := by
        apply inverseUnique a d ha
        simpa [add,mul,z,one] using det
      subst d
      have hb : norm b = 0 := by
        have e := h z one
        have he : norm b - n*norm (bar a) = 0-n*1 := by
          simpa [mul,add,norm,one,z] using e
        rw [normBar,ha] at he
        omega
      exact ⟨a,(unitLaw _).mp ha,by rw [normZero b hb]; rfl⟩
    · rintro ⟨u,hu,h⟩
      rw [h]
      exact ⟨diagValid n u ((unitLaw _).mpr hu),rfl⟩
  · refine ⟨diagValid n _ (by decide),by decide,?_⟩
    intro v
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [act,diag,bar,mul,z,add] <;> ring

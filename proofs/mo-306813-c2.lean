import OMAStatements.S_mo_306813_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_306813_c2

theorem OMA.solution : type_of% @OMA.S_mo_306813_c2.main := by
  intro M _ _ T tr sym nn cs f iso
  constructor
  · intro h n x y ξ η ε he
    let z := fun i => ξ i * y i * star (η i)
    let q := fun i => T (z i * star (z i))
    have hp (i) : 0 < q i + 1 := by
      unfold q
      linarith [nn (z i)]
    obtain ⟨u,hu,a⟩ := h n x (fun i => ε i ^ 2 / (q i + 1))
      (fun i => div_pos (pow_pos (he i) _) (hp i))
    refine ⟨u,hu,?_⟩
    intro i
    let b := Ad u (x i) - f (x i)
    have lt : T (b * star b) * (q i + 1) < ε i ^ 2 :=
      (lt_div_iff₀ (hp i)).mp (a i)
    have eq (g : M → M) :
        coef T g (x i) (y i) (ξ i) (η i) = T (g (x i) * z i) := by
      unfold coef z
      rw [tr (star (η i))]
      simp only [mul_assoc]
    rw [eq,eq,← map_sub,← sub_mul]
    have le : T (b * z i)^2 ≤ T (b * star b) * q i := cs b (z i)
    have ls : T (b * z i)^2 < ε i ^ 2 := by linarith [nn b]
    change |T (b * z i)| < ε i
    exact abs_lt.mpr ⟨by nlinarith [he i],by nlinarith [he i]⟩
  intro h n x δ hd
  obtain ⟨u,hu,a⟩ := h n x (fun i => star (f (x i))) (fun _ => 1)
    (fun _ => 1) (fun i => δ i / 2) (fun i => half_pos (hd i))
  refine ⟨u,hu,?_⟩
  intro i
  let b := Ad u (x i)
  let c := f (x i)
  have e : T (b * star b) = T (c * star c) := by
    unfold c
    rw [iso]
    unfold b Ad
    simp only [star_mul,star_star]
    rw [show u * x i * star u * (u * (star (x i) * star u)) =
        u * (x i * (star u * u) * star (x i) * star u) by simp only [mul_assoc]]
    rw [hu.2,mul_one,tr u,mul_assoc (x i * star (x i)),hu.2,mul_one]
  have e' : T (c * star b) = T (b * star c) := by
    rw [← sym (c * star b),star_mul,star_star]
  have h : |T (b * star c) - T (c * star c)| < δ i / 2 := by
    simpa [coef,b,c] using a i
  change T ((b-c) * star (b-c)) < δ i
  rw [star_sub,sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub]
  linarith [(abs_lt.mp h).1]

import OMAStatements.S_arxiv_1803_01377_c2
import Mathlib

namespace C2Proof_1803_01377

theorem cube2 : ∀ f : Fin 2 → Fin 2, f ∘ f ∘ f = f := by decide

theorem no_cube_root {X : Type} (x y z : X) (hxy : x ≠ y) (hyz : y ≠ z) (_hxz : x ≠ z)
    (g : X → X) (c : X → X) (hcx : c x = y) (hcy : c y = z) (hcz : c z = x)
    (hc : ∀ w, w ≠ x → w ≠ y → w ≠ z → c w = w)
    (hg : ∀ w, g (g (g w)) = c w) : False := by
  have comm : ∀ w, g (c w) = c (g w) := by
    intro w; rw [← hg w, hg (g w)]
  have gxT : g x = x ∨ g x = y ∨ g x = z := by
    by_contra hT
    simp only [not_or] at hT
    obtain ⟨h1, h2, h3⟩ := hT
    have e1 : g y = g x := by rw [← hcx, comm, hc _ h1 h2 h3]
    have : c y = c x := by rw [← hg y, ← hg x, e1]
    rw [hcx, hcy] at this
    exact hyz this.symm
  rcases gxT with h | h | h
  · have := hg x
    rw [h, h, h, hcx] at this
    exact hxy this
  · have gy : g y = z := by rw [← hcx, comm, h, hcy]
    have gz : g z = x := by rw [← hcy, comm, gy, hcz]
    have := hg x
    rw [h, gy, gz, hcx] at this
    exact hxy this
  · have gy : g y = x := by rw [← hcx, comm, h, hcz]
    have gz : g z = y := by rw [← hcy, comm, gy, hcx]
    have := hg x
    rw [h, gz, gy, hcx] at this
    exact hxy this

end C2Proof_1803_01377

open OMA.S_arxiv_1803_01377_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01377_c2.main := by
  constructor
  · intro values
    refine ⟨FreeSemigroup.lift values, fun n => ?_⟩
    simp only [cubes, map_mul, FreeSemigroup.lift_of]
    exact C2Proof_1803_01377.cube2 (values n)
  · intro X x y z hxy hyz hxz h
    classical
    let c : X → X := fun w => if w = x then y else if w = y then z else if w = z then x else w
    obtain ⟨eval, he⟩ := h (fun _ => (c : Function.End X))
    have h0 := he 0
    simp only [cubes, map_mul] at h0
    refine C2Proof_1803_01377.no_cube_root x y z hxy hyz hxz (eval (FreeSemigroup.of 0)) c
      (by simp [c]) (by simp [c, hxy.symm]) (by simp [c, hxz.symm, hyz.symm])
      (fun w h1 h2 h3 => by simp [c, h1, h2, h3]) (fun w => ?_)
    exact congrFun h0 w

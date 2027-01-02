import OMAStatements.S_arxiv_2410_17129_c2
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Group

open OMA.S_arxiv_2410_17129_c2

set_option maxHeartbeats 1700000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17129_c2.main := by
  classical
  intro G V _ m a rel extn unique L R v w ev cover meet edges c hc cent
  have conjAlt (z : G) (n : ℕ) (x y : G) :
      alt n (z*x*z⁻¹) (z*y*z⁻¹) = z * alt n x y * z⁻¹ := by
    induction n generalizing x y with
    | zero => simp [alt]
    | succ n ih =>
      rw [alt,alt,ih]
      group
  have agree (f : G →* G) (S : Set V) (z : G)
      (hf : ∀ x ∈ S, f (a x) = z*a x*z⁻¹)
      (t : G) (ht : t ∈ Subgroup.closure (a '' S)) : f t = z*t*z⁻¹ := by
    induction ht using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      exact hf i hi
    | one => simp
    | mul x y _ _ hx hy =>
      rw [map_mul,hx,hy]
      group
    | inv x _ hx => rw [map_inv,hx]; group
  have build (z : G) (h : ∀ x ∈ L, x ∈ R → z * a x = a x * z) :
      ∃ f : G →* G, (∀ x ∈ L, f (a x) = a x) ∧
        (∀ x ∈ R, f (a x) = z * a x * z⁻¹) ∧ f c = c := by
    let b : V → G := fun x => if x ∈ L then a x else z * a x * z⁻¹
    have bl (x : V) (hx : x ∈ L) : b x = a x := if_pos hx
    have br (x : V) (hx : x ∈ R) : b x = z * a x * z⁻¹ := by
      by_cases hy : x ∈ L
      · rw [bl x hy,h x hy hx]
        group
      · exact if_neg hy
    have good : relations m b := by
      intro x y hm
      rcases edges x y hm with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · rw [bl x hx,bl y hy,rel x y hm]
      · rw [br x hx,br y hy,conjAlt,conjAlt,rel x y hm]
    obtain ⟨f,hf⟩ := extn b good
    have fl (x : V) (hx : x ∈ L) := (hf x).trans (bl x hx)
    refine ⟨f,fl,fun x hx => (hf x).trans (br x hx),?_⟩
    simpa using agree f L 1 (fun x hx => by simp [fl x hx]) c hc
  obtain ⟨f,fl,fr,fc⟩ := build c cent
  obtain ⟨j,jl,jr,jc⟩ := build c⁻¹ (by
    intro x hl hr
    calc
      c⁻¹ * a x = c⁻¹ * (a x * c) * c⁻¹ := by group
      _ = _ := by rw [← cent x hl hr]; group)
  have jf : j.comp f = MonoidHom.id G := by
    apply unique
    intro x
    change j (f (a x)) = a x
    rcases cover x with hl | hr
    · rw [fl x hl,jl x hl]
    · rw [fr x hr,map_mul,map_mul,map_inv,jc,jr x hr]
      group
  have fj : f.comp j = MonoidHom.id G := by
    apply unique
    intro x
    change f (j (a x)) = a x
    rcases cover x with hl | hr
    · rw [jl x hl,fl x hl]
    · rw [jr x hr,inv_inv,map_mul,map_mul,map_inv,fc,fr x hr]
      group
  let F : G ≃* G := {
    toFun := f
    invFun := j
    left_inv := fun x => DFunLike.congr_fun jf x
    right_inv := fun x => DFunLike.congr_fun fj x
    map_mul' := map_mul f }
  refine ⟨F,fl,fr,?_⟩
  intro S hs g
  rcases hs L R v w ev (fun x _ => cover x) (fun x _ => meet x)
      (fun x _ y _ => edges x y) with left | right
  · refine ⟨f g,?_⟩
    intro t ht
    have h := agree f S 1 (fun x hx => by simp [fl x (left hx)]) t ht
    change f (g*t*g⁻¹) = _
    simp [map_mul,show f t = t by simpa using h]
  · refine ⟨f g*c,?_⟩
    intro t ht
    change f (g*t*g⁻¹) = _
    rw [map_mul,map_mul,map_inv,agree f S c (fun x hx => fr x (right hx)) t ht]
    group

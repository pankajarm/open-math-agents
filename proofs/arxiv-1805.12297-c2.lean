import OMAStatements.S_arxiv_1805_12297_c2
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel

open OMA.S_arxiv_1805_12297_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12297_c2.main := by
  intro K E _ _ _ B A hsym hnd hiso v u hv
  obtain ⟨x,hx⟩ := hnd v hv.1
  have kill (w z : E) (hn : normal B A w z) (a : E) (ha : a ∈ A) :
      moment B w z a = 0 := by
    simp [moment, hn.2.2 a ha, hiso w hn.2.1 a ha]
  have criterion : normal B A v u ↔ v ∈ A ∧ ∀ a ∈ A, moment B v u a = 0 := by
    refine ⟨fun h => ⟨h.2.1, kill v u h⟩, ?_⟩
    rintro ⟨ha,hm⟩
    refine ⟨hv,ha,?_⟩
    intro a h
    have he := congrArg (fun y => B y x) (hm a h)
    simpa [moment, hiso v ha a h, hx] using he
  refine ⟨⟨fun h => ⟨h.2.1,v,u,h,rfl⟩, ?_⟩,criterion,?_,?_⟩
  · rintro ⟨ha,w,z,hn,hw⟩
    exact criterion.mpr ⟨ha, hw ▸ kill w z hn⟩
  · intro y
    have huv := hv.2.2
    have hvv := hv.2.1
    have hvu : B v u = 0 := (hsym v u).trans huv
    simp [moment, huv, hvv, hvu]
  · intro z
    constructor
    · intro h
      have he := congrFun h x
      simp only [moment, hx, one_smul] at he
      refine ⟨B z x - B u x, ?_⟩
      rw [sub_smul]
      calc
        z = (B z x • v) - (B z x • v - z) := by abel
        _ = _ := by rw [he]; abel
    · rintro ⟨c,rfl⟩
      funext y
      simp only [moment, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, add_smul, smul_add, smul_smul]
      rw [mul_comm c]
      abel

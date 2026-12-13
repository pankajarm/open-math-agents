import OMAStatements.S_mo_297841
import Mathlib
-- Credit: @pankajarm

namespace OMA.X198W5B

open OMA.S_mo_297841

def flipMap (f : ℕ → Bool) (u : List Bool) : List Bool :=
  u.mapIdx (fun i b => xor b (f i))

theorem flipMap_flipMap (f : ℕ → Bool) (u : List Bool) : flipMap f (flipMap f u) = u := by
  apply List.ext_getElem?
  intro i
  simp only [flipMap, List.getElem?_mapIdx]
  cases u[i]? <;> simp

theorem flipMap_prefix (f : ℕ → Bool) (u v : List Bool) (h : u <+: v) :
    flipMap f u <+: flipMap f v := by
  obtain ⟨w, rfl⟩ := h
  simp only [flipMap, List.mapIdx_append]
  exact List.prefix_append _ _

def flipEquiv (f : ℕ → Bool) : List Bool ≃ List Bool :=
  ⟨flipMap f, flipMap f, flipMap_flipMap f, flipMap_flipMap f⟩

def flipAut (f : ℕ → Bool) : BinaryTreeAut :=
  ⟨flipEquiv f, fun u v => ⟨flipMap_prefix f u v, fun h => by
    have := flipMap_prefix f _ _ h
    simpa [flipEquiv, flipMap_flipMap] using this⟩⟩

theorem flipAut_injective : Function.Injective flipAut := by
  intro f g h
  funext n
  have h1 : flipMap f (List.replicate (n+1) false) = flipMap g (List.replicate (n+1) false) := by
    have := congrArg (fun φ : BinaryTreeAut => φ.1 (List.replicate (n+1) false)) h
    simpa [flipAut, flipEquiv] using this
  have h2 := congrArg (fun l => l[n]?) h1
  simpa [flipMap, List.getElem?_mapIdx, List.getElem?_replicate] using h2

theorem not_countable_cantor : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hs (fun k => !(s k k))
  have := congrFun hn n
  cases h : s n n <;> simp [h] at this

end OMA.X198W5B

theorem OMA.solution : type_of% @OMA.S_mo_297841.main := by
  refine ⟨fun hc => OMA.X198W5B.not_countable_cantor
    (OMA.X198W5B.flipAut_injective.countable), OMA.X198W5B.flipAut,
    OMA.X198W5B.flipAut_injective, fun f u => OMA.X198W5B.flipMap_flipMap f u⟩

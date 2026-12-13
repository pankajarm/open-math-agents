import OMAStatements.S_mo_357052
import Mathlib
-- Credit: @pankajarm

namespace OMA.X357052

open OMA.S_mo_357052

theorem notin_aux {M : Type} {S : Set M} {x₀ : {m : M // m ∉ S}} {y : {m : M // m ∉ S}}
    (h : y ≠ x₀) : y.val ∉ insert x₀.val S := by
  intro hm
  rcases hm with hm | hm
  · exact h (Subtype.ext hm)
  · exact y.2 hm

def fwd (M : Type) [TopologicalSpace M] (S : Set M) (k : ℕ) (x₀ : {m : M // m ∉ S})
    (f : {f : Conf (k + 1) {m : M // m ∉ S} // f.val 0 = x₀}) :
    Conf k {m : M // m ∉ insert x₀.val S} :=
  ⟨fun i => ⟨(f.1.1 i.succ).1, notin_aux (by
      intro h; exact Fin.succ_ne_zero i (f.1.2 (h.trans f.2.symm)))⟩,
    by
      intro i j h
      have h1 : (f.1.1 i.succ).1 = (f.1.1 j.succ).1 := congrArg (fun z => z.1) h
      exact Fin.succ_injective _ (f.1.2 (Subtype.ext h1))⟩

def bwd (M : Type) [TopologicalSpace M] (S : Set M) (k : ℕ) (x₀ : {m : M // m ∉ S})
    (g : Conf k {m : M // m ∉ insert x₀.val S}) :
    {f : Conf (k + 1) {m : M // m ∉ S} // f.val 0 = x₀} :=
  ⟨⟨Fin.cons x₀ (fun i => ⟨(g.1 i).1, fun h => (g.1 i).2 (Set.mem_insert_of_mem _ h)⟩), by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      all_goals intro h
      · rfl
      · exfalso
        simp only [Fin.cons_zero, Fin.cons_succ] at h
        exact (g.1 j').2 (Or.inl (congrArg Subtype.val h).symm)
      · exfalso
        simp only [Fin.cons_zero, Fin.cons_succ] at h
        exact (g.1 i').2 (Or.inl (congrArg Subtype.val h))
      · simp only [Fin.cons_succ] at h
        have h1 : (g.1 i').1 = (g.1 j').1 := congrArg (fun z => z.1) h
        rw [g.2 (Subtype.ext h1)]⟩, rfl⟩

theorem fwd_cont (M : Type) [TopologicalSpace M] (S : Set M) (k : ℕ) (x₀ : {m : M // m ∉ S}) :
    Continuous (fwd M S k x₀) := by
  unfold fwd
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Continuous.subtype_mk ?_ _
  exact continuous_subtype_val.comp ((continuous_apply i.succ).comp
    (continuous_subtype_val.comp continuous_subtype_val))

theorem bwd_cont (M : Type) [TopologicalSpace M] (S : Set M) (k : ℕ) (x₀ : {m : M // m ∉ S}) :
    Continuous (bwd M S k x₀) := by
  unfold bwd
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp only [Fin.cons_zero]; exact continuous_const
  · simp only [Fin.cons_succ]
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp ((continuous_apply i').comp continuous_subtype_val)

def homeo (M : Type) [TopologicalSpace M] (S : Set M) (k : ℕ) (x₀ : {m : M // m ∉ S}) :
    {f : Conf (k + 1) {m : M // m ∉ S} // f.val 0 = x₀} ≃ₜ
        Conf k {m : M // m ∉ insert x₀.val S} where
  toFun := fwd M S k x₀
  invFun := bwd M S k x₀
  left_inv f := by
    obtain ⟨⟨f, hf⟩, h0⟩ := f
    apply Subtype.ext; apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simpa [bwd] using h0.symm
    · simp [bwd, fwd]
  right_inv g := by
    apply Subtype.ext
    funext i
    simp [bwd, fwd]
  continuous_toFun := fwd_cont M S k x₀
  continuous_invFun := bwd_cont M S k x₀

end OMA.X357052

theorem OMA.solution : type_of% @OMA.S_mo_357052.main :=
  fun M _ S k x₀ => ⟨OMA.X357052.homeo M S k x₀⟩

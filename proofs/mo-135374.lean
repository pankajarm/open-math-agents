import OMAStatements.S_mo_135374
import Mathlib
-- Credit: @pankajarm

namespace X213h

open OMA.S_mo_135374

theorem bm_apply {n : ℕ} (w : List (Fin n × Bool)) (f : Fin n → ℤ) :
    boundaryMap w f = (w.map (fun p => if p.2 then f p.1 else -f p.1)).sum := rfl

theorem orient_zero (g : ℕ) : boundaryMap (orientableWord g) = 0 := by
  refine AddMonoidHom.ext (fun f => ?_)
  rw [bm_apply, AddMonoidHom.zero_apply, orientableWord]
  generalize List.finRange g = L
  induction L with
  | nil => rfl
  | cons k L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    simp

theorem nonorient_apply (m : ℕ) (f : Fin (m + 1) → ℤ) :
    boundaryMap (nonOrientableWord m) f = 2 * ∑ k : Fin (m + 1), f k := by
  rw [bm_apply, nonOrientableWord, Fin.sum_univ_def]
  generalize List.finRange (m + 1) = L
  induction L with
  | nil => rfl
  | cons k L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    simp
    ring

theorem mem_ker_iff (m : ℕ) (f : Fin (m + 1) → ℤ) :
    f ∈ (boundaryMap (nonOrientableWord m)).ker ↔ ∑ k, f k = 0 := by
  rw [AddMonoidHom.mem_ker, nonorient_apply]
  omega

def kerEquiv (m : ℕ) : (boundaryMap (nonOrientableWord m)).ker ≃+ (Fin m → ℤ) where
  toFun f := fun i => f.1 i.castSucc
  invFun u := ⟨Fin.snoc u (-∑ i, u i), by
    rw [mem_ker_iff, Fin.sum_univ_castSucc]
    simp⟩
  left_inv f := by
    obtain ⟨f, hf⟩ := f
    have h0 := (mem_ker_iff m f).mp hf
    rw [Fin.sum_univ_castSucc] at h0
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      linarith
    · simp only [Fin.snoc_castSucc]
  right_inv u := by
    funext i
    simp only [Fin.snoc_castSucc]
  map_add' f g := by
    funext i
    rfl

theorem range_eq (m : ℕ) :
    (boundaryMap (nonOrientableWord m)).range = AddSubgroup.zmultiples ((2 : ℕ) : ℤ) := by
  ext x
  rw [AddMonoidHom.mem_range, Int.mem_zmultiples_iff]
  constructor
  · rintro ⟨f, rfl⟩
    rw [nonorient_apply]
    exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨Pi.single 0 y, ?_⟩
    rw [nonorient_apply]
    simp

theorem sol : (∀ g : ℕ,
      boundaryMap (orientableWord g) = 0 ∧
      Nonempty ((boundaryMap (orientableWord g)).ker ≃+ (Fin (2 * g) → ℤ)) ∧
      Nonempty ((ℤ ⧸ (boundaryMap (orientableWord g)).range) ≃+ ℤ)) ∧
    (∀ m : ℕ,
      (∀ f : Fin (m + 1) → ℤ,
        boundaryMap (nonOrientableWord m) f = 2 * ∑ k : Fin (m + 1), f k) ∧
      Nonempty ((boundaryMap (nonOrientableWord m)).ker ≃+ (Fin m → ℤ)) ∧
      Nonempty ((ℤ ⧸ (boundaryMap (nonOrientableWord m)).range) ≃+ ZMod 2)) := by
  refine ⟨fun g => ⟨orient_zero g, ?_, ?_⟩, fun m => ⟨nonorient_apply m, ⟨kerEquiv m⟩, ?_⟩⟩
  · have hk : (boundaryMap (orientableWord g)).ker = ⊤ := by
      rw [orient_zero]; ext; simp
    exact ⟨(AddEquiv.addSubgroupCongr hk).trans AddSubgroup.topEquiv⟩
  · have hr : (boundaryMap (orientableWord g)).range = ⊥ := by
      rw [orient_zero]; ext; simp
    exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hr).trans QuotientAddGroup.quotientBot⟩
  · exact ⟨(QuotientAddGroup.quotientAddEquivOfEq (range_eq m)).trans
      (Int.quotientZMultiplesNatEquivZMod 2)⟩

end X213h

theorem OMA.solution : type_of% @OMA.S_mo_135374.main := X213h.sol

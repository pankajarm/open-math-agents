import OMAStatements.S_mo_289374
import Mathlib
-- Credit: @pankajarm

namespace OMA.X233w2D

open OMA.S_mo_289374

variable {X Y : Type} [TopologicalSpace Y] {m r : ℕ}

noncomputable def rk (C : Chart X Y m r) (x : X) : ℕ :=
  letI := C.field x
  (C.A x).rank

theorem rk_le (C : Chart X Y m r) (x : X) : rk C x ≤ r := by
  let _ := C.field x
  exact Matrix.rank_le_width _

theorem stab_eq (C : Chart X Y m r) (x : X) : stabilizer C x = r - rk C x := rfl

theorem fb (C : Chart X Y m r) (y : Y) : C.dim y + rk C (C.π y) ≤ C.baseDim (C.π y) + m := by
  let _ := C.field (C.π y)
  have := C.fiberBound y
  rw [Matrix.rank_transpose] at this
  exact this

theorem fg (C : Chart X Y m r) (x : X) :
    ∃ y, C.π y = x ∧ C.dim y + rk C x = C.baseDim x + m := by
  let _ := C.field x
  obtain ⟨y, h1, h2⟩ := C.fiberGeneric x
  rw [Matrix.rank_transpose] at h2
  exact ⟨y, h1, h2⟩

theorem rm (C : Chart X Y m r) (y z : Y) (h : y ∈ closure ({z} : Set Y)) :
    rk C (C.π y) ≤ rk C (C.π z) := C.rankMono y z h

theorem solve : ∀ (X Y : Type) [TopologicalSpace Y] (m r : ℕ) (C : Chart X Y m r),
      VeryGood C ↔ Dense {y : Y | stabilizer C (C.π y) = 0} := by
  intro X Y _ m r C
  constructor
  · intro hv
    have gen_good : ∀ z ∈ C.generic, stabilizer C (C.π z) = 0 := by
      intro z hz
      by_contra hne
      have hpos : 0 < stabilizer C (C.π z) := Nat.pos_of_ne_zero hne
      have h1 := hv _ hpos (C.π z) rfl
      have h2 := C.height z hz
      have h3 := fb C z
      have h4 := rk_le C (C.π z)
      have h5 := C.baseLe (C.π z)
      rw [stab_eq] at h1 hpos
      omega
    intro y
    obtain ⟨z, hz, hyz⟩ := C.cover y
    exact closure_mono (Set.singleton_subset_iff.mpr
      (show z ∈ {y : Y | stabilizer C (C.π y) = 0} from gen_good z hz)) hyz
  · intro hd n hn x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hyx, hdim⟩ := fg C x
    have hb := C.baseLe x
    have hrk := rk_le C x
    rw [stab_eq] at hx
    have hy2 : 2 * m ≤ C.dim y + r := by omega
    -- good points have small dimension
    have good_dim : ∀ g, stabilizer C (C.π g) = 0 → C.dim g + r ≤ 2 * m := by
      intro g hg
      have := fb C g
      have := rk_le C (C.π g)
      have := C.baseLe (C.π g)
      rw [stab_eq] at hg
      omega
    let S := {y : Y | stabilizer C (C.π y) = 0}
    have hsub : S ⊆ ⋃ g ∈ {g ∈ C.generic | g ∈ S}, closure ({g} : Set Y) := by
      intro s hs
      obtain ⟨g, hg, hsg⟩ := C.cover s
      have h1 := rm C s g hsg
      have h2 := rk_le C (C.π g)
      have hs' : stabilizer C (C.π s) = 0 := hs
      rw [stab_eq] at hs'
      have hgS : g ∈ S := by
        show stabilizer C (C.π g) = 0
        rw [stab_eq]; omega
      exact Set.mem_biUnion ⟨hg, hgS⟩ hsg
    have hclosed : IsClosed (⋃ g ∈ {g ∈ C.generic | g ∈ S}, closure ({g} : Set Y)) :=
      (C.finite.subset (fun g hg => hg.1)).isClosed_biUnion fun _ _ => isClosed_closure
    have hy : y ∈ closure S := hd y
    have := closure_minimal hsub hclosed hy
    simp only [Set.mem_iUnion] at this
    obtain ⟨g, ⟨_, hgS⟩, hyg⟩ := this
    have hgd := good_dim g hgS
    by_cases hyg' : y = g
    · subst hyg'
      have : stabilizer C (C.π y) = 0 := hgS
      rw [hyx, stab_eq] at this
      omega
    · have := C.drop y g hyg hyg'
      omega

end OMA.X233w2D

theorem OMA.solution : type_of% @OMA.S_mo_289374.main := OMA.X233w2D.solve

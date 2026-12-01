import OMAStatements.S_mo_485612
import Mathlib

namespace W296

open Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def IntEnt (M : Mat) : Prop := ∀ i j, ∃ z : ℤ, M i j = z

theorem intEnt_star {M : Mat} (h : IntEnt M) : star M = Mᵀ := by
  ext i j
  obtain ⟨z, hz⟩ := h j i
  simp [hz]

def S : Subgroup (unitary Mat) where
  carrier := {U | IntEnt (U : Mat) ∧ det (U : Mat) = 1}
  one_mem' := by
    refine ⟨fun i j => ⟨if i = j then 1 else 0, ?_⟩, by simp⟩
    by_cases h : i = j <;> simp [h]
  mul_mem' := by
    rintro U V ⟨hU, dU⟩ ⟨hV, dV⟩
    refine ⟨fun i j => ?_, by simp [det_mul, dU, dV]⟩
    choose zU hzU using hU
    choose zV hzV using hV
    refine ⟨∑ k, zU i k * zV k j, ?_⟩
    simp [Matrix.mul_apply, hzU, hzV]
  inv_mem' := by
    rintro U ⟨hU, dU⟩
    have hs : ((U⁻¹ : unitary Mat) : Mat) = (U : Mat)ᵀ := by
      rw [← intEnt_star hU]; rfl
    refine ⟨fun i j => ?_, by rw [hs, det_transpose, dU]⟩
    rw [hs]
    exact hU j i

theorem det_one_sub (M : Mat) (hM : M ∈ unitary Mat) (hI : IntEnt M) (hd : det M = 1) :
    det (1 - M) = 0 := by
  have hT : M * Mᵀ = 1 := by rw [← intEnt_star hI]; exact Unitary.mul_star_self_of_mem hM
  have h1 : 1 - M = M * (M - 1)ᵀ := by
    rw [transpose_sub, transpose_one, mul_sub, hT, mul_one]
  have h2 : det (M - 1) = - det (1 - M) := by
    rw [show M - 1 = -(1 - M) by abel, det_neg]
    simp; ring
  have h3 : det (1 - M) = det (M - 1) := by
    rw [h1, det_mul, det_transpose, hd, one_mul]
  linear_combination (h3 + h2) / 2

def GG : Type := ↥S

instance : Group GG := inferInstanceAs (Group ↥S)
instance : TopologicalSpace GG := ⊥
instance : DiscreteTopology GG := ⟨rfl⟩

def toS (g : GG) : ↥S := g

def toMat (g : GG) : Mat := ((toS g : unitary Mat) : Mat)

theorem toMat_mem (g : GG) : toMat g ∈ unitary Mat := (toS g : unitary Mat).2
theorem toMat_int (g : GG) : IntEnt (toMat g) := (toS g).2.1
theorem toMat_det (g : GG) : det (toMat g) = 1 := (toS g).2.2

theorem ent_mem (g : GG) (i j : Fin 3) : toMat g i j ∈ ({-1, 0, 1} : Set ℂ) := by
  have hI := toMat_int g
  choose z hz using hI
  have h0 : toMat g * star (toMat g) = 1 := Unitary.mul_star_self_of_mem (toMat_mem g)
  rw [intEnt_star (toMat_int g)] at h0
  have h : (toMat g * (toMat g)ᵀ) i i = (1 : Mat) i i := by rw [h0]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, hz, Matrix.one_apply_eq] at h
  have h' : z i 0 * z i 0 + z i 1 * z i 1 + z i 2 * z i 2 = 1 := by exact_mod_cast h
  rw [hz]
  have hb : z i j = -1 ∨ z i j = 0 ∨ z i j = 1 := by
    have : z i j * z i j ≤ 1 := by
      fin_cases j <;> simp <;> nlinarith [mul_self_nonneg (z i 0), mul_self_nonneg (z i 1),
        mul_self_nonneg (z i 2)]
    have h1 : -1 ≤ z i j := by nlinarith
    have h2 : z i j ≤ 1 := by nlinarith
    omega
  rcases hb with hb | hb | hb <;> simp [hb]

instance : Finite GG := by
  let f : GG → (Fin 3 → Fin 3 → ↥({-1, 0, 1} : Set ℂ)) := fun g i j => ⟨toMat g i j, ent_mem g i j⟩
  refine Finite.of_injective f ?_
  intro g h hgh
  have : toMat g = toMat h := by
    ext i j
    have := congrFun (congrFun hgh i) j
    exact congrArg Subtype.val this
  exact (Subtype.ext (Subtype.ext this) : toS g = toS h)

abbrev E3 := EuclideanSpace ℂ (Fin 3)

noncomputable def rep2 : OMA.S_mo_485612.UnitaryRep GG E3 where
  toFun :=
    { toFun := fun g => ⟨toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (toMat g),
        Unitary.map_mem (toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)) (toMat_mem g)⟩
      map_one' := Subtype.ext (map_one (toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)))
      map_mul' := fun g h => Subtype.ext (map_mul (toEuclideanCLM (n := Fin 3) (𝕜 := ℂ))
        (toMat g) (toMat h)) }
  stronglyContinuous := fun _ => continuous_of_discreteTopology

noncomputable def rep1 : OMA.S_mo_485612.UnitaryRep GG ℂ where
  toFun := 1
  stronglyContinuous := fun _ => continuous_of_discreteTopology

theorem rep2_op (g : GG) : rep2.op g = toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (toMat g) := rfl

theorem rep1_op (g : GG) : rep1.op g = 1 := rfl

theorem mem1 (g : GG) : (1 : ℂ) ∈ spectrum ℂ (rep1.op g) := by
  rw [rep1_op, spectrum.mem_iff, map_one, sub_self]
  exact not_isUnit_zero

theorem mem2 (g : GG) : (1 : ℂ) ∈ spectrum ℂ (rep2.op g) := by
  rw [rep2_op, AlgEquiv.spectrum_eq (toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)) (toMat g),
    spectrum.mem_iff, map_one, Matrix.isUnit_iff_isUnit_det,
    det_one_sub _ (toMat_mem g) (toMat_int g) (toMat_det g)]
  exact not_isUnit_zero

theorem irr1 : OMA.S_mo_485612.IsIrreducible rep1 :=
  ⟨inferInstance, fun W _ _ => Ideal.eq_bot_or_top W⟩

theorem neq : ¬ OMA.S_mo_485612.UnitarilyEquiv rep1 rep2 := by
  rintro ⟨U, -⟩
  have := U.toLinearEquiv.finrank_eq
  simp at this

theorem apply_toE (M : Mat) (v : E3) (k : Fin 3) :
    (toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) M v) k = ∑ j, M k j * v j := by
  rfl

def mkG (M : Mat) (hu : M ∈ unitary Mat) (hi : IntEnt M) (hd : det M = 1) : GG :=
  (⟨⟨M, hu⟩, hi, hd⟩ : ↥S)

theorem toMat_mkG (M : Mat) (hu : M ∈ unitary Mat) (hi : IntEnt M) (hd : det M = 1) :
    toMat (mkG M hu hi hd) = M := rfl

def Dm (i : Fin 3) : Mat := diagonal (fun k => if k = i then 1 else -1)

theorem Dm_unit (i : Fin 3) : Dm i ∈ unitary Mat := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, Dm, diagonal_conjTranspose, diagonal_mul_diagonal,
    diagonal_mul_diagonal, ← diagonal_one]
  constructor <;> (congr 1; ext k; split_ifs with h <;> simp [h])

theorem Dm_int (i : Fin 3) : IntEnt (Dm i) := by
  intro a b
  by_cases h : a = b
  · subst h
    by_cases h' : a = i
    · exact ⟨1, by simp [Dm, h']⟩
    · exact ⟨-1, by simp [Dm, h']⟩
  · exact ⟨0, by simp [Dm, h]⟩

theorem Dm_det (i : Fin 3) : det (Dm i) = 1 := by
  rw [Dm, det_diagonal, Fin.prod_univ_three]
  fin_cases i <;> simp

def Pm : Mat := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

theorem Pm_unit : Pm ∈ unitary Mat := by
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  have : Pmᴴ = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Pm]
  rw [this, Pm]
  constructor <;> simp [Matrix.one_fin_three]

theorem Pm_int : IntEnt Pm := by
  intro a b
  fin_cases a <;> fin_cases b <;> first | (refine ⟨0, ?_⟩; simp [Pm]; done) | (refine ⟨1, ?_⟩; simp [Pm])

theorem Pm_det : det Pm = 1 := by
  simp [Pm, det_fin_three]

theorem irr2 : OMA.S_mo_485612.IsIrreducible rep2 := by
  refine ⟨inferInstance, fun W _ hW => ?_⟩
  by_cases hb : W = ⊥
  · left; exact hb
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hD : ∀ i, (2 * v i) • EuclideanSpace.single i (1 : ℂ) ∈ W := by
    intro i
    have : rep2.op (mkG (Dm i) (Dm_unit i) (Dm_int i) (Dm_det i)) v + v =
        (2 * v i) • EuclideanSpace.single i (1 : ℂ) := by
      ext k
      rw [PiLp.add_apply, rep2_op, toMat_mkG, apply_toE]
      fin_cases i <;> fin_cases k <;> simp [Dm, Fin.sum_univ_three] <;> ring
    rw [← this]
    exact W.add_mem (hW _ _ hv) hv
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (by ext k; simp [h])
  have he : EuclideanSpace.single i (1 : ℂ) ∈ W := by
    have := W.smul_mem (2 * v i)⁻¹ (hD i)
    rwa [smul_smul, inv_mul_cancel₀ (by simpa using hi), one_smul] at this
  have hP : ∀ j : Fin 3, rep2.op (mkG Pm Pm_unit Pm_int Pm_det) (EuclideanSpace.single j (1 : ℂ))
      = EuclideanSpace.single (j + 1) (1 : ℂ) := by
    intro j
    ext k
    rw [rep2_op, toMat_mkG, apply_toE]
    fin_cases j <;> fin_cases k <;> simp [Pm]
  have h1 := hW (mkG Pm Pm_unit Pm_int Pm_det) _ he
  rw [hP] at h1
  have h2 := hW (mkG Pm Pm_unit Pm_int Pm_det) _ h1
  rw [hP] at h2
  have hall : ∀ j : Fin 3, EuclideanSpace.single j (1 : ℂ) ∈ W := by
    intro j
    have : j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by
      fin_cases i <;> fin_cases j <;> decide
    rcases this with rfl | rfl | rfl <;> assumption
  rw [eq_top_iff]
  intro x _
  have hx : x = x 0 • EuclideanSpace.single 0 (1 : ℂ) + x 1 • EuclideanSpace.single 1 (1 : ℂ) +
      x 2 • EuclideanSpace.single 2 (1 : ℂ) := by
    ext k
    fin_cases k <;> simp
  rw [hx]
  exact W.add_mem (W.add_mem (W.smul_mem _ (hall 0)) (W.smul_mem _ (hall 1)))
    (W.smul_mem _ (hall 2))

end W296

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485612.main) := by
  intro h
  obtain ⟨g, hg⟩ := h W296.GG ℂ W296.E3 W296.rep1 W296.rep2 W296.irr1 W296.irr2 W296.neq
  exact Set.disjoint_left.1 hg (W296.mem1 g) (W296.mem2 g)

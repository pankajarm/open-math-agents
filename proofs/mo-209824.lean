import OMAStatements.S_mo_209824
import Mathlib

namespace OMA.W284C
open OMA.S_mo_209824 MeasureTheory

theorem vol_aff (w : Fin 2 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (s : Set (Fin 2 → ℝ)) :
    volume ((fun x => w + M.mulVec x) '' s) = ENNReal.ofReal |M.det| * volume s := by
  have : (fun x => w + M.mulVec x) '' s = (fun x => w + x) '' (Matrix.toLin' M '' s) := by
    rw [Set.image_image]; rfl
  rw [this, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin']

def Sset : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

def Uset : Set (Fin 2 → ℝ) :=
  {x | 0 < x 0} ∩ ({x | 0 < x 1} ∩ {x | x 0 + x 1 < 1})

theorem Uopen : IsOpen Uset :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))

def T0 : Set (Fin 2 → ℝ) :=
  convexHull ℝ (latticePt '' ((({(0, 0), (1, 0), (0, 1)} : Finset (ℤ × ℤ))) : Set (ℤ × ℤ)))

theorem U_sub : Uset ⊆ T0 := by
  rintro x ⟨h0, h1, h2⟩
  simp only [Set.mem_ofPred_eq] at h0 h1 h2
  have key := (convex_convexHull ℝ (latticePt '' ((({(0, 0), (1, 0), (0, 1)} :
    Finset (ℤ × ℤ))) : Set (ℤ × ℤ)))).sum_mem (t := Finset.univ)
    (w := ![1 - x 0 - x 1, x 0, x 1])
    (z := ![latticePt (0, 0), latticePt (1, 0), latticePt (0, 1)])
    (fun i _ => by fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring)
    (fun i _ => by
      apply subset_convexHull
      fin_cases i
      · exact Set.mem_image_of_mem _ (by simp)
      · exact Set.mem_image_of_mem _ (by simp)
      · exact Set.mem_image_of_mem _ (by simp))
  have hx : x = ∑ i, ![1 - x 0 - x 1, x 0, x 1] i •
      ![latticePt (0, 0), latticePt (1, 0), latticePt (0, 1)] i := by
    funext i
    fin_cases i <;> simp [Fin.sum_univ_three, latticePt]
  unfold T0
  rw [hx]
  exact key

theorem T_sub : T0 ⊆ Sset := by
  apply convexHull_min
  · rintro _ ⟨z, hz, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> simp [Sset, latticePt]
  · intro x hx y hy a b ha hb hab
    simp only [Sset, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    obtain ⟨x0, x1, x2⟩ := hx
    obtain ⟨y0, y1, y2⟩ := hy
    refine ⟨by positivity, by positivity, by nlinarith⟩

theorem Sclosed : IsClosed Sset :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le continuous_const (continuous_apply 1)).inter
      (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))

theorem S_vol : volume Sset + volume Sset ≤ 1 := by
  set c : Fin 2 → ℝ := ![1, 1]
  set N : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -1]
  set S' := (fun x => c + N.mulVec x) '' Sset
  have hS' : volume S' = volume Sset := by
    rw [vol_aff]; simp [N, Matrix.det_fin_two_of]
  have hU : Sset ∪ S' ⊆ Set.Icc 0 1 := by
    rintro x (⟨h0, h1, h2⟩ | ⟨y, ⟨h0, h1, h2⟩, rfl⟩)
    · refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith
    · refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
        simp [c, N, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] <;> linarith
  set L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1, 0]
  have hI : Sset ∩ S' ⊆ (fun x => ![0, 1] + L.mulVec x) '' Set.univ := by
    rintro x ⟨⟨h0, h1, h2⟩, ⟨y, ⟨g0, g1, g2⟩, rfl⟩⟩
    refine ⟨c + N.mulVec y, trivial, ?_⟩
    simp only [c, N, L, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2 ⊢
    simp [Matrix.vecHead, Matrix.vecTail] at h0 h1 h2
    funext i
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> linarith
  have hI0 : volume (Sset ∩ S') = 0 := by
    apply le_antisymm _ bot_le
    calc volume (Sset ∩ S') ≤ volume ((fun x => ![0, 1] + L.mulVec x) '' Set.univ) :=
          measure_mono hI
      _ = 0 := by rw [vol_aff]; simp [L, Matrix.det_fin_two_of]
  have hIcc : volume (Set.Icc (0 : Fin 2 → ℝ) 1) = 1 := by
    rw [Real.volume_Icc_pi]; simp
  calc volume Sset + volume Sset = volume Sset + volume S' := by rw [hS']
    _ = volume (Sset ∪ S') + volume (Sset ∩ S') :=
        (measure_union_add_inter' Sclosed.measurableSet S').symm
    _ ≤ 1 := by rw [hI0, add_zero, ← hIcc]; exact measure_mono hU

theorem para_eq (v a b : ℤ × ℤ) : latticeParallelogram v a b =
    (fun x => latticePt v + (!![(a.1 : ℝ), b.1; a.2, b.2]).mulVec x) '' Set.Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨![s, t], ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · fin_cases i <;> simp [hs.1, ht.1]
    · fin_cases i <;> simp [hs.2, ht.2]
    · funext i
      fin_cases i <;> simp [latticePt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x 0, ⟨hx.1 0, hx.2 0⟩, x 1, ⟨hx.1 1, hx.2 1⟩, ?_⟩
    funext i
    fin_cases i <;> simp [latticePt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem para_vol (v a b : ℤ × ℤ) : volume (latticeParallelogram v a b) =
    ENNReal.ofReal |((a.1 * b.2 - b.1 * a.2 : ℤ) : ℝ)| := by
  rw [para_eq, vol_aff, Real.volume_Icc_pi]
  simp [Matrix.det_fin_two_of]

end OMA.W284C

open OMA.S_mo_209824 OMA.W284C MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_209824.main := by
  intro α hα
  have hpt : (![1/4, 1/4] : Fin 2 → ℝ) ∈ Uset := by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num
  have hpoly : IsConvexLatticePolygon T0 :=
    ⟨_, rfl, ⟨_, interior_maximal U_sub Uopen hpt⟩⟩
  obtain ⟨v, a, b, hsub, harea⟩ := hα T0 hpoly
  have hTpos : 0 < volume T0 :=
    lt_of_lt_of_le (Uopen.measure_pos volume ⟨_, hpt⟩) (measure_mono U_sub)
  have hd : a.1 * b.2 - b.1 * a.2 ≠ 0 := by
    intro h0
    have h1 : volume (latticeParallelogram v a b) = 0 := by
      rw [para_vol, h0]; simp
    have := measure_mono (μ := volume) hsub
    rw [h1] at this
    exact absurd (le_antisymm this bot_le) hTpos.ne'
  have hP : 1 ≤ area (latticeParallelogram v a b) := by
    unfold area
    rw [para_vol, ENNReal.toReal_ofReal (abs_nonneg _)]
    have : (1 : ℤ) ≤ |a.1 * b.2 - b.1 * a.2| := Int.one_le_abs hd
    rw [← Int.cast_abs]
    exact_mod_cast this
  have hS := S_vol
  have hfin : volume Sset ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_trans le_add_self hS)
  have hT : area T0 ≤ (volume Sset).toReal :=
    ENNReal.toReal_mono hfin (measure_mono T_sub)
  have hS2 : (volume Sset).toReal + (volume Sset).toReal ≤ 1 := by
    rw [← ENNReal.toReal_add hfin hfin]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hS)
  have hT0 : 0 ≤ area T0 := ENNReal.toReal_nonneg
  by_contra hlt
  push Not at hlt
  rcases le_or_gt α 0 with h | h
  · nlinarith
  · nlinarith

import OMAStatements.S_mo_330850_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Skeleton330850
open OMA.S_mo_330850_c2 Polynomial
noncomputable section

variable {K : Type} [NormedField K] [IsUltrametricDist K]

abbrev v (K : Type) [NormedField K] := NormedField.toAbsoluteValue K

omit [IsUltrametricDist K] in
theorem gx (r : ℝ) : gaussNorm (v K) r X = r := by
  rw [← monomial_one_one_eq_X, gaussNorm_monomial, map_one, one_mul, pow_one]

def gauss (r : ℝ) (hr : 0 < r) : Torus K := by
  have hv : IsNonarchimedean (v K) := IsUltrametricDist.isNonarchimedean_norm
  exact ⟨gaussNorm (v K) r, fun p => gaussNorm_nonneg _ p hr.le,
    isNonarchimedean_gaussNorm _ hv hr.le, gaussNorm_mul hv hr,
    fun a => gaussNorm_C _ _ a, by rw [gx]; exact hr⟩

omit [IsUltrametricDist K] in
theorem scale (q : K) (p : K[X]) :
    gaussNorm (v K) ‖q‖ p = gaussNorm (v K) 1 (p.comp (C q * X)) := by
  have e (n : ℕ) : v K ((p.comp (C q * X)).coeff n) * (1 : ℝ)^n =
      v K (p.coeff n) * ‖q‖^n := by
    rw [comp_C_mul_X_coeff, map_mul, map_pow, one_pow, mul_one]
    rfl
  apply le_antisymm
  · obtain ⟨i,hi⟩ := exists_eq_gaussNorm (v K) ‖q‖ p
    rw [hi, ← e i]
    exact le_gaussNorm _ _ zero_le_one i
  · obtain ⟨i,hi⟩ := exists_eq_gaussNorm (v K) 1 (p.comp (C q * X))
    rw [hi,e]
    exact le_gaussNorm _ _ (norm_nonneg _) i

def point (q : K) (t : ℝ) : Torus K :=
  gauss (Real.exp (t * Real.log ‖q‖)) (Real.exp_pos _)

theorem cp (q : K) : Continuous (point q) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro p
  change Continuous fun t : ℝ => gaussNorm (v K) (Real.exp (t * Real.log ‖q‖)) p
  by_cases h : p.support.Nonempty
  · simp only [gaussNorm, dif_pos h]
    exact Continuous.finset_sup'_apply (f := fun i (t : ℝ) =>
      v K (p.coeff i) * Real.exp (t * Real.log ‖q‖)^i) h (fun _ _ => by fun_prop)
  · simp only [gaussNorm, dif_neg h]
    exact continuous_const

def skel (q : K) (hq : q ≠ 0) : C(LoopCircle, Tate q) := by
  let f : ℝ → Tate q := fun t => Quot.mk _ (point q t)
  have h : f 0 = f 1 := by
    apply Quot.sound
    intro p
    change gaussNorm (v K) (Real.exp (1 * Real.log ‖q‖)) p =
      gaussNorm (v K) (Real.exp (0 * Real.log ‖q‖)) (p.comp (C q * X))
    rw [zero_mul, Real.exp_zero, one_mul, Real.exp_log (norm_pos_iff.mpr hq), scale]
  exact ⟨AddCircle.liftIco 1 0 f, AddCircle.liftIco_zero_continuous h
    (continuous_quot_mk.comp (cp q)).continuousOn⟩

def logmap (q : K) (hq : q ≠ 0) (h1 : ‖q‖ < 1) : C(Tate q, LoopCircle) := by
  let f : Torus K → LoopCircle := fun x => ↑(Real.log (x.val X) / Real.log ‖q‖)
  have hf : Continuous f := by
    have e : Continuous (fun x : Torus K => x.val X) :=
      (continuous_apply _).comp continuous_subtype_val
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((e.log (fun x => x.property.2.2.2.2.ne')).div_const _)
  have hf' : ∀ x y, translate q x y → f x = f y := by
    intro x y h
    have a := norm_pos_iff.mpr hq
    have b := (Real.log_neg a h1).ne
    have c := x.property.2.2.2.2
    unfold f
    rw [h, X_comp, x.property.2.2.1, x.property.2.2.2.1, Real.log_mul a.ne' c.ne',
      add_div, div_self b, add_comm, AddCircle.coe_add_period]
  exact ⟨Quot.lift f hf', continuous_quot_lift _ hf⟩

theorem retr (q : K) (hq : q ≠ 0) (h1 : ‖q‖ < 1) (z : LoopCircle) :
    logmap q hq h1 (skel q hq z) = z := by
  have hz : z ∈ ((↑) : ℝ → LoopCircle) '' Set.Ico (0:ℝ) 1 := by
    have hi := AddCircle.coe_image_Ico_eq (1 : ℝ) 0
    rw [zero_add] at hi
    rw [hi]
    exact Set.mem_univ z
  obtain ⟨t,ht,rfl⟩ := hz
  have hs : skel q hq ↑t = Quot.mk (translate q) (point q t) :=
    AddCircle.liftIco_zero_coe_apply (f := fun s => Quot.mk _ (point q s)) ht
  rw [hs]
  change ((Real.log (gaussNorm (v K) (Real.exp (t * Real.log ‖q‖)) X) /
    Real.log ‖q‖ : ℝ) : LoopCircle) = ↑t
  rw [gx, Real.log_exp, mul_div_cancel_right₀ _ (Real.log_neg (norm_pos_iff.mpr hq) h1).ne]

abbrev Deck := (Multiplicative (AddSubgroup.zmultiples (1:ℝ)))ᵐᵒᵖ

theorem integer (d : Deck) : ∃ i : ℤ, (i : ℝ) = d.unop.toAdd.val := by
  obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp d.unop.toAdd.property
  exact ⟨i, by simpa [zsmul_eq_mul] using hi⟩

def coeffZ (d : Deck) : ℤ := (integer d).choose

theorem coeff_cast (d : Deck) : (coeffZ d : ℝ) = d.unop.toAdd.val :=
  (integer d).choose_spec

theorem coeff_mul (a b : Deck) : coeffZ (a * b) = coeffZ a + coeffZ b := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add,coeff_cast,coeff_cast,coeff_cast, MulOpposite.unop_mul]
  exact add_comm _ _

theorem coeff_surj : Function.Surjective coeffZ := by
  intro i
  let d : Deck := MulOpposite.op (Multiplicative.ofAdd
    (⟨i, AddSubgroup.mem_zmultiples_iff.mpr ⟨i,by simp⟩⟩ : AddSubgroup.zmultiples (1:ℝ)))
  exact ⟨d, Int.cast_injective (α := ℝ) (coeff_cast d)⟩

theorem wind {Y : Type} [TopologicalSpace Y] (ρ : C(Y,LoopCircle)) (σ : C(LoopCircle,Y))
    (h : ∀ z, ρ (σ z) = z) :
    ∃ w : FundamentalGroup Y (σ 0) → ℤ,
      Function.Surjective w ∧ ∀ a b, w (a * b) = w a + w b := by
  let e : FundamentalGroup LoopCircle 0 ≃* Deck :=
    (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupEquiv ⟨0,rfl⟩
  let u := FundamentalGroup.mapOfEq ρ (h 0)
  have hu : Function.Surjective u := by
    intro p
    refine ⟨FundamentalGroup.map σ 0 p, ?_⟩
    change FundamentalGroup.mapOfEq ρ (h 0) (Path.Homotopic.Quotient.map p σ) = p
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.map_comp]
    change (Path.Homotopic.Quotient.map p (ρ.comp σ)).cast _ _ = p
    have aux (f : C(LoopCircle,LoopCircle)) (hf : ∀ z, f z = z) :
        (Path.Homotopic.Quotient.map p f).cast (hf 0).symm (hf 0).symm = p := by
      have q : f = ContinuousMap.id _ := ContinuousMap.ext hf
      subst f
      change Path.Homotopic.Quotient 0 0 at p
      induction p using Quotient.inductionOn with
      | _ γ => rfl
    exact aux _ h
  exact ⟨coeffZ ∘ e ∘ u, coeff_surj.comp (e.surjective.comp hu), fun a b => by
    simp only [Function.comp_apply,map_mul,coeff_mul]⟩

theorem obstruction {G : Type} [Group G] (w : G → ℤ) (hs : Function.Surjective w)
    (hw : ∀ a b, w (a*b) = w a + w b)
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] : ¬CompactSpace G := by
  intro hc
  obtain ⟨g,hg⟩ := hs 1
  let f : G → G := fun x => g * (x * x * x)
  have hf : Continuous f := by unfold f; fun_prop
  have it (n : ℕ) (x : G) : 2*w (f^[n] x)+1 = 3^n * (2*w x+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      have he (a : G) : w (f a) = 1 + (w a + w a + w a) := by
        simp only [f, hw, hg]
      rw [he]
      linear_combination 3*ih
  have hc' (n : ℕ) : IsCompact (Set.range f^[n]) := isCompact_range (hf.iterate n)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => Set.range f^[n])
    (fun n _ ⟨a,ha⟩ => ⟨f a, (Function.iterate_succ_apply f n a).symm.trans ha⟩)
    (fun _ => Set.range_nonempty _) (hc' 0) (fun n => (hc' n).isClosed)
  let b := 2 * w x + 1
  have hp : 0 < b.natAbs := Int.natAbs_pos.mpr (by unfold b; omega)
  have hd : (3:ℤ)^b.natAbs ∣ b := by
    obtain ⟨y,hy⟩ := Set.mem_iInter.mp hx b.natAbs
    exact ⟨2*w y+1, by unfold b; exact (congrArg (fun t => 2*w t+1) hy.symm).trans (it _ y)⟩
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_pow] at hd'
  exact (Nat.not_le_of_lt (Nat.lt_pow_self (a := (3:ℤ).natAbs) (by decide))) (Nat.le_of_dvd hp hd')

end
end Skeleton330850

open OMA.S_mo_330850_c2 Skeleton330850

theorem OMA.solution : type_of% @OMA.S_mo_330850_c2.main := by
  intro K _ _ _ q hq h1
  obtain ⟨w,hs,hw⟩ := wind _ _ (retr q hq h1)
  refine ⟨logmap q hq h1, skel q hq, fun _ => rfl, ?_, retr q hq h1,
    ⟨w,hs,hw⟩, by intro τ htop ht2; exact obstruction w hs hw⟩
  intro t ht
  exact ⟨point q t, AddCircle.liftIco_zero_coe_apply
    (f := fun s => Quot.mk (translate q) (point q s)) ht, fun _ => rfl⟩

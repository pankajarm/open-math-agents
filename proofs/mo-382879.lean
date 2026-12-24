import OMAStatements.S_mo_382879
import Mathlib

-- Geodesic blow-up in the chart formulation supplied by @kent234535.
-- On the unit bundle the radial coordinate stays constant.

open Set Matrix OMA.S_mo_382879
namespace Geo382879
variable {n : ℕ} {U : Set (Coord n)} {g : Coord n → Matrix (Fin n) (Fin n) ℝ}

lemma length_smul (x v : Coord n) (r : ℝ) :
    sqNorm g (x, r • v) = r^2 * sqNorm g (x, v) := by
  simp only [sqNorm, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma unit_ne {p : Coord n × Coord n} (hp : sqNorm g p = 1) : p.2 ≠ 0 := by
  intro h
  simp [sqNorm, h] at hp

lemma singular (x v : Coord n) :
    geodesicField g (x,v) = 0 ↔ v = 0 := by
  constructor
  · exact fun h => congrArg Prod.fst h
  · rintro rfl
    simp [geodesicField, Prod.mk_eq_zero]
    rfl

lemma polar_point (x v : Coord n) (hg : (g x).PosDef) (hv : v ≠ 0) :
    ∃ w : Coord n, ∃ r : ℝ, sqNorm g (x,w) = 1 ∧ 0 < r ∧ r • w = v := by
  have hp : 0 < sqNorm g (x,v) := by
    simpa [sqNorm] using hg.dotProduct_mulVec_pos hv
  let r := Real.sqrt (sqNorm g (x,v))
  have hr : 0 < r := Real.sqrt_pos.2 hp
  have he : r^2 = sqNorm g (x,v) := Real.sq_sqrt hp.le
  refine ⟨r⁻¹ • v, r, ?_, hr, smul_inv_smul₀ hr.ne' v⟩
  rw [length_smul, ← he, inv_pow, inv_mul_cancel₀ (by positivity)]

lemma polar_bij (hg : ∀ x ∈ U, (g x).PosDef) :
    BijOn blowDown (unitSphereBundle U g ×ˢ Ioi 0) {p | p.1 ∈ U ∧ p.2 ≠ 0} := by
  constructor
  · rintro ⟨⟨x,v⟩,r⟩ ⟨⟨hx,hv⟩,hr⟩
    exact ⟨hx, smul_ne_zero (ne_of_gt hr) (unit_ne hv)⟩
  constructor
  · rintro ⟨⟨x,v⟩,r⟩ ⟨⟨hx,hv⟩,hr⟩ ⟨⟨y,w⟩,s⟩ ⟨⟨hy,hw⟩,hs⟩ he
    change 0 < r at hr
    change 0 < s at hs
    change sqNorm g (x,v) = 1 at hv
    change sqNorm g (y,w) = 1 at hw
    have hx' : x = y := congrArg Prod.fst he
    subst y
    have h : r • v = s • w := congrArg Prod.snd he
    have hsq := congrArg (fun z => sqNorm g (x,z)) h
    rw [length_smul, length_smul, hv, hw, mul_one, mul_one] at hsq
    have heq : r = s := by nlinarith
    subst s
    have hvw : v = w := by
      simpa [inv_smul_smul₀ hr.ne'] using congrArg (fun z => r⁻¹ • z) h
    rw [hvw]
  · rintro ⟨x,v⟩ ⟨hx,hv⟩
    obtain ⟨w,r,hw,hr,h⟩ := polar_point x v (hg x hx) hv
    exact ⟨((x,w),r), ⟨⟨hx,hw⟩,hr⟩, Prod.ext rfl h⟩

lemma polar_zero (hg : ∀ x ∈ U, (g x).PosDef) (hn : 0 < n) :
    SurjOn blowDown (unitSphereBundle U g ×ˢ {0}) (U ×ˢ {0}) := by
  rintro ⟨x,v⟩ ⟨hx,hv⟩
  change v = 0 at hv
  subst v
  have h : (fun _ : Fin n => (1:ℝ)) ≠ 0 :=
    fun h => one_ne_zero (congrFun h ⟨0,hn⟩)
  obtain ⟨w, r, hw, _, _⟩ := polar_point x _ (hg x hx) h
  exact ⟨((x,w),0), ⟨⟨hx,hw⟩,rfl⟩, Prod.ext rfl (zero_smul ℝ w)⟩
end Geo382879

open Set Matrix OMA.S_mo_382879
namespace Geo382879
variable {n : ℕ} {U : Set (Coord n)} {g : Coord n → Matrix (Fin n) (Fin n) ℝ}
def Along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p h : E) (f : E → ℝ) (y : ℝ) : Prop :=
  ∃ L : E →L[ℝ] ℝ, HasFDerivAt f L p ∧ L h = y

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p h : E}

lemma Along.mul {a b : E → ℝ} {u v : ℝ}
    (ha : Along p h a u) (hb : Along p h b v) :
    Along p h (fun z => a z * b z) (u * b p + a p * v) := by
  obtain ⟨L, hL, rfl⟩ := ha
  obtain ⟨K, hK, rfl⟩ := hb
  refine ⟨_, hL.fun_mul hK, ?_⟩
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

lemma Along.sum {a : Fin n → E → ℝ} {u : Fin n → ℝ}
    (ha : ∀ i, Along p h (a i) (u i)) :
    Along p h (fun z => ∑ i, a i z) (∑ i, u i) := by
  choose L hL he using ha
  refine ⟨_, HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hL i), ?_⟩
  simp [he]
end

noncomputable def fieldDiff {n : ℕ} (g : Coord n → Matrix (Fin n) (Fin n) ℝ) (x v : Coord n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => fderiv ℝ (fun y => g y i j) x v)

lemma length_along (x v w : Coord n)
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) :
    Along (x,v) (v,w) (sqNorm g)
      (w ⬝ᵥ (g x *ᵥ v) + v ⬝ᵥ (fieldDiff g x v *ᵥ v) + v ⬝ᵥ (g x *ᵥ w)) := by
  have a (i : Fin n) : Along (x,v) (v,w) (fun p => p.2 i) (w i) :=
    ⟨_, ((ContinuousLinearMap.proj i : Coord n →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ (Coord n) (Coord n))).hasFDerivAt, rfl⟩
  have b (i j : Fin n) : Along (x,v) (v,w) (fun p => g p.1 i j) (fieldDiff g x v i j) :=
    by
      have hf := (hd i j).hasFDerivAt.comp (x,v) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,v)))
      exact ⟨_, hf, rfl⟩
  have H := Along.sum fun i => (a i).mul (Along.sum fun j => (b i j).mul (a j))
  simp only [Finset.sum_add_distrib, mul_add, ← add_assoc] at H
  exact H
end Geo382879

open Set Matrix OMA.S_mo_382879
namespace Geo382879
variable {n : ℕ} {U : Set (Coord n)} {g : Coord n → Matrix (Fin n) (Fin n) ℝ}
lemma lowered (x : Coord n) (hp : (g x).PosDef) (i j k : Fin n) :
    (∑ m, g x i m * christoffel g x m j k) =
      1/2 * (metricDeriv g x j i k + metricDeriv g x k i j - metricDeriv g x i j k) := by
  let b := fun l => metricDeriv g x j l k + metricDeriv g x k l j - metricDeriv g x l j k
  have h : g x *ᵥ ((g x)⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), one_mulVec]
  rw [show metricDeriv g x j i k + metricDeriv g x k i j - metricDeriv g x i j k =
    (g x *ᵥ ((g x)⁻¹ *ᵥ b)) i from (congrFun h i).symm]
  simp only [mulVec, dotProduct, christoffel, b, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma lower_accel (x v : Coord n) (hp : (g x).PosDef) (i : Fin n) :
    (g x *ᵥ (geodesicField g (x,v)).2) i =
      -(1/2) * ∑ j, ∑ k,
        (metricDeriv g x j i k + metricDeriv g x k i j - metricDeriv g x i j k) * v j * v k := by
  change (∑ m, g x i m * (-(∑ j, ∑ k, christoffel g x m j k * v j * v k))) = _
  simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.sum_neg_distrib, ← mul_assoc, ← Finset.sum_mul]
  rw [lowered x hp]
  ring

lemma deriv_decomp (x v : Coord n) (i j : Fin n) :
    fieldDiff g x v i j = ∑ k, metricDeriv g x k i j * v k := by
  let L := fderiv ℝ (fun y => g y i j) x
  have hv : ∑ k, v k • (Pi.single k (1:ℝ) : Coord n) = v := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  change L v = ∑ k, L (Pi.single k 1) * v k
  conv => lhs; rw [← hv, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]
end Geo382879

open Set Matrix OMA.S_mo_382879
namespace Geo382879
variable {n : ℕ} {U : Set (Coord n)} {g : Coord n → Matrix (Fin n) (Fin n) ℝ}
lemma accel_contract (x v : Coord n) (hp : (g x).PosDef) :
    v ⬝ᵥ (g x *ᵥ (geodesicField g (x,v)).2) =
      -(1/2) * (v ⬝ᵥ (fieldDiff g x v *ᵥ v)) := by
  let f : Fin n → Fin n → Fin n → ℝ := fun i j k =>
    metricDeriv g x i j k * v i * v j * v k
  have hswap : (∑ i, ∑ j, ∑ k, f j i k) = ∑ i, ∑ j, ∑ k, f i j k :=
    Finset.sum_comm
  calc
    _ = -(1/2) * ∑ i, ∑ j, ∑ k, (f j i k + f k i j - f i j k) := by
      unfold dotProduct
      simp only [lower_accel x v hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      unfold f
      ring
    _ = -(1/2) * ∑ i, ∑ j, ∑ k, f k i j := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap, add_sub_cancel_left]
    _ = _ := by
      congr 1
      change _ = ∑ i, v i * (∑ j, fieldDiff g x v i j * v j)
      simp only [deriv_decomp, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      unfold f
      ring

lemma conserved (x v : Coord n) (hp : (g x).PosDef)
    (hd : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) :
    Along (x,v) (geodesicField g (x,v)) (sqNorm g) 0 := by
  let w := (geodesicField g (x,v)).2
  have h := length_along x v w hd
  have symm : (g x)ᵀ = g x := by
    ext i j
    simpa using hp.isHermitian.apply i j
  have hw : w ⬝ᵥ (g x *ᵥ v) = v ⬝ᵥ (g x *ᵥ w) := by
    rw [dotProduct_comm, dotProduct_mulVec v, ← mulVec_transpose, symm]
  have hw' : v ⬝ᵥ (g x *ᵥ w) = -(1/2) * (v ⬝ᵥ (fieldDiff g x v *ᵥ v)) :=
    accel_contract x v hp
  rw [hw, hw', show ∀ z : ℝ, -(1/2) * z + z + -(1/2) * z = 0 by intro z; ring] at h
  exact h
end Geo382879

open Set Matrix OMA.S_mo_382879
namespace Geo382879
variable {n : ℕ} {U : Set (Coord n)} {g : Coord n → Matrix (Fin n) (Fin n) ℝ}
lemma down (q : (Coord n × Coord n) × ℝ) :
    ∃ L : ((Coord n × Coord n) × ℝ) →L[ℝ] (Coord n × Coord n),
      HasFDerivAt blowDown L q ∧ q.2 • L (blownUpField g q) = geodesicField g (blowDown q) := by
  have a := hasFDerivAt_fst (𝕜 := ℝ) (p := q)
  have b := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have c := (hasFDerivAt_fst (𝕜 := ℝ) (p := q.1)).comp q a
  have d := (hasFDerivAt_snd (𝕜 := ℝ) (p := q.1)).comp q a
  have e := c.prodMk (b.smul d)
  refine ⟨_, e, ?_⟩
  ext i
  · rfl
  · change q.2 * (q.2 * (-(∑ j, ∑ k, christoffel g q.1.1 i j k * q.1.2 j * q.1.2 k)) +
      (0:ℝ) * q.1.2 i) = -(∑ j, ∑ k, christoffel g q.1.1 i j k * (q.2 * q.1.2 j) * (q.2 * q.1.2 k))
    simp only [zero_mul, add_zero, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring

lemma constancy {a b : ℝ} {f : ℝ → ℝ} (hf : ∀ t ∈ Ioo a b, HasDerivAt f 0 t)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) : f s = f t :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx).deriv) hs ht
end Geo382879

open OMA.S_mo_382879 Set Matrix Geo382879
theorem OMA.solution : type_of% @OMA.S_mo_382879.main := by
  intro n U g hu hs hp
  have henergy (p : Coord n × Coord n) (hx : p.1 ∈ U) :
      Along p (geodesicField g p) (sqNorm g) 0 := by
    apply conserved p.1 p.2 (hp p.1 hx)
    intro i j
    exact ((hs i j).differentiableOn (by simp) _ hx).differentiableAt (hu.mem_nhds hx)
  refine ⟨fun x _ v => singular x v, polar_bij hp, ?_, polar_zero hp, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨x,v⟩,r⟩ ⟨⟨hx,_⟩,hr⟩
    change r = 0 at hr
    subst r
    exact ⟨hx, zero_smul ℝ v⟩
  · intro q _
    obtain ⟨L,hL,he⟩ := down (g := g) q
    rw [hL.fderiv]
    exact he
  · intro q hq
    obtain ⟨L,hL,he⟩ := henergy q.1 hq.1.1
    rw [hL.fderiv]
    exact ⟨he, rfl⟩
  · intro q hq he
    exact unit_ne hq.1.2 (congrArg (fun z => z.1.1) he)
  · intro a b γ hγ t₀ ht₀ h₀
    have hpr (t : ℝ) (ht : t ∈ Ioo a b) :
        HasDerivAt (fun t => (γ t).1) (geodesicField g (γ t).1) t := by
      have e := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t ht).2
      exact e
    have hr (t : ℝ) (ht : t ∈ Ioo a b) : (γ t).2 = (γ t₀).2 := by
      apply constancy (f := fun s => (γ s).2) _ ht ht₀
      intro s hs'
      have e := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ s)).comp_hasDerivAt s (hγ s hs').2
      exact e
    constructor
    · intro t ht
      refine ⟨⟨⟨(hγ t ht).1, ?_⟩, ?_⟩, hr t ht, hpr t ht⟩
      · have hz (s : ℝ) (hs' : s ∈ Ioo a b) :
            HasDerivAt (fun u => sqNorm g (γ u).1) 0 s := by
          obtain ⟨L,hL,he⟩ := henergy (γ s).1 (hγ s hs').1
          rw [← he]
          exact hL.comp_hasDerivAt s (hpr s hs')
        exact (constancy hz ht ht₀).trans h₀.1.2
      · rw [hr t ht]
        exact h₀.2
    · intro s hs'
      let r := (γ t₀).2
      obtain ⟨L,hL,he⟩ := down (g := g) (γ (r*s))
      have ht : HasDerivAt (fun u => r*u) r s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul r
      have hc := hL.comp_hasDerivAt (r*s) (hγ (r*s) hs').2
      have heq := hc.scomp s ht
      rw [hr (r*s) hs'] at he
      rw [← he]
      exact heq

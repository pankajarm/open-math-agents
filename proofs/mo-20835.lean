import OMAStatements.S_mo_20835
import Mathlib

namespace OMA_H_S
open OMA.S_mo_20835

lemma rot0 : rotMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat]

lemma curv_add (A B : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ)
    (a1 : DifferentiableAt ℝ (fun x => (A (x, q.2)).2) q.1)
    (a2 : DifferentiableAt ℝ (fun y => (A (q.1, y)).1) q.2)
    (b1 : DifferentiableAt ℝ (fun x => (B (x, q.2)).2) q.1)
    (b2 : DifferentiableAt ℝ (fun y => (B (q.1, y)).1) q.2) :
    curvature (fun z => ((A z).1 + (B z).1, (A z).2 + (B z).2)) q
      = curvature A q + curvature B q := by
  unfold curvature
  simp only
  rw [deriv_fun_add a1 b1, deriv_fun_add a2 b2]
  ring

lemma sqpos (p q : ℝ × ℝ) (h : q ≠ p) : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≠ 0 := by
  intro h0
  apply h
  have h1 : (q.1 - p.1) ^ 2 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
  have h2 : (q.2 - p.2) ^ 2 = 0 := by nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
  have h3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
  have h4 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  exact Prod.ext (by linarith) (by linarith)

lemma vx (p q : ℝ × ℝ) (c : ℝ) (h : q ≠ p) :
    HasDerivAt (fun x => (vortexConn p c (x, q.2)).2)
      ((c * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) - c * (q.1 - p.1) * (2 * (q.1 - p.1)))
        / ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) ^ 2) q.1 := by
  unfold vortexConn
  simp only
  have n : HasDerivAt (fun x => c * (x - p.1)) c q.1 := by
    simpa using ((hasDerivAt_id q.1).sub_const p.1).const_mul c
  have d : HasDerivAt (fun x => (x - p.1) ^ 2 + (q.2 - p.2) ^ 2) (2 * (q.1 - p.1)) q.1 := by
    simpa using (((hasDerivAt_id q.1).sub_const p.1).pow 2).add_const ((q.2 - p.2) ^ 2)
  exact n.div d (sqpos p q h)

lemma vy (p q : ℝ × ℝ) (c : ℝ) (h : q ≠ p) :
    HasDerivAt (fun y => (vortexConn p c (q.1, y)).1)
      ((-c * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) - -c * (q.2 - p.2) * (2 * (q.2 - p.2)))
        / ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) ^ 2) q.2 := by
  unfold vortexConn
  simp only
  have n : HasDerivAt (fun y => -c * (y - p.2)) (-c) q.2 := by
    simpa using ((hasDerivAt_id q.2).sub_const p.2).const_mul (-c)
  have d : HasDerivAt (fun y => (q.1 - p.1) ^ 2 + (y - p.2) ^ 2) (2 * (q.2 - p.2)) q.2 := by
    simpa using (((hasDerivAt_id q.2).sub_const p.2).pow 2).const_add ((q.1 - p.1) ^ 2)
  exact n.div d (sqpos p q h)

lemma main3 (q : ℝ × ℝ) : ∀ (pts : List ((ℝ × ℝ) × ℝ)), (∀ pc ∈ pts, q ≠ pc.1) →
    DifferentiableAt ℝ (fun x => (multiVortexConn pts (x, q.2)).2) q.1 ∧
    DifferentiableAt ℝ (fun y => (multiVortexConn pts (q.1, y)).1) q.2 ∧
    curvature (multiVortexConn pts) q = 0 := by
  intro pts
  induction pts with
  | nil =>
    intro _
    refine ⟨?_, ?_, ?_⟩
    · simp [multiVortexConn]
    · simp [multiVortexConn]
    · simp [curvature, multiVortexConn]
  | cons hd rest ih =>
    intro h
    obtain ⟨p, c⟩ := hd
    have hp : q ≠ p := h (p, c) (by simp)
    obtain ⟨b1, b2, b3⟩ := ih (fun pc hpc => h pc (List.mem_cons_of_mem _ hpc))
    have a1 := (vx p q c hp).differentiableAt
    have a2 := (vy p q c hp).differentiableAt
    refine ⟨a1.add b1, a2.add b2, ?_⟩
    have := curv_add (vortexConn p c) (multiVortexConn rest) q a1 a2 b1 b2
    refine this.trans ?_
    rw [b3, add_zero]
    unfold curvature
    rw [(vx p q c hp).deriv, (vy p q c hp).deriv]
    have := sqpos p q hp
    field_simp
    ring

lemma circ (p : ℝ × ℝ) (c r : ℝ) (hr : 0 < r) :
    holAngle (vortexConn p c) (circleLoop p r) 0 (2 * Real.pi) = 2 * Real.pi * c := by
  unfold holAngle
  have : ∀ t, ((vortexConn p c (circleLoop p r t)).1 * deriv (fun s => (circleLoop p r s).1) t +
      (vortexConn p c (circleLoop p r t)).2 * deriv (fun s => (circleLoop p r s).2) t) = c := by
    intro t
    have d1 : deriv (fun s => (circleLoop p r s).1) t = r * -Real.sin t :=
      (((Real.hasDerivAt_cos t).const_mul r).const_add p.1).deriv
    have d2 : deriv (fun s => (circleLoop p r s).2) t = r * Real.cos t :=
      (((Real.hasDerivAt_sin t).const_mul r).const_add p.2).deriv
    rw [d1, d2]
    simp only [vortexConn, circleLoop, add_sub_cancel_left]
    have e : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq t
    rw [e]
    have := hr.ne'
    field_simp
    linear_combination c * Real.sin_sq_add_cos_sq t
  simp only [this]
  simp

lemma rot1 (c : ℝ) : rotMat (2 * Real.pi * c) = 1 ↔ ∃ k : ℤ, c = (k : ℝ) := by
  constructor
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    simp [rotMat] at h0
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h0
    refine ⟨k, ?_⟩
    have := Real.pi_pos
    have : (2 * Real.pi) * (c - k) = 0 := by linear_combination -hk
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith
  · rintro ⟨k, rfl⟩
    have h1 : Real.cos (2 * Real.pi * k) = 1 := by
      rw [mul_comm]; exact Real.cos_int_mul_two_pi k
    have h2 : Real.sin (2 * Real.pi * k) = 0 := by
      have : 2 * Real.pi * k = ((2 * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [this]; exact Real.sin_int_mul_pi _
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat, h1, h2]

end OMA_H_S

open OMA.S_mo_20835 in
theorem OMA.solution : type_of% @OMA.S_mo_20835.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro A f γ a b hab hd hi
    have h : holAngle A γ a b = 0 := by
      unfold holAngle
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hab, sub_self]
    exact ⟨h, by unfold holonomy; rw [h, OMA_H_S.rot0]⟩
  · intro q
    have hD : q.1 ^ 2 + q.2 ^ 2 + 1 ≠ 0 := by positivity
    have hz : (q.1 ^ 2 + q.2 ^ 2 - 1) / (q.1 ^ 2 + q.2 ^ 2 + 1) ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq hD]; intro h; linarith
    refine ⟨?_, ?_, ?_⟩
    · show _ = (1:ℝ)
      simp only [stereoInv]
      field_simp
      ring
    · intro h
      exact hz (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h)
    · have e : 1 - (q.1 ^ 2 + q.2 ^ 2 - 1) / (q.1 ^ 2 + q.2 ^ 2 + 1) = 2 / (q.1 ^ 2 + q.2 ^ 2 + 1) := by
        field_simp
        ring
      simp only [stereo, stereoInv, e]
      refine Prod.ext ?_ ?_ <;> · simp only; field_simp
  · rintro ⟨x, y, z⟩ hs hn
    have hs' : x ^ 2 + y ^ 2 + z ^ 2 = 1 := hs
    have hz : 1 - z ≠ 0 := by
      intro h
      have hz1 : z = 1 := by linarith
      subst hz1
      have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact hn (by rw [hx, hy]; rfl)
    have e : (x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2 + 1 = 2 / (1 - z) := by
      field_simp
      linear_combination hs'
    have e2 : (x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2 - 1 = 2 * z / (1 - z) := by
      have : (x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2 - 1 = 2 / (1 - z) - 2 := by
        linear_combination e
      rw [this]; field_simp; ring
    simp only [stereo, stereoInv, e, e2]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> · simp only; field_simp
  · intro γ a b
    have h : holAngle (fun _ => (0, 0)) (stereo ∘ γ) a b = 0 := by simp [holAngle]
    exact ⟨h, by unfold holonomy; rw [h, OMA_H_S.rot0]⟩
  · intro pts q h
    exact (OMA_H_S.main3 q pts h).2.2
  · intro p c r hr
    have h := OMA_H_S.circ p c r hr
    refine ⟨h, ?_⟩
    unfold holonomy
    rw [h]
    exact OMA_H_S.rot1 c
  · intro G _ r
    constructor
    · have : (fun (ρ : FreeGroup (Fin r) →* G) (i : Fin r) => ρ (FreeGroup.of i))
          = FreeGroup.lift.symm := by
        funext ρ i; simp [FreeGroup.lift]
      rw [this]
      exact Equiv.bijective _
    · intro ρ
      constructor
      · exact fun h i => h _
      · intro h w
        have : ρ = 1 := FreeGroup.ext_hom _ _ (fun i => by simp [h i])
        simp [this]

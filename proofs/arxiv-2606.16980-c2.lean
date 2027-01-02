import OMAStatements.S_arxiv_2606_16980_c2
import Mathlib

namespace CSModes

open Real OMA.S_arxiv_2606_16980_c2

/-! ### Algebra -/

section alg
variable (cr sr ct st ca sa N : ℝ)

/-- `α'` -/
noncomputable def Al : ℝ := N * (ca / sr) * (ct / st - st / ct) - (2 * N + 1) * (cr / sr) * sa

/-- `κ_t` -/
noncomputable def Kt : ℝ := N * (ca / sr * (ct / st - st / ct) - 2 * (cr / sr * sa))

/-- half the logarithmic derivative of `(EG)^(n-1)` -/
noncomputable def Bt : ℝ := N * (2 * (cr / sr * ca) + (ct / st - st / ct) * (sa / sr))

/-- `|A|²` -/
noncomputable def A2 : ℝ := N * (ca / sr * (st / ct) + cr / sr * sa) ^ 2 +
  N * (cr / sr * sa - ca / sr * (ct / st)) ^ 2 + Kt cr sr ct st ca sa N ^ 2

/-- derivative of `κ_t` -/
noncomputable def dK (al : ℝ) : ℝ :=
  N * (((-sa * al) * sr - ca * (cr * ca)) / sr ^ 2 * (ct / st - st / ct) +
      ca / sr * (((-st * (sa / sr)) * st - ct * (ct * (sa / sr))) / st ^ 2 -
        ((ct * (sa / sr)) * ct - st * (-st * (sa / sr))) / ct ^ 2) -
    2 * (((-sr * ca) * sr - cr * (cr * ca)) / sr ^ 2 * sa + cr / sr * (ca * al)))

/-- derivative of `Bt` -/
noncomputable def dB (al : ℝ) : ℝ :=
  N * (2 * (((-sr * ca) * sr - cr * (cr * ca)) / sr ^ 2 * ca + cr / sr * (-sa * al)) +
      ((((-st * (sa / sr)) * st - ct * (ct * (sa / sr))) / st ^ 2 -
        ((ct * (sa / sr)) * ct - st * (-st * (sa / sr))) / ct ^ 2) * (sa / sr) +
      (ct / st - st / ct) * (((ca * al) * sr - sa * (cr * ca)) / sr ^ 2)))

variable {cr sr ct st ca sa N}
variable (h1 : cr ^ 2 + sr ^ 2 - 1 = 0) (h2 : ca ^ 2 + sa ^ 2 - 1 = 0) (h3 : ct ^ 2 + st ^ 2 - 1 = 0)
  (hs : sr ≠ 0) (hc : ct ≠ 0) (ht : st ≠ 0)
include h1 h2 h3 hs hc ht

lemma alg_f : dB cr sr ct st ca sa N (Al cr sr ct st ca sa N) =
    A2 cr sr ct st ca sa N - N / (sr ^ 2 * ct ^ 2) - N / (sr ^ 2 * st ^ 2) := by
  have h : dB cr sr ct st ca sa N (Al cr sr ct st ca sa N) -
      (A2 cr sr ct st ca sa N - N / (sr ^ 2 * ct ^ 2) - N / (sr ^ 2 * st ^ 2)) =
      (-2*N*ca^2*ct^2*st^2 * (cr ^ 2 + sr ^ 2 - 1) - N*(ct^2 + st^2)^2 * (ca ^ 2 + sa ^ 2 - 1)
        - N*(ct^2 + st^2) * (ct ^ 2 + st ^ 2 - 1)) / (ct^2*sr^2*st^2) := by
    unfold dB A2 Kt Al; field_simp; ring
  rw [h1, h2, h3] at h
  simp only [mul_zero, sub_zero, zero_div] at h
  linarith

lemma alg_0 : dK cr sr ct st ca sa N (Al cr sr ct st ca sa N) * (cr * ca * ct - sa * st) +
      Kt cr sr ct st ca sa N * (((-sr * ca) * ca + cr * (-sa * Al cr sr ct st ca sa N)) * ct +
        cr * ca * (-st * (sa / sr)) - (ca * Al cr sr ct st ca sa N * st + sa * (ct * (sa / sr)))) +
      Bt cr sr ct st ca sa N * (Kt cr sr ct st ca sa N * (cr * ca * ct - sa * st)) +
      (A2 cr sr ct st ca sa N - N / (sr ^ 2 * ct ^ 2)) * (cr * sa * ct + ca * st) = 0 := by
  have h : dK cr sr ct st ca sa N (Al cr sr ct st ca sa N) * (cr * ca * ct - sa * st) +
      Kt cr sr ct st ca sa N * (((-sr * ca) * ca + cr * (-sa * Al cr sr ct st ca sa N)) * ct +
        cr * ca * (-st * (sa / sr)) - (ca * Al cr sr ct st ca sa N * st + sa * (ct * (sa / sr)))) +
      Bt cr sr ct st ca sa N * (Kt cr sr ct st ca sa N * (cr * ca * ct - sa * st)) +
      (A2 cr sr ct st ca sa N - N / (sr ^ 2 * ct ^ 2)) * (cr * sa * ct + ca * st) =
      (-N*ca*ct^2*st*(ca^2*ct^2 - ca^2*st^2 - 4*ca*cr*ct*sa*st + 2*sa^2*st^2) *
          (cr ^ 2 + sr ^ 2 - 1)
        + N*st^2*(ct^2 + st^2)*(ca*st + cr*ct*sa) * (ca ^ 2 + sa ^ 2 - 1)
        + N*st^2*(ca*st + cr*ct*sa) * (ct ^ 2 + st ^ 2 - 1)) / (ct^2*sr^2*st^2) := by
    unfold dK Bt A2 Kt Al; field_simp; ring
  rw [h, h1, h2, h3]; simp

lemma alg_1 : dK cr sr ct st ca sa N (Al cr sr ct st ca sa N) * (cr * ca * st + sa * ct) +
      Kt cr sr ct st ca sa N * (((-sr * ca) * ca + cr * (-sa * Al cr sr ct st ca sa N)) * st +
        cr * ca * (ct * (sa / sr)) + (ca * Al cr sr ct st ca sa N * ct + sa * (-st * (sa / sr)))) +
      Bt cr sr ct st ca sa N * (Kt cr sr ct st ca sa N * (cr * ca * st + sa * ct)) +
      (A2 cr sr ct st ca sa N - N / (sr ^ 2 * st ^ 2)) * (cr * sa * st - ca * ct) = 0 := by
  have h : dK cr sr ct st ca sa N (Al cr sr ct st ca sa N) * (cr * ca * st + sa * ct) +
      Kt cr sr ct st ca sa N * (((-sr * ca) * ca + cr * (-sa * Al cr sr ct st ca sa N)) * st +
        cr * ca * (ct * (sa / sr)) + (ca * Al cr sr ct st ca sa N * ct + sa * (-st * (sa / sr)))) +
      Bt cr sr ct st ca sa N * (Kt cr sr ct st ca sa N * (cr * ca * st + sa * ct)) +
      (A2 cr sr ct st ca sa N - N / (sr ^ 2 * st ^ 2)) * (cr * sa * st - ca * ct) =
      (-N*ca*ct*st^2*(ca^2*ct^2 - ca^2*st^2 - 4*ca*cr*ct*sa*st - 2*ct^2*sa^2) *
          (cr ^ 2 + sr ^ 2 - 1)
        - N*ct^2*(ct^2 + st^2)*(ca*ct - cr*sa*st) * (ca ^ 2 + sa ^ 2 - 1)
        - N*ct^2*(ca*ct - cr*sa*st) * (ct ^ 2 + st ^ 2 - 1)) / (ct^2*sr^2*st^2) := by
    unfold dK Bt A2 Kt Al; field_simp; ring
  rw [h, h1, h2, h3]; simp

omit h2 h3 in
lemma alg_2 : dK cr sr ct st ca sa N (Al cr sr ct st ca sa N) * (-sr * ca) +
      Kt cr sr ct st ca sa N * (-(cr * ca) * ca + -sr * (-sa * Al cr sr ct st ca sa N)) +
      Bt cr sr ct st ca sa N * (Kt cr sr ct st ca sa N * (-sr * ca)) +
      A2 cr sr ct st ca sa N * (-sr * sa) = 0 := by
  have h : dK cr sr ct st ca sa N (Al cr sr ct st ca sa N) * (-sr * ca) +
      Kt cr sr ct st ca sa N * (-(cr * ca) * ca + -sr * (-sa * Al cr sr ct st ca sa N)) +
      Bt cr sr ct st ca sa N * (Kt cr sr ct st ca sa N * (-sr * ca)) +
      A2 cr sr ct st ca sa N * (-sr * sa) =
      (-2*N*ca^2*ct^2*sa*st^2 * (cr ^ 2 + sr ^ 2 - 1)) / (ct^2*sr*st^2) := by
    unfold dK Bt A2 Kt Al; field_simp; ring
  rw [h, h1]; simp

omit h2 h3 in
lemma nu_0 : ((-sr * ca) * sa + cr * (ca * Al cr sr ct st ca sa N)) * ct + cr * sa * (-st * (sa / sr)) +
      ((-sa * Al cr sr ct st ca sa N) * st + ca * (ct * (sa / sr))) =
    Kt cr sr ct st ca sa N * (cr * ca * ct - sa * st) := by
  have h : ((-sr * ca) * sa + cr * (ca * Al cr sr ct st ca sa N)) * ct + cr * sa * (-st * (sa / sr)) +
      ((-sa * Al cr sr ct st ca sa N) * st + ca * (ct * (sa / sr))) -
      Kt cr sr ct st ca sa N * (cr * ca * ct - sa * st) =
      (-ca*ct^2*sa*st * (cr ^ 2 + sr ^ 2 - 1)) / (ct*sr*st) := by
    unfold Kt Al; field_simp; ring
  rw [h1, mul_zero, zero_div] at h
  linarith

omit h2 h3 in
lemma nu_1 : ((-sr * ca) * sa + cr * (ca * Al cr sr ct st ca sa N)) * st + cr * sa * (ct * (sa / sr)) -
      ((-sa * Al cr sr ct st ca sa N) * ct + ca * (-st * (sa / sr))) =
    Kt cr sr ct st ca sa N * (cr * ca * st + sa * ct) := by
  have h : ((-sr * ca) * sa + cr * (ca * Al cr sr ct st ca sa N)) * st + cr * sa * (ct * (sa / sr)) -
      ((-sa * Al cr sr ct st ca sa N) * ct + ca * (-st * (sa / sr))) -
      Kt cr sr ct st ca sa N * (cr * ca * st + sa * ct) =
      (-ca*ct*sa*st^2 * (cr ^ 2 + sr ^ 2 - 1)) / (ct*sr*st) := by
    unfold Kt Al; field_simp; ring
  rw [h1, mul_zero, zero_div] at h
  linarith

omit h1 h2 h3 in
lemma nu_2 : -(cr * ca) * sa + -sr * (ca * Al cr sr ct st ca sa N) = Kt cr sr ct st ca sa N * (-sr * ca) := by
  unfold Kt Al; field_simp; ring

end alg

/-! ### Calculus -/

lemma second {I : Set ℝ} (hI : IsOpen I) {η η' : ℝ → ℝ} {c t : ℝ} (ht : t ∈ I)
    (h : ∀ x ∈ I, HasDerivAt η (η' x) x) (h' : HasDerivAt η' c t) :
    deriv η t = η' t ∧ deriv (deriv η) t = c := by
  refine ⟨(h t ht).deriv, ?_⟩
  have : deriv η =ᶠ[nhds t] η' := by
    filter_upwards [hI.mem_nhds ht] with x hx using (h x hx).deriv
  rw [this.deriv_eq, h'.deriv]

lemma cot_two {x : ℝ} (hs : sin x ≠ 0) (hc : cos x ≠ 0) :
    cos (2 * x) / sin (2 * x) = (cos x / sin x - sin x / cos x) / 2 := by
  rw [cos_two_mul', sin_two_mul]; field_simp

section prof
variable {n : ℕ} {I : Set ℝ} {r θ α : ℝ → ℝ} (h : IsProfile n I r θ α) {t : ℝ} (ht : t ∈ I)
include h ht

lemma nz : sin (r t) ≠ 0 ∧ cos (θ t) ≠ 0 ∧ sin (θ t) ≠ 0 ∧
    0 < sin (r t) ∧ 0 < cos (θ t) ∧ 0 < sin (θ t) := by
  have a := sin_pos_of_mem_Ioo (h.r_mem t ht)
  have hθ := h.θ_mem t ht
  have b : 0 < cos (θ t) := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have c : 0 < sin (θ t) := sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩
  exact ⟨a.ne', b.ne', c.ne', a, b, c⟩

/-- abbreviation for a function of the six trigonometric values -/
lemma al_eq : (2 * n - 2) * (cos (α t) / sin (r t)) * (cos (2 * θ t) / sin (2 * θ t)) -
      (2 * n - 1) * (cos (r t) / sin (r t)) * sin (α t) =
    Al (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t)) (sin (α t)) (n - 1) := by
  obtain ⟨_, b, c, _⟩ := nz h ht
  rw [cot_two c b, Al]; ring

lemma kt_eq : κt n r θ α t =
    Kt (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t)) (sin (α t)) (n - 1) := by
  obtain ⟨_, b, c, _⟩ := nz h ht
  rw [κt, cot_two c b, Kt]; ring

lemma a2_eq : normSq n r θ α t =
    A2 (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t)) (sin (α t)) (n - 1) := by
  rw [normSq, kt_eq h ht]; rfl

lemma trig : HasDerivAt (fun t => cos (r t)) (-sin (r t) * cos (α t)) t ∧
    HasDerivAt (fun t => sin (r t)) (cos (r t) * cos (α t)) t ∧
    HasDerivAt (fun t => cos (θ t)) (-sin (θ t) * (sin (α t) / sin (r t))) t ∧
    HasDerivAt (fun t => sin (θ t)) (cos (θ t) * (sin (α t) / sin (r t))) t ∧
    HasDerivAt (fun t => cos (α t)) (-sin (α t) *
      Al (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t)) (sin (α t)) (n - 1)) t ∧
    HasDerivAt (fun t => sin (α t)) (cos (α t) *
      Al (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t)) (sin (α t)) (n - 1)) t := by
  have a := h.α_eq t ht
  rw [al_eq h ht] at a
  exact ⟨(h.r_eq t ht).cos, (h.r_eq t ht).sin, (h.θ_eq t ht).cos, (h.θ_eq t ht).sin, a.cos, a.sin⟩

lemma dKt : HasDerivAt (fun t => Kt (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t))
      (sin (α t)) (n - 1))
    (dK (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t)) (sin (α t)) (n - 1)
      (Al (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t)) (sin (α t)) (n - 1))) t := by
  obtain ⟨a, b, c, _⟩ := nz h ht
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := trig h ht
  exact (((d5.div d2 a).mul ((d3.div d4 c).sub (d4.div d3 b))).sub
    (((d1.div d2 a).mul d6).const_mul 2)).const_mul _

lemma dBt : HasDerivAt (fun t => Bt (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t))
      (sin (α t)) (n - 1))
    (dB (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t)) (sin (α t)) (n - 1)
      (Al (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t)) (sin (α t)) (n - 1))) t := by
  obtain ⟨a, b, c, _⟩ := nz h ht
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := trig h ht
  exact ((((d1.div d2 a).mul d5).const_mul 2).add
    (((d3.div d4 c).sub (d4.div d3 b)).mul (d6.div d2 a))).const_mul _

lemma dlog : ((n : ℝ) - 1) / 2 * deriv (fun τ => log (E r θ τ * G r θ τ)) t =
    Bt (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t)) (sin (α t)) (n - 1) := by
  obtain ⟨a, b, c, _⟩ := nz h ht
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := trig h ht
  have hE : HasDerivAt (fun τ => E r θ τ * G r θ τ) _ t :=
    ((d2.pow 2).mul (d3.pow 2)).mul ((d2.pow 2).mul (d4.pow 2))
  have hne : E r θ t * G r θ t ≠ 0 := by unfold E G; positivity
  rw [(hE.log hne).deriv]
  simp only [E, G, Bt, Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

lemma dg0 : HasDerivAt (γ r θ 0)
    (cos (r t) * cos (α t) * cos (θ t) - sin (α t) * sin (θ t)) t := by
  obtain ⟨a, b, c, _⟩ := nz h ht
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := trig h ht
  refine (d2.mul d3).congr_deriv ?_
  field_simp
  try ring

lemma dg1 : HasDerivAt (γ r θ 1)
    (cos (r t) * cos (α t) * sin (θ t) + sin (α t) * cos (θ t)) t := by
  obtain ⟨a, b, c, _⟩ := nz h ht
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := trig h ht
  refine (d2.mul d4).congr_deriv ?_
  field_simp
  try ring

lemma dg2 : HasDerivAt (γ r θ 2) (-sin (r t) * cos (α t)) t := (trig h ht).1

lemma dn0 : HasDerivAt (ν r θ α 0)
    (Kt (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t)) (sin (α t)) (n - 1) *
      (cos (r t) * cos (α t) * cos (θ t) - sin (α t) * sin (θ t))) t := by
  obtain ⟨a, b, c, _⟩ := nz h ht
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := trig h ht
  have e : cos (r t) ^ 2 + sin (r t) ^ 2 - 1 = 0 := by linarith [sin_sq_add_cos_sq (r t)]
  exact (((d1.mul d6).mul d3).add (d5.mul d4)).congr_deriv (nu_0 e a b c)

lemma dn1 : HasDerivAt (ν r θ α 1)
    (Kt (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t)) (sin (α t)) (n - 1) *
      (cos (r t) * cos (α t) * sin (θ t) + sin (α t) * cos (θ t))) t := by
  obtain ⟨a, b, c, _⟩ := nz h ht
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := trig h ht
  have e : cos (r t) ^ 2 + sin (r t) ^ 2 - 1 = 0 := by linarith [sin_sq_add_cos_sq (r t)]
  exact (((d1.mul d6).mul d4).sub (d5.mul d3)).congr_deriv (nu_1 e a b c)

lemma dn2 : HasDerivAt (ν r θ α 2)
    (Kt (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t)) (sin (α t)) (n - 1) *
      (-sin (r t) * cos (α t))) t := by
  obtain ⟨a, b, c, _⟩ := nz h ht
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := trig h ht
  exact (d2.neg.mul d6).congr_deriv (nu_2 a b c)

end prof

lemma df {k : ℕ} {I : Set ℝ} {r θ α : ℝ → ℝ} (h : IsProfile (k + 2) I r θ α) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (f (k + 2) r θ)
      (-Bt (cos (r t)) (sin (r t)) (cos (θ t)) (sin (θ t)) (cos (α t)) (sin (α t))
        (((k + 2 : ℕ) : ℝ) - 1) * f (k + 2) r θ t) t := by
  obtain ⟨a, b, c, _⟩ := nz h ht
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := trig h ht
  have hu : HasDerivAt (fun t => (sin (r t))⁻¹ ^ 2 * (cos (θ t))⁻¹ * (sin (θ t))⁻¹) _ t :=
    (((d2.inv a).pow 2).mul (d3.inv b)).mul (d4.inv c)
  have hp := hu.pow (k + 1)
  refine hp.congr_deriv ?_
  simp only [f, Bt, show k + 2 - 1 = k + 1 from rfl, Nat.add_sub_cancel, pow_succ _ k]
  push_cast
  generalize ((sin (r t))⁻¹ ^ 2 * (cos (θ t))⁻¹ * (sin (θ t))⁻¹) ^ k = X
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply]
  field_simp
  ring

end CSModes

open CSModes Real OMA.S_arxiv_2606_16980_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_16980_c2.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  refine ⟨fun I r θ α hI h t ht => ?_, ?_⟩
  · obtain ⟨a, b, c, a', b', c'⟩ := nz h ht
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := trig h ht
    have h1 : cos (r t) ^ 2 + sin (r t) ^ 2 - 1 = 0 := by linarith [sin_sq_add_cos_sq (r t)]
    have h2 : cos (α t) ^ 2 + sin (α t) ^ 2 - 1 = 0 := by linarith [sin_sq_add_cos_sq (α t)]
    have h3 : cos (θ t) ^ 2 + sin (θ t) ^ 2 - 1 = 0 := by linarith [sin_sq_add_cos_sq (θ t)]
    refine ⟨⟨by unfold f; positivity, ?_⟩, ?_, ?_, ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := second hI ht (fun x hx => df h hx) ((dBt h ht).neg.mul (df h ht))
      have := alg_f (N := ((k + 2 : ℕ) : ℝ) - 1) h1 h2 h3 a b c
      rw [S, dlog h ht, a2_eq h ht, e1, e2, this, E, G]
      simp only [Pi.neg_apply]
      ring
    · obtain ⟨e1, e2⟩ := second hI ht (fun x hx => dn0 h hx)
        ((dKt h ht).mul (((d1.mul d5).mul d3).sub (d6.mul d4)))
      have := alg_0 (N := ((k + 2 : ℕ) : ℝ) - 1) h1 h2 h3 a b c
      rw [S, dlog h ht, a2_eq h ht, e1, e2, E, G]
      simp only [ν, Matrix.cons_val_zero, Pi.mul_apply, Pi.sub_apply]
      linear_combination -this
    · obtain ⟨e1, e2⟩ := second hI ht (fun x hx => dn1 h hx)
        ((dKt h ht).mul (((d1.mul d5).mul d4).add (d6.mul d3)))
      have := alg_1 (N := ((k + 2 : ℕ) : ℝ) - 1) h1 h2 h3 a b c
      rw [S, dlog h ht, a2_eq h ht, e1, e2, E, G]
      simp only [ν, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.mul_apply, Pi.add_apply]
      linear_combination -this
    · obtain ⟨e1, e2⟩ := second hI ht (fun x hx => dn2 h hx)
        ((dKt h ht).mul (d2.neg.mul d5))
      have := alg_2 (ca := cos (α t)) (sa := sin (α t)) (N := ((k + 2 : ℕ) : ℝ) - 1) h1 a b c
      rw [S, dlog h ht, a2_eq h ht, e1, e2, E, G]
      simp only [ν, Matrix.cons_val, Pi.mul_apply, Pi.neg_apply]
      linear_combination -this
    · intro i
      rw [kt_eq h ht]
      fin_cases i
      · exact (dn0 h ht).deriv.trans (congrArg _ (dg0 h ht).deriv.symm)
      · exact (dn1 h ht).deriv.trans (congrArg _ (dg1 h ht).deriv.symm)
      · exact (dn2 h ht).deriv.trans (congrArg _ (dg2 h ht).deriv.symm)
  · refine ⟨fun t _ => ⟨by positivity, by linarith [pi_pos]⟩, fun t ht => ht, fun t _ => ?_,
      fun t _ => ?_, fun t _ => ?_⟩
    · simpa using hasDerivAt_const t (π / 2)
    · exact (hasDerivAt_id' t).congr_deriv (by simp)
    · simpa using hasDerivAt_const t (π / 2)

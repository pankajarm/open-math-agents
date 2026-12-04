import OMAStatements.S_mo_435603
import Mathlib

namespace W290

def J (f : ℝ → ℝ) (x a b c : ℝ) : Prop :=
  AnalyticAt ℝ f x ∧ f x = a ∧ deriv f x = b ∧ deriv (deriv f) x = c

lemma J_congr {f : ℝ → ℝ} {x a b c a' b' c' : ℝ} (h : J f x a b c) (ha : a = a') (hb : b = b')
    (hc : c = c') : J f x a' b' c' := by
  subst ha hb hc; exact h

lemma J_const (k x : ℝ) : J (fun _ => k) x k 0 0 := by
  refine ⟨analyticAt_const, rfl, by simp, by simp⟩

lemma J_id (x : ℝ) : J (fun z => z) x x 1 0 := by
  refine ⟨analyticAt_id, rfl, by simp, ?_⟩
  have : deriv (fun z : ℝ => z) = fun _ => 1 := deriv_id''
  rw [this]; simp

lemma J_add {f g : ℝ → ℝ} {x a b c a' b' c' : ℝ} (hf : J f x a b c) (hg : J g x a' b' c') :
    J (fun z => f z + g z) x (a + a') (b + b') (c + c') := by
  obtain ⟨hf, hf0, hf1, hf2⟩ := hf
  obtain ⟨hg, hg0, hg1, hg2⟩ := hg
  refine ⟨hf.add hg, by simp [hf0, hg0], ?_, ?_⟩
  · refine (hf.differentiableAt.hasDerivAt.add hg.differentiableAt.hasDerivAt).deriv.trans ?_
    rw [hf1, hg1]
  · have e : deriv (fun z => f z + g z) =ᶠ[nhds x] fun z => deriv f z + deriv g z := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
      exact (hfz.differentiableAt.hasDerivAt.add hgz.differentiableAt.hasDerivAt).deriv
    rw [e.deriv_eq]
    refine (hf.deriv.differentiableAt.hasDerivAt.add
      hg.deriv.differentiableAt.hasDerivAt).deriv.trans ?_
    rw [hf2, hg2]

lemma J_mul {f g : ℝ → ℝ} {x a b c a' b' c' : ℝ} (hf : J f x a b c) (hg : J g x a' b' c') :
    J (fun z => f z * g z) x (a * a') (b * a' + a * b') (c * a' + 2 * (b * b') + a * c') := by
  obtain ⟨hf, hf0, hf1, hf2⟩ := hf
  obtain ⟨hg, hg0, hg1, hg2⟩ := hg
  refine ⟨hf.mul hg, by simp [hf0, hg0], ?_, ?_⟩
  · refine (hf.differentiableAt.hasDerivAt.mul hg.differentiableAt.hasDerivAt).deriv.trans ?_
    rw [hf1, hg1, hf0, hg0]
  · have e : deriv (fun z => f z * g z) =ᶠ[nhds x] fun z => deriv f z * g z + f z * deriv g z := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
      exact (hfz.differentiableAt.hasDerivAt.mul hgz.differentiableAt.hasDerivAt).deriv
    rw [e.deriv_eq]
    refine ((hf.deriv.differentiableAt.hasDerivAt.mul hg.differentiableAt.hasDerivAt).add
      (hf.differentiableAt.hasDerivAt.mul hg.deriv.differentiableAt.hasDerivAt)).deriv.trans ?_
    rw [hf0, hf1, hf2, hg0, hg1, hg2]
    ring

lemma J_inv {f : ℝ → ℝ} {x a b c : ℝ} (hf : J f x a b c) (ha : a ≠ 0) :
    J (fun z => (f z)⁻¹) x a⁻¹ (-b / a ^ 2) ((2 * b ^ 2 - a * c) / a ^ 3) := by
  obtain ⟨hf, hf0, hf1, hf2⟩ := hf
  have hx : f x ≠ 0 := by rw [hf0]; exact ha
  refine ⟨hf.inv hx, by simp [hf0], ?_, ?_⟩
  · refine (hf.differentiableAt.hasDerivAt.inv hx).deriv.trans ?_
    rw [hf1, hf0]
  · have e : deriv (fun z => (f z)⁻¹) =ᶠ[nhds x] fun z => -deriv f z / f z ^ 2 := by
      filter_upwards [hf.eventually_analyticAt, hf.continuousAt.eventually_ne hx] with z hfz hz
      exact (hfz.differentiableAt.hasDerivAt.inv hz).deriv
    rw [e.deriv_eq]
    refine ((hf.deriv.differentiableAt.hasDerivAt.neg).div
      (hf.differentiableAt.hasDerivAt.pow 2) (pow_ne_zero 2 hx)).deriv.trans ?_
    simp only [Pi.pow_apply, Pi.neg_apply]
    rw [hf0, hf1, hf2]
    field_simp
    ring

open OMA.S_mo_435603

noncomputable def phi : Forest → ℝ
  | .nil => 0
  | .cons k s => 8 * (count k : ℝ) ^ 2 + 8 * (count k : ℝ) - 2 + phi k + phi s

lemma key (f : Forest) :
    J (branchSum f) 1 (width f) (2 * count f - width f) (phi f + 2 * width f) := by
  induction f with
  | nil =>
    exact J_congr (J_const 0 1) (by simp [width]) (by simp [count, width])
      (by simp [phi, width])
  | cons k s ihk ihs =>
    have hD := J_add (J_const ((width k : ℝ) + 1) 1) (J_mul (J_const (-1) 1) (J_mul (J_id 1) ihk))
    have hD' : J (fun z => (width k : ℝ) + 1 + (-1) * (z * branchSum k z)) 1 1
        (-(2 * count k)) (-(4 * count k + phi k)) :=
      J_congr hD (by ring) (by ring) (by ring)
    have hE := J_inv hD' one_ne_zero
    have hT := J_add (J_mul (J_id 1) hE) ihs
    exact J_congr hT (by simp [width]) (by simp [width, count]; ring)
      (by simp [width, phi]; ring)

lemma sm (f : Forest) (hw : 0 < width f) :
    (width f : ℝ) * secondMoment f = 6 * count f + phi f := by
  have hw' : (width f : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have h := J_mul (J_const (1 / (width f : ℝ)) 1) (J_mul (J_id 1) (key f))
  obtain ⟨-, -, h1, h2⟩ := h
  have e : returnGen f = fun z => (1 / (width f : ℝ)) * (z * branchSum f z) := rfl
  unfold secondMoment
  rw [e, h1, h2]
  field_simp
  ring

lemma phi_le (f : Forest) : phi f ≤ (8 * (count f : ℝ) ^ 3 - 14 * count f) / 3 := by
  induction f with
  | nil => simp [phi, count]
  | cons k s ihk ihs =>
    simp only [phi, count]
    push_cast
    have ha : (0 : ℝ) ≤ count k + 1 := by positivity
    have hb : (0 : ℝ) ≤ count s := by positivity
    nlinarith [mul_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)]

lemma count_path (m : ℕ) : count (path m) = m := by
  induction m with
  | zero => rfl
  | succ n ih => simp [path, count, ih]

lemma phi_path (m : ℕ) : phi (path m) = (8 * (m : ℝ) ^ 3 - 14 * m) / 3 := by
  induction m with
  | zero => simp [path, phi]
  | succ n ih =>
    simp only [path, phi, count_path, ih]
    push_cast
    ring

end W290

open OMA.S_mo_435603 in
theorem OMA.solution : type_of% @OMA.S_mo_435603.main := by
  refine ⟨fun f hw => ?_, fun m hm => ?_⟩
  · rw [W290.sm f hw]
    have := W290.phi_le f
    linarith
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hw : width (path (n + 1)) = 1 := by simp [path, width]
    have := W290.sm (path (n + 1)) (by rw [hw]; norm_num)
    rw [hw, W290.phi_path, W290.count_path] at this
    push_cast at this ⊢
    linarith

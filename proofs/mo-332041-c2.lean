import OMAStatements.S_mo_332041_c2
import Mathlib.Order.Filter.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Prod

open OMA.S_mo_332041_c2

open Filter

private lemma n0 (z : V) : 0 ≤ normSq z := add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma ze (z : V) (h : normSq z = 0) : z = 0 := by
  unfold normSq at h
  apply Prod.ext
  · change z.1 = 0
    nlinarith [sq_nonneg z.2]
  · change z.2 = 0
    nlinarith [sq_nonneg z.1]

private lemma flux {s : ℝ} (hs : 0 < s) {w : ℝ → ℝ} (hw : Weight w)
    (a b : V) (h : a ≠ b) :
    s * w (normSq b) * dot b (a-b) < s * w (normSq a) * dot a (a-b) := by
  obtain ⟨hw0, hp, hm⟩ := hw
  have h1 : 0 < normSq (a-b) :=
    lt_of_le_of_ne (n0 _) (fun e => h (sub_eq_zero.mp (ze _ e.symm)))
  have h2 : 0 < w (normSq a) + w (normSq b) := by
    have hwA := hw0.trans (hm _ _ le_rfl (n0 a))
    have hwB := hw0.trans (hm _ _ le_rfl (n0 b))
    rcases (n0 a).eq_or_lt with ha|ha
    · rcases (n0 b).eq_or_lt with hb|hb
      · exact (h ((ze a ha.symm).trans (ze b hb.symm).symm)).elim
      · exact add_pos_of_nonneg_of_pos hwA (hp _ hb)
    · exact add_pos_of_pos_of_nonneg (hp _ ha) hwB
  have h3 : 0 ≤ (w (normSq a) - w (normSq b)) * (normSq a - normSq b) := by
    rcases le_total (normSq a) (normSq b) with hab|hab
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm _ _ (n0 _) hab)) (sub_nonpos.mpr hab)
    · exact mul_nonneg (sub_nonneg.mpr (hm _ _ (n0 _) hab)) (sub_nonneg.mpr hab)
  rw [mul_assoc, mul_assoc]
  apply mul_lt_mul_of_pos_left _ hs
  have eq : 2 * (w (normSq a) * dot a (a-b) - w (normSq b) * dot b (a-b)) =
      (w (normSq a) + w (normSq b)) * normSq (a-b) +
      (w (normSq a) - w (normSq b)) * (normSq a - normSq b) := by
    simp only [normSq, dot, Prod.fst_sub, Prod.snd_sub]
    ring
  linarith only [eq, h3, mul_pos h2 h1]

private lemma compareTrace {Ω B : Type} {S : Setup Ω B} {σ f : Ω → ℝ}
    {w : ℝ → ℝ} (hw : Weight w) (hs : ∀ᶠ x in S.ae, 0 < σ x)
    {u v : Data Ω B} {c : ℝ} (hu : weak S σ f w u) (hv : weak S σ f w v)
    (h : ∀ b, u.tr b ≤ v.tr b + c) : ∀ᶠ x in S.ae, u.val x ≤ v.val x + c := by
  let φ := trunc u v c
  have hφ : S.test φ := S.trunc_test u v c hu.1 hv.1 h
  obtain ⟨iu, eu⟩ := hu.2 φ hφ
  obtain ⟨iv, ev⟩ := hv.2 φ hφ
  have cmp (x : Ω) (hx : 0 < σ x) :
      φ.grad x = 0 ∨ integrand σ w v φ x < integrand σ w u φ x := by
    by_cases hc : v.val x + c < u.val x
    · by_cases he : u.grad x = v.grad x
      · left
        simp [φ, trunc, hc, he]
      · right
        simpa only [integrand, φ, trunc, if_pos hc] using flux hx hw _ _ he
    · left
      simp [φ, trunc, hc]
  have hEq := S.eq_ae _ _ iv iu (ev.trans eu.symm) (hs.mono fun x hx => by
    rcases cmp x hx with hz|hlt
    · simp [integrand, hz, dot]
    · exact hlt.le)
  have hz : ∀ᶠ x in S.ae, φ.grad x = 0 :=
    (hs.and hEq).mono fun x hx => (cmp x hx.1).resolve_right (not_lt_of_ge hx.2.ge)
  apply (S.zero φ hφ hz).mono
  intro x hx
  have hi : u.val x - v.val x - c ≤ 0 := (le_max_left _ _).trans_eq hx
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_332041_c2.main := by
  intro Ω B S σ f w hw hs u v c hu hv
  refine ⟨compareTrace hw hs hu hv, ?_⟩
  intro h
  have h₁ : ∀ b, u.tr b ≤ v.tr b + c := fun b => by linarith [(abs_le.mp (h b)).2]
  have h₂ : ∀ b, v.tr b ≤ u.tr b + c := fun b => by linarith [(abs_le.mp (h b)).1]
  apply ((compareTrace hw hs hu hv h₁).and (compareTrace hw hs hv hu h₂)).mono
  intro x hx
  exact abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩

import OMAStatements.S_mo_499570_c2
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_499570_c2

section

variable [TopologicalSpace ℝ] [OrderTopology ℝ] [ContinuousMul ℝ]

omit [ContinuousMul ℝ] in
private lemma constant_int (u : ℝ → ℝ) (hu : Continuous u)
    (hi : ∀ x, ∃ k : ℤ, u x = k) (x y : ℝ) : u x = u y := by
  have aux (a b : ℝ) : ¬ u a < u b := by
    intro h
    obtain ⟨k, hk⟩ := hi a
    obtain ⟨l, hl⟩ := hi b
    rw [hk, hl] at h
    have hkl : k < l := Int.cast_lt.mp h
    have hsucc : ((k + 1 : ℤ) : ℝ) ≤ l := Int.cast_le.mpr (by omega)
    rw [Int.cast_add, Int.cast_one] at hsucc
    obtain ⟨z, hz⟩ := intermediate_value_univ a b hu
      (show (k : ℝ) + 1/2 ∈ Set.Icc (u a) (u b) from ⟨by linarith, by linarith⟩)
    obtain ⟨j, hj⟩ := hi z
    rcases le_or_gt j k with h₁ | h₁
    · have : (j : ℝ) ≤ k := Int.cast_le.mpr h₁
      linarith
    · have hh : ((k + 1 : ℤ) : ℝ) ≤ j := Int.cast_le.mpr (by omega)
      rw [Int.cast_add, Int.cast_one] at hh
      linarith
  exact le_antisymm (le_of_not_gt (aux y x)) (le_of_not_gt (aux x y))

private lemma shift (f : FrameLift) (b : Bool) (x : ℝ) :
    f.angle b (x + 1) - f.angle b x = winding f b := by
  have hc : Continuous (fun z : ℝ => f.angle b (z + 1) - f.angle b z) :=
    ((f.cont b).comp (continuous_id.add continuous_const)).sub (f.cont b)
  simpa only [zero_add, winding] using constant_int _ hc (f.deck b) x 0

private lemma half_shift (f : FrameLift) (hf : Strict f) (b : Bool) (x : ℝ) :
    2 * (f.angle b (x + 1/2) - f.angle b x) = winding f b := by
  have hc : Continuous (fun z : ℝ => 2 * (f.angle b (z + 1/2) - f.angle b z)) :=
    continuous_const.mul (((f.cont b).comp (continuous_id.add continuous_const)).sub (f.cont b))
  have he := constant_int _ hc (hf b) x (x + 1/2)
  rw [show x + 1/2 + 1/2 = x + 1 by ring] at he
  linarith [shift f b x]

omit [OrderTopology ℝ] [ContinuousMul ℝ] in
private lemma winding_int (f : FrameLift) (b : Bool) :
    ∃ k : ℤ, winding f b = k := by
  simpa only [zero_add, winding] using f.deck b 0

private lemma necessity {s : Bool} {f g : FrameLift} (h : Joined s f g) : SameData f g := by
  obtain ⟨hs, H, hc, h₀, h₁, hd, _⟩ := h
  refine ⟨hs, fun b => ?_⟩
  have cont : Continuous (fun t : ℝ => H b (t, 1) - H b (t, 0)) :=
    ((hc b).comp (continuous_id.prodMk continuous_const)).sub
      ((hc b).comp (continuous_id.prodMk continuous_const))
  have steps (t : ℝ) : ∃ k : ℤ, H b (t, 1) - H b (t, 0) = k := by
    simpa only [zero_add] using hd b t 0
  simpa only [h₀, h₁, winding] using constant_int _ cont steps 0 1

private lemma interpolate {s : Bool} {f g : FrameLift} (h : SameData f g)
    (hs : s = true → Strict f ∧ Strict g) : Joined s f g := by
  let H := fun (b : Bool) (p : ℝ × ℝ) =>
    (1 - p.1) * f.angle b p.2 + p.1 * g.angle b p.2
  refine ⟨h.1, H, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    exact ((continuous_const.sub continuous_fst).mul ((f.cont b).comp continuous_snd)).add
      (continuous_fst.mul ((g.cont b).comp continuous_snd))
  · simp [H]
  · simp [H]
  · intro b t x
    obtain ⟨k, hk⟩ := winding_int f b
    refine ⟨k, ?_⟩
    have e₁ := (shift f b x).trans hk
    have e₂ := (shift g b x).trans ((h.2 b).symm.trans hk)
    simp only [H]
    rw [sub_eq_iff_eq_add.mp e₁, sub_eq_iff_eq_add.mp e₂]
    ring
  · intro ht b t x
    obtain ⟨k, hk⟩ := winding_int f b
    refine ⟨k, ?_⟩
    have e₁ := (half_shift f (hs ht).1 b x).trans hk
    have e₂ := (half_shift g (hs ht).2 b x).trans ((h.2 b).symm.trans hk)
    simp only [H]
    linarith only [e₁, e₂, congrArg (fun u : ℝ => t * u) e₁,
      congrArg (fun u : ℝ => t * u) e₂]

end

theorem OMA.solution : type_of% @OMA.S_mo_499570_c2.main := by
  intro _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro f
    let g : FrameLift := {
      sheet := f.sheet
      angle := fun b x => f.angle b (x + 1/2)
      cont := fun b => (f.cont b).comp (continuous_id.add continuous_const)
      deck := by
        intro b x
        rw [show x + 1 + 1/2 = x + 1/2 + 1 by ring]
        exact f.deck b _
    }
    refine ⟨g, rfl, fun _ _ => rfl, interpolate ⟨rfl, ?_⟩ (by simp)⟩
    intro b
    change winding f b = f.angle b (1 + 1/2) - f.angle b (0 + 1/2)
    rw [zero_add, add_comm (1 : ℝ), shift]
  · intro f g
    exact ⟨⟨necessity, fun h => interpolate h (by simp)⟩,
      fun hf hg => ⟨necessity, fun h => interpolate h (fun _ => ⟨hf, hg⟩)⟩⟩
  · intro f
    let g : FrameLift := {
      sheet := f.sheet
      angle := fun b x => winding f b * x
      cont := fun b => continuous_const.mul continuous_id
      deck := by
        intro b x
        obtain ⟨k, hk⟩ := winding_int f b
        exact ⟨k, by rw [← hk]; ring⟩
    }
    refine ⟨g, ?_, interpolate ⟨rfl, ?_⟩ (by simp)⟩
    · intro b x
      obtain ⟨k, hk⟩ := winding_int f b
      refine ⟨k, ?_⟩
      simp only [g, ← hk]
      ring
    · intro b
      change winding f b = winding f b * 1 - winding f b * 0
      ring

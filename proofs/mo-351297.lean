import OMAStatements.S_mo_351297
import Mathlib

namespace OMA_H_C
open OMA.S_mo_351297.BallPDE MeasureTheory Set Laplacian

lemma ground_neg {n : ℕ} {t : ℝ} {u : FieldOn n} (h : ground 3 t u) :
    ground 3 t (-u) := by
  have hs := h.1
  rcases hs with ⟨hd, hb, he, hp⟩
  refine ⟨⟨hd.neg, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp [hb x hx]
  · intro x hx
    refine ⟨Or.inr ⟨3, by norm_num⟩, ?_⟩
    have e := (he x hx).2
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at e ⊢
    rw [InnerProductSpace.laplacian_neg]
    simp only [Pi.neg_apply, neg_neg]
    calc
      Δ u x = -(t * u x + u x ^ 3) := by rw [← e, neg_neg]
      _ = _ := by ring
  · simpa only [Pi.neg_apply, neg_sq] using hp
  · intro v hv
    have ee : energy 3 t (-u) = energy 3 t u := by
      unfold energy
      congr 1
      funext x
      simp only [fderiv_neg, norm_neg, Pi.neg_apply, neg_sq]
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num]
      simp only [Real.rpow_natCast]
      ring
    rw [ee]
    exact h.2 v hv
end OMA_H_C

open OMA.S_mo_351297.BallPDE MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_351297.main := by
  classical
  intro h
  have ha : admissible 3 3 := by norm_num [admissible]
  obtain ⟨hf, hex⟩ := h 3 3 ha
  have h1 : (1 : ℝ) ∈ Ioo 0 (first 3) := ⟨by norm_num, hf⟩
  let v := Classical.choose (hex 1 h1)
  have hv : ground 3 1 v := Classical.choose_spec (hex 1 h1)
  have hp : 0 < pairing v v := by
    simpa only [pairing, pow_two] using hv.1.2.2.2
  let U : ℝ → FieldOn 3 := fun t =>
    if t = 1 then v else
    if ht : t ∈ Ioo 0 (first 3) then
      let w := Classical.choose (hex t ht)
      if pairing v w ≤ 0 then w else -w
    else 0
  have hu : family 3 U := by
    intro t ht
    by_cases e : t = 1
    · subst t
      simpa [U] using hv
    · have hw := Classical.choose_spec (hex t ht)
      simp only [U, if_neg e, dif_pos ht]
      split
      · exact hw
      · exact OMA_H_C.ground_neg hw
  have hn : ∀ t ∈ Ioo 0 (first 3), t ≠ 1 → pairing v (U t) ≤ 0 := by
    intro t ht e
    simp only [U, if_neg e, dif_pos ht]
    split
    · assumption
    · rename_i hw
      unfold pairing at *
      simp only [Pi.neg_apply, mul_neg, integral_neg]
      linarith
  have hc : ¬ ContinuousAt (fun t => pairing v (U t)) 1 := by
    intro hc
    have hpos : ∀ᶠ t in nhds (1 : ℝ), 0 < pairing v (U t) :=
      hc.eventually (lt_mem_nhds (show 0 < pairing v (U 1) by simpa [U] using hp))
    have hmem : ∀ᶠ t in nhds (1 : ℝ), t ∈ Ioo 0 (first 3) :=
      isOpen_Ioo.mem_nhds h1
    have he : ∀ᶠ t in nhdsWithin (1 : ℝ) ({1}ᶜ), False := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hpos,
        eventually_nhdsWithin_of_eventually_nhds hmem, self_mem_nhdsWithin] with t ht hm he
      exact (not_lt_of_ge (hn t hm (by simpa using he))) ht
    haveI : (nhdsWithin (1 : ℝ) ({1}ᶜ)).NeBot := inferInstance
    exact he.exists.choose_spec
  exact ⟨3, 3, ha, hf, U, v, hu, hv.1.1, hc, fun hd => hc hd.continuousAt⟩

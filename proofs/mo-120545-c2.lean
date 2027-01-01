import OMAStatements.S_mo_120545_c2
import Mathlib

namespace RootsC2
open Set Filter Topology OMA.S_mo_120545_c2

variable {n p : ℕ} {c d : Fin (n + 1) → ℝ}

lemma term_lt (hp : Odd p) {c u v : ℝ} (hc : 0 < c) (huv : u < v) (h : 0 < u * v) :
    c / v ^ p < c / u ^ p := by
  have h1 : u ^ p < v ^ p := hp.strictMono_pow huv
  have h2 : 0 < u ^ p * v ^ p := by rw [← mul_pow]; exact pow_pos h p
  have hu : u ^ p ≠ 0 := left_ne_zero_of_mul h2.ne'
  have hv : v ^ p ≠ 0 := right_ne_zero_of_mul h2.ne'
  have : c / u ^ p - c / v ^ p = c * (v ^ p - u ^ p) / (u ^ p * v ^ p) := by field_simp
  have h3 : 0 < c * (v ^ p - u ^ p) / (u ^ p * v ^ p) :=
    div_pos (mul_pos hc (sub_pos.2 h1)) h2
  linarith

lemma gap (hd : StrictMono d) (i : Fin n) (j : Fin (n + 1)) :
    d j ≤ d i.castSucc ∨ d i.succ ≤ d j := by
  rcases le_or_gt j i.castSucc with h | h
  · exact Or.inl (hd.monotone h)
  · exact Or.inr (hd.monotone (Fin.castSucc_lt_iff_succ_le.1 h))

lemma anti (hp : Odd p) (hc : ∀ i, 0 < c i) (hd : StrictMono d) (i : Fin n) :
    StrictAntiOn (f p c d) (Ioo (d i.castSucc) (d i.succ)) := by
  intro x hx y hy hxy
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
  refine term_lt hp (hc j) (by linarith) ?_
  rcases gap hd i j with h | h
  · exact mul_pos (by linarith [hx.1]) (by linarith [hy.1])
  · exact mul_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hy.2])

lemma cont {x : ℝ} (s : Finset (Fin (n + 1))) (hx : ∀ i ∈ s, x ≠ d i) :
    ContinuousAt (fun x => ∑ i ∈ s, c i / (x - d i) ^ p) x := by
  refine tendsto_finsetSum _ fun i hi => ?_
  have : (x - d i) ^ p ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (hx i hi))
  exact ContinuousAt.div (by fun_prop) (by fun_prop) this

lemma split (j : Fin (n + 1)) : f p c d =
    fun x => (∑ i ∈ Finset.univ.erase j, c i / (x - d i) ^ p) + c j / (x - d j) ^ p := by
  ext x
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ j)]; rfl

lemma top_right (hp : Odd p) (hc : ∀ i, 0 < c i) (hd : StrictMono d) (j : Fin (n + 1)) :
    Tendsto (f p c d) (𝓝[>] d j) atTop := by
  rw [split j]
  refine Tendsto.add_atTop
    ((cont (Finset.univ.erase j) (fun i hi h => (Finset.ne_of_mem_erase hi)
      (hd.injective h).symm)).tendsto.mono_left nhdsWithin_le_nhds) ?_
  have h1 : Tendsto (fun x => (x - d j) ^ p) (𝓝[>] d j) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun x => (x - d j) ^ p) (d j) := by fun_prop
      have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (d j)))
      simpa [hp.pos.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have h : 0 < x - d j := sub_pos.2 hx
      exact pow_pos h p
  simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (hc j)

lemma bot_left (hp : Odd p) (hc : ∀ i, 0 < c i) (hd : StrictMono d) (j : Fin (n + 1)) :
    Tendsto (f p c d) (𝓝[<] d j) atBot := by
  rw [split j]
  refine Tendsto.add_atBot
    ((cont (Finset.univ.erase j) (fun i hi h => (Finset.ne_of_mem_erase hi)
      (hd.injective h).symm)).tendsto.mono_left nhdsWithin_le_nhds) ?_
  have h1 : Tendsto (fun x => (x - d j) ^ p) (𝓝[<] d j) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun x => (x - d j) ^ p) (d j) := by fun_prop
      have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (d j)))
      simpa [hp.pos.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have h : x - d j < 0 := sub_neg.2 hx
      exact hp.pow_neg h
  simpa [div_eq_mul_inv] using (tendsto_inv_nhdsLT_zero.comp h1).const_mul_atBot (hc j)

lemma root (hp : Odd p) (hc : ∀ i, 0 < c i) (hd : StrictMono d) (i : Fin n) :
    ∃ r ∈ Ioo (d i.castSucc) (d i.succ), f p c d r = 0 := by
  have hlt : d i.castSucc < d i.succ := hd Fin.castSucc_lt_succ
  obtain ⟨x, hx, hx1⟩ := ((top_right hp hc hd i.castSucc).eventually_gt_atTop 0 |>.and
    (Ioo_mem_nhdsGT hlt)).exists
  obtain ⟨y, hy, hy1⟩ := ((bot_left hp hc hd i.succ).eventually_lt_atBot 0 |>.and
    (Ioo_mem_nhdsLT hlt)).exists
  have hconv : ContinuousOn (f p c d) (Ioo (d i.castSucc) (d i.succ)) := by
    intro z hz
    refine (cont Finset.univ fun j _ h => ?_).continuousWithinAt
    rcases gap hd i j with h' | h'
    · linarith [hz.1]
    · linarith [hz.2]
  obtain ⟨r, hr, h0⟩ := isPreconnected_Ioo.intermediate_value hy1 hx1 hconv ⟨hy.le, hx.le⟩
  exact ⟨r, hr, h0⟩

lemma out (hp : Odd p) (hc : ∀ i, 0 < c i) (hd : StrictMono d) (x : ℝ) (hne : ∀ i, x ≠ d i) (h0 : f p c d x = 0) :
    ∃ i : Fin n, x ∈ Ioo (d i.castSucc) (d i.succ) := by
  have hlow : d 0 < x := by
    by_contra h
    have hneg : f p c d x < 0 := by
      refine Finset.sum_neg (fun i _ => div_neg_of_pos_of_neg (hc i) (hp.pow_neg ?_))
        Finset.univ_nonempty
      have h1 : x < d 0 := lt_of_le_of_ne (not_lt.1 h) (hne 0)
      have h2 : d 0 ≤ d i := hd.monotone (Fin.zero_le i)
      linarith
    linarith
  by_contra hcon
  push Not at hcon
  have hall : ∀ i : Fin (n + 1), d i < x := by
    intro i
    induction i using Fin.induction with
    | zero => exact hlow
    | succ i ih =>
      by_contra h
      exact hcon i ⟨ih, lt_of_le_of_ne (not_lt.1 h) (hne _)⟩
  have : 0 < f p c d x :=
    Finset.sum_pos (fun i _ => div_pos (hc i) (pow_pos (sub_pos.2 (hall i)) p)) Finset.univ_nonempty
  linarith

end RootsC2

open Set OMA.S_mo_120545_c2 RootsC2 in
theorem OMA.solution : type_of% @OMA.S_mo_120545_c2.main := by
  refine ⟨?_, ?_⟩
  · intro p a b c x hb
    have : a + b * x = b * (x - (-(a / b))) := by field_simp; ring
    rw [this, mul_pow, div_div]
  intro n p c d hp hc hd
  have hout : ∀ x : ℝ, (∀ i, x ≠ d i) → f p c d x = 0 →
      ∃ i : Fin n, x ∈ Ioo (d i.castSucc) (d i.succ) := out hp hc hd
  have hroot : ∀ i : Fin n, ∃ r ∈ Ioo (d i.castSucc) (d i.succ), f p c d r = 0 := root hp hc hd
  refine ⟨?_, hout, ?_⟩
  · intro i
    obtain ⟨r, hr, h0⟩ := hroot i
    refine ⟨r, hr, h0, fun x hx => ?_, fun x hx => ?_⟩
    · have := anti hp hc hd i ⟨hx.1, hx.2.trans hr.2⟩ hr hx.2
      rwa [h0] at this
    · have := anti hp hc hd i hr ⟨hr.1.trans hx.1, hx.2⟩ hx.1
      rwa [h0] at this
  · choose r hr h0 using hroot
    have hinj : Function.Injective r := by
      intro i j h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 : d i.succ ≤ d j.castSucc := hd.monotone (by rw [Fin.le_def]; simpa using hlt)
        linarith [(hr i).2, (hr j).1]
      · have h1 : d j.succ ≤ d i.castSucc := hd.monotone (by rw [Fin.le_def]; simpa using hlt)
        linarith [(hr j).2, (hr i).1]
    have hset : {x : ℝ | (∀ i, x ≠ d i) ∧ f p c d x = 0} = r '' univ := by
      ext x
      constructor
      · rintro ⟨hne, hx⟩
        obtain ⟨i, hi⟩ := hout x hne hx
        exact ⟨i, mem_univ _, (anti hp hc hd i).injOn (hr i) hi ((h0 i).trans hx.symm)⟩
      · rintro ⟨i, -, rfl⟩
        refine ⟨fun j h => ?_, h0 i⟩
        rcases gap hd i j with h' | h'
        · linarith [(hr i).1]
        · linarith [(hr i).2]
    rw [hset, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

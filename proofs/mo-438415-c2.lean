import OMAStatements.S_mo_438415_c2
import Mathlib

namespace PdeC2
open Set Filter Topology OMA.S_mo_438415_c2

lemma deriv_nonneg_right {f : ℝ → ℝ} {a d : ℝ} (hf : HasDerivAt f d a)
    (h : ∀ᶠ t in 𝓝[>] a, f a ≤ f t) : 0 ≤ d := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono (s := Ioi a) (t := {a}ᶜ) a (fun t ht => ne_of_gt (mem_Ioi.1 ht)))
  refine ge_of_tendsto h1 ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht hta
  have hta : a < t := hta
  rw [slope_def_field]
  exact div_nonneg (by linarith) (by linarith)

lemma min_second {g : ℝ → ℝ} {a : ℝ} (h : IsLocalMin g a) (hc : ContinuousAt g a) :
    0 ≤ deriv (deriv g) a := by
  by_contra hneg
  push Not at hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hneg h.deriv_eq_zero hc
  have hconst : g =ᶠ[𝓝 a] fun _ => g a := by
    filter_upwards [h, hmax] with y h1 h2
    exact le_antisymm h2 h1
  have h2 : deriv (deriv g) a = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  linarith

/-- The algebra at a touching point. -/
lemma touch {A L M m z p q z' p' q' r r' d : ℝ} (hA : 1 < A) (hz : z < 0) (hmz : m ≤ -z)
    (hm : 0 < m) (hM : 0 < M) (hL : M < L * m) (h0 : z' = A * z) (h1 : p' = A * p)
    (h2 : A * q ≤ q') (hr : r = (q * z - p ^ 2) / z ^ 2) (hr' : r' = (q' * z' - p' ^ 2) / z' ^ 2)
    (hlow : -M ≤ r) (hd : d = r' - (-(L * (A - 1)) * z + A * r)) : d < 0 := by
  have hA0 : 0 < A := by linarith
  have hz2 : 0 < z ^ 2 := by have := hz.ne; positivity
  have hr1 : r' ≤ r := by
    rw [hr, hr', h0, h1]
    have : (q' * (A * z) - (A * p) ^ 2) / (A * z) ^ 2 = ((q' / A) * z - p ^ 2) / z ^ 2 := by
      have := hz.ne; field_simp
    rw [this]
    refine div_le_div_of_nonneg_right ?_ hz2.le
    have h3 : q ≤ q' / A := by rw [le_div_iff₀ hA0]; linarith
    nlinarith [mul_le_mul_of_nonpos_right h3 hz.le]
  have hL0 : 0 < L := by
    by_contra h; push Not at h; nlinarith
  have h4 : M < L * (-z) := hL.trans_le (mul_le_mul_of_nonneg_left hmz hL0.le)
  have h5 : 0 < (A - 1) * (L * (-z) - M) := mul_pos (by linarith) (by linarith)
  have h6 : 0 ≤ (A - 1) * (r + M) := mul_nonneg (by linarith) (by linarith)
  rw [hd]
  nlinarith

/-- Comparison with a time shift `η` and a factor `1 + ε e^(-Lt)`. -/
lemma compare {v w : ℝ → ℝ → ℝ} (hv : IsSol v) (hw : IsSol w) {t₀ η : ℝ} (hη : 0 < η)
    (ht₀ : η < t₀) (ht₁ : t₀ < 1) : ∃ L : ℝ, ∀ ε > 0, ∀ x ∈ Icc (0 : ℝ) 1,
      (1 + ε * Real.exp (-L * t₀)) * v (t₀ - η) x ≤ w t₀ x := by
  -- lower bound of |v| on the shifted rectangle
  obtain ⟨m, hm, hmv⟩ : ∃ m > 0, ∀ t ∈ Icc (t₀ - η) (1 - η), ∀ x ∈ Icc (0 : ℝ) 1, m ≤ -v t x := by
    have hK : IsCompact (Icc (t₀ - η) (1 - η) ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hsub : Icc (t₀ - η) (1 - η) ×ˢ Icc (0 : ℝ) 1 ⊆ Ioo 0 1 ×ˢ Icc 0 1 := by
      rintro ⟨t, x⟩ ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by simp at h1; linarith, by simp at h2; linarith⟩, h3⟩
    obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn
      ⟨(t₀ - η, 0), ⟨⟨le_rfl, by simp; linarith⟩, by simp⟩⟩ (hv.cont.mono hsub)
    refine ⟨-v p.1 p.2, by linarith [(hv.range p.1 (hsub hp).1 p.2 (hsub hp).2).2], ?_⟩
    intro t ht x hx
    have := hmax (show (t, x) ∈ _ from ⟨ht, hx⟩)
    simp at this
    linarith
  obtain ⟨M₀, hM₀⟩ := hv.lower (1 - η) (by linarith)
  let M := |M₀| + 1
  have hM : 0 < M := by positivity
  have hMv : ∀ t ∈ Ioc (0 : ℝ) (1 - η), ∀ x ∈ Ioo (0 : ℝ) 1, -M ≤ deriv (fun s => v s x) t := by
    intro t ht x hx
    have h1 := hM₀ t ht x hx
    have h2 := le_abs_self M₀
    simp only [M]; linarith
  let L := (M + 1) / m
  have hL : M < L * m := by simp only [L]; rw [div_mul_cancel₀ _ hm.ne']; linarith
  refine ⟨L, fun ε hε => ?_⟩
  let A : ℝ → ℝ := fun t => 1 + ε * Real.exp (-L * t)
  have hA : ∀ t, 1 < A t := fun t => by simp only [A]; linarith [mul_pos hε (Real.exp_pos (-L * t))]
  have hAd : ∀ t, HasDerivAt A (-(L * (A t - 1))) t := by
    intro t
    have h1 := ((((hasDerivAt_id t).const_mul (-L)).exp).const_mul ε).const_add 1
    refine h1.congr_deriv ?_
    simp only [A, id]; ring
  have hAc : Continuous A := by fun_prop
  let D : ℝ × ℝ → ℝ := fun p => w p.1 p.2 - A p.1 * v (p.1 - η) p.2
  let dom : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Icc 0 1
  let K : Set (ℝ × ℝ) := Icc t₀ 1 ×ˢ Icc 0 1
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let B : Set (ℝ × ℝ) := {p | p ∈ Ico t₀ 1 ×ˢ Icc (0 : ℝ) 1 ∧ D p ≤ 0}
  have hBdom : B ⊆ dom := fun p hp => ⟨⟨by linarith [hp.1.1.1], hp.1.1.2⟩, hp.1.2⟩
  have hBK : B ⊆ K := fun p hp => ⟨⟨hp.1.1.1, hp.1.1.2.le⟩, hp.1.2⟩
  -- the shifted function is continuous up to t = 1
  have hshift : ∀ p ∈ K, Tendsto (fun q : ℝ × ℝ => A q.1 * v (q.1 - η) q.2) (𝓝[B] p)
      (𝓝 (A p.1 * v (p.1 - η) p.2)) := by
    intro p hp
    have h1 : ContinuousWithinAt (fun q : ℝ × ℝ => v q.1 q.2) dom (p.1 - η, p.2) :=
      hv.cont _ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
    have h2 : Tendsto (fun q : ℝ × ℝ => (q.1 - η, q.2)) (𝓝[B] p) (𝓝[dom] (p.1 - η, p.2)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 - η, q.2)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact ⟨⟨by linarith [hq.1.1.1], by linarith [hq.1.1.2]⟩, hq.1.2⟩
    have h3 : Tendsto (fun q : ℝ × ℝ => A q.1) (𝓝[B] p) (𝓝 (A p.1)) :=
      (hAc.comp continuous_fst).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact h3.mul (h1.tendsto.comp h2)
  have hBclosed : IsClosed B := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have hpK : p ∈ K := closure_minimal hBK hKc.isClosed hp
    have hne : (𝓝[B] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
    have hsh := hshift p hpK
    rcases lt_or_eq_of_le hpK.1.2 with h1 | h1
    · refine ⟨⟨⟨hpK.1.1, h1⟩, hpK.2⟩, ?_⟩
      have h2 : Tendsto (fun q : ℝ × ℝ => w q.1 q.2) (𝓝[B] p) (𝓝 (w p.1 p.2)) :=
        (hw.cont p ⟨⟨by linarith [hpK.1.1], h1⟩, hpK.2⟩).tendsto.mono_left (nhdsWithin_mono _ hBdom)
      refine le_of_tendsto (h2.sub hsh) ?_
      filter_upwards [self_mem_nhdsWithin] with q hq using hq.2
    · exfalso
      have hvneg := hv.range (p.1 - η) ⟨by linarith [hpK.1.1], by linarith⟩ p.2 hpK.2
      have hA1 := hA p.1
      have hge : ∀ᶠ q in 𝓝[B] p, w q.1 q.2 ≤ A q.1 * v (q.1 - η) q.2 := by
        filter_upwards [self_mem_nhdsWithin] with q hq
        have : D q ≤ 0 := hq.2
        simp only [D] at this; linarith
      by_cases hx : p.2 ∈ Ioo (0 : ℝ) 1
      · have h2 : Tendsto (fun q : ℝ × ℝ => w q.1 q.2) (𝓝[B] p) (𝓝 0) := by
          have h3 : Tendsto (fun q : ℝ × ℝ => w q.1 q.2) (𝓝[dom] p) (𝓝 0) := by
            have h5 := hw.terminal p.2 hx
            have hp1 : p = ((1 : ℝ), p.2) := Prod.ext h1 rfl
            rw [hp1]; exact h5
          exact h3.mono_left (nhdsWithin_mono _ hBdom)
        have h4 := le_of_tendsto_of_tendsto h2 hsh hge
        nlinarith [hvneg.2]
      · have hb : v (p.1 - η) p.2 = -1 := by
          have hbd := hv.boundary (p.1 - η) ⟨by linarith [hpK.1.1], by linarith⟩
          have h01 : p.2 = 0 ∨ p.2 = 1 := by
            by_contra hcon
            push Not at hcon
            exact hx ⟨lt_of_le_of_ne hpK.2.1 (Ne.symm hcon.1), lt_of_le_of_ne hpK.2.2 hcon.2⟩
          rcases h01 with h | h
          · rw [h]; exact hbd.1
          · rw [h]; exact hbd.2
        have h4 : (-1 : ℝ) ≤ A p.1 * v (p.1 - η) p.2 := by
          refine ge_of_tendsto hsh ?_
          filter_upwards [hge, self_mem_nhdsWithin] with q hq hqB
          exact (hw.range q.1 (hBdom hqB).1 q.2 (hBdom hqB).2).1.trans hq
        rw [hb] at h4; linarith
  have hBempty : B = ∅ := by
    by_contra hne
    obtain ⟨p, hpB, hmax⟩ := (hKc.of_isClosed_subset hBclosed hBK).exists_isMaxOn
      (nonempty_iff_ne_empty.2 hne) continuous_fst.continuousOn
    obtain ⟨t, x⟩ := p
    have htI : t ∈ Ico t₀ 1 := hpB.1.1
    have hxI : x ∈ Icc (0 : ℝ) 1 := hpB.1.2
    have hDle : D (t, x) ≤ 0 := hpB.2
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [htI.1], htI.2⟩
    have hts : t - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [htI.1], by linarith [htI.2]⟩
    have hafter : ∀ s ∈ Ioo t 1, ∀ y ∈ Icc (0 : ℝ) 1, 0 < D (s, y) := by
      intro s hs y hy
      by_contra hcon
      have h1 : (s, y) ∈ B := ⟨⟨⟨by linarith [htI.1, hs.1], hs.2⟩, hy⟩, not_lt.1 hcon⟩
      have h2 := hmax h1
      simp at h2
      linarith [hs.1]
    have hDc : ∀ y ∈ Icc (0 : ℝ) 1, Tendsto (fun s => D (s, y)) (𝓝[>] t) (𝓝 (D (t, y))) := by
      intro y hy
      have hc1 : ∀ (u : ℝ → ℝ → ℝ), IsSol u → ∀ r ∈ Ioo (0 : ℝ) 1, ContinuousAt (fun s => u s y) r := by
        intro u hu r hr
        have h1 : ContinuousWithinAt (fun q : ℝ × ℝ => u q.1 q.2) dom (r, y) := hu.cont _ ⟨hr, hy⟩
        have h2 : Tendsto (fun s : ℝ => (s, y)) (𝓝 r) (𝓝[dom] (r, y)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨by exact (by fun_prop : Continuous fun s : ℝ => (s, y)).tendsto r, ?_⟩
          filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs using ⟨hs, hy⟩
        exact h1.tendsto.comp h2
      have h3 : ContinuousAt (fun s => D (s, y)) t := by
        refine (hc1 w hw t ht).sub (hAc.continuousAt.mul ?_)
        exact ContinuousAt.comp (f := fun s => s - η) (g := fun s => v s y) (hc1 v hv _ hts) (by fun_prop)
      exact h3.tendsto.mono_left nhdsWithin_le_nhds
    have hDnn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ D (t, y) := by
      intro y hy
      refine ge_of_tendsto (hDc y hy) ?_
      filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs using (hafter s hs y hy).le
    have hD0 : D (t, x) = 0 := le_antisymm hDle (hDnn x hxI)
    have hxo : x ∈ Ioo (0 : ℝ) 1 := by
      have hb1 := hv.boundary _ hts
      have hb2 := hw.boundary _ ht
      have hA1 := hA t
      refine ⟨lt_of_le_of_ne hxI.1 ?_, lt_of_le_of_ne hxI.2 ?_⟩
      · rintro rfl
        simp only [D, hb1.1, hb2.1] at hD0; linarith
      · rintro rfl
        simp only [D, hb1.2, hb2.2] at hD0; linarith
    -- space derivatives
    let g : ℝ → ℝ := fun y => w t y - A t * v (t - η) y
    have hgmin : IsLocalMin g x := by
      filter_upwards [isOpen_Ioo.mem_nhds hxo] with y hy
      have h1 := hDnn y ⟨hy.1.le, hy.2.le⟩
      have h2 : g x = 0 := hD0
      rw [h2]; exact h1
    have hgd : ∀ y ∈ Ioo (0 : ℝ) 1, deriv g y = deriv (w t) y - A t * deriv (v (t - η)) y := by
      intro y hy
      exact ((hw.diff_x t ht y hy).hasDerivAt.sub
        ((hv.diff_x _ hts y hy).hasDerivAt.const_mul (A t))).deriv
    have hg2 : deriv (deriv g) x = deriv (deriv (w t)) x - A t * deriv (deriv (v (t - η))) x := by
      have h1 : deriv g =ᶠ[𝓝 x] fun y => deriv (w t) y - A t * deriv (v (t - η)) y := by
        filter_upwards [isOpen_Ioo.mem_nhds hxo] with y hy using hgd y hy
      rw [h1.deriv_eq]
      exact ((hw.diff_xx t ht x hxo).hasDerivAt.sub
        ((hv.diff_xx _ hts x hxo).hasDerivAt.const_mul (A t))).deriv
    have hgc : ContinuousAt g x :=
      (hw.diff_x t ht x hxo).continuousAt.sub ((hv.diff_x _ hts x hxo).continuousAt.const_mul _)
    have e1 : deriv (w t) x = A t * deriv (v (t - η)) x := by
      have := hgmin.deriv_eq_zero
      rw [hgd x hxo] at this; linarith
    have e2 : A t * deriv (deriv (v (t - η))) x ≤ deriv (deriv (w t)) x := by
      have := min_second hgmin hgc
      rw [hg2] at this; linarith
    have e0 : w t x = A t * v (t - η) x := by simp only [D] at hD0; linarith
    -- time derivative
    have hvt : HasDerivAt (fun s => v (s - η) x) (deriv (fun s => v s x) (t - η)) t :=
      (hv.diff_t _ hts x hxo).hasDerivAt.comp_sub_const t η
    have hDt := (hw.diff_t t ht x hxo).hasDerivAt.sub ((hAd t).mul hvt)
    have hnn := deriv_nonneg_right hDt (by
      filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
      have h1 := hafter s hs x hxI
      have h2 : D (t, x) ≤ D (s, x) := by rw [hD0]; exact h1.le
      exact h2)
    have hneg := touch (hA t) (hv.range _ hts x hxI).2
      (hmv (t - η) ⟨by linarith [htI.1], by linarith [htI.2]⟩ x hxI) hm hM hL e0 e1 e2
      (hv.pde _ hts x hxo) (hw.pde _ ht x hxo)
      (hMv (t - η) ⟨hts.1, by linarith [htI.2]⟩ x hxo) rfl
    linarith
  intro x hx
  by_contra hcon
  push Not at hcon
  have : (t₀, x) ∈ B := ⟨⟨⟨le_rfl, ht₁⟩, hx⟩, by simp only [D, A]; linarith⟩
  rw [hBempty] at this
  exact this

lemma cont_t {u : ℝ → ℝ → ℝ} (hu : IsSol u) {r y : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : ContinuousAt (fun s => u s y) r := by
  have h1 : ContinuousWithinAt (fun q : ℝ × ℝ => u q.1 q.2) (Ioo 0 1 ×ˢ Icc 0 1) (r, y) :=
    hu.cont _ ⟨hr, hy⟩
  have h2 : Tendsto (fun s : ℝ => (s, y)) (𝓝 r) (𝓝[Ioo 0 1 ×ˢ Icc 0 1] (r, y)) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨by exact (by fun_prop : Continuous fun s : ℝ => (s, y)).tendsto r, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs using ⟨hs, hy⟩
  exact h1.tendsto.comp h2

lemma le_of_sol {v w : ℝ → ℝ → ℝ} (hv : IsSol v) (hw : IsSol w) {t x : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) : v t x ≤ w t x := by
  have h1 : ∀ η ∈ Ioo 0 t, v (t - η) x ≤ w t x := by
    intro η hη
    obtain ⟨L, hL⟩ := compare hv hw hη.1 hη.2 ht.2
    have hc : Continuous fun ε : ℝ => (1 + ε * Real.exp (-L * t)) * v (t - η) x := by fun_prop
    have h2 : Tendsto (fun ε : ℝ => (1 + ε * Real.exp (-L * t)) * v (t - η) x) (𝓝[>] 0)
        (𝓝 (v (t - η) x)) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine le_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using hL ε hε x hx
  have h3 : Tendsto (fun η : ℝ => v (t - η) x) (𝓝[>] 0) (𝓝 (v t x)) := by
    have h4 : ContinuousAt (fun η : ℝ => v (t - η) x) 0 :=
      ContinuousAt.comp (f := fun η => t - η) (g := fun s => v s x)
        (by simpa using cont_t hv ht hx) (by fun_prop)
    have := h4.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine le_of_tendsto h3 ?_
  filter_upwards [Ioo_mem_nhdsGT ht.1] with η hη using h1 η hη

end PdeC2

open Set Filter Topology OMA.S_mo_438415_c2 PdeC2 in
theorem OMA.solution : type_of% @OMA.S_mo_438415_c2.main := by
  refine ⟨fun v w hv hw t ht x hx => le_antisymm (le_of_sol hv hw ht hx) (le_of_sol hw hv ht hx), ?_⟩
  rintro v hv ⟨f, g, hfg⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hh' : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le, hh.2.le⟩
  have hconst : ∀ t ∈ Ioo (0 : ℝ) 1, v t (1 / 2) = v (1 / 2) (1 / 2) := by
    intro t ht
    have h1 := (hv.boundary t ht).1
    have h2 := (hv.boundary _ hh).1
    rw [hfg t ht 0 h0] at h1
    rw [hfg _ hh 0 h0] at h2
    have hg : g 0 ≠ 0 := by intro h; rw [h] at h1; simp at h1
    have hf : f t = f (1 / 2) := mul_right_cancel₀ hg (h1.trans h2.symm)
    rw [hfg t ht _ hh', hfg _ hh _ hh', hf]
  have h1 : Tendsto (fun s : ℝ => (s, (1 / 2 : ℝ))) (𝓝[<] 1)
      (𝓝[Ioo 0 1 ×ˢ Icc 0 1] ((1 : ℝ), (1 / 2 : ℝ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((by fun_prop : Continuous fun s : ℝ => (s, (1 / 2 : ℝ))).tendsto 1).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs using ⟨hs, hh'⟩
  have h2 := (hv.terminal _ hh).comp h1
  have h3 : Tendsto (fun _ : ℝ => v (1 / 2) (1 / 2)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs using hconst s hs
  have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
  have h5 := (hv.range _ hh _ hh').2
  linarith

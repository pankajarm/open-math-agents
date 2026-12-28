import OMAStatements.S_mo_176735_c2
import Mathlib
open Finset
namespace W176735
open OMA.S_mo_176735_c2
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def w (u v : V) : ℝ :=
  if G.Adj u v then 1 / (Real.sqrt (degR G u) * Real.sqrt (degR G v)) else 0
noncomputable def L (f : V → ℝ) (u : V) : ℝ := f u - ∑ v, w G u v * f v
noncomputable def B (f g : V → ℝ) : ℝ := ∑ u, f u * L G g u
noncomputable def N (f : V → ℝ) : ℝ := ∑ u, f u ^ 2

lemma w_symm (u v : V) : w G u v = w G v u := by
  unfold w; simp only [G.adj_comm u v, mul_comm]

lemma B_symm (f g : V → ℝ) : B G f g = B G g f := by
  unfold B L
  simp only [mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  · exact sum_congr rfl fun u _ => mul_comm _ _
  · rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [w_symm G u v]; ring

lemma L_lin (f g : V → ℝ) (t : ℝ) (u : V) : L G (f + t • g) u = L G f u + t * L G g u := by
  unfold L
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sub, mul_sum]
  have : ∀ v, w G u v * (t * g v) = t * (w G u v * g v) := fun v => by ring
  simp only [this]; ring

lemma B_exp (f g : V → ℝ) (t : ℝ) :
    B G (f + t • g) (f + t • g) = B G f f + 2 * t * B G f g + t ^ 2 * B G g g := by
  have h : B G (f + t • g) (f + t • g) = B G f f + t * B G f g + t * B G g f + t ^ 2 * B G g g := by
    unfold B
    simp only [L_lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by ring
  rw [h, B_symm G g f]; ring

lemma N_exp (f g : V → ℝ) (t : ℝ) :
    N (f + t • g) = N f + 2 * t * (∑ u, f u * g u) + t ^ 2 * N g := by
  unfold N
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by ring

lemma N_pos {f : V → ℝ} (hf : f ≠ 0) : 0 < N f := by
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra h; push_neg at h; exact hf (funext h)
  unfold N
  exact lt_of_lt_of_le (by positivity) (single_le_sum (f := fun u => f u ^ 2) (fun i _ => sq_nonneg _) (mem_univ u))

lemma exists_top [Nonempty V] : ∃ (r : ℝ) (f0 : V → ℝ), f0 ≠ 0 ∧ (∀ u, L G f0 u = r * f0 u) ∧
    ∀ g : V → ℝ, B G g g ≤ r * N g := by
  have hc : IsCompact (Metric.sphere (0 : V → ℝ) 1) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : V → ℝ) 1).Nonempty :=
    ⟨fun _ => 1, by simp [pi_norm_const]⟩
  have hB : Continuous (fun f : V → ℝ => B G f f) := by unfold B L; fun_prop
  have hN : Continuous (fun f : V → ℝ => N f) := by unfold N; fun_prop
  have hcont : ContinuousOn (fun f : V → ℝ => B G f f / N f) (Metric.sphere (0 : V → ℝ) 1) := by
    apply ContinuousOn.div hB.continuousOn hN.continuousOn
    intro f hf
    have : f ≠ 0 := by rintro rfl; simp at hf
    exact (N_pos this).ne'
  obtain ⟨f0, hf0, hmax⟩ := hc.exists_isMaxOn hne hcont
  have hf0ne : f0 ≠ 0 := by rintro rfl; simp at hf0
  set r := B G f0 f0 / N f0 with hr
  have hall : ∀ g : V → ℝ, B G g g ≤ r * N g := by
    intro g
    by_cases hg : g = 0
    · subst hg; simp [B, N, L]
    have hn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hmem : (‖g‖⁻¹ • g) ∈ Metric.sphere (0 : V → ℝ) 1 := by
      simp [norm_smul, hn.ne']
    have h1 := hmax hmem
    simp only [Set.mem_setOf_eq] at h1
    have e1 : B G (‖g‖⁻¹ • g) (‖g‖⁻¹ • g) = (‖g‖⁻¹) ^ 2 * B G g g := by
      have := B_exp G (0 : V → ℝ) g ‖g‖⁻¹
      simp only [zero_add] at this
      rw [this]; simp [B, L]
    have e2 : N (‖g‖⁻¹ • g) = (‖g‖⁻¹) ^ 2 * N g := by
      have := N_exp (0 : V → ℝ) g ‖g‖⁻¹
      simp only [zero_add] at this
      rw [this]; simp [N]
    rw [e1, e2, mul_div_mul_left _ _ (by positivity)] at h1
    have := N_pos hg
    rw [div_le_iff₀ this] at h1
    exact h1
  refine ⟨r, f0, hf0ne, ?_, hall⟩
  intro u
  have hN0 := N_pos hf0ne
  have h00 : B G f0 f0 = r * N f0 := by rw [hr]; field_simp
  set g : V → ℝ := Pi.single u 1 with hg
  set a := B G f0 g - r * (∑ v, f0 v * g v) with ha
  set c := B G g g - r * N g with hcdef
  have hcle : c ≤ 0 := by have := hall g; linarith
  have key : ∀ t : ℝ, 2 * t * a + t ^ 2 * c ≤ 0 := by
    intro t
    have := hall (f0 + t • g)
    rw [B_exp, N_exp] at this
    nlinarith
  have ha0 : a = 0 := by
    have hk : 0 < |c| + 1 := by positivity
    have := key (a / (|c| + 1))
    have h2 : a ^ 2 * (2 * (|c| + 1) + c) ≤ 0 := by
      have e : 2 * (a / (|c| + 1)) * a + (a / (|c| + 1)) ^ 2 * c
          = a ^ 2 * (2 * (|c| + 1) + c) / (|c| + 1) ^ 2 := by field_simp
      rw [e] at this
      have hk2 : 0 < (|c| + 1) ^ 2 := by positivity
      rwa [div_le_iff₀ hk2, zero_mul] at this
    have h3 : 0 < 2 * (|c| + 1) + c := by have := neg_abs_le c; linarith
    have : a ^ 2 ≤ 0 := by
      by_contra h; push_neg at h; nlinarith
    nlinarith [sq_nonneg a]
  have e1 : B G f0 g = L G f0 u := by
    rw [B_symm]; unfold B; simp [hg, Pi.single_apply]
  have e2 : (∑ v, f0 v * g v) = f0 u := by simp [hg, Pi.single_apply]
  rw [ha, e1, e2] at ha0
  linarith

lemma lower (r : ℝ) (hall : ∀ g : V → ℝ, B G g g ≤ r * N g) (s t : Finset V) (hd : Disjoint s t)
    (hv : 0 < volR G s + volR G t) : 2 * (2 * crossR G s t / (volR G s + volR G t)) ≤ r := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : V → ℝ, a = fun u => if u ∈ s then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : V → ℝ, b = fun u => if u ∈ t then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : V → V → ℝ, e = fun u v => if G.Adj u v then 1 else 0 := ⟨_, rfl⟩
  have hcase : ∀ u, (a u = 1 ∧ b u = 0) ∨ (a u = 0 ∧ b u = 1) ∨ (a u = 0 ∧ b u = 0) := by
    intro u
    by_cases h1 : u ∈ s
    · have h2 : u ∉ t := Finset.disjoint_left.mp hd h1
      left; simp [ha, hb, h1, h2]
    · by_cases h2 : u ∈ t
      · right; left; simp [ha, hb, h1, h2]
      · right; right; simp [ha, hb, h1, h2]
  have hesymm : ∀ u v, e u v = e v u := by intro u v; simp [he, G.adj_comm u v]
  have he0 : ∀ u v, 0 ≤ e u v := by intro u v; rw [he]; simp only; split_ifs <;> norm_num
  have hdeg : ∀ u, degR G u = ∑ v, e u v := by
    intro u; unfold degR; rw [Finset.natCast_card_filter, he]
  have hd0 : ∀ u, 0 ≤ degR G u := by intro u; unfold degR; positivity
  have hdpos : ∀ u v, G.Adj u v → 0 < degR G u := by
    intro u v huv
    unfold degR
    exact_mod_cast Finset.card_pos.mpr ⟨v, by simp [huv]⟩
  have hind : ∀ (x : Finset V) (F : V → ℝ),
      ∑ u ∈ x, F u = ∑ u, (if u ∈ x then (1:ℝ) else 0) * F u := by
    intro x F; simp [ite_mul]
  have hcr : crossR G s t = ∑ u, ∑ v, e u v * (a u * b v) := by
    simp only [crossR, Finset.natCast_card_filter]
    rw [hind s]
    refine sum_congr rfl fun u _ => ?_
    rw [hind t, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [ha, hb, he]; ring
  obtain ⟨g, hg⟩ : ∃ g : V → ℝ, g = fun u => (a u - b u) * Real.sqrt (degR G u) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : V → V → ℝ,
    F = fun u v => e u v * ((a u - b u) ^ 2 - (a u - b u) * (a v - b v)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : V → V → ℝ, K = fun u v => e u v * (a u * b v) := ⟨_, rfl⟩
  have hB : B G g g = ∑ u, ∑ v, F u v := by
    unfold B
    refine sum_congr rfl fun u _ => ?_
    have h1 : g u * g u = ∑ v, e u v * (a u - b u) ^ 2 := by
      rw [← sum_mul, ← hdeg, hg]
      have := Real.mul_self_sqrt (hd0 u)
      simp only
      linear_combination (a u - b u) ^ 2 * this
    have h2 : ∀ v, g u * (w G u v * g v) = e u v * ((a u - b u) * (a v - b v)) := by
      intro v
      by_cases hadj : G.Adj u v
      · have p1 := hdpos u v hadj
        have p2 := hdpos v u hadj.symm
        have q1 : Real.sqrt (degR G u) ≠ 0 := (Real.sqrt_pos.mpr p1).ne'
        have q2 : Real.sqrt (degR G v) ≠ 0 := (Real.sqrt_pos.mpr p2).ne'
        simp only [w, he, hg, hadj, if_true]
        field_simp
      · simp [w, he, hadj]
    unfold L
    rw [mul_sub, mul_sum, h1, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [h2 v, hF]; ring
  have hFs : ∑ u, ∑ v, F v u = ∑ u, ∑ v, F u v := sum_comm
  have hKs : ∑ u, ∑ v, K v u = ∑ u, ∑ v, K u v := sum_comm
  have hC : crossR G s t = ∑ u, ∑ v, K u v := by rw [hcr, hK]
  have hsum : 2 * B G g g - 8 * crossR G s t
      = ∑ u, ∑ v, (F u v + F v u - 4 * K u v - 4 * K v u) := by
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hFs, hKs, ← hB, ← hC]; ring
  have hnn : 0 ≤ 2 * B G g g - 8 * crossR G s t := by
    rw [hsum]
    refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
    have e1 : F u v + F v u - 4 * K u v - 4 * K v u
        = e u v * (((a u - b u) - (a v - b v)) ^ 2 - 4 * (a u * b v) - 4 * (a v * b u)) := by
      rw [hF, hK]; simp only; rw [hesymm v u]; ring
    rw [e1]
    apply mul_nonneg (he0 u v)
    rcases hcase u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hcase v with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h1, h2, h3, h4] <;> norm_num
  have hN : N g = volR G s + volR G t := by
    unfold N volR
    rw [hind s, hind t, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    have := Real.mul_self_sqrt (hd0 u)
    have ea : (if u ∈ s then (1:ℝ) else 0) = a u := by rw [ha]
    have eb : (if u ∈ t then (1:ℝ) else 0) = b u := by rw [hb]
    rw [ea, eb, hg]; simp only
    rcases hcase u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> nlinarith
  have h4 := hall g
  rw [hN] at h4
  rw [show 2 * (2 * crossR G s t / (volR G s + volR G t))
      = 4 * crossR G s t / (volR G s + volR G t) by ring, div_le_iff₀ hv]
  linarith

noncomputable def ee (u v : V) : ℝ := if G.Adj u v then 1 else 0
lemma ee_symm (u v : V) : ee G u v = ee G v u := by simp [ee, G.adj_comm u v]
lemma ee_nonneg (u v : V) : 0 ≤ ee G u v := by unfold ee; split_ifs <;> norm_num
lemma deg_eq (u : V) : degR G u = ∑ v, ee G u v := by
  unfold degR ee; rw [Finset.natCast_card_filter]
lemma deg_nonneg (u : V) : 0 ≤ degR G u := by unfold degR; positivity
lemma deg_pos {u v : V} (huv : G.Adj u v) : 0 < degR G u := by
  unfold degR
  exact_mod_cast Finset.card_pos.mpr ⟨v, by simp [huv]⟩
lemma hind (x : Finset V) (F : V → ℝ) :
    ∑ u ∈ x, F u = ∑ u, (if u ∈ x then (1:ℝ) else 0) * F u := by simp [ite_mul]

lemma level_id (s t : Finset V) (a b : V → ℝ) (ha : a = fun u => if u ∈ s then 1 else 0)
    (hb : b = fun u => if u ∈ t then 1 else 0) :
    volR G s + volR G t - 2 * crossR G s t = (1/2) * ∑ u, ∑ v, ee G u v *
      (a u + b u + a v + b v - 2 * (a u * b v) - 2 * (a v * b u)) := by
  obtain ⟨Fa, hFa⟩ : ∃ F : V → V → ℝ, F = fun u v => ee G u v * a u := ⟨_, rfl⟩
  obtain ⟨Fb, hFb⟩ : ∃ F : V → V → ℝ, F = fun u v => ee G u v * b u := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : V → V → ℝ, K = fun u v => ee G u v * (a u * b v) := ⟨_, rfl⟩
  have h1 : volR G s = ∑ u, ∑ v, Fa u v := by
    unfold volR; rw [hind s]
    refine sum_congr rfl fun u _ => ?_
    rw [deg_eq, mul_sum, hFa, ha]
    exact sum_congr rfl fun v _ => by ring
  have h2 : volR G t = ∑ u, ∑ v, Fb u v := by
    unfold volR; rw [hind t]
    refine sum_congr rfl fun u _ => ?_
    rw [deg_eq, mul_sum, hFb, hb]
    exact sum_congr rfl fun v _ => by ring
  have h3 : crossR G s t = ∑ u, ∑ v, K u v := by
    simp only [crossR, Finset.natCast_card_filter]
    rw [hind s]
    refine sum_congr rfl fun u _ => ?_
    rw [hind t, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [hK, ha, hb]; simp only [ee]; ring
  have s1 : ∑ u, ∑ v, Fa v u = ∑ u, ∑ v, Fa u v := sum_comm
  have s2 : ∑ u, ∑ v, Fb v u = ∑ u, ∑ v, Fb u v := sum_comm
  have s3 : ∑ u, ∑ v, K v u = ∑ u, ∑ v, K u v := sum_comm
  have e : ∑ u, ∑ v, ee G u v * (a u + b u + a v + b v - 2 * (a u * b v) - 2 * (a v * b u))
      = ∑ u, ∑ v, (Fa u v + Fb u v + Fa v u + Fb v u - 2 * K u v - 2 * K v u) := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [hFa, hFb, hK]; simp only; rw [ee_symm G v u]; ring
  rw [e]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [s1, s2, s3, ← h1, ← h2, ← h3]; ring

lemma lev_nonneg (s t : Finset V) (hd : Disjoint s t) :
    0 ≤ volR G s + volR G t - 2 * crossR G s t := by
  rw [level_id G s t _ _ rfl rfl]
  apply mul_nonneg (by norm_num)
  refine sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (ee_nonneg G u v) ?_
  have hcase : ∀ u, ¬ (u ∈ s ∧ u ∈ t) := fun u h => Finset.disjoint_left.mp hd h.1 h.2
  have h1 := hcase u; have h2 := hcase v
  by_cases a1 : u ∈ s <;> by_cases a2 : u ∈ t <;> by_cases a3 : v ∈ s <;> by_cases a4 : v ∈ t <;>
    simp [a1, a2, a3, a4] at h1 h2 ⊢ <;> norm_num

lemma vol_nonneg (s : Finset V) : 0 ≤ volR G s := sum_nonneg fun u _ => deg_nonneg G u

lemma layer (h : ℝ) (hh : ∀ s t : Finset V, Disjoint s t → 0 < volR G s + volR G t →
      2 * crossR G s t / (volR G s + volR G t) ≤ h) (P : V → Prop) [DecidablePred P] :
    ∀ n, ∀ c : V → ℝ, (∀ u, 0 ≤ c u) → (univ.filter (fun u => c u ≠ 0)).card = n →
      (1 - h) * ∑ u, degR G u * c u ≤ (1/2) * ∑ u, ∑ v, ee G u v *
        (if (P u ↔ P v) then c u + c v else |c u - c v|) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hc hn
  by_cases hemp : (univ.filter (fun u => c u ≠ 0)).Nonempty
  · obtain ⟨u0, hu0, hmin⟩ := Finset.exists_min_image _ c hemp
    have hu0' : c u0 ≠ 0 := (mem_filter.mp hu0).2
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = c u0 := ⟨_, rfl⟩
    have hmpos : 0 < m := by rw [hm]; exact lt_of_le_of_ne (hc u0) (Ne.symm hu0')
    obtain ⟨i, hi⟩ : ∃ i : V → ℝ, i = fun u => if c u = 0 then 0 else 1 := ⟨_, rfl⟩
    obtain ⟨c', hc'def⟩ : ∃ c' : V → ℝ, c' = fun u => c u - m * i u := ⟨_, rfl⟩
    have hlin : ∀ u, c u = c' u + m * i u := by intro u; rw [hc'def]; ring
    have hfacts : ∀ u, (i u = 0 ∧ c' u = 0) ∨ (i u = 1 ∧ 0 ≤ c' u) := by
      intro u
      by_cases hu : c u = 0
      · left; rw [hc'def, hi]; simp [hu]
      · right
        have : m ≤ c u := by rw [hm]; exact hmin u (mem_filter.mpr ⟨mem_univ _, hu⟩)
        exact ⟨by rw [hi]; simp [hu], by rw [hc'def, hi]; simp [hu]; linarith⟩
    have hc' : ∀ u, 0 ≤ c' u := fun u => by rcases hfacts u with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    have hcard : (univ.filter (fun u => c' u ≠ 0)).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨u0, hu0, ?_⟩
        simp only [mem_filter, mem_univ, true_and, not_not]
        rw [hc'def, hi]; simp [hu0', hm]
      · intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        intro h0; apply hu
        rcases hfacts u with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · rw [hi] at h1; simp [h0] at h1
    have IH := ih _ hcard c' hc' rfl
    obtain ⟨s, hs⟩ : ∃ s : Finset V, s = univ.filter (fun u => P u ∧ c u ≠ 0) := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : Finset V, t = univ.filter (fun u => ¬ P u ∧ c u ≠ 0) := ⟨_, rfl⟩
    have hdis : Disjoint s t := by
      rw [Finset.disjoint_left]; intro u h1 h2
      rw [hs] at h1; rw [ht] at h2
      exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
    obtain ⟨a, ha⟩ : ∃ a : V → ℝ, a = fun u => if u ∈ s then 1 else 0 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : V → ℝ, b = fun u => if u ∈ t then 1 else 0 := ⟨_, rfl⟩
    have hab : ∀ u, (P u → a u = i u ∧ b u = 0) ∧ (¬ P u → a u = 0 ∧ b u = i u) := by
      intro u
      rw [ha, hb, hi, hs, ht]
      by_cases h1 : P u <;> by_cases h2 : c u = 0 <;> simp [h1, h2]
    have hlev := level_id G s t a b ha hb
    have hnn := lev_nonneg G s t hdis
    have hvol : volR G s + volR G t = ∑ u, degR G u * i u := by
      unfold volR; rw [hind s, hind t, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      have ea : (if u ∈ s then (1:ℝ) else 0) = a u := by rw [ha]
      have eb : (if u ∈ t then (1:ℝ) else 0) = b u := by rw [hb]
      rw [ea, eb]
      by_cases hp : P u
      · rw [((hab u).1 hp).1, ((hab u).1 hp).2]; ring
      · rw [((hab u).2 hp).1, ((hab u).2 hp).2]; ring
    have hlv : (1 - h) * (volR G s + volR G t) ≤ volR G s + volR G t - 2 * crossR G s t := by
      rcases (add_nonneg (vol_nonneg G s) (vol_nonneg G t)).lt_or_eq with hv | hv
      · have := hh s t hdis hv
        rw [div_le_iff₀ hv] at this; linarith
      · rw [← hv] at hnn ⊢; linarith
    have habs : ∀ u v, |c u - c v| = |c' u - c' v| + m * (i u + i v - 2 * (i u * i v)) := by
      intro u v
      rw [hlin u, hlin v]
      rcases hfacts u with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hfacts v with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rw [h1, h3]
      · rw [h2, h4]; simp
      · rw [h2]
        rw [show (0 + m * 0 - (c' v + m * 1)) = -(c' v + m) by ring, abs_neg,
          abs_of_nonneg (by linarith), show (0 - c' v) = -(c' v) by ring, abs_neg,
          abs_of_nonneg h4]; ring
      · rw [h4]
        rw [show (c' u + m * 1 - (0 + m * 0)) = c' u + m by ring,
          abs_of_nonneg (by linarith), show (c' u - 0) = c' u by ring, abs_of_nonneg h2]; ring
      · rw [show (c' u + m * 1 - (c' v + m * 1)) = c' u - c' v by ring]; ring
    have hpt : ∀ u v, (if (P u ↔ P v) then c u + c v else |c u - c v|)
        = (if (P u ↔ P v) then c' u + c' v else |c' u - c' v|)
          + m * (a u + b u + a v + b v - 2 * (a u * b v) - 2 * (a v * b u)) := by
      intro u v
      by_cases hpu : P u <;> by_cases hpv : P v
      · rw [if_pos (by tauto), if_pos (by tauto), ((hab u).1 hpu).1, ((hab u).1 hpu).2,
          ((hab v).1 hpv).1, ((hab v).1 hpv).2, hlin u, hlin v]; ring
      · rw [if_neg (by tauto), if_neg (by tauto), ((hab u).1 hpu).1, ((hab u).1 hpu).2,
          ((hab v).2 hpv).1, ((hab v).2 hpv).2, habs u v]; ring
      · rw [if_neg (by tauto), if_neg (by tauto), ((hab u).2 hpu).1, ((hab u).2 hpu).2,
          ((hab v).1 hpv).1, ((hab v).1 hpv).2, habs u v]; ring
      · rw [if_pos (by tauto), if_pos (by tauto), ((hab u).2 hpu).1, ((hab u).2 hpu).2,
          ((hab v).2 hpv).1, ((hab v).2 hpv).2, hlin u, hlin v]; ring
    have hR : ∑ u, ∑ v, ee G u v * (if (P u ↔ P v) then c u + c v else |c u - c v|)
        = ∑ u, ∑ v, ee G u v * (if (P u ↔ P v) then c' u + c' v else |c' u - c' v|)
          + m * ∑ u, ∑ v, ee G u v *
            (a u + b u + a v + b v - 2 * (a u * b v) - 2 * (a v * b u)) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hpt u v]; ring
    have hLs : ∑ u, degR G u * c u = ∑ u, degR G u * c' u + m * ∑ u, degR G u * i u := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by rw [hlin u]; ring
    rw [hR, hLs, ← hvol]
    have : (1 - h) * (m * (volR G s + volR G t)) ≤ m * (volR G s + volR G t - 2 * crossR G s t) := by
      nlinarith
    rw [hlev] at this
    linarith
  · have hz : ∀ u, c u = 0 := by
      intro u; by_contra hu
      exact hemp ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
    simp [hz]

lemma upper (r h : ℝ) (f0 : V → ℝ) (hf : f0 ≠ 0) (he : ∀ u, L G f0 u = r * f0 u)
    (hh : IsGreatest (ratios G) h) : r ≤ 1 + Real.sqrt (1 - (1 - h) ^ 2) := by
  classical
  by_cases hr1 : r ≤ 1
  · have := Real.sqrt_nonneg (1 - (1 - h) ^ 2); linarith
  push_neg at hr1
  have hh1 : h ≤ 1 := by
    obtain ⟨s, t, hd, hv, rfl⟩ := hh.1
    have := lev_nonneg G s t hd
    rw [div_le_iff₀ hv]; linarith
  obtain ⟨x, hx⟩ : ∃ x : V → ℝ, x = fun u => f0 u / Real.sqrt (degR G u) := ⟨_, rfl⟩
  have hiso : ∀ u, degR G u = 0 → f0 u = 0 := by
    intro u hu
    have h1 := he u
    unfold L at h1
    have : ∑ v, w G u v * f0 v = 0 := by
      apply sum_eq_zero; intro v _; unfold w; rw [hu]; simp
    rw [this] at h1
    have : (r - 1) * f0 u = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hfx : ∀ u, f0 u = Real.sqrt (degR G u) * x u := by
    intro u
    rcases (deg_nonneg G u).lt_or_eq with hd | hd
    · have q := (Real.sqrt_pos.mpr hd).ne'
      rw [hx]; simp only; field_simp
    · rw [hiso u hd.symm, ← hd]; simp
  have star : ∀ u, ∑ v, ee G u v * (x u + x v) = (2 - r) * (degR G u * x u) := by
    intro u
    rcases (deg_nonneg G u).lt_or_eq with hd | hd
    · have q := (Real.sqrt_pos.mpr hd).ne'
      have h1 := he u
      unfold L at h1
      have h2 : ∑ v, w G u v * f0 v = (∑ v, ee G u v * x v) / Real.sqrt (degR G u) := by
        rw [sum_div]; refine sum_congr rfl fun v _ => ?_
        by_cases hadj : G.Adj u v
        · have q2 := (Real.sqrt_pos.mpr (deg_pos G hadj.symm)).ne'
          rw [hfx v]; simp only [w, ee, hadj, if_true]; field_simp
        · simp [w, ee, hadj]
      rw [h2, hfx u] at h1
      have h3 := Real.mul_self_sqrt (deg_nonneg G u)
      have h4 : ∑ v, ee G u v * (x u + x v) = degR G u * x u + ∑ v, ee G u v * x v := by
        simp only [mul_add, sum_add_distrib, ← sum_mul]; rw [← deg_eq]
      rw [h4]
      have h1' : (∑ v, ee G u v * x v) / Real.sqrt (degR G u)
          = Real.sqrt (degR G u) * x u - r * (Real.sqrt (degR G u) * x u) := by linarith
      rw [div_eq_iff q] at h1'
      have h5 : (∑ v, ee G u v * x v)
          = (1 - r) * x u * (Real.sqrt (degR G u) * Real.sqrt (degR G u)) := by rw [h1']; ring
      rw [h3] at h5
      rw [h5]; ring
    · have : ∀ v, ee G u v = 0 := by
        intro v; unfold ee; split_ifs with hadj
        · exact absurd hd (deg_pos G hadj).ne
        · rfl
      simp [this, ← hd]
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = ∑ u, degR G u * x u ^ 2 := ⟨_, rfl⟩
  have hD : D = N f0 := by
    rw [hDdef]; unfold N
    refine sum_congr rfl fun u _ => ?_
    rw [hfx u, mul_pow, Real.sq_sqrt (deg_nonneg G u)]
  have hDpos : 0 < D := by rw [hD]; exact N_pos hf
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ∑ u, ∑ v, ee G u v * (x u + x v) ^ 2 := ⟨_, rfl⟩
  have hA1 : ∑ u, ∑ v, ee G u v * (x u + x v) * x u = (2 - r) * D := by
    rw [hDdef, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_mul, star u]; ring
  have hA2 : ∑ u, ∑ v, ee G u v * (x u + x v) * x v = (2 - r) * D := by
    have : ∀ u v, ee G v u * (x v + x u) * x u = ee G u v * (x u + x v) * x u := by
      intro u v; rw [ee_symm]; ring
    rw [sum_comm]; simp only [this]; exact hA1
  have hA : A = 2 * (2 - r) * D := by
    have : A = (∑ u, ∑ v, ee G u v * (x u + x v) * x u)
        + (∑ u, ∑ v, ee G u v * (x u + x v) * x v) := by
      rw [hAdef]; simp only [← sum_add_distrib]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    rw [this, hA1, hA2]; ring
  have hDD : ∑ u, ∑ v, ee G u v * x u ^ 2 = D := by
    rw [hDdef]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_mul, ← deg_eq]
  have hDD' : ∑ u, ∑ v, ee G u v * x v ^ 2 = D := by
    have : ∀ u v, ee G v u * x u ^ 2 = ee G u v * x u ^ 2 := by intro u v; rw [ee_symm]
    rw [sum_comm]; simp only [this]; exact hDD
  obtain ⟨t, ht⟩ : ∃ t : V → V → ℝ, t = fun u v =>
    if (0 ≤ x u ↔ 0 ≤ x v) then x u ^ 2 + x v ^ 2 else (x u + x v) ^ 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : V → V → ℝ, p = fun u v =>
    if (0 ≤ x u ↔ 0 ≤ x v) then x u ^ 2 + x v ^ 2 else |x u ^ 2 - x v ^ 2| := ⟨_, rfl⟩
  have hfact : ∀ u v, 0 ≤ t u v ∧ t u v ≤ (x u + x v) ^ 2 ∧ t u v ≤ 2 * x u ^ 2 + 2 * x v ^ 2 ∧
      p u v ^ 2 ≤ t u v * (2 * x u ^ 2 + 2 * x v ^ 2 - t u v) ∧ 0 ≤ p u v := by
    intro u v
    rw [ht, hp]; simp only
    by_cases hc : (0 ≤ x u ↔ 0 ≤ x v)
    · rw [if_pos hc, if_pos hc]
      have hprod : 0 ≤ x u * x v := by
        by_cases h1 : 0 ≤ x u
        · exact mul_nonneg h1 (hc.mp h1)
        · have h2 : ¬ 0 ≤ x v := fun h => h1 (hc.mpr h)
          push_neg at h1 h2
          exact (mul_pos_of_neg_of_neg h1 h2).le
      refine ⟨by positivity, by nlinarith, by nlinarith [sq_nonneg (x u), sq_nonneg (x v)],
        le_of_eq (by ring), by positivity⟩
    · rw [if_neg hc, if_neg hc]
      refine ⟨by positivity, le_refl _, by nlinarith [sq_nonneg (x u - x v)], ?_, abs_nonneg _⟩
      rw [sq_abs]; exact le_of_eq (by ring)
  have hl := layer G h (fun s t hd hv => hh.2 ⟨s, t, hd, hv, rfl⟩) (fun u => 0 ≤ x u) _
    (fun u => x u ^ 2) (fun u => sq_nonneg _) rfl
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ u, ∑ v, ee G u v * p u v := ⟨_, rfl⟩
  have hl' : (1 - h) * D ≤ (1/2) * S := by
    rw [hDdef, hS, hp]; exact hl
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = ∑ u, ∑ v, ee G u v * t u v := ⟨_, rfl⟩
  have hA'0 : 0 ≤ A' := by
    rw [hA']
    exact sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (ee_nonneg G u v) (hfact u v).1
  have hA'A : A' ≤ A := by
    rw [hA', hAdef]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hfact u v).2.1 (ee_nonneg G u v)
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (ee_nonneg G u v) (hfact u v).2.2.2.2
  have hB' : ∑ u, ∑ v, ee G u v * (2 * x u ^ 2 + 2 * x v ^ 2 - t u v) = 4 * D - A' := by
    have : ∑ u, ∑ v, ee G u v * (2 * x u ^ 2 + 2 * x v ^ 2 - t u v)
        = 2 * (∑ u, ∑ v, ee G u v * x u ^ 2) + 2 * (∑ u, ∑ v, ee G u v * x v ^ 2)
          - ∑ u, ∑ v, ee G u v * t u v := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    rw [this, hDD, hDD', ← hA']; ring
  have hCS : S ^ 2 ≤ A' * (4 * D - A') := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V))
      (fun q => Real.sqrt (ee G q.1 q.2 * t q.1 q.2))
      (fun q => Real.sqrt (ee G q.1 q.2 * (2 * x q.1 ^ 2 + 2 * x q.2 ^ 2 - t q.1 q.2)))
    have hf2 : ∑ q : V × V, Real.sqrt (ee G q.1 q.2 * t q.1 q.2) ^ 2 = A' := by
      rw [Fintype.sum_prod_type, hA']
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
        Real.sq_sqrt (mul_nonneg (ee_nonneg G u v) (hfact u v).1)
    have hg2 : ∑ q : V × V,
        Real.sqrt (ee G q.1 q.2 * (2 * x q.1 ^ 2 + 2 * x q.2 ^ 2 - t q.1 q.2)) ^ 2
          = 4 * D - A' := by
      rw [Fintype.sum_prod_type, ← hB']
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
        Real.sq_sqrt (mul_nonneg (ee_nonneg G u v) (sub_nonneg.2 (hfact u v).2.2.1))
    have hSle : S ≤ ∑ q : V × V, Real.sqrt (ee G q.1 q.2 * t q.1 q.2) *
        Real.sqrt (ee G q.1 q.2 * (2 * x q.1 ^ 2 + 2 * x q.2 ^ 2 - t q.1 q.2)) := by
      rw [Fintype.sum_prod_type, hS]
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      simp only
      rw [← Real.sqrt_mul (mul_nonneg (ee_nonneg G u v) (hfact u v).1)]
      refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
      have h1 := (hfact u v).2.2.2.1
      have h2 := mul_nonneg (sq_nonneg (ee G u v)) (sub_nonneg.2 h1)
      nlinarith
    rw [hf2, hg2] at cs
    exact (pow_le_pow_left₀ hS0 hSle 2).trans cs
  have hA2D : A ≤ 2 * D := by rw [hA]; nlinarith
  have h1h : 0 ≤ 1 - h := by linarith
  have e1 : ((1 - h) * D) ^ 2 ≤ ((1/2) * S) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h1h hDpos.le) hl' 2
  have e2 : A' * (4 * D - A') ≤ A * (4 * D - A) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hA'A) (show 0 ≤ 4 * D - A - A' by linarith)]
  have e3 : (1 - h) ^ 2 * D ^ 2 ≤ ((2 - r) * r) * D ^ 2 := by
    have : A * (4 * D - A) = 4 * ((2 - r) * r) * D ^ 2 := by rw [hA]; ring
    nlinarith
  have e4 : (1 - h) ^ 2 ≤ (2 - r) * r := le_of_mul_le_mul_right e3 (by positivity)
  have e5 : (r - 1) ^ 2 ≤ 1 - (1 - h) ^ 2 := by nlinarith
  have := (le_abs_self (r - 1)).trans (Real.abs_le_sqrt e5)
  linarith

end W176735

open W176735 OMA.S_mo_176735_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_176735_c2.main := by
  intro V _ _ G _ ⟨u, v, huv⟩
  haveI : Nonempty V := ⟨u⟩
  have hfin : (ratios G).Finite := by
    apply Set.Finite.subset (Set.finite_range
      (fun p : Finset V × Finset V => 2 * crossR G p.1 p.2 / (volR G p.1 + volR G p.2)))
    rintro h ⟨s, t, -, -, rfl⟩
    exact ⟨(s, t), rfl⟩
  have hdu : 0 < degR G u := by
    unfold degR
    exact_mod_cast Finset.card_pos.mpr ⟨v, by simp [huv]⟩
  have hdv : 0 ≤ degR G v := by unfold degR; positivity
  have hne : (ratios G).Nonempty := by
    refine ⟨_, {u}, {v}, ?_, ?_, rfl⟩
    · simp [G.ne_of_adj huv]
    · simp only [volR, Finset.sum_singleton]; linarith
  obtain ⟨h, hh, hmax⟩ := Set.exists_max_image (ratios G) id hfin hne
  obtain ⟨r, f0, hf0, heig, hall⟩ := exists_top G
  have hspec : ∀ (r' : ℝ) (f : V → ℝ), (∀ u : V,
      f u - (∑ v : V, if G.Adj u v then
        f v / (Real.sqrt (degR G u) * Real.sqrt (degR G v)) else 0) = r' * f u) ↔
      ∀ u, L G f u = r' * f u := by
    intro r' f
    refine forall_congr' fun u => ?_
    have : (∑ v : V, if G.Adj u v then
        f v / (Real.sqrt (degR G u) * Real.sqrt (degR G v)) else 0) = ∑ v, w G u v * f v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold w; split_ifs
      · ring
      · simp
    unfold L; rw [this]
  have hgr : IsGreatest (ratios G) h := ⟨hh, fun x hx => hmax x hx⟩
  refine ⟨h, r, hgr, ⟨⟨f0, hf0, (hspec r f0).2 heig⟩, ?_⟩, ?_, upper G r h f0 hf0 heig hgr⟩
  · rintro r' ⟨f, hf, hfe⟩
    have hfe' := (hspec r' f).1 hfe
    have h1 : B G f f = r' * N f := by
      unfold B N; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by rw [hfe' u]; ring
    have h2 := hall f
    have h3 := N_pos hf
    rw [h1] at h2
    exact le_of_mul_le_mul_right h2 h3
  · obtain ⟨s, t, hd, hv, rfl⟩ := hh
    exact lower G r hall s t hd hv

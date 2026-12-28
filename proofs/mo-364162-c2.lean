import OMAStatements.S_mo_364162_c2
import Mathlib

namespace W364162
open Topology Filter OMA.S_mo_364162_c2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]

lemma uc (R η : ℝ) (hR : 0 ≤ R) (hη : 0 < η) : ∃ δ > 0, ∀ x y : E, ‖x‖ ≤ R + δ → ‖y‖ ≤ R + δ →
    η ≤ ‖x - y‖ → ‖x + y‖ ≤ 2 * R := by
  rcases hR.eq_or_lt with rfl | hR
  · refine ⟨η / 3, by positivity, fun x y hx hy h => ?_⟩
    have := norm_sub_le x y
    linarith
  · obtain ⟨θ, hθ, h⟩ := exists_forall_closed_ball_dist_add_le_two_mul_sub (E := E) hη (R + 1)
    have hR1 : 0 < R + 1 := by linarith
    have hδ0 : 0 < min 1 (θ * R / (2 * (R + 1))) := lt_min one_pos (by positivity)
    refine ⟨min 1 (θ * R / (2 * (R + 1))), hδ0, fun x y hx hy hxy => ?_⟩
    have hδ1 : min 1 (θ * R / (2 * (R + 1))) ≤ 1 := min_le_left _ _
    have hδ2 : min 1 (θ * R / (2 * (R + 1))) ≤ θ * R / (2 * (R + 1)) := min_le_right _ _
    generalize min 1 (θ * R / (2 * (R + 1))) = δ at *
    have hr : 0 < R + δ := by linarith
    have hk1 : 1 ≤ (R + 1) / (R + δ) := by rw [le_div_iff₀ hr]; linarith
    have hk0 : 0 ≤ (R + 1) / (R + δ) := by linarith
    have hx' : ‖((R + 1) / (R + δ)) • x‖ ≤ R + 1 := by
      rw [norm_smul_of_nonneg hk0, div_mul_eq_mul_div, div_le_iff₀ hr]
      nlinarith
    have hy' : ‖((R + 1) / (R + δ)) • y‖ ≤ R + 1 := by
      rw [norm_smul_of_nonneg hk0, div_mul_eq_mul_div, div_le_iff₀ hr]
      nlinarith
    have hxy' : η ≤ ‖((R + 1) / (R + δ)) • x - ((R + 1) / (R + δ)) • y‖ := by
      rw [← smul_sub, norm_smul_of_nonneg hk0]; nlinarith [norm_nonneg (x - y)]
    have key := h hx' hy' hxy'
    rw [← smul_add, norm_smul_of_nonneg hk0, div_mul_eq_mul_div, div_le_iff₀ hr] at key
    have h2 : 2 * (R + 1) * δ ≤ θ * R := by
      rw [le_div_iff₀ (by positivity)] at hδ2; linarith
    have : (R + 1) * ‖x + y‖ ≤ (R + 1) * (2 * R) := by nlinarith [mul_pos hθ hδ0]
    exact le_of_mul_le_mul_left this hR1

lemma centre (R η : ℝ) (hR : 0 ≤ R) (hη : 0 < η) : ∃ δ > 0, ∀ (S : Set E) (c z0 : E) (δ' : ℝ),
    0 ≤ δ' → δ' ≤ δ → (∀ s ∈ S, dist s c ≤ R + δ) → (∀ s ∈ S, dist s z0 ≤ R + δ') →
    ∃ z, (∀ s ∈ S, dist s z ≤ R + δ') ∧ dist z c ≤ η := by
  obtain ⟨δ, hδ, h⟩ := uc (E := E) R η hR hη
  refine ⟨δ, hδ, fun S c z0 δ' h0 hle hc hz0 => ?_⟩
  have key : ∀ k : ℕ, ∀ z, (∀ s ∈ S, dist s z ≤ R + δ') → dist z c ≤ 2 ^ k * η →
      ∃ z, (∀ s ∈ S, dist s z ≤ R + δ') ∧ dist z c ≤ η := by
    intro k
    induction k with
    | zero => intro z hz hd; exact ⟨z, hz, by simpa using hd⟩
    | succ k ih =>
      intro z hz hd
      by_cases hzc : dist z c ≤ η
      · exact ⟨z, hz, hzc⟩
      · push_neg at hzc
        apply ih ((1/2 : ℝ) • (c + z))
        · intro s hs
          have h1 := h (s - c) (s - z) (by rw [← dist_eq_norm]; exact hc s hs)
            (by rw [← dist_eq_norm]; linarith [hz s hs])
            (by rw [show s - c - (s - z) = z - c by abel, ← dist_eq_norm]; exact hzc.le)
          rw [dist_eq_norm]
          have e1 : s - (1/2 : ℝ) • (c + z) = (1/2 : ℝ) • ((s - c) + (s - z)) := by module
          rw [e1, norm_smul_of_nonneg (by norm_num)]
          linarith
        · rw [dist_eq_norm]
          have e1 : (1/2 : ℝ) • (c + z) - c = (1/2 : ℝ) • (z - c) := by module
          rw [e1, norm_smul_of_nonneg (by norm_num), ← dist_eq_norm]
          rw [pow_succ] at hd
          linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist z0 c / η) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ hη] at hk
  exact key k z0 hz0 hk.le

variable {K : Type} [TopologicalSpace K] [ParacompactSpace K] [T2Space K]

lemma base (f : K → E) (R : ℝ)
    (HA : ∀ x, ∀ ε > 0, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ z, ∀ y ∈ U, dist (f y) z ≤ R + ε)
    (ε : ℝ) (hε : 0 < ε) : ∃ g : K → E, Continuous g ∧ ∀ y, dist (f y) (g y) ≤ R + ε := by
  have := exists_continuous_forall_mem_convex_of_local_const (X := K)
    (t := fun y => Metric.closedBall (f y) (R + ε)) (fun y => convex_closedBall _ _) ?_
  · obtain ⟨g', hg'⟩ := this
    exact ⟨g', g'.continuous, fun y => by
      have := hg' y; rw [Metric.mem_closedBall, dist_comm] at this; exact this⟩
  · intro x
    obtain ⟨U, hU, hxU, z0, hz0⟩ := HA x ε hε
    refine ⟨z0, ?_⟩
    filter_upwards [hU.mem_nhds hxU] with y hyU
    rw [Metric.mem_closedBall, dist_comm]; exact hz0 y hyU

lemma step (f : K → E) (R : ℝ) (hR : 0 ≤ R)
    (HA : ∀ x, ∀ ε > 0, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ z, ∀ y ∈ U, dist (f y) z ≤ R + ε)
    (η : ℝ) (hη : 0 < η) : ∃ δ > 0, ∀ g : K → E, Continuous g →
      (∀ y, dist (f y) (g y) ≤ R + δ / 2) → ∀ e', 0 < e' → e' ≤ δ / 2 →
      ∃ g' : K → E, Continuous g' ∧ (∀ y, dist (f y) (g' y) ≤ R + e') ∧
        ∀ y, dist (g' y) (g y) ≤ 2 * η := by
  obtain ⟨δ, hδ, hC⟩ := centre (E := E) R η hR hη
  refine ⟨δ, hδ, fun g hg hgerr e' he' hle => ?_⟩
  have := exists_continuous_forall_mem_convex_of_local_const (X := K)
    (t := fun y => Metric.closedBall (f y) (R + e') ∩ Metric.closedBall (g y) (2 * η))
    (fun y => (convex_closedBall _ _).inter (convex_closedBall _ _)) ?_
  · obtain ⟨g', hg'⟩ := this
    exact ⟨g', g'.continuous, fun y => by
      have := (hg' y).1; rw [Metric.mem_closedBall, dist_comm] at this; exact this,
      fun y => (hg' y).2⟩
  · intro x
    obtain ⟨U, hU, hxU, z0, hz0⟩ := HA x e' he'
    have hm : 0 < min (δ / 2) η := lt_min (by positivity) hη
    have hV : ∀ᶠ y in 𝓝 x, dist (g y) (g x) < min (δ / 2) η :=
      (hg.tendsto x).eventually (Metric.ball_mem_nhds _ hm)
    have hA1 : ∀ s ∈ {s | ∃ y ∈ U, dist (g y) (g x) < min (δ / 2) η ∧ s = f y},
        dist s (g x) ≤ R + δ := by
      rintro s ⟨y, hyU, hy, rfl⟩
      have := dist_triangle (f y) (g y) (g x)
      have h3 := lt_of_lt_of_le hy (min_le_left _ _)
      linarith [hgerr y]
    have hA2 : ∀ s ∈ {s | ∃ y ∈ U, dist (g y) (g x) < min (δ / 2) η ∧ s = f y},
        dist s z0 ≤ R + e' := by
      rintro s ⟨y, hyU, hy, rfl⟩; exact hz0 y hyU
    obtain ⟨z, hz, hzc⟩ := hC _ (g x) z0 e' he'.le (by linarith) hA1 hA2
    refine ⟨z, ?_⟩
    filter_upwards [hV, hU.mem_nhds hxU] with y hy hyU
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_comm]; exact hz _ ⟨y, hyU, hy, rfl⟩
    · rw [Metric.mem_closedBall]
      have := dist_triangle z (g x) (g y)
      have h3 := lt_of_lt_of_le hy (min_le_right _ _)
      rw [dist_comm (g x)] at this; linarith

end W364162

open Topology Filter OMA.S_mo_364162_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_364162_c2.main := by
  intro K E _ _ _ _ _ _ _ f hf
  obtain ⟨B, hB0, hB⟩ := hf
  have hset : ∀ x, B ∈ {r : ℝ | 0 ≤ r ∧ ∃ (U : Set K) (z : E),
      IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ‖f y - z‖ ≤ r} :=
    fun x => ⟨hB0, Set.univ, 0, isOpen_univ, trivial, fun y _ => by simpa using hB y⟩
  have hbb : ∀ x, BddBelow {r : ℝ | 0 ≤ r ∧ ∃ (U : Set K) (z : E),
      IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ‖f y - z‖ ≤ r} := fun x => ⟨0, fun r hr => hr.1⟩
  have hlr0 : ∀ x, 0 ≤ localRadius f x := fun x => Real.sInf_nonneg (fun r hr => hr.1)
  have hlrB : ∀ x, localRadius f x ≤ B := fun x => csInf_le (hbb x) (hset x)
  set R := sSup (Set.range (localRadius f)) with hRdef
  have hR0 : 0 ≤ R := Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact hlr0 x)
  have hlrR : ∀ x, localRadius f x ≤ R := fun x =>
    le_csSup ⟨B, by rintro _ ⟨x, rfl⟩; exact hlrB x⟩ ⟨x, rfl⟩
  have HA : ∀ x, ∀ ε > 0, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ z, ∀ y ∈ U, dist (f y) z ≤ R + ε := by
    intro x ε hε
    obtain ⟨r, ⟨_, U, z, hU, hx, h⟩, hr⟩ := exists_lt_of_csInf_lt ⟨B, hset x⟩
      (show localRadius f x < R + ε by linarith [hlrR x])
    exact ⟨U, hU, hx, z, fun y hy => by rw [dist_eq_norm]; linarith [h y hy]⟩
  have HL : ∀ h : K → E, Continuous h → boundedValues h → R ≤ supError f h := by
    rintro h hh ⟨Bh, hBh0, hBh⟩
    have hle : ∀ y, ‖f y - h y‖ ≤ supError f h := fun y =>
      le_csSup ⟨B + Bh, by
        rintro _ ⟨y, rfl⟩; exact (norm_sub_le _ _).trans (add_le_add (hB y) (hBh y))⟩ ⟨y, rfl⟩
    apply Real.sSup_le
    · rintro _ ⟨x, rfl⟩
      apply le_of_forall_pos_le_add
      intro ε hε
      apply csInf_le (hbb x)
      refine ⟨?_, {y | dist (h y) (h x) < ε}, h x, ?_, ?_, ?_⟩
      · linarith [(norm_nonneg _).trans (hle x)]
      · exact isOpen_lt (hh.dist continuous_const) continuous_const
      · simpa using hε
      · intro y hy
        have : f y - h x = (f y - h y) + (h y - h x) := by abel
        rw [this]; refine (norm_add_le _ _).trans ?_
        have hy' : dist (h y) (h x) < ε := hy
        rw [dist_eq_norm] at hy'; linarith [hle y]
    · exact Real.sSup_nonneg (by rintro _ ⟨y, rfl⟩; exact norm_nonneg _)
  have hstep := fun n : ℕ => W364162.step f R hR0 HA (1 / 2 ^ n) (by positivity)
  choose δ hδ hst using hstep
  obtain ⟨e, he, he1, he2⟩ : ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ (∀ n, e n ≤ δ n / 2) ∧
      ∀ n, e n ≤ 1 / 2 ^ n :=
    ⟨fun n => min (δ n / 2) (1 / 2 ^ n),
      fun n => lt_min (by have := hδ n; positivity) (by positivity),
      fun n => min_le_left _ _, fun n => min_le_right _ _⟩
  obtain ⟨g0, hg0c, hg0⟩ := W364162.base f R HA (e 0) (he 0)
  have hS : ∀ n (g : K → E), (Continuous g ∧ ∀ y, dist (f y) (g y) ≤ R + e n) →
      ∃ g' : K → E, (Continuous g' ∧ ∀ y, dist (f y) (g' y) ≤ R + e (n + 1)) ∧
        ∀ y, dist (g' y) (g y) ≤ 2 * (1 / 2 ^ n) := by
    intro n g hg
    obtain ⟨g', h1, h2, h3⟩ := hst n g hg.1 (fun y => (hg.2 y).trans (by linarith [he1 n]))
      (min (e (n + 1)) (δ n / 2)) (lt_min (he _) (by have := hδ n; positivity)) (min_le_right _ _)
    exact ⟨g', ⟨h1, fun y => (h2 y).trans
      (by have := min_le_left (e (n + 1)) (δ n / 2); linarith)⟩, h3⟩
  choose! nxt hnxt using hS
  let G : ℕ → K → E := fun n => Nat.rec g0 (fun n g => nxt n g) n
  have hG : ∀ n, Continuous (G n) ∧ ∀ y, dist (f y) (G n y) ≤ R + e n := by
    intro n
    induction n with
    | zero => exact ⟨hg0c, hg0⟩
    | succ n ih => exact (hnxt n _ ih).1
  have hGd : ∀ n y, dist (G n y) (G (n + 1) y) ≤ 4 / 2 / 2 ^ n := fun n y => by
    rw [dist_comm]; exact ((hnxt n _ (hG n)).2 y).trans (le_of_eq (by ring))
  have hc : ∀ y, CauchySeq fun n => G n y := fun y =>
    cauchySeq_of_le_geometric_two (C := 4) (fun n => hGd n y)
  choose g hg using fun y => cauchySeq_tendsto_of_complete (hc y)
  have hgd : ∀ n y, dist (G n y) (g y) ≤ 4 / 2 ^ n := fun n y =>
    dist_le_of_le_geometric_two_of_tendsto (C := 4) (fun n => hGd n y) (hg y) n
  have hpow : ∀ c : ℝ, Tendsto (fun n : ℕ => c / 2 ^ n) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hgc : Continuous g := by
    have : TendstoUniformly G g atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [(hpow 4).eventually (gt_mem_nhds hε)] with n hn y
      rw [dist_comm]; exact (hgd n y).trans_lt hn
    exact this.continuous (Frequently.of_forall fun n => (hG n).1)
  have hgerr : ∀ y, dist (f y) (g y) ≤ R := by
    intro y
    have ht : Tendsto (fun n : ℕ => R + 5 / 2 ^ n) atTop (𝓝 R) := by
      simpa using tendsto_const_nhds.add (hpow 5)
    refine ge_of_tendsto' ht fun n => ?_
    have := dist_triangle (f y) (G n y) (g y)
    have h5 : (5 : ℝ) / 2 ^ n = 1 / 2 ^ n + 4 / 2 ^ n := by ring
    linarith [(hG n).2 y, hgd n y, he2 n]
  have hgB : boundedValues g := ⟨B + R, by linarith, fun y => by
    have h1 : g y = f y - (f y - g y) := by abel
    rw [h1]; refine (norm_sub_le _ _).trans ?_
    have := hgerr y; rw [dist_eq_norm] at this; linarith [hB y]⟩
  have hup : supError f g ≤ R :=
    Real.sSup_le (by rintro _ ⟨y, rfl⟩; have := hgerr y; rw [dist_eq_norm] at this; exact this) hR0
  exact ⟨g, ⟨hgc, hgB⟩, le_antisymm hup (HL g hgc hgB), fun h hh hb => hup.trans (HL h hh hb)⟩

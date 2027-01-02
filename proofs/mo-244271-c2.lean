import OMAStatements.S_mo_244271_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open OMA.S_mo_244271_c2 Filter Set BoundedContinuousFunction

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_244271_c2.main := by
  classical
  intro A _ _
  have split (S : Set A) :
      ∀ᶠ f : A →ᵇ ℝ in residual _, ∀ a ∈ S, ∀ b ∉ S, f a ≠ f b := by
    let U := {f : A →ᵇ ℝ | ∀ a ∈ S, ∀ b ∉ S, f a ≠ f b}
    suffices Dense (interior U) from
      Filter.mem_of_superset (residual_of_dense_open isOpen_interior this) interior_subset
    apply Metric.dense_iff.mpr
    intro f ε hε
    let r := ε / 2
    have hr : 0 < r := half_pos hε
    let k (x : A) := ⌊f x / r⌋
    let h (x : A) := ((k x : ℝ) + if x ∈ S then 0 else 1/2) * r
    have close (x : A) : dist (h x) (f x) ≤ r := by
      have lo : (k x : ℝ) * r ≤ f x := (le_div_iff₀ hr).mp (Int.floor_le _)
      have hi : f x < ((k x : ℝ)+1)*r := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)
      rw [Real.dist_eq, abs_le]
      dsimp only [h]
      split <;> constructor <;> linarith
    obtain ⟨C,hC⟩ := f.bounded
    let F : A →ᵇ ℝ := mkOfBound ⟨h,continuous_of_discreteTopology⟩ (r + C + r) (by
      intro x y
      change dist (h x) (h y) ≤ _
      have a := dist_triangle (h x) (f x) (f y)
      have b := dist_triangle (h x) (f y) (h y)
      rw [dist_comm (f y) (h y)] at b
      linarith [close x,close y,hC x y])
    refine ⟨F,Metric.mem_ball.mpr (lt_of_le_of_lt
      ((BoundedContinuousFunction.dist_le hr.le).mpr close) (half_lt_self hε)),?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply Metric.mem_nhds_iff.mpr
    refine ⟨r/4, by positivity, ?_⟩
    intro u hu a ha b hb he
    have ha' : dist (u a) (h a) < r/4 :=
      lt_of_le_of_lt (dist_coe_le_dist (f := u) (g := F) a) (Metric.mem_ball.mp hu)
    have hb' : dist (u b) (h b) < r/4 :=
      lt_of_le_of_lt (dist_coe_le_dist (f := u) (g := F) b) (Metric.mem_ball.mp hu)
    rw [he,Real.dist_eq,abs_lt] at ha'
    rw [Real.dist_eq,abs_lt] at hb'
    simp only [h, if_pos ha, if_neg hb, add_zero] at ha' hb'
    rcases le_or_gt (k a) (k b) with hl|hl
    · linarith [mul_le_mul_of_nonneg_right (Int.cast_le.mpr hl : (k a : ℝ) ≤ k b) hr.le]
    · have hh : (k b : ℝ)+1 ≤ k a := by exact_mod_cast (show k b + 1 ≤ k a by omega)
      linarith [mul_le_mul_of_nonneg_right hh hr.le]
  have key (g : A → ℝ) : ∀ᶠ f : A →ᵇ ℝ in residual _, Function.FactorsThrough g f := by
    have cuts := eventually_countable_forall.mpr (fun q : ℚ => split {a | g a < q})
    filter_upwards [cuts] with f hf
    intro a b hab
    rcases lt_trichotomy (g a) (g b) with h|h|h
    · obtain ⟨q,ha,hb⟩ := exists_rat_btwn h
      exact (hf q a ha b (not_lt.mpr hb.le) hab).elim
    · exact h
    · obtain ⟨q,hb,ha⟩ := exists_rat_btwn h
      exact (hf q b hb a (not_lt.mpr ha.le) hab.symm).elim
  refine ⟨key, ?_⟩
  intro E
  by_cases he : E = univ
  · exact ⟨Or.inl he, he.symm ▸ isOpen_univ.baireMeasurableSet⟩
  have hm : IsMeagre E := by
    have ex : ∃ g, g ∉ E := by
      by_contra! all
      exact he (Set.eq_univ_of_forall all)
    obtain ⟨g,hg⟩ := ex
    refine Filter.mem_of_superset (key g) ?_
    intro f hf hc
    obtain ⟨v,hv⟩ := (Function.factorsThrough_iff _).mp hf
    apply hg
    change (Set.range (⇑g)).Countable
    rw [hv, Set.range_comp]
    exact Set.Countable.image hc v
  exact ⟨Or.inr hm, hm.baireMeasurableSet⟩

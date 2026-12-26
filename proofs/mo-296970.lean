import OMAStatements.S_mo_296970
import Mathlib

open Metric Filter Topology MeasureTheory OMA.S_mo_296970

namespace OMA_H_S

variable {X : Type} [MetricSpace X] [CompactSpace X]

theorem far_ex (o : X) (L : Level X) : ∃ z, ∀ x, radius o L x ≤ radius o L z := by
  have : Nonempty X := ⟨o⟩
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_infDist_pt (grid o L : Set X)).continuousOn
  exact ⟨z, fun x => hz (Set.mem_univ x)⟩

noncomputable def far (o : X) (L : Level X) : X := Classical.choose (far_ex o L)

noncomputable def ker (o : X) (L : Level X) (x : X) : ℝ :=
  kernel (radius o L (far o L)) (far o L) x

noncomputable def S (o : X) (L : Level X) : ℝ := ∑ v ∈ grid o L, ker o L v

noncomputable def mn (o : X) (L : Level X) : ℝ := by
  classical
  exact (insert (1:ℝ) ((grid o L).offDiag.image fun p => L.w p.1 p.2)).min'
    (Finset.insert_nonempty _ _)

noncomputable def a (o : X) (L : Level X) : ℝ := S o L * mn o L / 2

noncomputable def step (o : X) (L : Level X) : Level X := by
  classical
  exact if far o L ∈ grid o L then L else
    { points := far o L :: L.points
      w := fun x y => if x = y then 0 else if x = far o L then a o L * ker o L y
        else if y = far o L then a o L * ker o L x
        else L.w x y - a o L * ker o L x * ker o L y / S o L
      c := L.c / Real.sqrt (Real.pi / (a o L * S o L / 2)) }

theorem step_props (o : X) (L : Level X) (h : valid o L) :
    valid o (step o L) ∧ refines o L (step o L) (far o L) ∧ grid o L ⊆ grid o (step o L) ∧
      (∀ x ∈ grid o (step o L), x ∈ grid o L ∨ x = far o L) ∧ far o L ∈ grid o (step o L) := by
  classical
  have hmax := Classical.choose_spec (far_ex o L)
  change ∀ x, radius o L x ≤ radius o L (far o L) at hmax
  by_cases hz : far o L ∈ grid o L
  · have e : step o L = L := by unfold step; rw [if_pos hz]
    rw [e]
    refine ⟨h, ⟨hmax, ?_⟩, subset_rfl, fun x hx => Or.inl hx, hz⟩
    rw [if_pos hz]
  obtain ⟨hnd, ho, hc, hsym, hdiag, hwpos, hmass⟩ := h
  set z := far o L with hzd
  set k := ker o L with hk
  have hr : 0 < radius o L z := by
    have hne : (grid o L : Set X).Nonempty := ⟨o, by simp [grid]⟩
    exact ((grid o L).finite_toSet.isClosed.notMem_iff_infDist_pos hne).1 (by exact_mod_cast hz)
  have kpos : ∀ x, 0 < k x := fun x => Real.exp_pos _
  have kle : ∀ x, k x ≤ 1 := fun x => by
    show Real.exp _ ≤ 1
    rw [Real.exp_le_one_iff, neg_nonpos]; positivity
  have Spos : 0 < S o L :=
    Finset.sum_pos (fun x _ => kpos x) ⟨o, by simp [grid]⟩
  have mpos : 0 < mn o L := by
    unfold mn
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · norm_num
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hp
      exact hwpos _ h1 _ h2 h3
  have apos : 0 < a o L := by unfold a; positivity
  have mle : ∀ x ∈ grid o L, ∀ y ∈ grid o L, x ≠ y → mn o L ≤ L.w x y := by
    intro x hx y hy hxy
    unfold mn
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.2 ⟨(x, y), Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩, rfl⟩
  set L' := step o L with hL'
  have e : L' = { points := z :: L.points
                  w := fun x y => if x = y then 0 else if x = z then a o L * k y
                    else if y = z then a o L * k x
                    else L.w x y - a o L * k x * k y / S o L
                  c := L.c / Real.sqrt (Real.pi / (a o L * S o L / 2)) } := by
    rw [hL']; unfold step; rw [if_neg hz]
  have hpts : L'.points = z :: L.points := by rw [e]
  have hg : grid o L' = insert z (grid o L) := by
    unfold grid; rw [hpts, List.toFinset_cons, Finset.insert_comm]
  have ne : ∀ x ∈ grid o L, x ≠ z := fun x hx h => hz (h ▸ hx)
  have wz : ∀ x ∈ grid o L, L'.w z x = a o L * k x := by
    intro x hx
    rw [e]; simp [(ne x hx).symm]
  have wz' : ∀ x ∈ grid o L, L'.w x z = a o L * k x := by
    intro x hx
    rw [e]; simp [ne x hx]
  have wold : ∀ x ∈ grid o L, ∀ y ∈ grid o L, x ≠ y →
      L'.w x y = L.w x y - a o L * k x * k y / S o L := by
    intro x hx y hy hxy
    rw [e]; simp [hxy, ne x hx, ne y hy]
  have wself : ∀ x, L'.w x x = 0 := fun x => by rw [e]; simp
  have hmarg : ∀ u : X → ℝ, (∫ t : ℝ, density o L' (Function.update u z t)) = density o L u := by
    intro u
    set Su := ∑ x ∈ grid o L, k x * u x with hSu
    have hen : ∀ t, energy o L' (Function.update u z t) =
        energy o L u + 2 * a o L * S o L * (t - Su / S o L)^2 := by
      intro t
      set v := Function.update u z t with hv
      have vz : v z = t := by simp [hv]
      have vo : ∀ x ∈ grid o L, v x = u x := fun x hx => by simp [hv, ne x hx]
      have h1 : energy o L' v = (∑ x ∈ grid o L, ∑ y ∈ grid o L, L'.w x y * (v x - v y)^2)
          + 2 * ∑ x ∈ grid o L, a o L * k x * (t - u x)^2 := by
        unfold energy
        rw [hg, Finset.sum_insert hz, Finset.sum_insert hz, wself]
        simp only [Finset.sum_insert hz, Finset.sum_add_distrib]
        have A : ∑ x ∈ grid o L, L'.w z x * (v z - v x)^2
            = ∑ x ∈ grid o L, a o L * k x * (t - u x)^2 :=
          Finset.sum_congr rfl fun x hx => by rw [wz x hx, vz, vo x hx]
        have B : ∑ x ∈ grid o L, L'.w x z * (v x - v z)^2
            = ∑ x ∈ grid o L, a o L * k x * (t - u x)^2 :=
          Finset.sum_congr rfl fun x hx => by rw [wz' x hx, vz, vo x hx]; ring
        rw [A, B]; ring
      have h2 : (∑ x ∈ grid o L, ∑ y ∈ grid o L, L'.w x y * (v x - v y)^2)
          = energy o L u - a o L / S o L *
            ∑ x ∈ grid o L, ∑ y ∈ grid o L, k x * k y * (u x - u y)^2 := by
        unfold energy
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [vo x hx, vo y hy]
        by_cases hxy : x = y
        · subst hxy; simp
        · rw [wold x hx y hy hxy]; ring
      set Q := ∑ x ∈ grid o L, k x * u x^2 with hQ
      have h3 : ∑ x ∈ grid o L, ∑ y ∈ grid o L, k x * k y * (u x - u y)^2
          = 2 * S o L * Q - 2 * Su^2 := by
        have : ∀ x y, k x * k y * (u x - u y)^2 =
            (k x * u x^2) * k y + k x * (k y * u y^2) - 2 * ((k x * u x) * (k y * u y)) :=
          fun x y => by ring
        simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]
        rw [← hQ, ← hSu]
        change Q * S o L + S o L * Q - 2 * (Su * Su) = _
        ring
      have h4 : ∑ x ∈ grid o L, a o L * k x * (t - u x)^2
          = a o L * (t^2 * S o L - 2 * t * Su + Q) := by
        have : ∀ x, a o L * k x * (t - u x)^2 =
            a o L * (t^2 * k x - 2 * t * (k x * u x) + k x * u x^2) := fun x => by ring
        simp only [this, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rfl
      rw [h1, h2, h3, h4]
      field_simp
      ring
    have hd : ∀ t, density o L' (Function.update u z t) =
        (L'.c * Real.exp (-energy o L u / 4)) *
          Real.exp (-(a o L * S o L / 2) * (t - Su / S o L)^2) := by
      intro t
      unfold density
      rw [hen, mul_assoc L'.c, ← Real.exp_add]
      congr 2; ring
    simp only [hd]
    rw [integral_const_mul, integral_sub_right_eq_self
      (fun t => Real.exp (-(a o L * S o L / 2) * t^2)), integral_gaussian]
    have : 0 < Real.sqrt (Real.pi / (a o L * S o L / 2)) := by
      apply Real.sqrt_pos.2; have := Real.pi_pos; positivity
    have ec : L'.c = L.c / Real.sqrt (Real.pi / (a o L * S o L / 2)) := by rw [e]
    rw [ec]; unfold density; field_simp
  refine ⟨⟨?_, ?_, ?_, ?_, wself, ?_, ?_⟩, ⟨hmax, ?_⟩, ?_, ?_, ?_⟩
  · rw [hpts, List.nodup_cons]
    exact ⟨fun h => hz (by simp [grid, h]), hnd⟩
  · rw [hpts, List.mem_cons, not_or]
    exact ⟨fun h => hz (by simp [grid, ← h]), ho⟩
  · rw [e]
    refine div_pos hc (Real.sqrt_pos.2 ?_)
    have := Real.pi_pos; positivity
  · intro x y
    rw [e]
    dsimp only
    by_cases h1 : x = y
    · rw [h1]
    rw [if_neg h1, if_neg (Ne.symm h1)]
    by_cases h2 : x = z
    · have h3 : y ≠ z := fun h => h1 (h2.trans h.symm)
      simp [h2, h3]
    by_cases h3 : y = z
    · simp [h2, h3]
    simp only [if_neg h2, if_neg h3]
    rw [hsym]; ring
  · intro x hx y hy hxy
    rw [hg, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · rw [wz y hy]; exact mul_pos apos (kpos _)
    · rw [wz' x hx]; exact mul_pos apos (kpos _)
    · rw [wold x hx y hy hxy]
      have h1 : a o L * k x * k y / S o L ≤ mn o L / 2 := by
        rw [div_le_iff₀ Spos]
        have : a o L * k x * k y ≤ a o L :=
          le_trans (mul_le_of_le_one_right (mul_nonneg apos.le (kpos x).le) (kle y))
            (mul_le_of_le_one_right apos.le (kle x))
        refine this.trans (le_of_eq ?_)
        unfold a; ring
      have := mle x hx y hy hxy
      linarith
  · rw [hpts]
    show mass L.points (fun u => ∫ t : ℝ, density o L' (Function.update u z t)) = 1
    simp only [hmarg]; exact hmass
  · rw [if_neg hz]
    exact ⟨hr, hpts, ⟨a o L, apos, wz, fun x hx y hy hxy => wold x hx y hy hxy⟩, hmarg⟩
  · rw [hg]; exact Finset.subset_insert _ _
  · intro x hx
    rw [hg, Finset.mem_insert] at hx
    exact hx.symm
  · rw [hg]; exact Finset.mem_insert_self _ _

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_296970.main := by
  intro X _ _ o
  classical
  let L : ℕ → Level X := fun n => Nat.rec ⟨[], fun _ _ => 0, 1⟩ (fun _ L => OMA_H_S.step o L) n
  let z : ℕ → X := fun n => OMA_H_S.far o (L n)
  have hL : ∀ n, L (n+1) = OMA_H_S.step o (L n) := fun n => rfl
  have g0 : grid o (L 0) = {o} := by simp [L, grid]
  have hv : ∀ n, valid o (L n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨List.nodup_nil, List.not_mem_nil, one_pos, fun _ _ => rfl, fun _ => rfl, ?_, ?_⟩
      · intro x hx y hy hxy
        rw [g0, Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      · show density o (L 0) (fun _ => 0) = 1
        simp [density, energy, L]
    | succ n ih => exact (OMA_H_S.step_props o (L n) ih).1
  have P := fun n => OMA_H_S.step_props o (L n) (hv n)
  have mono : Monotone (fun n => grid o (L n)) :=
    monotone_nat_of_le_succ fun n => (P n).2.2.1
  have hne : ∀ n, (grid o (L n) : Set X).Nonempty := fun n => ⟨o, by simp [grid]⟩
  set r : ℕ → ℝ := fun n => radius o (L n) (z n) with hr
  have ranti : Antitone r := by
    apply antitone_nat_of_succ_le
    intro n
    have h1 : radius o (L (n+1)) (z (n+1)) ≤ radius o (L n) (z (n+1)) :=
      infDist_le_infDist_of_subset (Finset.coe_subset.2 (P n).2.2.1) (hne n)
    exact h1.trans ((P n).2.1.1 _)
  have sep : ∀ n, ∀ x ∈ grid o (L n), ∀ y ∈ grid o (L n), x ≠ y → r n ≤ dist x y := by
    intro n
    induction n with
    | zero =>
      intro x hx y hy hxy
      rw [g0, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    | succ n ih =>
      intro x hx y hy hxy
      refine (ranti (Nat.le_succ n)).trans ?_
      have key : ∀ w ∈ grid o (L n), r n ≤ dist (z n) w := fun w hw =>
        infDist_le_dist_of_mem (Finset.mem_coe.2 hw)
      rcases (P n).2.2.2.1 x hx with hx' | hx' <;> rcases (P n).2.2.2.1 y hy with hy' | hy'
      · exact ih x hx' y hy' hxy
      · rw [hy', dist_comm]; exact key x hx'
      · rw [hx']; exact key y hy'
      · exact absurd (hx'.trans hy'.symm) hxy
  have rnn : ∀ n, 0 ≤ r n := fun n => infDist_nonneg
  have rlim : Tendsto r atTop (𝓝 0) := by
    have hb : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨n, rfl⟩; exact rnn n⟩
    have ht := tendsto_atTop_ciInf ranti hb
    have h0 : 0 ≤ ⨅ n, r n := le_ciInf rnn
    rcases h0.eq_or_lt with h | h
    · rwa [← h] at ht
    exfalso
    set e := ⨅ n, r n with he
    have re : ∀ n, e ≤ r n := fun n => ciInf_le hb n
    have zs : ∀ m n, m < n → e ≤ dist (z m) (z n) := by
      intro m n hmn
      have hm : z m ∈ grid o (L n) := mono (Nat.succ_le_of_lt hmn) (P m).2.2.2.2
      rw [dist_comm]
      exact (re n).trans (infDist_le_dist_of_mem (Finset.mem_coe.2 hm))
    obtain ⟨p, φ, hφ, hp⟩ := CompactSpace.tendsto_subseq z
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hp.cauchySeq e h
    exact absurd (hN N le_rfl (N+1) (Nat.le_succ N))
      (not_lt.2 (zs _ _ (hφ (Nat.lt_succ_self N))))
  refine ⟨L, z, rfl, hv, fun n => (P n).2.1, mono, rlim, sep, ?_, ?_⟩
  · intro n u
    obtain ⟨-, -, -, -, -, hw, -⟩ := hv n
    have ho : o ∈ grid o (L n) := by simp [grid]
    have nn : ∀ x ∈ grid o (L n), ∀ y ∈ grid o (L n), 0 ≤ (L n).w x y * (u x - u y)^2 := by
      intro x hx y hy
      by_cases hxy : x = y
      · subst hxy; simp
      · exact mul_nonneg (hw x hx y hy hxy).le (sq_nonneg _)
    constructor
    · intro h x hx
      by_cases hxo : x = o
      · rw [hxo]
      unfold energy at h
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a ha => Finset.sum_nonneg (nn a ha))).1 h x hx
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (nn x hx)).1 h1 o ho
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 (hw x hx o ho hxo).ne'
      · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)
    · intro h
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      rw [h x hx, h y hy]; simp
  · intro n u b
    simp only [density, energy, add_sub_add_right_eq_sub]

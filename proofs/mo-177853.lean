import OMAStatements.S_mo_177853
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_177853.main := by
  intro E _ _ _ hsurj C hanti hclosed hconv hR
  obtain ⟨R, hR⟩ := hR
  set J := NormedSpace.inclusionInDoubleDual ℝ E with hJ
  let Φ : E → WeakDual ℝ (StrongDual ℝ E) := fun x => StrongDual.toWeakDual (J x)
  have hΦf : ∀ x (f : StrongDual ℝ E), Φ x f = f x := fun x f => rfl
  have hJinj : Function.Injective J := (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).injective
  have hΦinj : Function.Injective Φ := fun x y h => hJinj (by
    have := congrArg WeakDual.toStrongDual h
    exact this)
  let B : Set (WeakDual ℝ (StrongDual ℝ E)) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R
  let K : ℕ → Set (WeakDual ℝ (StrongDual ℝ E)) := fun n => (Φ '' C n) ∩ B
  have himg_closed : ∀ n, IsClosed (Φ '' C n) := by
    intro n
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨x, hx⟩ := hsurj (WeakDual.toStrongDual z)
    have hzx : Φ x = z := by
      show StrongDual.toWeakDual (J x) = z
      rw [hx]
      rfl
    have hxC : x ∉ C n := fun h => hz ⟨x, h, hzx⟩
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (hconv n) (hclosed n) hxC
    refine ⟨{w | u < w f}, ?_, isOpen_lt continuous_const (WeakDual.eval_continuous f), ?_⟩
    · rintro w hw ⟨a, ha, rfl⟩
      have h1 : u < f a := by
        rw [← hΦf]
        exact hw
      exact lt_asymm (hf a ha) h1
    · show u < z f
      rw [← hzx, hΦf]
      exact hu
  have hKcl : ∀ n, IsClosed (K n) := fun n =>
    (himg_closed n).inter (WeakDual.isClosed_closedBall 0 R)
  have hKne : ∀ n, (K n).Nonempty := by
    intro n
    obtain ⟨x, hx, hxR⟩ := hR n
    refine ⟨Φ x, ⟨x, hx, rfl⟩, ?_⟩
    show WeakDual.toStrongDual (Φ x) ∈ Metric.closedBall 0 R
    show dist (J x) (0 : StrongDual ℝ (StrongDual ℝ E)) ≤ R
    have h1 := (NormedSpace.double_dual_bound ℝ E x).trans hxR
    exact (le_of_eq (dist_zero_right (J x))).trans h1
  have hKd : ∀ n, K (n + 1) ⊆ K n := by
    rintro n w ⟨⟨a, ha, rfl⟩, hb⟩
    exact ⟨⟨a, hanti (Nat.le_succ n) ha, rfl⟩, hb⟩
  have hK0 : IsCompact (K 0) :=
    (WeakDual.isCompact_closedBall 0 R).of_isClosed_subset (hKcl 0) Set.inter_subset_right
  obtain ⟨w, hw⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hKd hKne hK0 hKcl
  rw [Set.mem_iInter] at hw
  obtain ⟨⟨x0, hx0, hx0w⟩, _⟩ := hw 0
  refine ⟨x0, Set.mem_iInter.2 fun n => ?_⟩
  obtain ⟨⟨xn, hxn, hxnw⟩, _⟩ := hw n
  have : xn = x0 := hΦinj (hxnw.trans hx0w.symm)
  rw [← this]
  exact hxn

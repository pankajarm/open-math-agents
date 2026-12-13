import OMAStatements.S_mo_215594
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_215594.Pf

open OMA.S_mo_215594 Filter Topology

theorem ul_iff (ω : Ultrafilter ℕ) (a : ℕ → ℝ) (L : ℝ) :
    IsUltralim ω a L ↔ Tendsto a (ω : Filter ℕ) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq]
  rfl

theorem ur_spec (ω : Ultrafilter ℕ) (a : ℕ → ℝ) (B : ℝ) (h0 : ∀ i, 0 ≤ a i)
    (hB : ∀ i, a i ≤ B) : IsUltralim ω a (ultralimReal ω a) := by
  set S := {t : ℝ | {i : ℕ | t ≤ a i} ∈ (ω : Filter ℕ)} with hS
  have hdef : ultralimReal ω a = sSup S := rfl
  have hne : S.Nonempty := ⟨0, Filter.univ_mem' (fun i => h0 i)⟩
  have hbdd : BddAbove S := by
    refine ⟨B, fun t ht => ?_⟩
    by_contra hlt
    push_neg at hlt
    have : {i : ℕ | t ≤ a i} = ∅ := by
      ext i; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [hB i]
    have ht' : {i : ℕ | t ≤ a i} ∈ (ω : Filter ℕ) := ht
    rw [this] at ht'
    exact Ultrafilter.empty_notMem ht'
  intro ε hε
  have h1 : {i | ultralimReal ω a - ε < a i} ∈ (ω : Filter ℕ) := by
    obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup hne (show sSup S - ε < sSup S by linarith)
    have ht' : {i : ℕ | t ≤ a i} ∈ (ω : Filter ℕ) := ht
    rw [hdef]
    exact Filter.mem_of_superset ht' (fun i hi => lt_of_lt_of_le hlt hi)
  have h2 : {i | a i < ultralimReal ω a + ε} ∈ (ω : Filter ℕ) := by
    by_contra hn
    have hn' : ({i | a i < ultralimReal ω a + ε}ᶜ : Set ℕ) ∈ (ω : Filter ℕ) :=
      Ultrafilter.compl_mem_iff_notMem.2 hn
    have hm : ultralimReal ω a + ε ∈ S := by
      show {i : ℕ | ultralimReal ω a + ε ≤ a i} ∈ (ω : Filter ℕ)
      exact Filter.mem_of_superset hn' (fun i hi => by
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hi; exact hi)
    have := le_csSup hbdd hm
    rw [hdef] at this; linarith
  filter_upwards [h1, h2] with i hi1 hi2
  rw [abs_lt]; constructor <;> linarith

section

variable {M : ℕ → Type*} [∀ i, MetricSpace (M i)] {p : ∀ i, M i} {ω : Ultrafilter ℕ}

noncomputable def DD (ω : Ultrafilter ℕ) (x y : BoundedSeq M p) : ℝ :=
  ultralimReal ω (fun i => dist (x.1 i) (y.1 i))

theorem bdd_dist (x y : BoundedSeq M p) : ∃ B, ∀ i, dist (x.1 i) (y.1 i) ≤ B := by
  obtain ⟨Cx, hx⟩ := x.2
  obtain ⟨Cy, hy⟩ := y.2
  exact ⟨Cx + Cy, fun i => (dist_triangle_right _ _ (p i)).trans (add_le_add (hx i) (hy i))⟩

theorem DD_tendsto (x y : BoundedSeq M p) :
    Tendsto (fun i => dist (x.1 i) (y.1 i)) (ω : Filter ℕ) (𝓝 (DD ω x y)) := by
  obtain ⟨B, hB⟩ := bdd_dist x y
  exact (ul_iff _ _ _).1 (ur_spec ω _ B (fun i => dist_nonneg) hB)

theorem rel_iff (x y : BoundedSeq M p) : UltralimRel M p ω x y ↔
    Tendsto (fun i => dist (x.1 i) (y.1 i)) (ω : Filter ℕ) (𝓝 0) := ul_iff _ _ _

theorem rel_equiv : Equivalence (UltralimRel M p ω) := by
  refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
  · rw [rel_iff]; simp only [dist_self]; exact tendsto_const_nhds
  · rw [rel_iff] at h ⊢; simp only [dist_comm] at h ⊢; exact h
  · rw [rel_iff] at h1 h2 ⊢
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact squeeze_zero (fun i => dist_nonneg) (fun i => dist_triangle _ _ _) h3

theorem DD_congr {x x' y y' : BoundedSeq M p} (hx : UltralimRel M p ω x x')
    (hy : UltralimRel M p ω y y') : DD ω x y = DD ω x' y' := by
  rw [rel_iff] at hx hy
  have h1 := DD_tendsto (ω := ω) x y
  have h2 : Tendsto (fun i => dist (x'.1 i) (y'.1 i)) (ω : Filter ℕ) (𝓝 (DD ω x y)) := by
    refine h1.congr_dist ?_
    have h3 := hx.add hy
    rw [add_zero] at h3
    exact squeeze_zero (fun i => dist_nonneg) (fun i => dist_dist_dist_le _ _ _ _) h3
  exact tendsto_nhds_unique h2 (DD_tendsto x' y')

theorem out_rel (x : BoundedSeq M p) :
    UltralimRel M p ω (Quot.out (Quot.mk (UltralimRel M p ω) x)) x := by
  have h := Quot.eqvGen_exact (Quot.out_eq (Quot.mk (UltralimRel M p ω) x))
  exact (rel_equiv.eqvGen_iff).1 h

theorem dist_mk (x y : BoundedSeq M p) :
    ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ y) = DD ω x y :=
  DD_congr (out_rel x) (out_rel y)

theorem part1a : IsMetricOn (ultralimDist M p ω) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with
    | mk x =>
      rw [dist_mk]
      have h := DD_tendsto (ω := ω) x x
      simp only [dist_self] at h
      exact tendsto_nhds_unique h tendsto_const_nhds
  · intro x y
    induction x using Quot.ind with
    | mk x =>
    induction y using Quot.ind with
    | mk y =>
      rw [dist_mk]
      exact ge_of_tendsto (DD_tendsto x y) (Eventually.of_forall (fun i => dist_nonneg))
  · intro x y
    induction x using Quot.ind with
    | mk x =>
    induction y using Quot.ind with
    | mk y =>
      rw [dist_mk, dist_mk]
      unfold DD; simp only [dist_comm]
  · intro x y z
    induction x using Quot.ind with
    | mk x =>
    induction y using Quot.ind with
    | mk y =>
    induction z using Quot.ind with
    | mk z =>
      rw [dist_mk, dist_mk, dist_mk]
      exact le_of_tendsto_of_tendsto' (DD_tendsto x z) ((DD_tendsto x y).add (DD_tendsto y z))
        (fun i => dist_triangle _ _ _)
  · intro x y
    induction x using Quot.ind with
    | mk x =>
    induction y using Quot.ind with
    | mk y =>
      rw [dist_mk]
      intro h
      apply Quot.sound
      rw [rel_iff, ← h]
      exact DD_tendsto x y

theorem part1b (x y : BoundedSeq M p) :
    IsUltralim ω (fun i => dist (x.1 i) (y.1 i))
      (ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ y)) := by
  rw [dist_mk, ul_iff]; exact DD_tendsto x y

end

end OMA.S_mo_215594.Pf
namespace OMA.S_mo_215594.Pf

open OMA.S_mo_215594 Filter Topology

theorem approx_mono {Y X : Type*} [MetricSpace Y] (dX : X → X → ℝ)
    (hsymm : ∀ x y, dX x y = dX y x) (htri : ∀ x y z, dX x z ≤ dX x y + dX y z)
    (y₀ : Y) (x₀ : X) (R ε R' ε' : ℝ) (f : Y → X)
    (h : IsPointedEpsApprox dX y₀ x₀ R' ε' f) (hR0 : 0 ≤ R) (hR : R ≤ R') (hε : 2 * ε' ≤ ε)
    (hε' : 0 ≤ ε') : IsPointedEpsApprox dX y₀ x₀ R ε f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun x y hx hy => (h2 x y (hx.trans hR) (hy.trans hR)).trans (by linarith), ?_⟩
  intro q hq
  obtain ⟨x, hx, hqx⟩ := h3 q (by linarith)
  refine ⟨x, ?_, by linarith⟩
  have h4 := h2 x y₀ hx (by rw [dist_self]; linarith)
  rw [h1] at h4
  have h5 := htri (f x) q x₀
  rw [hsymm (f x) q] at h5
  have h6 := (abs_le.1 h4).1
  linarith

section

variable {M : ℕ → Type*} [∀ i, MetricSpace (M i)] {p : ∀ i, M i} {ω : Ultrafilter ℕ}

theorem approx_mem (hU : UniformlyTotallyBoundedBalls M p) (R : ℝ) (hR : 0 < R) (ε : ℝ)
    (hε : 0 < ε) :
    {i | ∃ f : M i → UltralimSpace M p ω,
      IsPointedEpsApprox (ultralimDist M p ω) (p i) (ultralimBasepoint M p ω) R ε f}
      ∈ (ω : Filter ℕ) := by
  classical
  obtain ⟨hd0, hdnn, hdsymm, hdtri, _⟩ := part1a (M := M) (p := p) (ω := ω)
  set δ := ε / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := hU R hR δ hδ0
  choose c hcR hcov using hN
  let Q : ∀ i, Option (Fin N) → M i := fun i o => o.elim (p i) (c i)
  have hQR : ∀ i o, dist (Q i o) (p i) ≤ R := by
    intro i o
    cases o with
    | none => simp only [Q, Option.elim, dist_self]; linarith
    | some j => exact hcR i j
  let bs : Option (Fin N) → BoundedSeq M p := fun o => ⟨fun i => Q i o, R, fun i => hQR i o⟩
  let ξ : Option (Fin N) → UltralimSpace M p ω := fun o => Quot.mk _ (bs o)
  have hξ0 : ξ none = ultralimBasepoint M p ω := rfl
  have hG : ∀ᶠ i in (ω : Filter ℕ), ∀ o o',
      |ultralimDist M p ω (ξ o) (ξ o') - dist (Q i o) (Q i o')| < δ := by
    rw [eventually_all]; intro o; rw [eventually_all]; intro o'
    have h := part1b (ω := ω) (bs o) (bs o') δ hδ0
    filter_upwards [h] with i hi
    rw [abs_sub_comm]; exact hi
  have hnet : ∀ q, ultralimDist M p ω q (ultralimBasepoint M p ω) ≤ R - ε →
      ∃ j, ultralimDist M p ω q (ξ (some j)) ≤ δ := by
    intro q hq
    obtain ⟨y, rfl⟩ := Quot.exists_rep q
    rw [← hξ0, dist_mk] at hq
    have ht := DD_tendsto (ω := ω) y (bs none)
    have hev : ∀ᶠ i in (ω : Filter ℕ), dist (y.1 i) (p i) < R :=
      ht.eventually_lt_const (by linarith)
    have hev2 : ∀ᶠ i in (ω : Filter ℕ), ∃ j, dist (y.1 i) (c i j) ≤ δ :=
      hev.mono (fun i hi => hcov i (y.1 i) hi.le)
    have hU2 : (⋃ j ∈ (Set.univ : Set (Fin N)), {i | dist (y.1 i) (c i j) ≤ δ}) ∈ ω := by
      have : (⋃ j ∈ (Set.univ : Set (Fin N)), {i | dist (y.1 i) (c i j) ≤ δ}) =
          {i | ∃ j, dist (y.1 i) (c i j) ≤ δ} := by ext i; simp
      rw [this]; exact hev2
    obtain ⟨j, _, hj⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 hU2
    refine ⟨j, ?_⟩
    rw [dist_mk]
    exact le_of_tendsto (DD_tendsto y (bs (some j))) hj
  filter_upwards [hG] with i hi
  let o : M i → Option (Fin N) := fun x =>
    if x = p i then none else
      if h : dist x (p i) ≤ R then some (Classical.choose (hcov i x h)) else none
  have ho : ∀ x, dist x (p i) ≤ R → dist x (Q i (o x)) ≤ δ := by
    intro x hx
    by_cases h1 : x = p i
    · simp only [o, if_pos h1, Q, Option.elim]; rw [h1, dist_self]; exact hδ0.le
    · simp only [o, if_neg h1, dif_pos hx, Q, Option.elim]
      exact Classical.choose_spec (hcov i x hx)
  refine ⟨fun x => ξ (o x), ?_, ?_, ?_⟩
  · show ξ (if p i = p i then none else _) = _
    rw [if_pos rfl]; exact hξ0
  · intro x y hx hy
    have h1 := hi (o x) (o y)
    have h2 := dist_dist_dist_le (Q i (o x)) (Q i (o y)) x y
    rw [Real.dist_eq] at h2
    have h3 : dist (Q i (o x)) x ≤ δ := by rw [dist_comm]; exact ho x hx
    have h4 : dist (Q i (o y)) y ≤ δ := by rw [dist_comm]; exact ho y hy
    have h5 := abs_sub_le (ultralimDist M p ω (ξ (o x)) (ξ (o y))) (dist (Q i (o x)) (Q i (o y)))
      (dist x y)
    show |ultralimDist M p ω (ξ (o x)) (ξ (o y)) - dist x y| ≤ ε
    linarith
  · intro q hq
    obtain ⟨j, hj⟩ := hnet q hq
    refine ⟨c i j, hcR i j, ?_⟩
    have h1 := hi (some j) (o (c i j))
    have h2 := ho (c i j) (hcR i j)
    have h3 := hdtri q (ξ (some j)) (ξ (o (c i j)))
    have h4 := (abs_lt.1 h1).2
    have h5 : dist (Q i (some j)) (Q i (o (c i j))) = dist (c i j) (Q i (o (c i j))) := rfl
    show ultralimDist M p ω q (ξ (o (c i j))) ≤ ε
    linarith

end

end OMA.S_mo_215594.Pf
namespace OMA.S_mo_215594.Pf

open OMA.S_mo_215594 Filter Topology

theorem infinite_mem (ω : Ultrafilter ℕ) (hnp : IsNonPrincipal ω) (S : Set ℕ)
    (hS : S ∈ (ω : Filter ℕ)) (N : ℕ) : ∃ i, i ∈ S ∧ N < i := by
  rcases Ultrafilter.le_cofinite_or_eq_pure ω with h | ⟨a, ha⟩
  · have h1 : Set.Ioi N ∈ (ω : Filter ℕ) := by
      apply h
      rw [Filter.mem_cofinite]
      have : (Set.Ioi N)ᶜ = Set.Iic N := by ext i; simp
      rw [this]; exact Set.finite_Iic N
    obtain ⟨i, hi1, hi2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hS h1)
    exact ⟨i, hi1, hi2⟩
  · exfalso
    apply hnp a
    rw [ha]; simp

section

variable {M : ℕ → Type*} [∀ i, MetricSpace (M i)] {p : ∀ i, M i} {ω : Ultrafilter ℕ}

theorem conv_of (m : ℕ → ℕ) (hm : StrictMono m)
    (hA : ∀ k, ∀ j ≤ k, ∃ f : M (m k) → UltralimSpace M p ω,
      IsPointedEpsApprox (ultralimDist M p ω) (p (m k)) (ultralimBasepoint M p ω)
        ((j : ℝ) + 1) (1 / ((j : ℝ) + 1)) f) :
    PointedGHConverges M p (ultralimDist M p ω) (ultralimBasepoint M p ω) m := by
  obtain ⟨_, _, hdsymm, hdtri, _⟩ := part1a (M := M) (p := p) (ω := ω)
  refine ⟨hm, fun R hR ε hε => ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (max R (2 / ε))
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨f, hf⟩ := hA k K hk
  refine ⟨f, approx_mono _ hdsymm hdtri _ _ R ε _ _ f hf hR.le ?_ ?_ ?_⟩
  · have := le_max_left R (2 / ε); linarith
  · have h1 := le_max_right R (2 / ε)
    have h2 : 2 / ε < (K : ℝ) + 1 := by linarith
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hε] at h2
    rw [mul_one_div, div_le_iff₀ hK1]; linarith
  · positivity

theorem part2 (hnp : IsNonPrincipal ω) (hU : UniformlyTotallyBoundedBalls M p) :
    ∃ n : ℕ → ℕ,
      PointedGHConverges M p (ultralimDist M p ω) (ultralimBasepoint M p ω) n ∧
      Set.range n ∉ (ω : Filter ℕ) := by
  classical
  let A : ℕ → Set ℕ := fun k => {i | ∃ f : M i → UltralimSpace M p ω,
      IsPointedEpsApprox (ultralimDist M p ω) (p i) (ultralimBasepoint M p ω)
        ((k : ℝ) + 1) (1 / ((k : ℝ) + 1)) f}
  have hA : ∀ k, A k ∈ (ω : Filter ℕ) := fun k =>
    approx_mem hU _ (by positivity) _ (by positivity)
  let B : ℕ → Set ℕ := fun k => {i | ∀ j : Fin (k + 1), i ∈ A j}
  have hB : ∀ k, B k ∈ (ω : Filter ℕ) := by
    intro k
    show ∀ᶠ i in (ω : Filter ℕ), ∀ j : Fin (k + 1), i ∈ A j
    rw [eventually_all]; intro j; exact hA j
  choose g hg using fun k N => infinite_mem ω hnp (B k) (hB k) N
  let n : ℕ → ℕ := fun k => Nat.rec (g 0 0) (fun k prev => g (k + 1) prev) k
  have hn0 : n 0 = g 0 0 := rfl
  have hnS : ∀ k, n (k + 1) = g (k + 1) (n k) := fun k => rfl
  have hnB : ∀ k, n k ∈ B k := by
    intro k; cases k with
    | zero => rw [hn0]; exact (hg 0 0).1
    | succ k => rw [hnS]; exact (hg (k + 1) (n k)).1
  have hnm : StrictMono n := strictMono_nat_of_lt_succ (fun k => by rw [hnS]; exact (hg _ _).2)
  have hsub : ∀ e : ℕ, e ≤ 1 →
      PointedGHConverges M p (ultralimDist M p ω) (ultralimBasepoint M p ω)
        (fun k => n (2 * k + e)) := by
    intro e he
    refine conv_of _ (hnm.comp (fun a b h => by omega)) ?_
    intro k j hj
    exact hnB (2 * k + e) ⟨j, by omega⟩
  by_cases h0 : Set.range (fun k => n (2 * k + 0)) ∈ (ω : Filter ℕ)
  · refine ⟨_, hsub 1 le_rfl, fun h1 => ?_⟩
    have h2 := Filter.inter_mem h0 h1
    obtain ⟨i, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Ultrafilter.nonempty_of_mem h2
    have h3 : n (2 * a + 0) = n (2 * b + 1) := ha.trans hb.symm
    have := StrictMono.injective hnm (a₁ := 2 * a + 0) (a₂ := 2 * b + 1) h3
    omega
  · exact ⟨_, hsub 0 (by omega), h0⟩

end

theorem sol : type_of% @OMA.S_mo_215594.main := by
  intro M _ p ω hnp hU
  exact ⟨part1a, fun x y => part1b x y, part2 hnp hU⟩

end OMA.S_mo_215594.Pf

theorem OMA.solution : type_of% @OMA.S_mo_215594.main := OMA.S_mo_215594.Pf.sol

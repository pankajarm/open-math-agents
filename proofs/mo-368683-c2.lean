import OMAStatements.S_mo_368683_c2
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Noetherian.Basic

open OMA.S_mo_368683_c2

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_368683_c2.main := by
  intro R B G _ _ _ _ _ H hnorm σ ρ hr hc hf
  have scal (r : R) : finiteOrbit R ρ (algebraMap R B r) := by
    refine ⟨(⊥ : Subalgebra R B).toSubmodule, Subalgebra.fg_bot_toSubmodule, ?_⟩
    intro g
    rw [hc]
    exact (⊥ : Subalgebra R B).algebraMap_mem _
  let U : Subalgebra R B := {
    carrier := {b | finiteOrbit R ρ b}
    zero_mem' := by simpa using scal 0
    one_mem' := by simpa using scal 1
    algebraMap_mem' := scal
    add_mem' := by
      rintro x y ⟨P, hp, hx⟩ ⟨Q, hq, hy⟩
      refine ⟨P ⊔ Q, hp.sup hq, fun g => ?_⟩
      rw [map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hx g)) (Submodule.mem_sup_right (hy g))
    mul_mem' := by
      rintro x y ⟨P, hp, hx⟩ ⟨Q, hq, hy⟩
      refine ⟨P * Q, hp.mul hq, fun g => ?_⟩
      rw [map_mul]
      exact Submodule.mul_mem_mul (hx g) (hy g) }
  refine ⟨U, fun _ => Iff.rfl, ?_, ?_⟩
  · rintro g x ⟨P, hp, hx⟩
    exact ⟨P, hp, fun a => by rw [hr]; exact hx (a * g)⟩
  intro ι _ T M N h1 hm hs ha hb x
  constructor
  · rintro ⟨fix, h⟩
    change ∀ i, finiteOrbit R ρ (x i) at h
    unfold finiteOrbit at h
    choose P hp horbit using h
    let Q := ⨆ i, P i
    have hq : Q.FG := Submodule.fg_iSup P hp
    let D := Submodule.span R (Set.range (fun g => T g x))
    have hor (g : G) : T g x ∈ D := Submodule.subset_span ⟨g, rfl⟩
    have hle : D ≤ Submodule.pi Set.univ (fun _ : ι => Q) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      refine Submodule.mem_pi.mpr fun i _ => ?_
      change T g x i ∈ Q
      rw [ha]
      exact Q.sum_mem fun j _ => Q.smul_mem _ ((le_iSup P j : P j ≤ Q) (horbit j g))
    have hfg : D.FG := (Submodule.fg_pi (p := fun _ : ι => Q) (fun _ => hq)).of_le hle
    refine ⟨D, hfg, h1 x ▸ hor 1, ?_, ?_⟩
    · intro g y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, rfl⟩ := hz
        rw [hm]
        exact hor _
      | zero => rw [map_zero]; exact D.zero_mem
      | add z w _ _ hz hw => rw [map_add]; exact D.add_mem hz hw
      | smul r z _ hz => rw [hs]; exact D.smul_mem _ hz
    · intro g hg y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, rfl⟩ := hz
        have h := fix _ (hnorm.conj_mem' g hg a)
        rw [hm, show g * a = a * (a⁻¹ * g * a) by simp [← mul_assoc], ← hm, h]
      | zero => exact map_zero _
      | add z w _ _ hz hw => rw [map_add, hz, hw]
      | smul r z _ hz => rw [hs, hf g hg, hz]
  · rintro ⟨D, hd, hx, stab, fixed⟩
    refine ⟨fun h hh => fixed h hh x hx, fun i => ?_⟩
    let π (j : ι) : (ι → B) →ₗ[R] B := LinearMap.proj j
    let Q := ⨆ j, D.map (π j)
    have hq : Q.FG := Submodule.fg_iSup _ (fun j => hd.map (π j))
    refine ⟨Q, hq, fun g => ?_⟩
    rw [hb]
    refine Q.sum_mem fun j _ => Q.smul_mem _ ?_
    apply (le_iSup (fun t => D.map (π t)) j : D.map (π j) ≤ Q)
    exact ⟨T g x, stab g x hx, rfl⟩

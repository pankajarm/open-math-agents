import OMAStatements.S_mo_432424
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_432424
open scoped commutatorElement

namespace X154W3b

section Basic
variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

/-- linear forms with prescribed values on a linearly independent family -/
lemma exists_dual {ι : Type*} {u : ι → V} (hu : LinearIndependent D u) (c : ι → D) :
    ∃ f : V →ₗ[D] D, ∀ i, f (u i) = c i := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Finsupp.linearCombination D c).comp hu.repr)
  refine ⟨g, fun i => ?_⟩
  have h1 : g (u i) = ((Finsupp.linearCombination D c).comp hu.repr)
      ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ := by
    rw [← hg]; rfl
  rw [h1, LinearMap.comp_apply, hu.repr_eq_single i _ rfl]
  simp

lemma span_ne_top_of_card (h3 : 3 ≤ Module.rank D V) (s : Finset V) (hs : s.card ≤ 2) :
    Submodule.span D (s : Set V) ≠ ⊤ := by
  intro htop
  have h := rank_span_finset_le (R := D) s
  rw [htop, rank_top] at h
  have h2 : (s.card : Cardinal) ≤ 2 := by exact_mod_cast hs
  have := h3.trans (h.trans h2)
  exact absurd this (by norm_num)

lemma exists_not_mem_span2 (h3 : 3 ≤ Module.rank D V) (x y : V) :
    ∃ z, z ∉ Submodule.span D ({x, y} : Set V) := by
  classical
  by_contra hcon
  push Not at hcon
  apply span_ne_top_of_card h3 {x, y} (Finset.card_le_two)
  rw [eq_top_iff]
  intro z _
  simpa using hcon z

lemma li_pair {x y : V} (hx : x ≠ 0) (hy : y ∉ Submodule.span D {x}) :
    LinearIndependent D ![x, y] := by
  rw [LinearIndependent.pair_iff' hx]
  intro a ha
  exact hy (ha ▸ Submodule.smul_mem _ a (Submodule.mem_span_singleton_self x))

end Basic
section Trans
variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

lemma range2 {W : Type*} (a b : W) : Set.range ![a, b] = {a, b} := by
  ext z
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h) <;> simp [h]
  · rintro (h | h) <;> simp [h]

noncomputable def trS {f : V →ₗ[D] D} {v : V} (h : f v = 0) : SL D V :=
  ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.transvection h), by
    by_cases hv : v = 0
    · subst hv
      convert (SL D V).one_mem
      ext x
      simp [LinearMap.GeneralLinearGroup.ofLinearEquiv]
    · exact Subgroup.subset_closure ⟨f, v, hv, h, fun x => rfl⟩⟩

lemma trS_smul {f : V →ₗ[D] D} {v : V} (h : f v = 0) (x : V) : trS h • x = x + f x • v := rfl

lemma gext {a b : SL D V} (h : ∀ x : V, a • x = b • x) : a = b :=
  Subtype.ext (Units.ext (LinearMap.ext h))

lemma smul_mk' (g : SL D V) {v : V} (hv : v ≠ 0) :
    g • Projectivization.mk D v hv = Projectivization.mk D (g • v) ((smul_ne_zero_iff_ne g).mpr hv) := rfl

lemma smul_rep (g : SL D V) (p : Projectivization D V) :
    g • p = Projectivization.mk D (g • p.rep) ((smul_ne_zero_iff_ne g).mpr p.rep_nonzero) := by
  conv_lhs => rw [← Projectivization.mk_rep p]
  rw [smul_mk']

lemma moveA {x y : V} (hli : LinearIndependent D ![x, y]) :
    ∃ g : SL D V, g • x = y := by
  obtain ⟨f, hf⟩ := exists_dual hli (fun _ => 1)
  have hx : f x = 1 := hf 0
  have hy : f y = 1 := hf 1
  have hfv : f (y - x) = 0 := by simp [map_sub, hx, hy]
  exact ⟨trS hfv, by rw [trS_smul, hx, one_smul]; abel⟩

lemma moveA' (h3 : 3 ≤ Module.rank D V) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : SL D V, g • x = y := by
  obtain ⟨z, hz⟩ := exists_not_mem_span2 h3 x y
  have hzx : z ∉ Submodule.span D {x} := fun h => hz (Submodule.span_mono (by simp) h)
  have hzy : z ∉ Submodule.span D {y} := fun h => hz (Submodule.span_mono (by simp) h)
  obtain ⟨g1, hg1⟩ := moveA (li_pair hx hzx)
  obtain ⟨f, hf⟩ := exists_dual (li_pair hy hzy) (fun _ => 1)
  have hfy : f y = 1 := hf 0
  have hfz : f z = 1 := hf 1
  have hfv : f (y - z) = 0 := by simp [map_sub, hfy, hfz]
  refine ⟨trS hfv * g1, ?_⟩
  rw [mul_smul, hg1, trS_smul, hfz, one_smul]
  abel

lemma moveBt {a b c : V} (hab : LinearIndependent D ![a, b])
    (hc : c ∉ Submodule.span D {a, b}) :
    ∃ g : SL D V, g • a = a ∧ g • b = c := by
  have hli : LinearIndependent D ![c, a, b] := by
    rw [show ![c, a, b] = Fin.cons c ![a, b] from rfl, linearIndependent_finCons, range2]
    exact ⟨hab, hc⟩
  obtain ⟨f, hf⟩ := exists_dual hli ![1, 0, 1]
  have hfc : f c = 1 := hf 0
  have hfa : f a = 0 := hf 1
  have hfb : f b = 1 := hf 2
  have hfv : f (c - b) = 0 := by simp [map_sub, hfc, hfb]
  refine ⟨trS hfv, ?_, ?_⟩
  · rw [trS_smul, hfa, zero_smul, add_zero]
  · rw [trS_smul, hfb, one_smul]; abel

lemma moveB (h3 : 3 ≤ Module.rank D V) {a u y : V} (hau : LinearIndependent D ![a, u])
    (hay : LinearIndependent D ![a, y]) :
    ∃ g : SL D V, g • a = a ∧ g • u = y := by
  by_cases hy : y ∈ Submodule.span D {a, u}
  · obtain ⟨z, hz⟩ := exists_not_mem_span2 h3 a u
    obtain ⟨g1, h1a, h1u⟩ := moveBt hau hz
    have ha0 : a ≠ 0 := hau.ne_zero 0
    have hza : z ∉ Submodule.span D {a} := fun h => hz (Submodule.span_mono (by simp) h)
    have hy' : y ∉ Submodule.span D {a, z} := by
      intro hyz
      rw [Submodule.mem_span_pair] at hy hyz
      obtain ⟨α, β, hαβ⟩ := hyz
      obtain ⟨γ, δ, hγδ⟩ := hy
      by_cases hβ : β = 0
      · rw [LinearIndependent.pair_iff' ha0] at hay
        apply hay α
        rw [← hαβ, hβ, zero_smul, add_zero]
      · apply hz
        rw [Submodule.mem_span_pair]
        refine ⟨β⁻¹ * (γ - α), β⁻¹ * δ, ?_⟩
        have : β • z = γ • a + δ • u - α • a := by rw [hγδ, ← hαβ]; abel
        calc (β⁻¹ * (γ - α)) • a + (β⁻¹ * δ) • u = β⁻¹ • (γ • a + δ • u - α • a) := by
              simp only [mul_smul, sub_smul, smul_sub, smul_add]; abel
          _ = z := by rw [← this, smul_smul, inv_mul_cancel₀ hβ, one_smul]
    obtain ⟨g2, h2a, h2z⟩ := moveBt (li_pair ha0 hza) hy'
    exact ⟨g2 * g1, by rw [mul_smul, h1a, h2a], by rw [mul_smul, h1u, h2z]⟩
  · exact moveBt hau hy

lemma two_trans (h3 : 3 ≤ Module.rank D V) :
    MulAction.IsMultiplyPretransitive (SL D V) (Projectivization D V) 2 := by
  rw [MulAction.is_two_pretransitive_iff]
  intro a b c d hab hcd
  rw [← Projectivization.linearIndependent_pair_iff_ne] at hab hcd
  obtain ⟨g1, hg1⟩ := moveA' h3 a.rep_nonzero c.rep_nonzero
  have hli : LinearIndependent D ![c.rep, g1 • b.rep] := by
    rw [LinearIndependent.pair_iff' c.rep_nonzero]
    rw [LinearIndependent.pair_iff' a.rep_nonzero] at hab
    intro α hα
    apply hab α
    have : g1 • (α • a.rep) = g1 • b.rep := by rw [smul_comm, hg1, hα]
    simpa using congrArg (fun w => g1⁻¹ • w) this
  obtain ⟨g2, h2a, h2u⟩ := moveB h3 hli hcd
  refine ⟨g2 * g1, ?_, ?_⟩
  · conv_rhs => rw [← Projectivization.mk_rep c]
    rw [smul_rep, Projectivization.mk_eq_mk_iff]
    exact ⟨1, by rw [one_smul, mul_smul, hg1, h2a]⟩
  · conv_rhs => rw [← Projectivization.mk_rep d]
    rw [smul_rep, Projectivization.mk_eq_mk_iff]
    exact ⟨1, by rw [one_smul, mul_smul, h2u]⟩

end Trans

section Iwa
variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

def TT (r : V) : Subgroup (SL D V) where
  carrier := {g | ∃ f : V →ₗ[D] D, f r = 0 ∧ ∀ x, g • x = x + f x • r}
  one_mem' := ⟨0, by simp, fun x => by simp⟩
  mul_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    refine ⟨f + g, by simp [hf, hg], fun x => ?_⟩
    rw [mul_smul, hb, ha]
    simp only [LinearMap.add_apply, map_add, map_smul, smul_eq_mul, hf, mul_zero, add_zero,
      add_smul]
    abel
  inv_mem' := by
    rintro a ⟨f, hf, ha⟩
    refine ⟨-f, by simp [hf], fun x => ?_⟩
    have h1 : a • (x - f x • r) = x := by rw [ha]; simp [map_sub, hf]
    calc a⁻¹ • x = a⁻¹ • (a • (x - f x • r)) := by rw [h1]
      _ = x - f x • r := inv_smul_smul a _
      _ = x + (-f) x • r := by simp [sub_eq_add_neg]

lemma rescale {a : SL D V} {f : V →ₗ[D] D} {v w : V} {c : D} (hc : c ≠ 0) (hw : w = c • v)
    (hf : f v = 0) (ha : ∀ x, a • x = x + f x • v) : a ∈ TT w := by
  refine ⟨f.smulRight c⁻¹, ?_, fun x => ?_⟩
  · simp [hw, hf]
  · rw [ha, hw, LinearMap.smulRight_apply, smul_smul, smul_eq_mul, mul_assoc,
      inv_mul_cancel₀ hc, mul_one]

lemma rep_scale (g : SL D V) (L : Projectivization D V) :
    ∃ c : D, c ≠ 0 ∧ (g • L).rep = c • (g • L.rep) := by
  have h := Projectivization.mk_rep (g • L)
  conv_rhs at h => rw [smul_rep]
  rw [Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact (g • L).rep_nonzero (by rw [← hc, zero_smul])

noncomputable def iwa : MulAction.IwasawaStructure (SL D V) (Projectivization D V) where
  T L := TT L.rep
  is_comm L := by
    refine ⟨⟨fun a b => Subtype.ext (gext fun x => ?_)⟩⟩
    obtain ⟨f, hf, ha⟩ := a.2
    obtain ⟨g, hg, hb⟩ := b.2
    show ((a : SL D V) * b) • x = ((b : SL D V) * a) • x
    rw [mul_smul, mul_smul, ha, hb, ha, hb]
    simp only [map_add, map_smul, smul_eq_mul, hf, hg, mul_zero, add_zero]
    abel
  is_conj g L := by
    ext a
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have e : (MulAut.conj g)⁻¹ • a = g⁻¹ * a * g := by
      rw [MulAut.smul_def, MulAut.inv_def, MulAut.conj_symm_apply]
    rw [e]
    obtain ⟨c, hc0, hc⟩ := rep_scale g L
    constructor
    · rintro ⟨f, hf, ha⟩
      have hfg : f (g • L.rep) = 0 := by
        rw [hc, map_smul, smul_eq_mul] at hf
        exact (mul_eq_zero.mp hf).resolve_left hc0
      let F : V →ₗ[D] D := f.comp ((g : LinearMap.GeneralLinearGroup D V) : V →ₗ[D] V)
      refine ⟨F.smulRight c, ?_, fun x => ?_⟩
      · show f (g • L.rep) • c = 0
        rw [hfg, zero_smul]
      · show g⁻¹ • (a • (g • x)) = x + (f (g • x) • c) • L.rep
        rw [ha, smul_add, inv_smul_smul, smul_comm, hc, smul_comm g⁻¹ c, inv_smul_smul, smul_smul]
        rfl
    · rintro ⟨f, hf, ha⟩
      let F : V →ₗ[D] D := f.comp (((g⁻¹ : SL D V) : LinearMap.GeneralLinearGroup D V) : V →ₗ[D] V)
      refine rescale hc0 hc (f := F) ?_ fun y => ?_
      · show f (g⁻¹ • g • L.rep) = 0
        rw [inv_smul_smul, hf]
      · have : a • y = g • ((g⁻¹ * a * g) • (g⁻¹ • y)) := by
          rw [mul_smul, mul_smul, smul_inv_smul, smul_inv_smul]
        rw [this, ha, smul_add, smul_inv_smul, smul_comm]
        rfl
  is_generator := by
    rw [eq_top_iff]
    rintro ⟨g, hg⟩ -
    refine Subgroup.closure_induction
      (p := fun x hx => (⟨x, hx⟩ : SL D V) ∈ ⨆ L : Projectivization D V, TT (D := D) L.rep)
      ?_ ?_ ?_ ?_ hg
    · rintro x ⟨f, v, hv, hfv, hx⟩
      apply Subgroup.mem_iSup_of_mem (Projectivization.mk D v hv)
      have h := Projectivization.mk_rep (Projectivization.mk D v hv)
      rw [Projectivization.mk_eq_mk_iff'] at h
      obtain ⟨c, hc⟩ := h
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact (Projectivization.mk D v hv).rep_nonzero (by rw [← hc, zero_smul])
      exact rescale hc0 hc.symm hfv (fun y => hx y)
    · exact Subgroup.one_mem _
    · intro x y hx hy px py
      exact Subgroup.mul_mem _ px py
    · intro x hx px
      exact Subgroup.inv_mem _ px

end Iwa

section Perf
variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

lemma comm_formula {f h : V →ₗ[D] D} {v w : V} (hfv : f v = 0) (hfw : f w = 0) (hhv : h v = 0)
    (hhw : h w = 1) : ⁅trS hhv, trS hfw⁆ = trS hfv := by
  have key : trS hhv * trS hfw = trS hfv * trS hfw * trS hhv := by
    apply gext
    intro x
    simp only [mul_smul, trS_smul, map_add, map_smul, smul_eq_mul, hfv, hfw, hhw,
      mul_zero, add_zero, mul_one, add_smul]
    abel
  rw [commutatorElement_def, key]
  group

lemma kerw (h3 : 3 ≤ Module.rank D V) {f : V →ₗ[D] D} {v : V} (hf0 : f ≠ 0) :
    ∃ w, f w = 0 ∧ w ∉ Submodule.span D {v} := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf0 (LinearMap.ext hcon)
  by_contra hcon
  push Not at hcon
  apply span_ne_top_of_card h3 {v, u} Finset.card_le_two
  rw [eq_top_iff]
  intro x _
  have hk : f (x - (f x * (f u)⁻¹) • u) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu, mul_one, sub_self]
  have h1 := hcon _ hk
  have hx : x = (x - (f x * (f u)⁻¹) • u) + (f x * (f u)⁻¹) • u := by abel
  rw [hx]
  simp only [Finset.coe_insert, Finset.coe_singleton]
  refine Submodule.add_mem _ (Submodule.span_mono (by simp) h1) ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

lemma trS_mem_comm (h3 : 3 ≤ Module.rank D V) {f : V →ₗ[D] D} {v : V} (hv : v ≠ 0)
    (hfv : f v = 0) : trS hfv ∈ commutator (SL D V) := by
  by_cases hf0 : f = 0
  · have : trS hfv = 1 := gext fun x => by rw [trS_smul, one_smul, hf0]; simp
    rw [this]; exact Subgroup.one_mem _
  obtain ⟨w, hfw, hw⟩ := kerw h3 (v := v) hf0
  obtain ⟨h, hh⟩ := exists_dual (li_pair hv hw) ![0, 1]
  have hhv : h v = 0 := hh 0
  have hhw : h w = 1 := hh 1
  rw [← comm_formula hfv hfw hhv hhw]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma perfect (h3 : 3 ≤ Module.rank D V) : commutator (SL D V) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨g, hg⟩ -
  refine Subgroup.closure_induction
    (p := fun x hx => (⟨x, hx⟩ : SL D V) ∈ commutator (SL D V)) ?_ ?_ ?_ ?_ hg
  · rintro x ⟨f, v, hv, hfv, hx⟩
    have : (⟨x, Subgroup.subset_closure ⟨f, v, hv, hfv, hx⟩⟩ : SL D V) = trS hfv :=
      gext fun y => hx y
    rw [this]
    exact trS_mem_comm h3 hv hfv
  · exact Subgroup.one_mem _
  · intro x y hx hy px py
    exact Subgroup.mul_mem _ px py
  · intro x hx px
    exact Subgroup.inv_mem _ px

lemma ker_le (h3 : 3 ≤ Module.rank D V) (N : Subgroup (SL D V))
    (hfix : MulAction.fixedPoints N (Projectivization D V) = Set.univ) :
    N ≤ Subgroup.center (SL D V) := by
  intro n hn
  have hdep : ∀ v : V, ¬ LinearIndependent D
      ![v, ((n : LinearMap.GeneralLinearGroup D V) : V →ₗ[D] V) v] := by
    intro v hli
    by_cases hv : v = 0
    · exact hli.ne_zero 0 (by simp [hv])
    have h1 : (⟨n, hn⟩ : N) • Projectivization.mk D v hv = Projectivization.mk D v hv :=
      (Set.eq_univ_iff_forall.mp hfix _) ⟨n, hn⟩
    have h2 : n • Projectivization.mk D v hv = Projectivization.mk D v hv := h1
    rw [smul_mk', Projectivization.mk_eq_mk_iff'] at h2
    obtain ⟨a, ha⟩ := h2
    rw [LinearIndependent.pair_iff' hv] at hli
    exact hli a ha
  have hfin : Module.finrank D V ≠ 1 := by
    intro h
    have : Module.rank D V = 1 := Cardinal.toNat_eq_one.mp h
    rw [this] at h3
    exact absurd h3 (by norm_num)
  obtain ⟨a, ha⟩ := LinearMap.exists_mem_center_apply_eq_smul_of_forall_notLinearIndependent hfin hdep
  have hn' : ∀ x : V, n • x = (a : D) • x := by
    intro x
    show ((n : LinearMap.GeneralLinearGroup D V) : V →ₗ[D] V) x = _
    rw [ha]
    rfl
  rw [Subgroup.mem_center_iff]
  intro g
  apply gext
  intro x
  rw [mul_smul, mul_smul, hn', hn', smul_comm]

lemma noncentral (h3 : 3 ≤ Module.rank D V) : ∃ σ : SL D V, σ ∉ Subgroup.center (SL D V) := by
  obtain ⟨v, hv⟩ := exists_not_mem_span2 h3 (0 : V) 0
  have hv0 : v ≠ 0 := by rintro rfl; exact hv (Submodule.zero_mem _)
  obtain ⟨w, hw⟩ := exists_not_mem_span2 h3 v v
  have hw' : w ∉ Submodule.span D {v} := by simpa using hw
  obtain ⟨f, hf⟩ := exists_dual (li_pair hv0 hw') ![0, 1]
  have hfv : f v = 0 := hf 0
  have hfw : f w = 1 := hf 1
  have hf0 : f ≠ 0 := by rintro rfl; simp at hfw
  obtain ⟨w', hfw', hw''⟩ := kerw h3 (v := v) hf0
  obtain ⟨h, hh⟩ := exists_dual (li_pair hv0 hw'') ![0, 1]
  have hhv : h v = 0 := hh 0
  have hhw : h w' = 1 := hh 1
  refine ⟨trS hfw', fun hc => ?_⟩
  rw [Subgroup.mem_center_iff] at hc
  have h1 : ⁅trS hhv, trS hfw'⁆ = 1 := by
    rw [commutatorElement_def, hc (trS hhv)]
    group
  rw [comm_formula hfv hfw' hhv hhw] at h1
  have h2 := congrArg (fun g : SL D V => g • w) h1
  simp only [trS_smul, hfw, one_smul] at h2
  exact hv0 (by simpa using h2)

end Perf

theorem pslSimple (D V : Type*) [DivisionRing D] [AddCommGroup V] [Module D V]
    (h3 : 3 ≤ Module.rank D V) : IsSimpleGroup (SL D V ⧸ Subgroup.center (SL D V)) := by
  have h2 := two_trans h3
  have : MulAction.IsPreprimitive (SL D V) (Projectivization D V) :=
    MulAction.isPreprimitive_of_is_two_pretransitive h2
  have key : ∀ N : Subgroup (SL D V), N.Normal → N ≤ Subgroup.center (SL D V) ∨ N = ⊤ := by
    intro N hN
    by_cases hfix : MulAction.fixedPoints N (Projectivization D V) = Set.univ
    · exact Or.inl (ker_le h3 N hfix)
    · right
      have := (iwa (D := D) (V := V)).commutator_le N hfix
      rw [perfect h3] at this
      exact top_le_iff.mp this
  obtain ⟨σ, hσ⟩ := noncentral h3
  have : Nontrivial (SL D V ⧸ Subgroup.center (SL D V)) :=
    ⟨⟨QuotientGroup.mk σ, 1, fun h => hσ ((QuotientGroup.eq_one_iff σ).mp h)⟩⟩
  refine { eq_bot_or_eq_top_of_normal := fun H hH => ?_ }
  rcases key (H.comap (QuotientGroup.mk' _)) (hH.comap _) with h | h
  · left
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff g).mpr (h hq)
  · right
    rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have : g ∈ H.comap (QuotientGroup.mk' _) := h ▸ Subgroup.mem_top g
    exact this

theorem sol432424 : type_of% @OMA.S_mo_432424.main := fun D V _ _ _ h3 => pslSimple D V h3

end X154W3b

theorem OMA.solution : type_of% @OMA.S_mo_432424.main := X154W3b.sol432424


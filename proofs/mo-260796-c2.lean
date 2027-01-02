import OMAStatements.S_mo_260796_c2
import Mathlib

namespace P260796
open OMA.S_mo_260796_c2

section
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [DistribMulAction G M]

lemma mk_zero (f : Z1 G M) : (QuotientAddGroup.mk f : H1 G M) = 0 ↔ ∃ m : M, ∀ g, f.1 g = g • m - m :=
  QuotientAddGroup.eq_zero_iff f

lemma res_zero (I : Subgroup G) (f : Z1 G M) :
    (res I : H1 G M →+ H1 I M) (QuotientAddGroup.mk f) = 0 ↔ ∃ m : M, ∀ g ∈ I, f.1 g = g • m - m := by
  refine (mk_zero (G := I) (M := M) _).trans ?_
  exact ⟨fun ⟨m, h⟩ => ⟨m, fun g hg => h ⟨g, hg⟩⟩, fun ⟨m, h⟩ => ⟨m, fun g => h g.1 g.2⟩⟩

lemma Z_one (f : Z1 G M) : f.1 1 = 0 := by
  have := f.2.2 1 1; simpa using this

end

section
variable {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

lemma loc (M' : Type) [AddCommGroup M'] [TopologicalSpace M'] [IsTopologicalAddGroup M'] [DistribMulAction (G ⧸ N) M']
    (ι : M' →+ M) (hι : Topology.IsEmbedding ι) (hc : ∀ (g : G) (m : M'), ι ((g : G ⧸ N) • m) = g • ι m)
    (hr : Set.range ι = {m : M | ∀ n ∈ N, n • m = m}) :
    Function.Injective (infl N ι hι.continuous hc) ∧
    (infl N ι hι.continuous hc).range = (res N : H1 G M →+ H1 N M).ker := by
  have hone (n : G) (hn : n ∈ N) : (n : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff n).2 hn
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c => ?_
    induction c using QuotientAddGroup.induction_on with | _ F =>
    intro h
    obtain ⟨m, hm⟩ := (mk_zero _).1 h
    replace hm : ∀ g : G, ι (F.1 (g : G ⧸ N)) = g • m - m := hm
    have hmem : m ∈ Set.range ι := by
      rw [hr]; intro n hn
      have := hm n
      rw [hone n hn, Z_one, map_zero] at this
      exact (sub_eq_zero.1 this.symm)
    obtain ⟨m', rfl⟩ := hmem
    refine (mk_zero F).2 ⟨m', fun q => ?_⟩
    induction q using QuotientGroup.induction_on with | _ g =>
    apply hι.injective
    rw [hm, map_sub, hc]
  · ext c
    induction c using QuotientAddGroup.induction_on with | _ f =>
    rw [AddMonoidHom.mem_ker, res_zero, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨d, hd⟩
      induction d using QuotientAddGroup.induction_on with | _ F =>
      have h2 : (QuotientAddGroup.mk (pullZ (QuotientGroup.mk' N) continuous_quotient_mk' ι hι.continuous hc F - f) :
          H1 G M) = 0 := by
        rw [QuotientAddGroup.mk_sub]; exact sub_eq_zero.2 hd
      obtain ⟨m, hm⟩ := (mk_zero _).1 h2
      replace hm : ∀ g : G, ι (F.1 (g : G ⧸ N)) - f.1 g = g • m - m := hm
      refine ⟨-m, fun n hn => ?_⟩
      have := hm n
      rw [hone n hn, Z_one, map_zero] at this
      rw [smul_neg, ← neg_inj, ← zero_sub, this]; abel
    · rintro ⟨m, hm⟩
      let f' : G → M := fun g => f.1 g - (g • m - m)
      have hf'c : Continuous f' := f.2.1.sub ((continuous_id.smul continuous_const).sub continuous_const)
      have hf' (g h : G) : f' (g * h) = f' g + g • f' h := by
        simp only [f', f.2.2 g h, smul_sub, mul_smul]; abel
      have h0 (n) (hn : n ∈ N) : f' n = 0 := by simp [f', hm n hn]
      have hright (g n) (hn : n ∈ N) : f' (g * n) = f' g := by rw [hf', h0 n hn]; simp
      have hinv (g : G) : f' g ∈ Set.range ι := by
        rw [hr]; intro n hn
        have e1 : f' (n * g) = n • f' g := by rw [hf', h0 n hn, zero_add]
        have e2 : n * g = g * (g⁻¹ * n * g) := by group
        rw [← e1, e2]
        exact hright _ _ (by simpa using Subgroup.Normal.conj_mem ‹N.Normal› n hn g⁻¹)
      choose F0 hF0 using hinv
      let F : G ⧸ N → M' := Quotient.lift F0 (by
        intro a b hab
        apply hι.injective
        have : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.1 hab
        rw [hF0, hF0, ← hright a _ this]; group)
      have hF (g : G) : ι (F (g : G ⧸ N)) = f' g := hF0 g
      have hFc : Continuous F := by
        refine Continuous.quotient_lift ?_ _
        rw [hι.continuous_iff]
        exact hf'c.congr fun g => (hF0 g).symm
      let Fz : Z1 (G ⧸ N) M' := ⟨F, hFc, by
        intro a b
        induction a using QuotientGroup.induction_on with | _ a =>
        induction b using QuotientGroup.induction_on with | _ b =>
        apply hι.injective
        rw [map_add, hc, hF, hF, ← QuotientGroup.mk_mul, hF, hf']⟩
      refine ⟨QuotientAddGroup.mk Fz, ?_⟩
      have h2 : (QuotientAddGroup.mk (pullZ (QuotientGroup.mk' N) continuous_quotient_mk' ι hι.continuous hc Fz - f) :
          H1 G M) = 0 := by
        refine (mk_zero _).2 ⟨-m, fun g => ?_⟩
        change ι (F (g : G ⧸ N)) - f.1 g = _
        rw [hF, smul_neg]; simp only [f']; abel
      rw [QuotientAddGroup.mk_sub] at h2
      exact sub_eq_zero.1 h2

lemma glob [T2Space M] (V : Type) (I : V → Subgroup G)
    (hN : N = (Subgroup.normalClosure (⋃ v, (I v : Set G))).topologicalClosure)
    [DistribMulAction (G ⧸ N) M] (hc : ∀ (g : G) (m : M), (g : G ⧸ N) • m = g • m) :
    Function.Injective (infl N (AddMonoidHom.id M) continuous_id hc) ∧
    (infl N (AddMonoidHom.id M) continuous_id hc).range = ⨅ v, (res (I v) : H1 G M →+ H1 (I v) M).ker := by
  have htriv (n) (hn : n ∈ N) (m : M) : n • m = m := by
    rw [← hc, (QuotientGroup.eq_one_iff n).2 hn, one_smul]
  obtain ⟨h1, h2⟩ := loc N M (AddMonoidHom.id M) Topology.IsEmbedding.id hc (by
    ext m; simpa using fun n hn => htriv n hn m)
  refine ⟨h1, h2.trans ?_⟩
  have hsub : (Subgroup.normalClosure (⋃ v, (I v : Set G))) ≤ N := by
    rw [hN]; exact Subgroup.le_topologicalClosure _
  have hIN (v) : I v ≤ N := fun g hg =>
    hsub (Subgroup.subset_normalClosure (Set.mem_iUnion.2 ⟨v, hg⟩))
  ext c
  induction c using QuotientAddGroup.induction_on with | _ f =>
  simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker, res_zero]
  constructor
  · rintro ⟨m, hm⟩ v
    exact ⟨m, fun g hg => hm g (hIN v hg)⟩
  · intro h
    let K : Subgroup G :=
      { carrier := {g | g ∈ N ∧ f.1 g = 0}
        one_mem' := ⟨N.one_mem, Z_one f⟩
        mul_mem' := fun {a b} ha hb => ⟨N.mul_mem ha.1 hb.1, by rw [f.2.2, ha.2, hb.2]; simp⟩
        inv_mem' := fun {a} ha => ⟨N.inv_mem ha.1, by
          have := f.2.2 a⁻¹ a
          rw [inv_mul_cancel, Z_one, ha.2, smul_zero, add_zero] at this
          exact this.symm⟩ }
    have hKn : K.Normal := ⟨fun n hn g => by
      have hm : g * n * g⁻¹ ∈ N := Subgroup.Normal.conj_mem ‹N.Normal› n hn.1 g
      refine ⟨hm, ?_⟩
      have e : g * n * g⁻¹ * g = g * n := by group
      have h3 := f.2.2 (g * n * g⁻¹) g
      rw [e, f.2.2, hn.2, smul_zero, add_zero, htriv _ hm] at h3
      exact (add_eq_right.1 h3.symm)⟩
    have hle : Subgroup.normalClosure (⋃ v, (I v : Set G)) ≤ K := by
      refine Subgroup.normalClosure_le_normal (Set.iUnion_subset fun v g hg => ?_)
      obtain ⟨m, hm⟩ := h v
      exact ⟨hIN v hg, by rw [hm g hg, htriv g (hIN v hg), sub_self]⟩
    refine ⟨0, fun g hg => ?_⟩
    rw [smul_zero, sub_zero]
    have hcl : IsClosed {g : G | f.1 g = 0} := isClosed_eq f.2.1 continuous_const
    have hg' : g ∈ closure ((Subgroup.normalClosure (⋃ v, (I v : Set G)) : Subgroup G) : Set G) := by
      rw [hN] at hg; exact hg
    exact closure_minimal (fun x hx => (hle hx).2) hcl hg'
end

end P260796

theorem OMA.solution : type_of% @OMA.S_mo_260796_c2.main := by
  intro G M _ _ _ _ _ _ _ _ _ N _
  exact ⟨fun M' _ _ _ _ ι hι hc hr => P260796.loc N M' ι hι hc hr,
    fun V I hN _ hc => P260796.glob N V I hN hc⟩

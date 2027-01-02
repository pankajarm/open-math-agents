import OMAStatements.S_mo_186687_c2
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Topology.Algebra.OpenSubgroup

open OMA.S_mo_186687_c2 Subgroup
variable {p : ℕ} [hp : Fact p.Prime]
variable {G : Type} [Group G]

private lemma countCp (p : ℕ) [Fact p.Prime] : Nat.card (Cp p) = p := by
  change Nat.card (ZMod p) = p
  rw [Nat.card_eq_fintype_card,ZMod.card]

private lemma ontoCp {χ : G →* Cp p} (h : χ ≠ 1) : Function.Surjective χ := by
  have : Fact (Nat.card (Cp p)).Prime := ⟨(countCp p).symm ▸ hp.out⟩
  rcases χ.range.eq_bot_or_eq_top_of_prime_card with hbot|htop
  · exfalso
    apply h
    ext x
    have hx : χ x ∈ χ.range := ⟨x,rfl⟩
    rw [hbot,Subgroup.mem_bot] at hx
    exact hx
  · exact MonoidHom.range_eq_top.mp htop

private lemma detect {P : Type} [Group P] [Finite P] (hP : IsPGroup p P)
    {H : Subgroup P} (h : H ≠ ⊤) :
    ∃ χ : P →* Cp p, Function.Surjective χ ∧ H ≤ χ.ker := by
  obtain htop|⟨M,hM,hHM⟩ := eq_top_or_exists_le_coatom H
  · exact (h htop).elim
  have := hP.isNilpotent
  have := NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have hd : p ∣ Nat.card (P ⧸ M) := by
    rcases (hP.to_quotient M).card_eq_or_dvd with he|hd
    · rw [← M.index_eq_card,Subgroup.index_eq_one] at he
      exact (hM.1 he).elim
    · exact hd
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p hd
  have ha' : (⊥ : Subgroup (P ⧸ M)) < zpowers a := by
    rw [bot_lt_iff_ne_bot, ne_eq, zpowers_eq_bot]
    intro he
    rw [he,orderOf_one] at ha
    exact hp.out.ne_one ha.symm
  have e := QuotientGroup.mk'_surjective M
  have hlt := (Subgroup.comap_lt_comap_of_surjective e).mpr ha'
  change (QuotientGroup.mk' M).ker < _ at hlt
  rw [QuotientGroup.ker_mk'] at hlt
  have ht : zpowers a = ⊤ := (Subgroup.comap_injective e) (by
    rw [Subgroup.comap_top]; exact hM.2 _ hlt)
  have hc : Nat.card (P ⧸ M) = p :=
    ((zpowers a).card_eq_iff_eq_top.mpr ht).symm.trans ((Nat.card_zpowers a).trans ha)
  let E := mulEquivOfPrimeCardEq hc (countCp p)
  refine ⟨E.toMonoidHom.comp (QuotientGroup.mk' M),E.surjective.comp e,?_⟩
  intro g hg
  have hm : g ∈ (QuotientGroup.mk' M).ker := by rw [QuotientGroup.ker_mk']; exact hHM hg
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hm,map_one]

private lemma separating (f : ℕ) {D : Type} [Group D] (j : D →* (G →* Cp p))
    (hj : Function.Injective j) (hc : Nat.card D = p^f) :
    ∃ x : Fin f → G, ∀ d, (∀ i, j d (x i) = 1) → d = 1 := by
  induction f generalizing D with
  | zero =>
    rw [pow_zero,Nat.card_eq_one_iff_unique] at hc
    exact ⟨Fin.elim0,fun d _ => hc.1.elim d 1⟩
  | succ f ih =>
    have he : ∃ d g, j d g ≠ 1 := by
      by_contra! hh
      have : Subsingleton D := ⟨fun a b => hj (by ext x; rw [hh a,hh b])⟩
      have ho : Nat.card D = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
      exact (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero f)).ne (ho.symm.trans hc)
    obtain ⟨d,g,hd⟩ := he
    let ev : D →* Cp p :=
      { toFun := fun a => j a g
        map_one' := by simp
        map_mul' := by intros; simp }
    have evs : Function.Surjective ev :=
      ontoCp (fun heq => hd (congrArg (fun k : D →* Cp p => k d) heq))
    have kerCard : Nat.card ev.ker = p^f := by
      have hk := ev.ker.card_eq_card_quotient_mul_card_subgroup
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ev evs).toEquiv,
        countCp,hc,pow_succ'] at hk
      exact (Nat.eq_of_mul_eq_mul_left hp.out.pos hk).symm
    obtain ⟨ys,hys⟩ := ih (j.comp ev.ker.subtype) (hj.comp Subtype.val_injective) kerCard
    refine ⟨Fin.cons g ys,fun a ha => ?_⟩
    have hg : a ∈ ev.ker := by
      change j a g = 1
      simpa using ha 0
    exact congrArg Subtype.val (hys ⟨a,hg⟩ fun i => by
      change j a (ys i) = 1
      simpa using ha i.succ)

variable [TopologicalSpace G] [IsTopologicalGroup G]

private def allChars (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Subgroup (G →* Cp p) where
  carrier := characters p G
  one_mem' := by
    change IsOpen ((1 : G →* Cp p).ker : Set G)
    rw [MonoidHom.ker_eq_top_iff.mpr rfl,Subgroup.coe_top]
    exact isOpen_univ
  mul_mem' := by
    intro a b ha hb
    change IsOpen (a.ker : Set G) at ha
    change IsOpen (b.ker : Set G) at hb
    apply (a*b).ker.isOpen_of_mem_nhds (g := 1)
    apply Filter.mem_of_superset ((ha.inter hb).mem_nhds ⟨a.ker.one_mem,b.ker.one_mem⟩)
    rintro g ⟨hg,hg'⟩
    simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp hg, MonoidHom.mem_ker.mp hg']
  inv_mem' := by
    intro a ha
    change IsOpen (a.ker : Set G) at ha
    apply (a⁻¹).ker.isOpen_of_mem_nhds (g := 1)
    apply Filter.mem_of_superset (ha.mem_nhds a.ker.one_mem)
    intro g hg
    simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp hg]

theorem OMA.solution : type_of% @OMA.S_mo_186687_c2.main := by
  intro p f hp G _ _ _ hc
  let D := allChars p G
  have hD : Nat.card D = p^f := hc
  constructor
  · obtain ⟨x,hx⟩ := separating f D.subtype Subtype.val_injective hD
    refine ⟨x,?_⟩
    intro P _ _ hP q hq ho
    by_contra hn
    obtain ⟨χ,hχ,hker⟩ := detect hP hn
    have hc' : χ.comp q ∈ D := by
      apply (χ.comp q).ker.isOpen_of_mem_nhds (g := 1)
      apply Filter.mem_of_superset (ho.mem_nhds q.ker.one_mem)
      intro g hg
      change χ (q g) = 1
      rw [MonoidHom.mem_ker.mp hg,map_one]
    have h := hx ⟨χ.comp q,hc'⟩ (fun i => hker (Subgroup.subset_closure ⟨i,rfl⟩))
    obtain ⟨z,hz⟩ := exists_ne (1:Cp p)
    obtain ⟨g,hg⟩ := (hχ.comp hq) z
    exact hz (hg.symm.trans (congrArg (fun d : D => d.val g) h))
  · rintro m ⟨x,hx⟩
    have sep : ∀ d : D, (∀ i, d.val (x i) = 1) → d = 1 := by
      intro d hd
      by_contra hn
      have hs := ontoCp (p := p) (χ := d.val) (fun h => hn (Subtype.ext h))
      have hP : IsPGroup p (Cp p) := IsPGroup.of_card ((countCp p).trans (pow_one p).symm)
      have hl : Subgroup.closure (Set.range (d.val ∘ x)) ≤ ⊥ := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i,rfl⟩
        exact Subgroup.mem_bot.mpr (hd i)
      rw [hx _ hP d.val hs d.property] at hl
      obtain ⟨z,hz⟩ := exists_ne (1:Cp p)
      exact hz (Subgroup.mem_bot.mp (hl (Subgroup.mem_top z)))
    have hi : Function.Injective (fun d : D => fun i => d.val (x i)) := by
      intro a b he
      apply div_eq_one.mp
      apply sep
      intro i
      change a.val (x i) / b.val (x i) = 1
      exact div_eq_one.mpr (congrFun he i)
    have hcard := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_fun, Nat.card_fin, countCp, hD, Nat.pow_le_pow_iff_right hp.out.one_lt] at hcard
    exact hcard

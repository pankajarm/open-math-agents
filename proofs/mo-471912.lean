import OMAStatements.S_mo_471912
import Mathlib
-- Credit: @pankajarm
-- Residual finiteness of finitely generated nilpotent groups, proved from scratch (classical argument).

namespace OMA.X183w1B
open Subgroup
open scoped commutatorElement

def Noeth (G : Type) [Group G] : Prop := ∀ H : Subgroup G, H.FG

theorem comm_sub_fg {C : Type} [CommGroup C] [Group.FG C] (K : Subgroup C) : K.FG := by
  rw [Subgroup.fg_iff_add_fg]
  have : Module.Finite ℤ (Additive C) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have h := IsNoetherian.noetherian (R := ℤ) (K.toAddSubgroup.toIntSubmodule)
  rw [Submodule.fg_iff_addSubgroup_fg] at h
  exact h

theorem abel_noeth {G : Type} [Group G] (A : Subgroup G) (hA : A.FG)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : ∀ H ≤ A, H.FG := by
  intro H hH
  let _ : CommGroup A := { A.toGroup with
    mul_comm := fun x y => Subtype.ext (hc x x.2 y y.2) }
  have : Group.FG A := (Group.fg_iff_subgroup_fg A).mpr hA
  have h1 := comm_sub_fg (H.subgroupOf A)
  obtain ⟨S, hS, hSf⟩ := (Subgroup.fg_iff _).mp h1
  refine (Subgroup.fg_iff _).mpr ⟨A.subtype '' S, ?_, hSf.image _⟩
  rw [← MonoidHom.map_closure, hS, subgroupOf_map_subtype, inf_eq_left.mpr hH]

theorem noeth_ext {G : Type} [Group G] (N : Subgroup G) [N.Normal] (h1 : ∀ H ≤ N, H.FG)
    (h2 : Noeth (G ⧸ N)) : Noeth G := by
  intro H
  obtain ⟨S1, hS1, hS1f⟩ := (Subgroup.fg_iff _).mp (h1 (H ⊓ N) inf_le_right)
  obtain ⟨T, hT, hTf⟩ := (Subgroup.fg_iff _).mp (h2 (H.map (QuotientGroup.mk' N)))
  have hlift : ∀ t : T, ∃ h : G, h ∈ H ∧ QuotientGroup.mk' N h = t := by
    intro t
    have : (t : G ⧸ N) ∈ H.map (QuotientGroup.mk' N) := hT ▸ subset_closure t.2
    obtain ⟨h, hh, he⟩ := this
    exact ⟨h, hh, he⟩
  choose f hfH hfe using hlift
  have : Finite T := hTf.to_subtype
  refine (Subgroup.fg_iff _).mpr ⟨S1 ∪ Set.range f, ?_, hS1f.union (Set.finite_range f)⟩
  apply le_antisymm
  · rw [closure_le]
    rintro x (hx | ⟨t, rfl⟩)
    · have : x ∈ H ⊓ N := hS1 ▸ subset_closure hx
      exact this.1
    · exact hfH t
  · intro h hh
    set K := closure (S1 ∪ Set.range f)
    have hTK : closure T ≤ K.map (QuotientGroup.mk' N) := by
      rw [closure_le]
      intro t ht
      exact ⟨f ⟨t, ht⟩, subset_closure (Or.inr ⟨⟨t, ht⟩, rfl⟩), hfe ⟨t, ht⟩⟩
    have hm : QuotientGroup.mk' N h ∈ closure T := hT ▸ mem_map_of_mem _ hh
    obtain ⟨k, hk, hke⟩ := hTK hm
    have hkn : k⁻¹ * h ∈ N := by
      rw [← QuotientGroup.eq]; exact hke
    have hKH : K ≤ H := by
      rw [closure_le]
      rintro x (hx | ⟨t, rfl⟩)
      · have : x ∈ H ⊓ N := hS1 ▸ subset_closure hx
        exact this.1
      · exact hfH t
    have hkh : k⁻¹ * h ∈ H ⊓ N := Subgroup.mem_inf.mpr ⟨H.mul_mem (H.inv_mem (hKH hk)) hh, hkn⟩
    rw [← hS1] at hkh
    have : k⁻¹ * h ∈ K := closure_mono Set.subset_union_left hkh
    have := mul_mem hk this
    simpa using this

theorem comm_mul_right {G : Type} [Group G] (b g g' : G)
    (hz : ∀ w, w * ⁅b, g'⁆ = ⁅b, g'⁆ * w) : ⁅b, g * g'⁆ = ⁅b, g⁆ * ⁅b, g'⁆ := by
  have e : g⁻¹ * ⁅b, g'⁆ = ⁅b, g'⁆ * g⁻¹ := hz g⁻¹
  calc ⁅b, g * g'⁆ = b * g * b⁻¹ * (⁅b, g'⁆ * g⁻¹) := by
        simp only [commutatorElement_def]; group
    _ = b * g * b⁻¹ * (g⁻¹ * ⁅b, g'⁆) := by rw [e]
    _ = ⁅b, g⁆ * ⁅b, g'⁆ := by simp only [commutatorElement_def]; group

theorem comm_mul_left {G : Type} [Group G] (b b' g : G)
    (hz : ∀ w, w * ⁅b', g⁆ = ⁅b', g⁆ * w) : ⁅b * b', g⁆ = ⁅b', g⁆ * ⁅b, g⁆ := by
  have e : b * ⁅b', g⁆ = ⁅b', g⁆ * b := hz b
  calc ⁅b * b', g⁆ = (b * ⁅b', g⁆) * g * b⁻¹ * g⁻¹ := by
        simp only [commutatorElement_def]; group
    _ = (⁅b', g⁆ * b) * g * b⁻¹ * g⁻¹ := by rw [e]
    _ = ⁅b', g⁆ * ⁅b, g⁆ := by simp only [commutatorElement_def]; group

theorem comm_central_left {G : Type} [Group G] (y a x : G)
    (ha : ∀ w, w * a = a * w) : ⁅y * a, x⁆ = ⁅y, x⁆ := by
  have e : x * a = a * x := ha x
  calc ⁅y * a, x⁆ = y * (a * x) * a⁻¹ * y⁻¹ * x⁻¹ := by
        simp only [commutatorElement_def]; group
    _ = y * (x * a) * a⁻¹ * y⁻¹ * x⁻¹ := by rw [e]
    _ = ⁅y, x⁆ := by simp only [commutatorElement_def]; group

theorem comm_gen {G : Type} [Group G] (B : Subgroup G) (hBc : ⁅B, (⊤ : Subgroup G)⁆ ≤ center G)
    (Y X : Set G) (hYB : Y ⊆ B) (hX : closure X = ⊤)
    (hB : ∀ b ∈ B, ∃ y ∈ closure Y, y⁻¹ * b ∈ ⁅B, (⊤ : Subgroup G)⁆) :
    ⁅B, (⊤ : Subgroup G)⁆ ≤ closure (Set.image2 (fun y x => ⁅y, x⁆) Y X) := by
  set C := closure (Set.image2 (fun y x => ⁅y, x⁆) Y X)
  have cen : ∀ b ∈ B, ∀ g : G, ∀ w : G, w * ⁅b, g⁆ = ⁅b, g⁆ * w := by
    intro b hb g w
    have := hBc (commutator_mem_commutator hb (mem_top g))
    exact (Subgroup.mem_center_iff.mp this w)
  have hcY : closure Y ≤ B := (closure_le B).mpr hYB
  -- step b: for x ∈ X, y ∈ closure Y
  have stepb : ∀ x ∈ X, ∀ y ∈ closure Y, ⁅y, x⁆ ∈ C := by
    intro x hx
    let T : Subgroup G :=
      { carrier := {y | y ∈ B ∧ ⁅y, x⁆ ∈ C}
        mul_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          refine ⟨mul_mem ha hb, ?_⟩
          rw [comm_mul_left a b x (cen b hb x)]
          exact mul_mem hb' ha'
        one_mem' := ⟨one_mem _, by simp⟩
        inv_mem' := by
          rintro a ⟨ha, ha'⟩
          refine ⟨inv_mem ha, ?_⟩
          have h := comm_mul_left a⁻¹ a x (cen a ha x)
          rw [inv_mul_cancel, commutatorElement_one_left] at h
          have : ⁅a⁻¹, x⁆ = ⁅a, x⁆⁻¹ := eq_inv_of_mul_eq_one_right h.symm
          rw [this]; exact inv_mem ha' }
    have : closure Y ≤ T := by
      rw [closure_le]
      intro y hy
      exact ⟨hYB hy, subset_closure ⟨y, hy, x, hx, rfl⟩⟩
    intro y hy
    exact (this hy).2
  have stepB : ∀ b ∈ B, ∀ x ∈ X, ⁅b, x⁆ ∈ C := by
    intro b hb x hx
    obtain ⟨y, hy, ha⟩ := hB b hb
    have hac : ∀ w, w * (y⁻¹ * b) = (y⁻¹ * b) * w := fun w =>
      (Subgroup.mem_center_iff.mp (hBc ha) w)
    have : b = y * (y⁻¹ * b) := by group
    rw [this, comm_central_left y _ x hac]
    exact stepb x hx y hy
  rw [commutator_le]
  intro b hb g _
  let S : Subgroup G :=
    { carrier := {g | ⁅b, g⁆ ∈ C}
      mul_mem' := by
        intro g g' hg hg'
        show ⁅b, g * g'⁆ ∈ C
        rw [comm_mul_right b g g' (cen b hb g')]
        exact mul_mem hg hg'
      one_mem' := by simp
      inv_mem' := by
        intro g hg
        show ⁅b, g⁻¹⁆ ∈ C
        have h := comm_mul_right b g g⁻¹ (cen b hb g⁻¹)
        rw [mul_inv_cancel, commutatorElement_one_right] at h
        rw [eq_inv_of_mul_eq_one_right h.symm]
        exact inv_mem hg }
  have : closure X ≤ S := by
    rw [closure_le]
    intro x hx
    exact stepB b hb x hx
  rw [hX] at this
  exact this (mem_top g)

theorem lcs_quot {G : Type} [Group G] (N : Subgroup G) [N.Normal] (n : ℕ) :
    (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries n =
      ((⊤ : Subgroup G).lowerCentralSeries n).map (QuotientGroup.mk' N) := by
  rw [map_lowerCentralSeries, map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]

theorem noeth_of (c : ℕ) : ∀ (G : Type) [Group G] [Group.FG G],
    (⊤ : Subgroup G).lowerCentralSeries c = ⊥ → Noeth G := by
  induction c with
  | zero =>
    intro G _ _ hc H
    have : H = ⊥ := le_bot_iff.mp (hc ▸ le_top)
    rw [this]
    exact (Subgroup.fg_iff _).mpr ⟨∅, closure_empty, Set.finite_empty⟩
  | succ c ih =>
    intro G _ _ hc
    set A := (⊤ : Subgroup G).lowerCentralSeries c with hAdef
    have hAc : ⁅A, (⊤ : Subgroup G)⁆ = ⊥ := hc
    have hcen : ∀ a ∈ A, ∀ g : G, a * g = g * a := by
      intro a ha g
      have : ⁅a, g⁆ ∈ ⁅A, (⊤ : Subgroup G)⁆ := commutator_mem_commutator ha (mem_top g)
      rw [hAc, mem_bot] at this
      exact commutatorElement_eq_one_iff_mul_comm.mp this
    have hQ : (⊤ : Subgroup (G ⧸ A)).lowerCentralSeries c = ⊥ := by
      rw [lcs_quot, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    have IH := ih (G ⧸ A) hQ
    have hAfg : A.FG := by
      cases c with
      | zero =>
        rw [hAdef, Subgroup.lowerCentralSeries_zero]
        exact Group.fg_def.mp inferInstance
      | succ c' =>
        set B := (⊤ : Subgroup G).lowerCentralSeries c' with hBdef
        have hAB : A = ⁅B, (⊤ : Subgroup G)⁆ := rfl
        obtain ⟨T, hT, hTf⟩ := (Subgroup.fg_iff _).mp (IH (B.map (QuotientGroup.mk' A)))
        have hlift : ∀ t : T, ∃ b : G, b ∈ B ∧ QuotientGroup.mk' A b = t := by
          intro t
          have : (t : G ⧸ A) ∈ B.map (QuotientGroup.mk' A) := hT ▸ subset_closure t.2
          obtain ⟨b, hb, he⟩ := this
          exact ⟨b, hb, he⟩
        choose f hfB hfe using hlift
        have : Finite T := hTf.to_subtype
        obtain ⟨X, hX, hXf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
        have hcl : closure (Set.image2 (fun y x => ⁅y, x⁆) (Set.range f) X) = A := by
          apply le_antisymm
          · rw [closure_le]
            rintro _ ⟨y, ⟨t, rfl⟩, x, -, rfl⟩
            exact (commutator_mem_commutator (hfB t) (mem_top x) : _ ∈ ⁅B, (⊤ : Subgroup G)⁆)
          · refine (comm_gen B ?_ (Set.range f) X ?_ hX ?_ :
              ⁅B, (⊤ : Subgroup G)⁆ ≤ _)
            · intro z hz
              rw [mem_center_iff]
              intro g
              exact (hcen z hz g).symm
            · rintro _ ⟨t, rfl⟩
              exact hfB t
            · intro b hb
              have hm : QuotientGroup.mk' A b ∈ closure T := hT ▸ mem_map_of_mem _ hb
              have hTY : closure T ≤ (closure (Set.range f)).map (QuotientGroup.mk' A) := by
                rw [closure_le]
                intro t ht
                exact ⟨f ⟨t, ht⟩, subset_closure ⟨⟨t, ht⟩, rfl⟩, hfe ⟨t, ht⟩⟩
              obtain ⟨y, hy, hye⟩ := hTY hm
              refine ⟨y, hy, ?_⟩
              show y⁻¹ * b ∈ A
              rw [← QuotientGroup.eq]
              exact hye
        rw [← hcl]
        exact (Subgroup.fg_iff _).mpr ⟨_, rfl, (Set.finite_range f).image2 _ hXf⟩
    refine noeth_ext A (abel_noeth A hAfg ?_) IH
    intro a ha b _
    exact hcen a ha b

theorem comm_eq_center {G : Type} [Group G] (u u' x : G) (h : ⁅u, x⁆ = ⁅u', x⁆) :
    x * (u'⁻¹ * u) = (u'⁻¹ * u) * x := by
  set c := ⁅u, x⁆
  have e1 : u * x = c * x * u := by simp only [c, commutatorElement_def]; group
  have e2 : u' * x = c * x * u' := by rw [h]; simp only [commutatorElement_def]; group
  have e3 : x * u'⁻¹ = u'⁻¹ * c * x := by
    calc x * u'⁻¹ = u'⁻¹ * (u' * x) * u'⁻¹ := by group
      _ = u'⁻¹ * (c * x * u') * u'⁻¹ := by rw [e2]
      _ = u'⁻¹ * c * x := by group
  calc x * (u'⁻¹ * u) = (x * u'⁻¹) * u := by group
    _ = u'⁻¹ * (c * x * u) := by rw [e3]; group
    _ = u'⁻¹ * (u * x) := by rw [e1]
    _ = (u'⁻¹ * u) * x := by group

theorem center_quot_finite (G : Type) [Group G] [Group.FG G] [Finite (center G)] :
    Finite (center (G ⧸ center G)) := by
  obtain ⟨X, hX, hXf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  have : Finite X := hXf.to_subtype
  have hmem : ∀ q : center (G ⧸ center G), ∀ x : G,
      ⁅(Quotient.out (q : G ⧸ center G) : G), x⁆ ∈ center G := by
    intro q x
    rw [← QuotientGroup.eq_one_iff]
    have hq := Subgroup.mem_center_iff.mp q.2 (x : G ⧸ center G)
    have : ((Quotient.out (q : G ⧸ center G) : G) : G ⧸ center G) = q := Quotient.out_eq' _
    simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv, this]
    rw [← hq]; group
  let φ : center (G ⧸ center G) → (X → center G) := fun q x => ⟨_, hmem q x⟩
  refine Finite.of_injective φ ?_
  intro q q' hqq
  set u := (Quotient.out (q : G ⧸ center G) : G)
  set u' := (Quotient.out (q' : G ⧸ center G) : G)
  have hc : u'⁻¹ * u ∈ center G := by
    have hcz : closure X ≤ centralizer {u'⁻¹ * u} := by
      rw [closure_le]
      intro x hx
      rw [SetLike.mem_coe, mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have := congrArg Subtype.val (congrFun hqq ⟨x, hx⟩)
      exact (comm_eq_center u u' x this).symm
    rw [hX] at hcz
    rw [mem_center_iff]
    intro g
    have := mem_centralizer_iff.mp (hcz (mem_top g)) _ rfl
    exact this.symm
  have hq : (u : G ⧸ center G) = (u' : G ⧸ center G) := by
    rw [QuotientGroup.eq]
    have := inv_mem hc
    simpa using this
  have e1 : ((u : G) : G ⧸ center G) = q := Quotient.out_eq' _
  have e2 : ((u' : G) : G ⧸ center G) = q' := Quotient.out_eq' _
  apply Subtype.ext
  rw [← e1, ← e2, hq]

theorem finite_of_center : ∀ (G : Type) [Group G] [Group.IsNilpotent G],
    Group.FG G → Finite (center G) → Finite G := by
  intro G _ _
  refine Group.nilpotent_center_quotient_ind (P := fun (H : Type) [Group H] [Group.IsNilpotent H] => Group.FG H → Finite (center H) → Finite H)
    G ?_ ?_
  · intro G _ _ _ _
    exact Finite.of_subsingleton
  · intro G _ _ ih hfg hfin
    have hQ := ih inferInstance (center_quot_finite G)
    exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := center G)).symm

theorem noeth_nil (G : Type) [Group G] [Group.IsNilpotent G] [Group.FG G] : Noeth G := by
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
  exact noeth_of n G hn

theorem exists_max (G : Type) [Group G] (g : G) (hg : g ≠ 1) :
    ∃ N : Subgroup G, N.Normal ∧ g ∉ N ∧
      ∀ K : Subgroup G, K.Normal → g ∉ K → N ≤ K → K ≤ N := by
  let s : Set (Subgroup G) := {N | N.Normal ∧ g ∉ N}
  have h0 : (⊥ : Subgroup G) ∈ s := ⟨inferInstance, by simpa using hg⟩
  have hch : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ s, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    have hd : DirectedOn (· ≤ ·) c := hc.directedOn
    refine ⟨sSup c, ⟨⟨fun n hn x => ?_⟩, ?_⟩, fun z hz => le_sSup hz⟩
    · obtain ⟨t, ht, hnt⟩ := (mem_sSup_of_directedOn hne hd).mp hn
      exact (mem_sSup_of_directedOn hne hd).mpr ⟨t, ht, (hcs ht).1.conj_mem n hnt x⟩
    · intro hmem
      obtain ⟨t, ht, hgt⟩ := (mem_sSup_of_directedOn hne hd).mp hmem
      exact (hcs ht).2 hgt
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ s hch ⊥ h0
  exact ⟨m, hm.prop.1, hm.prop.2, fun K hK hgK hmK => hm.le_of_ge ⟨hK, hgK⟩ hmK⟩

theorem rf_one (G : Type) [Group G] [Group.IsNilpotent G] [Group.FG G] (g : G) (hg : g ≠ 1) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N := by
  obtain ⟨N, hN, hgN, hmax⟩ := exists_max G g hg
  refine ⟨N, hN, ?_, hgN⟩
  set Q := G ⧸ N
  set q : Q := (g : Q)
  have hq1 : q ≠ 1 := by
    intro h; exact hgN ((QuotientGroup.eq_one_iff g).mp h)
  have key : ∀ K : Subgroup Q, K.Normal → K ≠ ⊥ → q ∈ K := by
    intro K hK hKb
    by_contra hqK
    have hK' : (K.comap (QuotientGroup.mk' N)).Normal := Subgroup.Normal.comap hK _
    have hgK' : g ∉ K.comap (QuotientGroup.mk' N) := hqK
    have hNK : N ≤ K.comap (QuotientGroup.mk' N) := by
      intro n hn
      show (n : Q) ∈ K
      rw [(QuotientGroup.eq_one_iff n).mpr hn]
      exact one_mem K
    have := hmax _ hK' hgK' hNK
    apply hKb
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N x
    have := this hx
    rw [mem_bot]
    exact (QuotientGroup.eq_one_iff y).mpr this
  have hnoeth := noeth_nil Q
  have hcen_normal : ∀ w ∈ center Q, (zpowers w).Normal := by
    intro w hw
    refine ⟨fun n hn x => ?_⟩
    have hn' : n ∈ center Q := (zpowers_le.mpr hw) hn
    rw [(mem_center_iff.mp hn' x)]
    simpa using hn
  have hpow : ∀ w ∈ center Q, w ≠ 1 → ∃ k : ℤ, w ^ k = q := by
    intro w hw hw1
    have := key (zpowers w) (hcen_normal w hw) (by
      intro h; apply hw1; rw [← mem_bot, ← h]; exact mem_zpowers w)
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp this
    exact ⟨k, hk⟩
  have htors : ∀ z ∈ center Q, IsOfFinOrder z := by
    intro z hz
    by_contra hinf
    have hne : ∀ n : ℤ, n ≠ 0 → z ^ n ≠ 1 := by
      intro n hn h
      exact hinf (isOfFinOrder_iff_zpow_eq_one.mpr ⟨n, hn, h⟩)
    have hz1 : z ≠ 1 := by
      intro h; apply hne 1 one_ne_zero; simpa using h
    obtain ⟨a, ha⟩ := hpow z hz hz1
    have ha0 : a ≠ 0 := by
      rintro rfl; apply hq1; rw [← ha]; simp
    have hz2 : z ^ (2 * a) ≠ 1 := hne _ (mul_ne_zero two_ne_zero ha0)
    obtain ⟨b, hb⟩ := hpow (z ^ (2 * a)) (zpow_mem hz _) hz2
    rw [← zpow_mul, ← ha] at hb
    have : z ^ (a - 2 * a * b) = 1 := by
      rw [zpow_sub, hb, mul_inv_cancel]
    apply hne _ _ this
    have : a - 2 * a * b = a * (1 - 2 * b) := by ring
    rw [this]
    refine mul_ne_zero ha0 ?_
    omega
  let _ : CommGroup (center Q) := { (center Q).toGroup with
    mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.2 x) }
  have : Group.FG (center Q) := (Group.fg_iff_subgroup_fg _).mpr (hnoeth _)
  have hfinc : Finite (center Q) := by
    apply CommGroup.finite_of_fg_isMulTorsion
    intro z
    have := htors z z.2
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp this
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext (by simpa using h)⟩
  have : Finite Q := finite_of_center Q inferInstance hfinc
  exact Subgroup.finiteIndex_of_finite_quotient

theorem finite_ball (G : Type) [Group G] [MetricSpace G] [ProperSpace G]
    (hinv : ∀ g x y : G, dist (g * x) (g * y) = dist x y)
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    Finite {γ : Γ | dist (γ : G) 1 ≤ 1} := by
  have hop : IsOpen ({1} : Set Γ) := isOpen_discrete _
  obtain ⟨ε, hε, hε1⟩ := Metric.isOpen_singleton_iff.mp hop
  have sep : ∀ γ δ : Γ, dist (γ : G) δ < ε → γ = δ := by
    intro γ δ h
    have h1 : dist (δ⁻¹ * γ) 1 < ε := by
      rw [Subtype.dist_eq]
      have e : (((δ⁻¹ * γ : Γ)) : G) = (δ : G)⁻¹ * γ := by simp
      have e2 : ((1 : Γ) : G) = (δ : G)⁻¹ * δ := by simp
      rw [e, e2, hinv]; exact h
    have := hε1 _ h1
    rw [inv_mul_eq_one] at this
    exact this.symm
  obtain ⟨t, -, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (1 : G) 1).totallyBounded (ε / 2) (by linarith)
  have hc : ∀ γ : {γ : Γ | dist (γ : G) 1 ≤ 1}, ∃ y : t, dist ((γ : Γ) : G) y < ε / 2 := by
    intro γ
    have : ((γ : Γ) : G) ∈ Metric.closedBall (1 : G) 1 := γ.2
    have := hcov this
    simp only [Set.mem_iUnion, Metric.mem_ball] at this
    obtain ⟨y, hy, h⟩ := this
    exact ⟨⟨y, hy⟩, h⟩
  choose c hc using hc
  have : Finite t := htf.to_subtype
  refine Finite.of_injective c ?_
  intro γ γ' h
  apply Subtype.ext
  apply sep
  have h1 := hc γ
  have h2 := hc γ'
  rw [h] at h1
  calc dist ((γ : Γ) : G) ((γ' : Γ) : G) ≤ dist ((γ : Γ) : G) (c γ' : G) +
        dist (c γ' : G) ((γ' : Γ) : G) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by rw [dist_comm (c γ' : G)]; exact add_lt_add h1 h2
    _ = ε := by ring

end OMA.X183w1B

theorem OMA.solution : type_of% @OMA.S_mo_471912.main := by
  intro G _ _ _ _ hinv Γ _ hfg
  have : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr hfg
  have hfin := OMA.X183w1B.finite_ball G hinv Γ
  let ι := {γ : Γ // dist (γ : G) 1 ≤ 1 ∧ γ ≠ 1}
  have : Finite ι := by
    refine Finite.of_injective (fun x : ι => (⟨x.1, x.2.1⟩ : {γ : Γ | dist (γ : G) 1 ≤ 1})) ?_
    intro x y h
    have := congrArg Subtype.val h
    exact Subtype.ext this
  have hN : ∀ x : ι, ∃ N : Subgroup Γ, N.Normal ∧ N.FiniteIndex ∧ x.1 ∉ N :=
    fun x => OMA.X183w1B.rf_one Γ x.1 x.2.2
  choose N hNn hNf hNg using hN
  refine ⟨⨅ x, N x, Subgroup.normal_iInf_normal hNn, Subgroup.finiteIndex_iInf hNf, ?_⟩
  intro γ hγ hd
  by_contra h1
  have := Subgroup.mem_iInf.mp hγ ⟨γ, hd.le, h1⟩
  exact hNg _ this

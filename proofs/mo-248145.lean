import OMAStatements.S_mo_248145
import Mathlib
-- Credit: @pankajarm

namespace OMA.X248145

open OMA.S_mo_248145 Equiv
open scoped commutatorElement

theorem ec_ext (B : ∀ (G : Type) [Group G], Prop) (G : Type) [Group G] (h : B G) :
    ElemClosure B G := by
  intro C hB _ _ _ _ _
  exact hB G h

theorem ec_idem (B : ∀ (G : Type) [Group G], Prop) (G : Type) [Group G] :
    ElemClosure (ElemClosure B) G ↔ ElemClosure B G := by
  constructor
  · intro h C hB hi hs hq he hd
    refine h C ?_ hi hs hq he hd
    intro H _ hH
    exact hH C hB hi hs hq he hd
  · exact ec_ext _ G

theorem ec_sq (B : ∀ (G : Type) [Group G], Prop) : IsSQClosed (ElemClosure B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e hG C hB hi hs hq he hd
    exact hi G H e (hG C hB hi hs hq he hd)
  · intro G _ K hG C hB hi hs hq he hd
    exact hs G K (hG C hB hi hs hq he hd)
  · intro G _ N _ hG C hB hi hs hq he hd
    exact hq G N (hG C hB hi hs hq he hd)

theorem ec_mono (B₁ B₂ : ∀ (G : Type) [Group G], Prop)
    (h : ∀ (G : Type) [Group G], B₁ G → B₂ G) (G : Type) [Group G] :
    ElemClosure B₁ G → ElemClosure B₂ G := by
  intro hG C hB hi hs hq he hd
  refine hG C ?_ hi hs hq he hd
  intro H _ hH
  exact hB H (h H hH)

theorem fa_sq : IsSQClosed BaseFA := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h
    rcases h with hf | hc
    · left; exact Finite.of_equiv G e.toEquiv
    · right; intro a b
      apply e.symm.injective
      rw [map_mul, map_mul, hc]
  · intro G _ K h
    rcases h with hf | hc
    · left; infer_instance
    · right; intro a b; exact Subtype.ext (hc a.1 b.1)
  · intro G _ N _ h
    rcases h with hf | hc
    · left; exact Finite.of_surjective _ (QuotientGroup.mk_surjective (s := N))
    · right; intro a b
      induction a using QuotientGroup.induction_on with
      | H a =>
        induction b using QuotientGroup.induction_on with
        | H b => rw [← QuotientGroup.mk_mul, hc, QuotientGroup.mk_mul]

theorem nil_sq : IsSQClosed (fun G _ => Group.IsNilpotent G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h
    exact Group.nilpotent_of_mulEquiv e
  · intro G _ K h
    infer_instance
  · intro G _ N _ h
    infer_instance

theorem solv_sq : IsSQClosed (fun G _ => Group.IsSolvable G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  · intro G _ K h
    infer_instance
  · intro G _ N _ h
    infer_instance

theorem lf_surj {G H : Type} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f)
    (hG : IsLocallyFinite G) : IsLocallyFinite H := by
  intro s
  classical
  let t : Finset G := s.image (Function.surjInv hf)
  have e : Subgroup.closure (s : Set H) = (Subgroup.closure (t : Set G)).map f := by
    rw [MonoidHom.map_closure]
    congr 1
    ext x
    simp [t, Function.surjInv_eq hf]
  haveI := hG t
  rw [e]
  refine Finite.of_surjective (fun x : Subgroup.closure (t : Set G) =>
    (⟨f x, Subgroup.mem_map_of_mem f x.2⟩ : (Subgroup.closure (t : Set G)).map f)) ?_
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
  exact ⟨⟨x, hx⟩, rfl⟩

theorem lf_inj {G H : Type} [Group G] [Group H] (f : G →* H) (hf : Function.Injective f)
    (hH : IsLocallyFinite H) : IsLocallyFinite G := by
  intro s
  classical
  haveI := hH (s.image f)
  have hm : ∀ x ∈ Subgroup.closure (s : Set G),
      f x ∈ Subgroup.closure ((s.image f : Finset H) : Set H) := by
    intro x hx
    rw [Finset.coe_image, ← MonoidHom.map_closure]
    exact Subgroup.mem_map_of_mem f hx
  refine Finite.of_injective (fun x : Subgroup.closure (s : Set G) =>
    (⟨f x, hm x x.2⟩ : Subgroup.closure ((s.image f : Finset H) : Set H))) ?_
  intro a b hab
  exact Subtype.ext (hf (congrArg Subtype.val hab))

theorem lf_sq : IsSQClosed IsLocallyFinite := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h
    exact lf_surj e.toMonoidHom e.surjective h
  · intro G _ K h
    exact lf_inj K.subtype Subtype.val_injective h
  · intro G _ N _ h
    exact lf_surj (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) h

theorem not_fin_prod (A B : Type) [Infinite A] [Nonempty B] : ¬ Finite (A × B) := by
  intro h
  have : Finite A := Finite.of_surjective (Prod.fst : A × B → A) Prod.fst_surjective
  exact not_finite A

instance : Infinite (Multiplicative ℤ) := Infinite.of_injective _ Multiplicative.ofAdd.injective

instance unitsNontriv : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩

theorem d4_nil : Group.IsNilpotent (DihedralGroup 4) := by
  have : IsPGroup 2 (DihedralGroup 4) := IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; norm_num)
  exact this.isNilpotent

theorem s3_solv : Group.IsSolvable (Perm (Fin 3)) := by
  haveI : Group.IsSolvable (alternatingGroup (Fin 3)) := Group.isSolvable_of_comm (by decide)
  refine Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 3)).subtype Equiv.Perm.sign ?_
  intro x hx
  exact ⟨⟨x, Equiv.Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hx)⟩, rfl⟩

theorem s3_center : ∀ z : Perm (Fin 3), (∀ g : Perm (Fin 3), g * z = z * g) → z = 1 := by
  decide

theorem s3_not_nil : ¬ Group.IsNilpotent (Perm (Fin 3)) := by
  intro h
  apply Group.IsNilpotent.center_ne_bot (G := Perm (Fin 3))
  rw [Subgroup.eq_bot_iff_forall]
  intro z hz
  exact s3_center z (fun g => Subgroup.mem_center_iff.mp hz g)

theorem s3_nc : (swap (0 : Fin 3) 1) * swap 1 2 ≠ swap 1 2 * swap 0 1 := by decide

theorem d4_nc : (DihedralGroup.r (1 : ZMod 4)) * DihedralGroup.sr 0 ≠
    DihedralGroup.sr 0 * DihedralGroup.r 1 := by decide

theorem units_sq_one (x : ℕ → ℤˣ) : x ^ 2 = 1 := by
  funext i
  simp [Int.units_sq]

theorem lf_pi : IsLocallyFinite (ℕ → ℤˣ) := by
  intro s
  haveI : Group.FG (Subgroup.closure (s : Set (ℕ → ℤˣ))) := Group.closure_finset_fg s
  apply CommGroup.finite_of_fg_isMulTorsion
  intro g
  rw [isOfFinOrder_iff_pow_eq_one]
  exact ⟨2, by norm_num, Subtype.ext (units_sq_one g.1)⟩

theorem lf_prod : IsLocallyFinite ((ℕ → ℤˣ) × Perm (Fin 3)) := by
  intro s
  classical
  let t : Finset (ℕ → ℤˣ) := s.image Prod.fst
  haveI := lf_pi t
  have hle : Subgroup.closure (s : Set ((ℕ → ℤˣ) × Perm (Fin 3))) ≤
      (Subgroup.closure (t : Set (ℕ → ℤˣ))).prod ⊤ := by
    rw [Subgroup.closure_le]
    intro x hx
    rw [SetLike.mem_coe, Subgroup.mem_prod]
    exact ⟨Subgroup.subset_closure (by simp [t]; exact ⟨x.2, hx⟩), Subgroup.mem_top _⟩
  refine Finite.of_injective (fun x : Subgroup.closure (s : Set ((ℕ → ℤˣ) × Perm (Fin 3))) =>
    ((⟨x.1.1, (Subgroup.mem_prod.mp (hle x.2)).1⟩ : Subgroup.closure (t : Set (ℕ → ℤˣ))),
      x.1.2)) ?_
  intro a b hab
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hab
  exact Subtype.ext (Prod.ext hab.1 hab.2)

theorem lf_fin (G : Type) [Group G] [Finite G] : IsLocallyFinite G := by
  intro s; infer_instance

theorem solv_ec (G : Type) [Group G] (h : Group.IsSolvable G) : ElemClosure BaseFA G := by
  intro C hB hi hs hq he hd
  have key : ∀ (n : ℕ) (G : Type) [Group G], derivedSeries G n = ⊥ → C G := by
    intro n
    induction n with
    | zero =>
      intro G _ hG
      apply hB
      left
      have h1 : ∀ g : G, g = 1 := by
        intro g
        have : g ∈ derivedSeries G 0 := by rw [derivedSeries_zero]; exact Subgroup.mem_top g
        rw [hG] at this
        exact Subgroup.mem_bot.mp this
      haveI : Subsingleton G := ⟨fun a b => by rw [h1 a, h1 b]⟩
      infer_instance
    | succ n ih =>
      intro G _ hG
      haveI : (derivedSeries G n).Normal := derivedSeries_normal G n
      apply he G (derivedSeries G n)
      · apply hB
        right
        intro a b
        have hc : ⁅(a : G), (b : G)⁆ ∈ derivedSeries G (n + 1) := by
          rw [derivedSeries_succ]
          exact Subgroup.commutator_mem_commutator a.2 b.2
        rw [hG, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
        exact Subtype.ext hc
      · apply ih
        rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (derivedSeries G n)) n,
          Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  obtain ⟨n, hn⟩ := h.1
  exact key n G hn

theorem lf_ec (G : Type) [Group G] (h : IsLocallyFinite G) : ElemClosure BaseFA G := by
  intro C hB hi hs hq he hd
  classical
  apply hd G (Finset G) (fun s => Subgroup.closure (s : Set G))
  · intro s t
    refine ⟨s ∪ t, Subgroup.closure_mono ?_, Subgroup.closure_mono ?_⟩
    · rw [Finset.coe_union]; exact Set.subset_union_left
    · rw [Finset.coe_union]; exact Set.subset_union_right
  · rw [eq_top_iff]
    intro g _
    exact Subgroup.mem_iSup_of_mem ({g} : Finset G) (Subgroup.subset_closure (by simp))
  · intro s
    apply hB
    left
    exact h s

end OMA.X248145

open OMA.S_mo_248145 OMA.X248145 Equiv in
theorem OMA.solution : type_of% @OMA.S_mo_248145.main := by
  refine ⟨fun B => ⟨ec_ext B, ec_idem B, ec_sq B⟩, ec_mono, ⟨fa_sq, nil_sq, solv_sq, lf_sq⟩,
    ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨lf_prod, ?_⟩, ⟨lf_fin _, Equiv.Perm.not_isSolvable_fin_5⟩⟩,
    fun G _ => ⟨solv_ec G, lf_ec G⟩, ?_⟩
  · haveI := d4_nil
    infer_instance
  · rintro (hf | hc)
    · exact not_fin_prod _ _ hf
    · exact d4_nc (congrArg Prod.snd (hc (1, DihedralGroup.r 1) (1, DihedralGroup.sr 0)))
  · haveI := s3_solv
    infer_instance
  · intro h
    exact s3_not_nil (Group.nilpotent_of_surjective (MonoidHom.snd (Multiplicative ℤ) (Perm (Fin 3)))
      (fun y => ⟨(1, y), rfl⟩))
  · rintro (hf | hc)
    · exact not_fin_prod _ _ hf
    · exact s3_nc (congrArg Prod.snd (hc (1, swap 0 1) (1, swap 1 2)))
  · rintro (hf | hc)
    · exact not_fin_prod _ _ hf
    · exact s3_nc (congrArg Prod.snd (hc (1, swap 0 1) (1, swap 1 2)))
  · intro G _
    have back : ∀ (B : ∀ (H : Type) [Group H], Prop),
        (∀ (H : Type) [Group H], B H → ElemClosure BaseFA H) →
        (ElemClosure (fun H _ => BaseFA H ∨ B H) G ↔ ElemClosure BaseFA G) := by
      intro B hB
      constructor
      · intro hG
        apply (ec_idem BaseFA G).mp
        refine ec_mono _ _ ?_ G hG
        intro H _ hH
        rcases hH with h | h
        · exact ec_ext _ H h
        · exact hB H h
      · exact ec_mono _ _ (fun H _ h => Or.inl h) G
    refine ⟨back _ ?_, back _ ?_, back _ ?_⟩
    · intro H _ h
      haveI := h
      exact solv_ec H inferInstance
    · intro H _ h
      exact solv_ec H h
    · intro H _ h
      exact lf_ec H h

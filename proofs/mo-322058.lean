import OMAStatements.S_mo_322058
import Mathlib

namespace OMA.W217b

open OMA.S_mo_322058 unitInterval ContinuousMap

theorem prop_open_true {V : Set Prop} (hV : IsOpen V) (p : Prop) (hp : p ∈ V) : True ∈ V := by
  have h := hV.mem_nhds hp
  rcases Classical.propComplete p with h1 | h1
  · rw [h1] at hp; exact hp
  · rw [h1, nhds_false] at h
    rw [Filter.mem_top.mp h]; trivial

theorem prop_isOpen_of {V : Set Prop} (h : False ∈ V → True ∈ V) : IsOpen V := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  rcases Classical.propComplete p with h1 | h1
  · rw [h1, nhds_true, Filter.mem_pure]; rw [h1] at hp; exact hp
  · rw [h1] at hp
    have hT := h hp
    have : V = Set.univ := by
      ext q; simp only [Set.mem_univ, iff_true]
      rcases Classical.propComplete q with h2 | h2 <;> rw [h2] <;> assumption
    rw [this]; exact Filter.univ_mem

theorem contr_of_min {X : Type} [TopologicalSpace X] (m : X)
    (hm : ∀ U : Set X, IsOpen U → ∀ x ∈ U, m ∈ U) : ContractibleSpace X := by
  classical
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨m, ⟨{ toFun := fun p : I × X => if p.1 = 0 then p.2 else m
                continuous_toFun := ?_
                map_zero_left := ?_
                map_one_left := ?_ }⟩⟩
  · rw [continuous_def]
    intro U hU
    by_cases hmU : m ∈ U
    · have : ((fun p : I × X => if p.1 = 0 then p.2 else m) ⁻¹' U) =
          (Prod.fst ⁻¹' ({(0:I)}ᶜ)) ∪ (Prod.snd ⁻¹' U) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff]
        split_ifs with h <;> simp [h, hmU]
      rw [this]
      exact (isClosed_singleton.isOpen_compl.preimage continuous_fst).union
        (hU.preimage continuous_snd)
    · have : ((fun p : I × X => if p.1 = 0 then p.2 else m) ⁻¹' U) = ∅ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        split_ifs
        · exact fun h => hmU (hm U hU _ h)
        · exact hmU
      rw [this]; exact isOpen_empty
  · intro x; simp
  · intro x; simp

theorem contr_of_max {X : Type} [TopologicalSpace X] (m : X)
    (hm : ∀ U : Set X, IsOpen U → m ∈ U → ∀ x, x ∈ U) : ContractibleSpace X := by
  classical
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨m, ⟨{ toFun := fun p : I × X => if p.1 = 1 then m else p.2
                continuous_toFun := ?_
                map_zero_left := ?_
                map_one_left := ?_ }⟩⟩
  · rw [continuous_def]
    intro U hU
    by_cases hmU : m ∈ U
    · have : ((fun p : I × X => if p.1 = 1 then m else p.2) ⁻¹' U) = Set.univ := by
        ext p
        simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        split_ifs
        · exact hmU
        · exact hm U hU hmU _
      rw [this]; exact isOpen_univ
    · have : ((fun p : I × X => if p.1 = 1 then m else p.2) ⁻¹' U) =
          (Prod.fst ⁻¹' ({(1:I)}ᶜ)) ∩ (Prod.snd ⁻¹' U) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
        split_ifs with h <;> simp [h, hmU]
      rw [this]
      exact (isClosed_singleton.isOpen_compl.preimage continuous_fst).inter
        (hU.preimage continuous_snd)
  · intro x; simp
  · intro x; simp

abbrev le (q p : Pt) : Prop := q = p ∨ q.level < p.level

theorem isOpen_pt (s : Set Pt) :
    IsOpen s ↔ ∀ p ∈ s, ∀ q : Pt, q.level < p.level → q ∈ s := Iff.rfl

theorem down_aux : ∀ p a b : Pt, le a p → b.level < a.level → le b p := by decide

theorem up_aux : ∀ p a b : Pt, ¬ le p a → b.level < a.level → ¬ le p b := by decide

theorem down_open (p : Pt) : IsOpen {q | le q p} := by
  rw [isOpen_pt]
  intro a ha b hb
  exact down_aux p a b ha hb

theorem up_closed (p : Pt) : IsClosed {q | le p q} := by
  constructor
  rw [isOpen_pt]
  intro a ha b hb
  exact up_aux p a b ha hb

theorem cont_mono (g : Pt → Pt) (hg : Continuous g) : ∀ q p, le q p → le (g q) (g p) := by
  intro q p hqp
  have h := (down_open (g p)).preimage hg
  rw [isOpen_pt] at h
  rcases hqp with rfl | hlt
  · exact Or.inl rfl
  · exact h p (Or.inl rfl) q hlt

theorem key1 : ∀ x y : Pt, (∀ z : Pt, z.level < x.level → le z y) → le y x → y = x := by
  decide

theorem key2 : ∀ x y : Pt, (∀ z : Pt, x.level < z.level → le y z) → le x y → y = x := by
  decide

theorem fix_le (g : Pt → Pt) (hm : ∀ q p, le q p → le (g q) (g p))
    (hle : ∀ x, le (g x) x) : ∀ x, g x = x := by
  have : ∀ n : ℕ, ∀ x : Pt, x.level.val = n → g x = x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      apply key1 x (g x) _ (hle x)
      intro z hz
      have h := hm z x (Or.inr hz)
      have hz' : z.level.val < n := by rw [← hx]; exact hz
      rwa [ih z.level.val hz' z rfl] at h
  exact fun x => this _ x rfl

theorem fix_ge (g : Pt → Pt) (hm : ∀ q p, le q p → le (g q) (g p))
    (hge : ∀ x, le x (g x)) : ∀ x, g x = x := by
  have : ∀ n : ℕ, ∀ x : Pt, 2 - x.level.val = n → g x = x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      apply key2 x (g x) _ (hge x)
      intro z hz
      have h := hm x z (Or.inr hz)
      have hz1 : x.level.val < z.level.val := hz
      have hz2 := z.level.isLt
      have hz' : 2 - z.level.val < n := by omega
      rwa [ih (2 - z.level.val) hz' z rfl] at h
  exact fun x => this _ x rfl

theorem not_contr : ¬ ContractibleSpace Pt := by
  intro hc
  obtain ⟨m, ⟨F⟩⟩ := id_nullhomotopic Pt
  let A : Set I := {t | ∀ x, F (t, x) = x}
  have hcont : ∀ t, Continuous (fun x => F (t, x)) := fun t =>
    F.continuous.comp (Continuous.prodMk continuous_const continuous_id)
  have hcx : ∀ x, Continuous (fun t => F (t, x)) := fun x =>
    F.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  have hA1 : A = ⋂ x, (fun t => F (t, x)) ⁻¹' {q | le q x} := by
    ext t
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq, A]
    constructor
    · intro h x; rw [h x]; exact Or.inl rfl
    · intro h; exact fix_le _ (cont_mono _ (hcont t)) h
  have hA2 : A = ⋂ x, (fun t => F (t, x)) ⁻¹' {q | le x q} := by
    ext t
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq, A]
    constructor
    · intro h x; rw [h x]; exact Or.inl rfl
    · intro h; exact fix_ge _ (cont_mono _ (hcont t)) h
  have hopen : IsOpen A := by
    rw [hA1]; exact isOpen_iInter_of_finite (fun x => (down_open x).preimage (hcx x))
  have hclosed : IsClosed A := by
    rw [hA2]; exact isClosed_iInter (fun x => (up_closed x).preimage (hcx x))
  have h0 : (0:I) ∈ A := fun x => by rw [F.apply_zero]; rfl
  rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with h | h
  · rw [h] at h0; exact h0
  · have h1 : (1:I) ∈ A := by rw [h]; trivial
    have a := h1 ⟨0, 0⟩
    have b := h1 ⟨0, 1⟩
    rw [F.apply_one] at a b
    have := a.symm.trans b
    exact absurd this (by decide)

theorem phi_open_aux : ∀ p : Pt, phi p → ∀ q : Pt, q.level < p.level → phi q := by
  unfold phi; decide

theorem phi_not_aux : ∀ p : Pt, ¬ phi p → (⟨0, 0⟩ : Pt).level < p.level := by
  unfold phi; decide

theorem phi_yes_aux : ∀ p : Pt, phi p → p.level < (⟨2, 0⟩ : Pt).level := by
  unfold phi; decide

theorem phi_false_aux : ∀ q : Pt, ¬ phi q → q = ⟨1, 1⟩ ∨ (⟨1, 1⟩ : Pt).level < q.level := by
  unfold phi; decide

theorem phi_true_aux : ∀ q : Pt, phi q → q = ⟨1, 0⟩ ∨ q.level < (⟨1, 0⟩ : Pt).level := by
  unfold phi; decide

theorem phi10 : phi ⟨1, 0⟩ := Or.inr rfl
theorem phi11 : ¬ phi ⟨1, 1⟩ := by unfold phi; decide
theorem phi20 : ¬ phi ⟨2, 0⟩ := by unfold phi; decide
theorem phi00 : phi ⟨0, 0⟩ := Or.inl rfl

theorem phi_cont : Continuous phi := by
  rw [continuous_Prop, isOpen_pt]
  exact phi_open_aux

theorem phi_openMap : IsOpenMap phi := by
  intro U hU
  apply prop_isOpen_of
  rintro ⟨p, hp, hpF⟩
  rw [isOpen_pt] at hU
  have h := hU p hp ⟨0, 0⟩ (phi_not_aux p (fun h => by rw [hpF] at h; exact h))
  exact ⟨⟨0, 0⟩, h, eq_true phi00⟩

theorem phi_closedMap : IsClosedMap phi := by
  intro C hC
  constructor
  apply prop_isOpen_of
  intro hF hT
  apply hF
  obtain ⟨p, hp, hpT⟩ := hT
  have hpp : phi p := by rw [hpT]; trivial
  have hc := hC.isOpen_compl
  rw [isOpen_pt] at hc
  by_cases h2 : (⟨2, 0⟩ : Pt) ∈ C
  · exact ⟨⟨2, 0⟩, h2, eq_false phi20⟩
  · exact absurd hp (hc ⟨2, 0⟩ h2 p (phi_yes_aux p hpp))

theorem phi_proper : IsProperMap phi := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  exact ⟨phi_cont, phi_closedMap, fun y => (Set.toFinite _).isCompact⟩

theorem prop_contr : ContractibleSpace Prop :=
  contr_of_min True (fun U hU x hx => prop_open_true hU x hx)

theorem prop_slc : StronglyLocallyContractibleSpace Prop := by
  constructor
  intro x
  apply Filter.hasBasis_self.mpr
  intro t ht
  refine ⟨t, ht, ?_, subset_rfl⟩
  obtain ⟨V, hVt, hV, hxV⟩ := mem_nhds_iff.mp ht
  have hT : True ∈ t := hVt (prop_open_true hV x hxV)
  apply contr_of_min (⟨True, hT⟩ : t)
  intro U hU y hy
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
  exact prop_open_true hW y.val hy

theorem fibers (y : Prop) : ContractibleSpace (phi ⁻¹' {y}) := by
  rcases Classical.propComplete y with h | h
  · subst h
    apply contr_of_max (⟨⟨1, 0⟩, eq_true phi10⟩ : phi ⁻¹' {True})
    intro U hU hm x
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
    rw [isOpen_pt] at hW
    have hx : phi x.val := by
      have := x.2
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
      rw [this]; trivial
    rcases phi_true_aux x.val hx with h1 | h1
    · show x.val ∈ W
      rw [h1]; exact hm
    · exact hW _ hm _ h1
  · subst h
    apply contr_of_min (⟨⟨1, 1⟩, eq_false phi11⟩ : phi ⁻¹' {False})
    intro U hU x hx
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
    rw [isOpen_pt] at hW
    have hnx : ¬ phi x.val := by
      have := x.2
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
      rw [this]; exact id
    rcases phi_false_aux x.val hnx with h1 | h1
    · show (⟨1, 1⟩ : Pt) ∈ W
      rw [← h1]; exact hx
    · exact hW _ hx _ h1

theorem aux :
    Continuous phi ∧ IsOpenMap phi ∧ IsProperMap phi ∧
    ContractibleSpace Prop ∧ LocallyContractibleSpace Prop ∧
    StronglyLocallyContractibleSpace Prop ∧
    (∀ y : Prop, ContractibleSpace (phi ⁻¹' {y})) ∧
    ¬ ContractibleSpace Pt :=
  ⟨phi_cont, phi_openMap, phi_proper, prop_contr,
    @StronglyLocallyContractibleSpace.locallyContractible Prop _ prop_slc, prop_slc,
    fibers, not_contr⟩

end OMA.W217b

theorem OMA.solution : type_of% @OMA.S_mo_322058.main := OMA.W217b.aux

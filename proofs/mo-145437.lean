import OMAStatements.S_mo_145437
import Mathlib
-- Credit: @pankajarm

open IsLocalRing

namespace OMA.X145437

theorem pig {I : Type} [Finite I] (P : I → ℕ → Prop)
    (hP : ∀ i m n, m ≤ n → P i n → P i m) (h : ∀ n, ∃ i, P i n) : ∃ i, ∀ n, P i n := by
  by_contra hc
  push Not at hc
  choose f hf using hc
  obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
  obtain ⟨i, hi⟩ := h N
  exact hf i (hP i (f i) N (hN ⟨i, rfl⟩) hi)

theorem cantor {X : Type} [TopologicalSpace X] [CompactSpace X] (t : ℕ → Set X)
    (htd : ∀ m n, m ≤ n → t n ⊆ t m) (htn : ∀ n, (t n).Nonempty)
    (htcl : ∀ n, IsClosed (t n)) : (⋂ n, t n).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun n => htd n (n + 1) (Nat.le_succ n)) htn (htcl 0).isCompact htcl

theorem pow_closed {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A] (n : ℕ) :
    IsClosed (((maximalIdeal A) ^ n : Ideal A) : Set A) :=
  IsNoetherianRing.isClosed_ideal _

theorem pow_anti {A : Type} [CommRing A] [IsLocalRing A] {a : A} {m n : ℕ} (hmn : m ≤ n)
    (h : a ∈ (maximalIdeal A) ^ n) : a ∈ (maximalIdeal A) ^ m :=
  Ideal.pow_le_pow_right hmn h

theorem eq_of_all {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {a : A}
    (h : ∀ n, a ∈ (maximalIdeal A) ^ n) : a = 0 := by
  have hb := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A)
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have : a ∈ ⨅ n : ℕ, (maximalIdeal A) ^ n := Submodule.mem_iInf _ |>.2 h
  rw [hb] at this
  exact (Submodule.mem_bot A).1 this

theorem closed_all {A X J : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A]
    [TopologicalSpace X] (f : J → X → A) (hf : ∀ j, Continuous (f j)) (n : ℕ) :
    IsClosed {p : X | ∀ j, f j p ∈ (maximalIdeal A) ^ n} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter fun j => (pow_closed n).preimage (hf j)

theorem exact_to_eb {A G J : Type} [CommRing A] [IsLocalRing A] [Group G]
    (x : G → J → A) (H : Subgroup G) (I : Type) (r : I → G)
    (hr : ∀ g, ∃ i : I, ∃ h : H, g = r i * h.val) :
    OMA.S_mo_145437.EventuallyBounded x H I := by
  intro N
  refine ⟨N, le_refl N, r, fun g => ?_⟩
  obtain ⟨i, h, hg⟩ := hr g
  exact ⟨i, h, fun j => by rw [← hg, sub_self]; exact Submodule.zero_mem _⟩

theorem cont_term {A G J : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (x : G → J → A) (hx : ∀ j, Continuous (fun g => x g j)) {I : Type} (g : G) (i : I) (j : J) :
    Continuous (fun p : (I → G) × G => x g j - x (p.1 i * p.2) j) :=
  continuous_const.sub ((hx j).comp (((continuous_apply i).comp continuous_fst).mul continuous_snd))

theorem eb_to_exact {A G J : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (x : G → J → A) (hxi : Function.Injective x) (hx : ∀ j, Continuous (fun g => x g j))
    (H : Subgroup G) (hH : IsClosed (H : Set G)) (I : Type) [Finite I]
    (heb : OMA.S_mo_145437.EventuallyBounded x H I) :
    ∃ r : I → G, ∀ g, ∃ i : I, ∃ h : H, g = r i * h.val := by
  -- the sets of good translate families at level n
  let R : ℕ → Set (I → G) := fun n =>
    {s | ∀ g, ∃ i : I, ∃ h ∈ H, ∀ j, x g j - x (s i * h) j ∈ (maximalIdeal A) ^ n}
  have hRanti : ∀ m n, m ≤ n → R n ⊆ R m := by
    intro m n hmn s hs g
    obtain ⟨i, h, hh, hj⟩ := hs g
    exact ⟨i, h, hh, fun j => pow_anti hmn (hj j)⟩
  have hRne : ∀ n, (R n).Nonempty := by
    intro n
    obtain ⟨m, hm, s, hs⟩ := heb n
    refine ⟨s, hRanti n m hm ?_⟩
    intro g
    obtain ⟨i, h, hj⟩ := hs g
    exact ⟨i, h.val, h.2, hj⟩
  have hRcl : ∀ n, IsClosed (R n) := by
    intro n
    have hR : R n = ⋂ g : G, ⋃ i : I, Prod.fst ''
        {p : (I → G) × G | p.2 ∈ H ∧ ∀ j, x g j - x (p.1 i * p.2) j ∈ (maximalIdeal A) ^ n} := by
      ext s
      simp only [R, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_image,
        Prod.exists, exists_and_right, exists_eq_right]
    rw [hR]
    apply isClosed_iInter
    intro g
    apply isClosed_iUnion_of_finite
    intro i
    apply isClosedMap_fst_of_compactSpace
    refine IsClosed.inter (hH.preimage continuous_snd) ?_
    exact closed_all (fun j (p : (I → G) × G) => x g j - x (p.1 i * p.2) j)
      (fun j => cont_term x hx g i j) n
  obtain ⟨r, hr⟩ := cantor R hRanti hRne hRcl
  rw [Set.mem_iInter] at hr
  refine ⟨r, fun g => ?_⟩
  obtain ⟨i, hi⟩ := pig (fun i n => ∃ h ∈ H, ∀ j, x g j - x (r i * h) j ∈ (maximalIdeal A) ^ n)
    (fun i m n hmn ⟨h, hh, hj⟩ => ⟨h, hh, fun j => pow_anti hmn (hj j)⟩)
    (fun n => hr n g)
  let T : ℕ → Set G := fun n => {h | h ∈ H ∧ ∀ j, x g j - x (r i * h) j ∈ (maximalIdeal A) ^ n}
  have hT : (⋂ n, T n).Nonempty := by
    apply cantor T
    · intro m n hmn h ⟨hh, hj⟩
      exact ⟨hh, fun j => pow_anti hmn (hj j)⟩
    · intro n
      obtain ⟨h, hh, hj⟩ := hi n
      exact ⟨h, hh, hj⟩
    · intro n
      refine IsClosed.inter hH ?_
      exact closed_all (fun j (h : G) => x g j - x (r i * h) j)
        (fun j => continuous_const.sub ((hx j).comp (continuous_const_mul (r i)))) n
  obtain ⟨h, hh⟩ := hT
  rw [Set.mem_iInter] at hh
  refine ⟨i, ⟨h, (hh 0).1⟩, ?_⟩
  apply hxi
  funext j
  exact sub_eq_zero.1 (eq_of_all fun n => (hh n).2 j)

end OMA.X145437

open OMA.X145437 in
theorem OMA.solution : type_of% @OMA.S_mo_145437.main := by
  intro A G J _ _ _ _ _ _ _ _ _ _ _ x hxi hx H hH
  have part1 : ∀ (I : Type) [Finite I], OMA.S_mo_145437.EventuallyBounded x H I ↔
      ∃ r : I → G, ∀ g, ∃ i : I, ∃ h : H, g = r i * h.val := by
    intro I _
    constructor
    · exact eb_to_exact x hxi hx H hH I
    · rintro ⟨r, hr⟩
      exact exact_to_eb x H I r hr
  refine ⟨part1, ?_⟩
  constructor
  · intro hopen
    have hfin : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen H hopen
    refine ⟨G ⧸ H, hfin, exact_to_eb x H (G ⧸ H) Quotient.out (fun g => ?_)⟩
    have hq : ((Quotient.out (QuotientGroup.mk g : G ⧸ H) : G) : G ⧸ H) = (g : G ⧸ H) :=
      QuotientGroup.out_eq' _
    refine ⟨(g : G ⧸ H), ⟨_, QuotientGroup.eq.1 hq⟩, ?_⟩
    simp
  · rintro ⟨I, hI, heb⟩
    obtain ⟨r, hr⟩ := (part1 I).1 heb
    have hfin : Finite (G ⧸ H) := by
      apply Finite.of_surjective (fun i : I => (r i : G ⧸ H))
      intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨i, h, hg⟩ := hr g
        refine ⟨i, ?_⟩
        apply QuotientGroup.eq.2
        rw [hg, ← mul_assoc, inv_mul_cancel, one_mul]
        exact h.2
    have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact H.isOpen_of_isClosed_of_finiteIndex hH

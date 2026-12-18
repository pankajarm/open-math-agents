import OMAStatements.S_mo_238718
import Mathlib.Data.Nat.Nth

open OMA.S_mo_238718 Cardinal Ordinal
open scoped Classical

private lemma mk_toType_eq (θ : Ordinal.{0}) : #θ.ToType = θ.card := by
  rw [← Ordinal.card_type ((· < ·) : θ.ToType → θ.ToType → Prop), Ordinal.type_toType]

private noncomputable def toOrd {θ : Ordinal.{0}} (x : θ.ToType) : Ordinal.{0} :=
  Ordinal.typein ((· < ·) : θ.ToType → θ.ToType → Prop) x

private lemma toOrd_lt {θ : Ordinal.{0}} (x : θ.ToType) : toOrd x < θ := by
  simpa [toOrd, Ordinal.type_toType] using Ordinal.typein_lt_type ((· < ·) : θ.ToType → θ.ToType → Prop) x

private lemma toOrd_lt_iff {θ : Ordinal.{0}} {x y : θ.ToType} : toOrd x < toOrd y ↔ x < y :=
  Ordinal.typein_lt_typein ((· < ·) : θ.ToType → θ.ToType → Prop)

private lemma toOrd_le_iff {θ : Ordinal.{0}} {x y : θ.ToType} : toOrd x ≤ toOrd y ↔ x ≤ y := by
  rw [← not_lt, ← not_lt, toOrd_lt_iff]

private lemma toOrd_inj {θ : Ordinal.{0}} {x y : θ.ToType} : toOrd x = toOrd y ↔ x = y :=
  Ordinal.typein_inj ((· < ·) : θ.ToType → θ.ToType → Prop)

private noncomputable def ofOrd (θ : Ordinal.{0}) (a : Ordinal.{0}) (ha : a < θ) : θ.ToType :=
  Ordinal.enum ((· < ·) : θ.ToType → θ.ToType → Prop) ⟨a, by simpa [Ordinal.type_toType] using ha⟩

private lemma toOrd_ofOrd (θ : Ordinal.{0}) (a : Ordinal.{0}) (ha : a < θ) :
    toOrd (ofOrd θ a ha) = a := by
  simpa [toOrd, ofOrd] using
    Ordinal.typein_enum ((· < ·) : θ.ToType → θ.ToType → Prop) (o := a) (by simpa [Ordinal.type_toType] using ha)

private def mkInfNat (f : ℕ → ℕ) : InfNat :=
  let g : ℕ → ℕ := Nat.rec (f 0) (fun n acc => max (acc + 1) (f (n + 1)))
  ⟨g, strictMono_nat_of_lt_succ fun n => by
    change g n < max (g n + 1) (f (n + 1))
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)⟩

private lemma le_mkInfNat (f : ℕ → ℕ) (n : ℕ) : f n ≤ (mkInfNat f).1 n := by
  cases n with
  | zero => exact le_refl _
  | succ n =>
    change f (n + 1) ≤ max _ (f (n + 1))
    exact le_max_right _ _

private lemma almostSubset_refl (a : InfNat) : almostSubset a a :=
  ⟨0, fun i _ => ⟨i, rfl⟩⟩

private lemma almostSubset_trans {a b c : InfNat}
    (hab : almostSubset a b) (hbc : almostSubset b c) : almostSubset a c := by
  rcases hab with ⟨N1, h1⟩
  rcases hbc with ⟨N2, h2⟩
  refine ⟨max N1 (b.1 N2 + 1), fun i hi => ?_⟩
  have hi1 : N1 ≤ i := le_trans (le_max_left _ _) hi
  rcases h1 i hi1 with ⟨j, hj⟩
  have hlt : b.1 N2 < b.1 j := by
    rw [hj]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hi)) (a.2.id_le i)
  have hj2 : N2 ≤ j := le_of_lt (b.2.lt_iff_lt.mp hlt)
  rcases h2 j hj2 with ⟨k, hk⟩
  exact ⟨k, hk.trans hj⟩

private lemma eventuallyLe_trans {f g h : ℕ → ℕ}
    (h1 : eventuallyLe f g) (h2 : eventuallyLe g h) : eventuallyLe f h := by
  rcases h1 with ⟨N1, h1⟩
  rcases h2 with ⟨N2, h2⟩
  exact ⟨max N1 N2, fun n hn => le_trans (h1 n (le_trans (le_max_left _ _) hn)) (h2 n (le_trans (le_max_right _ _) hn))⟩

private lemma eventuallyLe_of_almostSubset {p a : InfNat} (h : almostSubset p a) :
    eventuallyLe a.1 (fun n => p.1 (2 * n)) := by
  rcases h with ⟨N, hN⟩
  choose j hj using fun k : ℕ => hN (N + k) (Nat.le_add_right N k)
  have hj_mono : StrictMono j := by
    intro k1 k2 hlt
    have : a.1 (j k1) < a.1 (j k2) := by
      rw [hj k1, hj k2]
      exact p.2 (Nat.add_lt_add_left hlt N)
    exact a.2.lt_iff_lt.mp this
  refine ⟨N, fun n hn => ?_⟩
  have h1 : a.1 n ≤ a.1 (j n) := a.2.monotone (hj_mono.id_le n)
  rw [hj n] at h1
  exact le_trans h1 (p.2.monotone (by omega))

private lemma not_pseudointersection_of_unbounded {X : Set InfNat} (hX : ¬ IsBounded X) :
    ¬ ∃ p : InfNat, IsPseudointersection p X := by
  rintro ⟨p, hp⟩
  exact hX ⟨fun n => p.1 (2 * n), fun a ha => eventuallyLe_of_almostSubset (hp a ha)⟩

private lemma isUnboundedTower_iff_aux (θ : Ordinal.{0}) (s : θ.ToType → InfNat) :
    IsUnboundedTower θ s ↔ IsDecreasingSeq s ∧ ¬ IsBounded (Set.range s) := by
  constructor
  · rintro ⟨⟨hdec, _⟩, hunb⟩
    exact ⟨hdec, hunb⟩
  · rintro ⟨hdec, hunb⟩
    exact ⟨⟨hdec, not_pseudointersection_of_unbounded hunb⟩, hunb⟩

private lemma exists_strictAlmostSubset_dominating (p : InfNat) (f : ℕ → ℕ) :
    ∃ q : InfNat, strictAlmostSubset q p ∧ eventuallyLe f q.1 := by
  let idx : ℕ → ℕ := Nat.rec (f 0) (fun n acc => max (acc + 2) (f (n + 1)))
  have hidx_step : ∀ n, idx n + 2 ≤ idx (n + 1) := fun n => le_max_left _ _
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun n => by
    have := hidx_step n
    omega
  let q : InfNat := ⟨fun n => p.1 (idx n), p.2.comp hidx_mono⟩
  refine ⟨q, ⟨⟨0, fun i _ => ⟨idx i, rfl⟩⟩, ?_⟩, ⟨0, fun n _ => ?_⟩⟩
  · rintro ⟨N, hN⟩
    have hge : N ≤ idx N + 1 := by
      have := hidx_mono.id_le N
      dsimp at this
      omega
    rcases hN (idx N + 1) hge with ⟨j, hj⟩
    have hEq : idx j = idx N + 1 := p.2.injective hj
    rcases lt_trichotomy j N with hlt | rfl | hgt
    · have : idx j < idx N := hidx_mono hlt
      omega
    · omega
    · have : idx (N + 1) ≤ idx j := hidx_mono.monotone hgt
      have := hidx_step N
      omega
  · cases n with
    | zero => exact p.2.id_le (f 0)
    | succ n =>
      have h1 : f (n + 1) ≤ idx (n + 1) := le_max_right _ _
      exact le_trans h1 (p.2.id_le _)

private lemma exists_pseudointersection_nat (s : ℕ → InfNat)
    (hs : ∀ n, almostSubset (s (n + 1)) (s n)) :
    ∃ p : InfNat, ∀ n, almostSubset p (s n) := by
  have hs_le : ∀ m n, m ≤ n → almostSubset (s n) (s m) := by
    intro m n hmn
    induction hmn with
    | refl => exact almostSubset_refl _
    | step _ ih => exact almostSubset_trans (hs _) ih
  have hstep : ∀ n (prev : ℕ), ∃ k, prev < (s (n + 1)).1 k ∧
      ∀ m ≤ n, ∃ j, (s m).1 j = (s (n + 1)).1 k := by
    intro n prev
    have hN : ∀ m : Fin (n + 1), ∃ N, ∀ i ≥ N, ∃ j, (s m.1).1 j = (s (n + 1)).1 i :=
      fun m => hs_le m.1 (n + 1) (Nat.le_succ_of_le (Nat.lt_succ_iff.mp m.2))
    choose N hN using hN
    let M := (Finset.univ : Finset (Fin (n + 1))).sup N
    refine ⟨max (prev + 1) M, ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
        ((s (n + 1)).2.id_le _)
    · intro m hm
      have hle : N ⟨m, Nat.lt_succ_of_le hm⟩ ≤ M := Finset.le_sup (f := N) (Finset.mem_univ _)
      exact hN ⟨m, Nat.lt_succ_of_le hm⟩ _ (le_trans hle (le_max_right _ _))
  let f : ℕ → ℕ := Nat.rec ((s 0).1 0) (fun n acc => (s (n + 1)).1 (Classical.choose (hstep n acc)))
  have hf_mono : StrictMono f := strictMono_nat_of_lt_succ fun n =>
    (Classical.choose_spec (hstep n (f n))).1
  refine ⟨⟨f, hf_mono⟩, fun m => ⟨m + 1, fun i hi => ?_⟩⟩
  cases i with
  | zero => omega
  | succ n =>
    have hmn : m ≤ n := by omega
    exact (Classical.choose_spec (hstep n (f n))).2 m hmn

private lemma exists_pseudointersection_of_countable {θ : Ordinal.{0}} [Countable θ.ToType]
    (s : θ.ToType → InfNat) (hdec : IsDecreasingSeq s) :
    ∃ p : InfNat, IsPseudointersection p (Set.range s) := by
  by_cases hne : Nonempty θ.ToType
  · by_cases hmax : ∃ m : θ.ToType, ∀ x : θ.ToType, x ≤ m
    · rcases hmax with ⟨m, hm⟩
      refine ⟨s m, ?_⟩
      rintro _ ⟨x, rfl⟩
      rcases eq_or_lt_of_le (hm x) with rfl | hlt
      · exact almostSubset_refl _
      · exact (hdec x m hlt).1
    · push Not at hmax
      rcases exists_surjective_nat θ.ToType with ⟨e, he⟩
      have hgt : ∀ x y : θ.ToType, ∃ z : θ.ToType, max x y < z :=
        fun x y => hmax (max x y)
      let a : ℕ → θ.ToType := Nat.rec (e 0) (fun n acc => Classical.choose (hgt acc (e (n + 1))))
      have ha_step : ∀ n, max (a n) (e (n + 1)) < a (n + 1) :=
        fun n => Classical.choose_spec (hgt (a n) (e (n + 1)))
      have ha_lt : ∀ n, a n < a (n + 1) := fun n => lt_of_le_of_lt (le_max_left _ _) (ha_step n)
      rcases exists_pseudointersection_nat (fun n => s (a n)) (fun n => (hdec (a n) (a (n + 1)) (ha_lt n)).1) with ⟨p, hp⟩
      refine ⟨p, ?_⟩
      rintro _ ⟨x, rfl⟩
      rcases he x with ⟨n, rfl⟩
      cases n with
      | zero => exact hp 0
      | succ n =>
        have hlt : e (n + 1) < a (n + 1) := lt_of_le_of_lt (le_max_right _ _) (ha_step n)
        exact almostSubset_trans (hp (n + 1)) (hdec (e (n + 1)) (a (n + 1)) hlt).1
  · refine ⟨⟨id, strictMono_id⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (hne ⟨x⟩).elim

private lemma mk_Iio_lt_of_ord {κ : Cardinal.{0}} (γ : κ.ord.ToType) :
    #(Set.Iio γ) < κ := by
  have hlt : toOrd γ < κ.ord := toOrd_lt γ
  have hcard : (toOrd γ).card < κ := Cardinal.lt_ord.mp hlt
  have hinj : Function.Injective (fun δ : Set.Iio γ =>
      ofOrd (toOrd γ) (toOrd δ.1) (toOrd_lt_iff.mpr δ.2)) := by
    intro a b hab
    have h1 : toOrd (ofOrd (toOrd γ) (toOrd a.1) (toOrd_lt_iff.mpr a.2)) =
        toOrd (ofOrd (toOrd γ) (toOrd b.1) (toOrd_lt_iff.mpr b.2)) := congrArg toOrd hab
    rw [toOrd_ofOrd, toOrd_ofOrd] at h1
    exact Subtype.ext (toOrd_inj.mp h1)
  calc
    #(Set.Iio γ) ≤ #((toOrd γ).ToType) := Cardinal.mk_le_of_injective hinj
    _ = (toOrd γ).card := mk_toType_eq (toOrd γ)
    _ < κ := hcard

private lemma exists_cofinal_strictMono (θ : Ordinal.{0}) :
    ∃ c : θ.cof.ord.ToType → θ.ToType, StrictMono c ∧ ∀ α : θ.ToType, ∃ β, α ≤ c β := by
  rcases eq_zero_or_pos θ with rfl | hpos
  · have hemp : ∀ x : (0 : Ordinal.{0}).cof.ord.ToType, False := fun x => by
      have hx : toOrd x < 0 := by
        have h0 : (0 : Ordinal.{0}).cof.ord = 0 := by rw [Ordinal.cof_zero, Cardinal.ord_zero]
        exact lt_of_lt_of_eq (toOrd_lt x) h0
      exact not_lt_zero hx
    refine ⟨fun x => (hemp x).elim, fun x => (hemp x).elim, fun α => (not_lt_zero (toOrd_lt α)).elim⟩
  · by_cases hmax : ∃ m : θ.ToType, ∀ α : θ.ToType, α ≤ m
    · rcases hmax with ⟨m, hm⟩
      have hθ_eq : θ = toOrd m + 1 := by
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          have hle := hm (ofOrd θ (toOrd m + 1) hgt)
          rw [← toOrd_le_iff, toOrd_ofOrd] at hle
          exact not_lt_of_ge hle (Order.lt_add_one_iff.mpr (le_refl _))
        · exact Order.add_one_le_of_lt (toOrd_lt m)
      have hcof1 : θ.cof = 1 := by
        rw [hθ_eq]
        exact Ordinal.cof_add_one (toOrd m)
      refine ⟨fun _ => m, ?_, ?_⟩
      · intro x y hxy
        have hx : toOrd x < (1 : Cardinal.{0}).ord := by
          rw [← hcof1]; exact toOrd_lt x
        have hy : toOrd y < (1 : Cardinal.{0}).ord := by
          rw [← hcof1]; exact toOrd_lt y
        rw [Cardinal.ord_one] at hx hy
        have h1 : toOrd x = 0 := Ordinal.lt_one_iff_zero.mp hx
        have h2 : toOrd y = 0 := Ordinal.lt_one_iff_zero.mp hy
        have : x = y := toOrd_inj.mp (h1.trans h2.symm)
        exact (lt_irrefl x (this ▸ hxy)).elim
      · intro α
        have hne_cof : Nonempty θ.cof.ord.ToType := by
          rw [← Cardinal.mk_ne_zero_iff, mk_toType_eq, Cardinal.card_ord]
          exact (Ordinal.cof_pos.mpr hpos).ne'
        exact ⟨Classical.arbitrary _, hm α⟩
    · push Not at hmax
      rcases Ordinal.exists_lsub_cof θ with ⟨ι, f, hf, hι⟩
      let e : θ.cof.ord.ToType ≃ ι :=
        Classical.choice (Cardinal.eq.mp (by rw [mk_toType_eq, Cardinal.card_ord, hι]))
      let g : θ.cof.ord.ToType → θ.ToType := fun i =>
        ofOrd θ (f (e i)) (hf ▸ Ordinal.lt_lsub f (e i))
      have hg_cof : ∀ α : θ.ToType, ∃ i, α ≤ g i := by
        intro α
        have hlt : toOrd α < Ordinal.lsub f := by
          rw [hf]; exact toOrd_lt α
        rcases Ordinal.lt_lsub_iff.mp hlt with ⟨j, hj⟩
        refine ⟨e.symm j, ?_⟩
        rw [← toOrd_le_iff]
        dsimp [g]
        rw [toOrd_ofOrd, Equiv.apply_symm_apply]
        exact hj
      have hbd : ∀ (γ : θ.cof.ord.ToType) (h : ∀ δ < γ, θ.ToType),
          ∃ u : θ.ToType, (∀ δ (hδ : δ < γ), h δ hδ < u) ∧ g γ ≤ u := by
        intro γ h
        let F : Set.Iio γ → Ordinal.{0} := fun δ => toOrd (h δ.1 δ.2)
        have hF_lt : ∀ δ, F δ < θ := fun δ => toOrd_lt _
        have hcard_lt : #(Set.Iio γ) < θ.cof := mk_Iio_lt_of_ord γ
        have hlsub_lt : Ordinal.lsub F < θ := Ordinal.lsub_lt_ord_lift (by simpa using hcard_lt) hF_lt
        let u0 : θ.ToType := ofOrd θ (Ordinal.lsub F) hlsub_lt
        rcases hmax (max u0 (g γ)) with ⟨u, hu⟩
        refine ⟨u, ?_, le_of_lt (lt_of_le_of_lt (le_max_right _ _) hu)⟩
        intro δ hδ
        have h1 : h δ hδ < u0 := by
          rw [← toOrd_lt_iff]
          dsimp [u0]
          rw [toOrd_ofOrd]
          exact Ordinal.lt_lsub F ⟨δ, hδ⟩
        exact lt_trans h1 (lt_of_le_of_lt (le_max_left _ _) hu)
      let c : θ.cof.ord.ToType → θ.ToType :=
        WellFounded.fix wellFounded_lt fun γ h => Classical.choose (hbd γ h)
      have hc_spec : ∀ γ, (∀ δ < γ, c δ < c γ) ∧ g γ ≤ c γ := by
        intro γ
        have hfix : c γ = Classical.choose (hbd γ fun δ _ => c δ) := WellFounded.fix_eq _ _ γ
        rw [hfix]
        exact Classical.choose_spec (hbd γ fun δ _ => c δ)
      refine ⟨c, fun δ γ hδ => (hc_spec γ).1 δ hδ, fun α => ?_⟩
      rcases hg_cof α with ⟨i, hi⟩
      exact ⟨i, le_trans hi (hc_spec i).2⟩

private lemma exists_dominating_continuum :
    ∃ X : Set InfNat, #X ≤ Cardinal.continuum ∧ IsDominating X := by
  refine ⟨Set.univ, ?_, fun f => ⟨mkInfNat f, Set.mem_univ _, ⟨0, fun n _ => le_mkInfNat f n⟩⟩⟩
  rw [Cardinal.mk_univ]
  have hinj : Function.Injective (Subtype.val : InfNat → ℕ → ℕ) := Subtype.val_injective
  calc
    #InfNat ≤ #(ℕ → ℕ) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.continuum := by rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_denumerable]; simp [Cardinal.aleph0_power_aleph0]

private lemma dominatingNum_le_continuum : dominatingNum ≤ Cardinal.continuum := by
  rcases exists_dominating_continuum with ⟨X, hXcard, hXdom⟩
  exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨X, rfl, hXdom⟩) hXcard

private lemma unbounded_of_dominating {X : Set InfNat} (hX : IsDominating X) : ¬ IsBounded X := by
  rintro ⟨g, hg⟩
  rcases hX (fun n => g n + 1) with ⟨a, ha, h1⟩
  rcases eventuallyLe_trans h1 (hg a ha) with ⟨N, hN⟩
  have := hN N (le_refl N)
  dsimp at this
  omega

private lemma boundingNum_le_dominatingNum : boundingNum ≤ dominatingNum := by
  have hne : { κ : Cardinal.{0} | ∃ X : Set InfNat, #X = κ ∧ IsDominating X }.Nonempty := by
    rcases exists_dominating_continuum with ⟨X, _, hXdom⟩
    exact ⟨#X, X, rfl, hXdom⟩
  refine csInf_le_csInf (OrderBot.bddBelow _) hne ?_
  rintro κ ⟨X, hXcard, hXdom⟩
  exact ⟨X, hXcard, unbounded_of_dominating hXdom⟩

private lemma exists_unbounded_of_boundingNum :
    ∃ X : Set InfNat, #X = boundingNum ∧ ¬ IsBounded X := by
  have hne : { κ : Cardinal.{0} | ∃ X : Set InfNat, #X = κ ∧ ¬ IsBounded X }.Nonempty := by
    rcases exists_dominating_continuum with ⟨X, _, hXdom⟩
    exact ⟨#X, X, rfl, unbounded_of_dominating hXdom⟩
  exact csInf_mem hne

private lemma exists_dominating_of_dominatingNum :
    ∃ X : Set InfNat, #X = dominatingNum ∧ IsDominating X := by
  have hne : { κ : Cardinal.{0} | ∃ X : Set InfNat, #X = κ ∧ IsDominating X }.Nonempty := by
    rcases exists_dominating_continuum with ⟨X, _, hXdom⟩
    exact ⟨#X, X, rfl, hXdom⟩
  exact csInf_mem hne

private lemma bounded_of_lt_boundingNum {X : Set InfNat} (hX : #X < boundingNum) : IsBounded X := by
  by_contra hunb
  exact not_le_of_gt hX (csInf_le (OrderBot.bddBelow _) ⟨X, rfl, hunb⟩)

private lemma exists_unboundedTower_of_no_small_tower
    (hbt : ∀ κ < boundingNum, ¬ ∃ s : κ.ord.ToType → InfNat, IsTower κ.ord s) :
    AxiomBT := by
  rcases exists_unbounded_of_boundingNum with ⟨X, hXcard, hXunb⟩
  let e : boundingNum.ord.ToType ≃ X :=
    Classical.choice (Cardinal.eq.mp (by rw [mk_toType_eq, Cardinal.card_ord, hXcard]))
  have hstep : ∀ (α : boundingNum.ord.ToType) (h : ∀ β < α, InfNat),
      (∀ β (hβ : β < α) γ (hγ : γ < α), β < γ → strictAlmostSubset (h γ hγ) (h β hβ)) →
      ∃ q : InfNat, (∀ β (hβ : β < α), strictAlmostSubset q (h β hβ)) ∧ eventuallyLe (e α).1.1 q.1 := by
    intro α h hdec
    let θ := toOrd α
    have hθ_lt : θ < boundingNum.ord := toOrd_lt α
    have hθ_card : θ.card < boundingNum := Cardinal.lt_ord.mp hθ_lt
    let s0 : θ.ToType → InfNat := fun x =>
      h (ofOrd boundingNum.ord (toOrd x) (lt_trans (toOrd_lt x) hθ_lt)) (by
        rw [← toOrd_lt_iff, toOrd_ofOrd]
        exact toOrd_lt x)
    have hs0_dec : IsDecreasingSeq s0 := by
      intro x y hxy
      apply hdec
      rw [← toOrd_lt_iff, toOrd_ofOrd, toOrd_ofOrd]
      exact toOrd_lt_iff.mpr hxy
    have hpi : ∃ p : InfNat, IsPseudointersection p (Set.range s0) := by
      rcases exists_cofinal_strictMono θ with ⟨c, hc_mono, hc_cof⟩
      have hcof_lt : θ.cof < boundingNum := lt_of_le_of_lt (Ordinal.cof_le_card θ) hθ_card
      have hnot_tower := hbt θ.cof hcof_lt
      have hsc_dec : IsDecreasingSeq (s0 ∘ c) := fun x y hxy => hs0_dec _ _ (hc_mono hxy)
      have hsc_pi : ∃ p : InfNat, IsPseudointersection p (Set.range (s0 ∘ c)) := by
        by_contra hno
        exact hnot_tower ⟨s0 ∘ c, hsc_dec, hno⟩
      rcases hsc_pi with ⟨p, hp⟩
      refine ⟨p, ?_⟩
      rintro _ ⟨x, rfl⟩
      rcases hc_cof x with ⟨y, hy⟩
      rcases eq_or_lt_of_le hy with rfl | hlt
      · exact hp (s0 (c y)) ⟨y, rfl⟩
      · exact almostSubset_trans (hp (s0 (c y)) ⟨y, rfl⟩) (hs0_dec x (c y) hlt).1
    rcases hpi with ⟨p, hp⟩
    rcases exists_strictAlmostSubset_dominating p (e α).1.1 with ⟨q, hqp, hqdom⟩
    refine ⟨q, ?_, hqdom⟩
    intro β hβ
    let x : θ.ToType := ofOrd θ (toOrd β) (toOrd_lt_iff.mpr hβ)
    have hs0x : s0 x = h β hβ := by
      dsimp [s0, x]
      congr 1
      apply toOrd_inj.mp
      rw [toOrd_ofOrd, toOrd_ofOrd]
    have hpb : almostSubset p (h β hβ) := hs0x ▸ hp (s0 x) ⟨x, rfl⟩
    refine ⟨almostSubset_trans hqp.1 hpb, ?_⟩
    intro hbq
    exact hqp.2 (almostSubset_trans hpb hbq)
  let s : boundingNum.ord.ToType → InfNat :=
    WellFounded.fix wellFounded_lt fun α h =>
      if hdec : ∀ β (hβ : β < α) γ (hγ : γ < α), β < γ → strictAlmostSubset (h γ hγ) (h β hβ) then
        Classical.choose (hstep α h hdec)
      else ⟨id, strictMono_id⟩
  have hs_prop : ∀ α, (∀ β < α, strictAlmostSubset (s α) (s β)) ∧ eventuallyLe (e α).1.1 (s α).1 := by
    intro α
    refine wellFounded_lt.induction (C := fun α => (∀ β < α, strictAlmostSubset (s α) (s β)) ∧ eventuallyLe (e α).1.1 (s α).1) α fun α ih => ?_
    have hdec : ∀ β (hβ : β < α) γ (hγ : γ < α), β < γ → strictAlmostSubset (s γ) (s β) :=
      fun β _ γ hγ hlt => (ih γ hγ).1 β hlt
    have hfix : s α = Classical.choose (hstep α (fun β _ => s β) hdec) := by
      have h1 : s α =
          if hdec : ∀ β (hβ : β < α) γ (hγ : γ < α), β < γ → strictAlmostSubset (s γ) (s β) then
            Classical.choose (hstep α (fun β _ => s β) hdec)
          else ⟨id, strictMono_id⟩ :=
        WellFounded.fix_eq _ _ α
      rw [h1, dif_pos hdec]
    rw [hfix]
    exact Classical.choose_spec (hstep α (fun β _ => s β) hdec)
  refine ⟨s, (isUnboundedTower_iff_aux _ _).mpr ⟨fun α β hlt => (hs_prop β).1 α hlt, ?_⟩⟩
  rintro ⟨g, hg⟩
  apply hXunb
  refine ⟨g, fun a ha => ?_⟩
  let α := e.symm ⟨a, ha⟩
  have heα : (e α).1 = a := by simp [α]
  rw [← heα]
  exact eventuallyLe_trans (hs_prop α).2 (hg (s α) ⟨α, rfl⟩)

private lemma tower_set_nonempty_and_le_boundingNum :
    { κ : Cardinal.{0} | ∃ s : κ.ord.ToType → InfNat, IsTower κ.ord s }.Nonempty ∧
    towerNum ≤ boundingNum := by
  by_cases h : ∃ κ < boundingNum, ∃ s : κ.ord.ToType → InfNat, IsTower κ.ord s
  · rcases h with ⟨κ, hκ, s, hs⟩
    exact ⟨⟨κ, s, hs⟩, le_trans (csInf_le (OrderBot.bddBelow _) ⟨s, hs⟩) (le_of_lt hκ)⟩
  · push Not at h
    rcases exists_unboundedTower_of_no_small_tower (fun κ hκ ⟨s, hs⟩ => h κ hκ s hs) with ⟨s, hs, _⟩
    exact ⟨⟨boundingNum, s, hs⟩, csInf_le (OrderBot.bddBelow _) ⟨s, hs⟩⟩

private lemma aleph_one_le_towerNum : Cardinal.aleph 1 ≤ towerNum := by
  refine le_csInf tower_set_nonempty_and_le_boundingNum.1 ?_
  rintro κ ⟨s, hdec, hnop⟩
  by_contra hlt
  push Not at hlt
  have hle : κ ≤ Cardinal.aleph0 := (Cardinal.lt_aleph_one_iff).mp hlt
  have : Countable κ.ord.ToType :=
    Cardinal.mk_le_aleph0_iff.mp (by rw [mk_toType_eq, Cardinal.card_ord]; exact hle)
  exact hnop (exists_pseudointersection_of_countable s hdec)

private lemma cofinality_sandwich (θ : Ordinal.{0}) (s : θ.ToType → InfNat)
    (hs : IsUnboundedTower θ s) :
    boundingNum ≤ θ.cof ∧ θ.cof ≤ dominatingNum := by
  rcases (isUnboundedTower_iff_aux θ s).mp hs with ⟨hdec, hunb⟩
  constructor
  · rcases exists_cofinal_strictMono θ with ⟨c, _, hc_cof⟩
    have hrunb : ¬ IsBounded (Set.range (s ∘ c)) := by
      rintro ⟨g, hg⟩
      let g' : ℕ → ℕ := fun n => (Finset.range (2 * n + 1)).sup g
      apply hunb
      refine ⟨g', ?_⟩
      rintro _ ⟨α, rfl⟩
      rcases hc_cof α with ⟨β, hβ⟩
      have hsub : almostSubset (s (c β)) (s α) := by
        rcases eq_or_lt_of_le hβ with rfl | hlt
        · exact almostSubset_refl _
        · exact (hdec α (c β) hlt).1
      have h1 : eventuallyLe (s α).1 (fun n => (s (c β)).1 (2 * n)) := eventuallyLe_of_almostSubset hsub
      rcases hg (s (c β)) ⟨β, rfl⟩ with ⟨N2, hN2⟩
      have h2 : eventuallyLe (fun n => (s (c β)).1 (2 * n)) g' := by
        refine ⟨N2, fun n hn => ?_⟩
        have hle1 : (s (c β)).1 (2 * n) ≤ g (2 * n) := hN2 (2 * n) (by omega)
        have hle2 : g (2 * n) ≤ g' n := Finset.le_sup (f := g) (Finset.mem_range.mpr (by omega))
        exact le_trans hle1 hle2
      exact eventuallyLe_trans h1 h2
    calc
      boundingNum ≤ #(Set.range (s ∘ c)) := csInf_le (OrderBot.bddBelow _) ⟨Set.range (s ∘ c), rfl, hrunb⟩
      _ ≤ #(θ.cof.ord.ToType) := Cardinal.mk_range_le
      _ = θ.cof := by rw [mk_toType_eq, Cardinal.card_ord]
  · rcases exists_dominating_of_dominatingNum with ⟨D, hDcard, hDdom⟩
    have hnot_dom : ∀ d : D, ∃ α : θ.ToType, ¬ eventuallyLe (s α).1 d.1.1 := by
      intro d
      by_contra hall
      push Not at hall
      exact hunb ⟨d.1.1, by rintro _ ⟨α, rfl⟩; exact hall α⟩
    choose α hα using hnot_dom
    by_contra hgt
    push Not at hgt
    let F : D → Ordinal.{0} := fun d => toOrd (α d)
    have hF_lt : ∀ d, F d < θ := fun d => toOrd_lt _
    have hlsub_lt : Ordinal.lsub F < θ := Ordinal.lsub_lt_ord_lift (by simpa [hDcard] using hgt) hF_lt
    let β : θ.ToType := ofOrd θ (Ordinal.lsub F) hlsub_lt
    rcases hDdom (fun n => (s β).1 (2 * n)) with ⟨d, hd, hdom⟩
    have hlt : α ⟨d, hd⟩ < β := by
      rw [← toOrd_lt_iff]
      dsimp [β]
      rw [toOrd_ofOrd]
      exact Ordinal.lt_lsub F ⟨d, hd⟩
    have h1 : eventuallyLe (s (α ⟨d, hd⟩)).1 (fun n => (s β).1 (2 * n)) :=
      eventuallyLe_of_almostSubset (hdec (α ⟨d, hd⟩) β hlt).1
    exact hα ⟨d, hd⟩ (eventuallyLe_trans h1 hdom)

private lemma boundingNum_regular : boundingNum.ord.cof = boundingNum := by
  apply le_antisymm
  · exact Ordinal.cof_ord_le boundingNum
  · by_contra hlt
    push Not at hlt
    rcases exists_unbounded_of_boundingNum with ⟨X, hXcard, hXunb⟩
    let e : boundingNum.ord.ToType ≃ X :=
      Classical.choice (Cardinal.eq.mp (by rw [mk_toType_eq, Cardinal.card_ord, hXcard]))
    rcases exists_cofinal_strictMono boundingNum.ord with ⟨c, _, hc_cof⟩
    have hbd_each : ∀ i : boundingNum.ord.cof.ord.ToType,
        ∃ g : ℕ → ℕ, ∀ α ≤ c i, eventuallyLe (e α).1.1 g := by
      intro i
      let Y : Set InfNat := (fun α : Set.Iic (c i) => (e α.1).1) '' Set.univ
      have hY_card : #Y < boundingNum := by
        have hIic_lt : #(Set.Iic (c i)) < boundingNum := by
          have h1 : #(Set.Iic (c i)) ≤ #(Set.Iio (c i)) + 1 := by
            have hsub : (Set.Iic (c i) : Set boundingNum.ord.ToType) = Set.Iio (c i) ∪ {c i} := by
              ext x; simp [le_iff_lt_or_eq]
            rw [hsub]
            exact le_trans (Cardinal.mk_union_le _ _) (by simp)
          have hinf : Cardinal.aleph0 ≤ boundingNum :=
            le_trans (le_of_lt (Cardinal.aleph0_lt_aleph_one))
              (le_trans aleph_one_le_towerNum tower_set_nonempty_and_le_boundingNum.2)
          exact lt_of_le_of_lt h1 (Cardinal.add_lt_of_lt hinf (mk_Iio_lt_of_ord (c i)) (lt_of_lt_of_le (Cardinal.nat_lt_aleph0 1) hinf))
        exact lt_of_le_of_lt (Cardinal.mk_image_le.trans (by simp)) hIic_lt
      rcases bounded_of_lt_boundingNum hY_card with ⟨g, hg⟩
      exact ⟨g, fun α hα => hg (e α).1 ⟨⟨α, hα⟩, Set.mem_univ _, rfl⟩⟩
    choose g hg using hbd_each
    let Z : Set InfNat := Set.range (fun i => mkInfNat (g i))
    have hZ_card : #Z < boundingNum := by
      calc
        #Z ≤ #(boundingNum.ord.cof.ord.ToType) := Cardinal.mk_range_le
        _ = boundingNum.ord.cof := by rw [mk_toType_eq, Cardinal.card_ord]
        _ < boundingNum := hlt
    rcases bounded_of_lt_boundingNum hZ_card with ⟨G, hG⟩
    apply hXunb
    refine ⟨G, fun a ha => ?_⟩
    let α := e.symm ⟨a, ha⟩
    have heα : (e α).1 = a := by simp [α]
    rw [← heα]
    rcases hc_cof α with ⟨i, hi⟩
    exact eventuallyLe_trans (hg i α hi)
      (eventuallyLe_trans ⟨0, fun n _ => le_mkInfNat (g i) n⟩ (hG (mkInfNat (g i)) ⟨i, rfl⟩))

private lemma axiomBT_of_boundingNum_lt_dominatingNum (hbd : boundingNum < dominatingNum) : AxiomBT := by
  rcases exists_unbounded_of_boundingNum with ⟨X, hXcard, hXunb⟩
  let e : boundingNum.ord.ToType ≃ X :=
    Classical.choice (Cardinal.eq.mp (by rw [mk_toType_eq, Cardinal.card_ord, hXcard]))
  have hstep_f : ∀ (α : boundingNum.ord.ToType) (h : ∀ β < α, InfNat),
      ∃ q : InfNat, (∀ β (hβ : β < α), eventuallyLe (h β hβ).1 q.1) ∧ eventuallyLe (e α).1.1 q.1 := by
    intro α h
    let Y : Set InfNat := Set.range (fun β : Set.Iio α => h β.1 β.2)
    have hY_card : #Y < boundingNum := lt_of_le_of_lt Cardinal.mk_range_le (mk_Iio_lt_of_ord α)
    rcases bounded_of_lt_boundingNum hY_card with ⟨g, hg⟩
    refine ⟨mkInfNat (fun n => max (g n) ((e α).1.1 n)), ?_, ?_⟩
    · intro β hβ
      exact eventuallyLe_trans (hg (h β hβ) ⟨⟨β, hβ⟩, rfl⟩)
        ⟨0, fun n _ => le_trans (le_max_left _ _) (le_mkInfNat (fun n => max (g n) ((e α).1.1 n)) n)⟩
    · exact ⟨0, fun n _ => le_trans (le_max_right _ _) (le_mkInfNat (fun n => max (g n) ((e α).1.1 n)) n)⟩
  let f : boundingNum.ord.ToType → InfNat :=
    WellFounded.fix wellFounded_lt fun α h => Classical.choose (hstep_f α h)
  have hf_spec : ∀ α, (∀ β < α, eventuallyLe (f β).1 (f α).1) ∧ eventuallyLe (e α).1.1 (f α).1 := by
    intro α
    have hfix : f α = Classical.choose (hstep_f α fun β _ => f β) := WellFounded.fix_eq _ _ α
    rw [hfix]
    exact Classical.choose_spec (hstep_f α fun β _ => f β)
  have hf_unb : ¬ IsBounded (Set.range f) := by
    rintro ⟨G, hG⟩
    apply hXunb
    refine ⟨G, fun a ha => ?_⟩
    let α := e.symm ⟨a, ha⟩
    have heα : (e α).1 = a := by simp [α]
    rw [← heα]
    exact eventuallyLe_trans (hf_spec α).2 (hG (f α) ⟨α, rfl⟩)
  have hf_not_dom : ¬ IsDominating (Set.range f) := by
    intro hdom
    have hcard : #(Set.range f) ≤ boundingNum := by
      calc
        #(Set.range f) ≤ #(boundingNum.ord.ToType) := Cardinal.mk_range_le
        _ = boundingNum := by rw [mk_toType_eq, Cardinal.card_ord]
    exact not_le_of_gt hbd (le_trans (csInf_le (OrderBot.bddBelow _) ⟨Set.range f, rfl, hdom⟩) hcard)
  unfold IsDominating at hf_not_dom
  push Not at hf_not_dom
  rcases hf_not_dom with ⟨g, hg⟩
  have hinf : ∀ α : boundingNum.ord.ToType, Set.Infinite { n : ℕ | (f α).1 n < g n } := by
    intro α
    rw [Set.infinite_iff_exists_gt]
    intro N
    have hnot := hg (f α) ⟨α, rfl⟩
    unfold eventuallyLe at hnot
    push Not at hnot
    rcases hnot (N + 1) with ⟨n, hn, hlt⟩
    exact ⟨n, hlt, by omega⟩
  let a : boundingNum.ord.ToType → InfNat := fun α =>
    ⟨Nat.nth (fun n => (f α).1 n < g n), Nat.nth_strictMono (hinf α)⟩
  have ha_mem : ∀ α k, (f α).1 ((a α).1 k) < g ((a α).1 k) := fun α k =>
    Nat.nth_mem_of_infinite (hinf α) k
  have ha_sub : ∀ α β, α < β → almostSubset (a β) (a α) := by
    intro α β hlt
    rcases (hf_spec β).1 α hlt with ⟨N, hN⟩
    refine ⟨N, fun i hi => ?_⟩
    have hge : N ≤ (a β).1 i := le_trans hi ((a β).2.id_le i)
    have hlt_g : (f α).1 ((a β).1 i) < g ((a β).1 i) :=
      lt_of_le_of_lt (hN _ hge) (ha_mem β i)
    have hcnt := Nat.nth_count (p := fun n => (f α).1 n < g n) hlt_g
    exact ⟨Nat.count (fun n => (f α).1 n < g n) ((a β).1 i), hcnt⟩
  have ha_unb : ¬ IsBounded (Set.range a) := by
    rintro ⟨h, hh⟩
    apply hf_unb
    refine ⟨fun k => (Finset.range (h k + 1)).sup g, ?_⟩
    rintro _ ⟨α, rfl⟩
    rcases hh (a α) ⟨α, rfl⟩ with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have h1 : (f α).1 k ≤ (f α).1 ((a α).1 k) := (f α).2.monotone ((a α).2.id_le k)
    have h2 : (f α).1 ((a α).1 k) < g ((a α).1 k) := ha_mem α k
    have h3 : g ((a α).1 k) ≤ (Finset.range (h k + 1)).sup g :=
      Finset.le_sup (f := g) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hN k hk)))
    exact le_trans h1 (le_trans (le_of_lt h2) h3)
  have hstrict_next : ∀ γ : boundingNum.ord.ToType, ∃ δ : boundingNum.ord.ToType,
      γ < δ ∧ strictAlmostSubset (a δ) (a γ) := by
    intro γ
    have hnot_pi : ¬ IsPseudointersection (a γ) (Set.range a) := by
      intro hpi
      exact not_pseudointersection_of_unbounded ha_unb ⟨a γ, hpi⟩
    unfold IsPseudointersection at hnot_pi
    push Not at hnot_pi
    rcases hnot_pi with ⟨_, ⟨δ, rfl⟩, hnot_sub⟩
    have hlt : γ < δ := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · exact hnot_sub (almostSubset_refl _)
      · exact hnot_sub (ha_sub δ γ hgt)
    exact ⟨δ, hlt, ha_sub γ δ hlt, hnot_sub⟩
  have hstep_idx : ∀ (ξ : boundingNum.ord.ToType) (h : ∀ η < ξ, boundingNum.ord.ToType),
      ∃ δ : boundingNum.ord.ToType, (∀ η (hη : η < ξ), h η hη < δ ∧ strictAlmostSubset (a δ) (a (h η hη))) ∧ ξ ≤ δ := by
    intro ξ h
    let F : Set.Iio ξ → Ordinal.{0} := fun η => toOrd (h η.1 η.2)
    have hF_lt : ∀ η, F η < boundingNum.ord := fun η => toOrd_lt _
    have hcard_lt : #(Set.Iio ξ) < boundingNum.ord.cof := by
      rw [boundingNum_regular]; exact mk_Iio_lt_of_ord ξ
    have hlsub_lt : Ordinal.lsub F < boundingNum.ord :=
      Ordinal.lsub_lt_ord_lift (by simpa using hcard_lt) hF_lt
    let u0 : boundingNum.ord.ToType := ofOrd boundingNum.ord (Ordinal.lsub F) hlsub_lt
    let γ : boundingNum.ord.ToType := max u0 ξ
    rcases hstrict_next γ with ⟨δ, hγδ, hsub_γδ⟩
    refine ⟨δ, ?_, le_trans (le_max_right u0 ξ) (le_of_lt hγδ)⟩
    intro η hη
    have hlt_u0 : h η hη < u0 := by
      rw [← toOrd_lt_iff]
      dsimp [u0]
      rw [toOrd_ofOrd]
      exact Ordinal.lt_lsub F ⟨η, hη⟩
    have hle_γ : h η hη ≤ γ := le_trans (le_of_lt hlt_u0) (le_max_left u0 ξ)
    have hlt_δ : h η hη < δ := lt_of_le_of_lt hle_γ hγδ
    refine ⟨hlt_δ, ha_sub _ _ hlt_δ, ?_⟩
    intro hcontra
    have hγ_le : almostSubset (a γ) (a (h η hη)) := by
      rcases eq_or_lt_of_le hle_γ with hEq | hlt
      · rw [hEq]; exact almostSubset_refl _
      · exact ha_sub _ _ hlt
    exact hsub_γδ.2 (almostSubset_trans hγ_le hcontra)
  let idx : boundingNum.ord.ToType → boundingNum.ord.ToType :=
    WellFounded.fix wellFounded_lt fun ξ h => Classical.choose (hstep_idx ξ h)
  have hidx_spec : ∀ ξ, (∀ η < ξ, idx η < idx ξ ∧ strictAlmostSubset (a (idx ξ)) (a (idx η))) ∧ ξ ≤ idx ξ := by
    intro ξ
    have hfix : idx ξ = Classical.choose (hstep_idx ξ fun η _ => idx η) := WellFounded.fix_eq _ _ ξ
    rw [hfix]
    exact Classical.choose_spec (hstep_idx ξ fun η _ => idx η)
  refine ⟨fun ξ => a (idx ξ), (isUnboundedTower_iff_aux _ _).mpr ⟨fun η ξ hlt => ((hidx_spec ξ).1 η hlt).2, ?_⟩⟩
  rintro ⟨G, hG⟩
  let G' : ℕ → ℕ := fun n => (Finset.range (2 * n + 1)).sup G
  apply ha_unb
  refine ⟨G', ?_⟩
  rintro _ ⟨α, rfl⟩
  have hle : α ≤ idx α := (hidx_spec α).2
  have hsub : almostSubset (a (idx α)) (a α) := by
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq]; exact almostSubset_refl _
    · exact ha_sub α (idx α) hlt
  have h1 : eventuallyLe (a α).1 (fun n => (a (idx α)).1 (2 * n)) := eventuallyLe_of_almostSubset hsub
  rcases hG (a (idx α)) ⟨α, rfl⟩ with ⟨N2, hN2⟩
  have h2 : eventuallyLe (fun n => (a (idx α)).1 (2 * n)) G' := by
    refine ⟨N2, fun n hn => ?_⟩
    have hle1 : (a (idx α)).1 (2 * n) ≤ G (2 * n) := hN2 (2 * n) (by omega)
    have hle2 : G (2 * n) ≤ G' n := Finset.le_sup (f := G) (Finset.mem_range.mpr (by omega))
    exact le_trans hle1 hle2
  exact eventuallyLe_trans h1 h2

private lemma axiomBT_of_towerNum_eq_boundingNum (htb : towerNum = boundingNum) : AxiomBT := by
  apply exists_unboundedTower_of_no_small_tower
  intro κ hκ ⟨s, hs⟩
  have hle : towerNum ≤ κ := csInf_le (OrderBot.bddBelow _) ⟨s, hs⟩
  rw [htb] at hle
  exact not_le_of_gt hκ hle

theorem OMA.solution : type_of% @OMA.S_mo_238718.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨aleph_one_le_towerNum, tower_set_nonempty_and_le_boundingNum.2,
      boundingNum_le_dominatingNum, dominatingNum_le_continuum⟩
  · exact fun X hX => not_pseudointersection_of_unbounded hX
  · exact isUnboundedTower_iff_aux
  · exact cofinality_sandwich
  · rintro (htb | hbd)
    · exact axiomBT_of_towerNum_eq_boundingNum htb
    · exact axiomBT_of_boundingNum_lt_dominatingNum hbd
  · intro hch
    have htb : towerNum = boundingNum := by
      apply le_antisymm tower_set_nonempty_and_le_boundingNum.2
      calc
        boundingNum ≤ dominatingNum := boundingNum_le_dominatingNum
        _ ≤ Cardinal.continuum := dominatingNum_le_continuum
        _ = Cardinal.aleph 1 := hch
        _ ≤ towerNum := aleph_one_le_towerNum
    exact axiomBT_of_towerNum_eq_boundingNum htb
  · constructor
    · rintro ⟨κ, s, hs⟩
      rcases eq_or_lt_of_le boundingNum_le_dominatingNum with hbd | hbd
      · have hsand := cofinality_sandwich κ.ord s hs
        have hcof : κ.ord.cof = boundingNum := le_antisymm (hbd ▸ hsand.2) hsand.1
        rcases exists_cofinal_strictMono κ.ord with ⟨c, hc_mono, hc_cof⟩
        let c' : boundingNum.ord.ToType → κ.ord.ToType := fun α =>
          c (ofOrd κ.ord.cof.ord (toOrd α) (by rw [hcof]; exact toOrd_lt α))
        have hc'_mono : StrictMono c' := by
          intro α β hlt
          apply hc_mono
          rw [← toOrd_lt_iff, toOrd_ofOrd, toOrd_ofOrd]
          exact toOrd_lt_iff.mpr hlt
        have hc'_cof : ∀ α : κ.ord.ToType, ∃ β : boundingNum.ord.ToType, α ≤ c' β := by
          intro α
          rcases hc_cof α with ⟨γ, hγ⟩
          let β : boundingNum.ord.ToType :=
            ofOrd boundingNum.ord (toOrd γ) (by rw [← hcof]; exact toOrd_lt γ)
          refine ⟨β, ?_⟩
          have hEq : c' β = c γ := by
            dsimp [c', β]
            congr 1
            apply toOrd_inj.mp
            rw [toOrd_ofOrd, toOrd_ofOrd]
          rw [hEq]
          exact hγ
        rcases (isUnboundedTower_iff_aux _ _).mp hs with ⟨hdec, hunb⟩
        refine ⟨s ∘ c', (isUnboundedTower_iff_aux _ _).mpr ⟨fun α β hlt => hdec _ _ (hc'_mono hlt), ?_⟩⟩
        rintro ⟨G, hG⟩
        let G' : ℕ → ℕ := fun n => (Finset.range (2 * n + 1)).sup G
        apply hunb
        refine ⟨G', ?_⟩
        rintro _ ⟨α, rfl⟩
        rcases hc'_cof α with ⟨β, hβ⟩
        have hsub : almostSubset (s (c' β)) (s α) := by
          rcases eq_or_lt_of_le hβ with rfl | hlt
          · exact almostSubset_refl _
          · exact (hdec α (c' β) hlt).1
        have h1 : eventuallyLe (s α).1 (fun n => (s (c' β)).1 (2 * n)) := eventuallyLe_of_almostSubset hsub
        rcases hG (s (c' β)) ⟨β, rfl⟩ with ⟨N2, hN2⟩
        have h2 : eventuallyLe (fun n => (s (c' β)).1 (2 * n)) G' := by
          refine ⟨N2, fun n hn => ?_⟩
          have hle1 : (s (c' β)).1 (2 * n) ≤ G (2 * n) := hN2 (2 * n) (by omega)
          have hle2 : G (2 * n) ≤ G' n := Finset.le_sup (f := G) (Finset.mem_range.mpr (by omega))
          exact le_trans hle1 hle2
        exact eventuallyLe_trans h1 h2
      · exact axiomBT_of_boundingNum_lt_dominatingNum hbd
    · rintro ⟨s, hs⟩
      exact ⟨boundingNum, s, hs⟩

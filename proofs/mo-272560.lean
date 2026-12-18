import OMAStatements.S_mo_272560
import Mathlib.Tactic

namespace OMA.S_mo_272560

-- =========================================================================
-- Basic CommGrp helpers
-- =========================================================================

private lemma mul_one {G : Type} (grp : CommGrp G) (a : G) : grp.mul a grp.one = a := by
  rw [grp.mul_comm, grp.one_mul]

private lemma inv_mul {G : Type} (grp : CommGrp G) (a : G) : grp.mul (grp.inv a) a = grp.one := by
  rw [grp.mul_comm, grp.mul_inv]

private lemma inv_unique {G : Type} (grp : CommGrp G) {a b : G} (h : grp.mul a b = grp.one) :
    b = grp.inv a := by
  calc
    b = grp.mul grp.one b := (grp.one_mul b).symm
    _ = grp.mul (grp.mul (grp.inv a) a) b := by rw [inv_mul]
    _ = grp.mul (grp.inv a) (grp.mul a b) := grp.mul_assoc _ _ _
    _ = grp.mul (grp.inv a) grp.one := by rw [h]
    _ = grp.inv a := mul_one grp _

private lemma inv_inv {G : Type} (grp : CommGrp G) (a : G) : grp.inv (grp.inv a) = a :=
  (inv_unique grp (inv_mul grp a)).symm

private lemma inv_one {G : Type} (grp : CommGrp G) : grp.inv grp.one = grp.one :=
  (inv_unique grp (grp.one_mul grp.one)).symm

private lemma inv_mul_eq {G : Type} (grp : CommGrp G) (a b : G) :
    grp.inv (grp.mul a b) = grp.mul (grp.inv a) (grp.inv b) := by
  symm
  apply inv_unique grp
  calc
    grp.mul (grp.mul a b) (grp.mul (grp.inv a) (grp.inv b))
        = grp.mul (grp.mul a (grp.inv a)) (grp.mul b (grp.inv b)) := by
            rw [grp.mul_assoc, ← grp.mul_assoc b, grp.mul_comm b (grp.inv a), grp.mul_assoc,
              ← grp.mul_assoc]
    _ = grp.mul grp.one grp.one := by rw [grp.mul_inv, grp.mul_inv]
    _ = grp.one := grp.one_mul grp.one

private lemma mul_left_cancel {G : Type} (grp : CommGrp G) {a b c : G}
    (h : grp.mul a b = grp.mul a c) : b = c := by
  calc
    b = grp.mul (grp.mul (grp.inv a) a) b := by rw [inv_mul, grp.one_mul]
    _ = grp.mul (grp.inv a) (grp.mul a b) := grp.mul_assoc _ _ _
    _ = grp.mul (grp.inv a) (grp.mul a c) := by rw [h]
    _ = grp.mul (grp.mul (grp.inv a) a) c := (grp.mul_assoc _ _ _).symm
    _ = c := by rw [inv_mul, grp.one_mul]

private lemma mul_inv_eq_one_iff {G : Type} (grp : CommGrp G) (a b : G) :
    grp.mul a (grp.inv b) = grp.one ↔ a = b := by
  constructor
  · intro h
    have := inv_unique grp h
    rw [← inv_inv grp b, ← inv_inv grp a]
    exact congrArg grp.inv this.symm
  · rintro rfl
    exact grp.mul_inv a

private lemma act_one {G : Type} {grp : CommGrp G} (σ : GrpInvolution grp) :
    σ.act grp.one = grp.one := by
  apply mul_left_cancel grp (a := σ.act grp.one)
  rw [← σ.act_mul, grp.one_mul, mul_one]

private lemma act_inv {G : Type} {grp : CommGrp G} (σ : GrpInvolution grp) (a : G) :
    σ.act (grp.inv a) = grp.inv (σ.act a) := by
  apply inv_unique grp
  rw [← σ.act_mul, grp.mul_inv, act_one]

-- =========================================================================
-- Part 1: Finite commutative group involution parity & 2-torsion criterion
-- =========================================================================

private lemma countBool_eq_card_filter (n : Nat) (p : Fin n → Bool) :
    countBool n p = (Finset.univ.filter (fun i : Fin n => p i = true)).card := by
  induction n with
  | zero => simp [countBool]
  | succ k ih =>
    simp only [countBool, ih]
    have huniv : (Finset.univ : Finset (Fin (k + 1))) =
        insert (Fin.last k) (Finset.univ.map (Fin.castSuccEmb (n := k))) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
      exact Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
    rw [huniv]
    rw [Finset.filter_insert]
    have hnot : Fin.last k ∉ (Finset.univ.map (Fin.castSuccEmb (n := k))).filter
        (fun i : Fin (k + 1) => p i = true) := by
      simp [Fin.castSucc_ne_last]
    have hmap : ((Finset.univ.map (Fin.castSuccEmb (n := k))).filter
        (fun i : Fin (k + 1) => p i = true)).card =
        (Finset.univ.filter (fun i : Fin k => p ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = true)).card := by
      rw [Finset.filter_map, Finset.card_map]
      rfl
    change _ + (if p (Fin.last k) = true then 1 else 0) = _
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem hnot, hmap]
    · rw [hmap, add_zero]

private lemma card_parity_of_invol {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hf_mem : ∀ x ∈ s, f x ∈ s)
    (hf_invol : ∀ x ∈ s, f (f x) = x) :
    s.card % 2 = (s.filter (fun x => f x = x)).card % 2 := by
  have hpart : s.card = (s.filter (fun x => f x = x)).card +
      (s.filter (fun x => f x ≠ x)).card :=
    (Finset.card_filter_add_card_filter_not (s := s) (p := fun x => f x = x)).symm
  -- Show (s.filter (fun x => f x ≠ x)).card is even by strong induction on card
  have heven : ∀ (t : Finset α),
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) →
      t.card % 2 = 0 := by
    intro t
    induction hn : t.card using Nat.strong_induction_on generalizing t with
    | h m ih =>
      intro ht_mem ht_invol ht_ne
      by_cases hemp : t = ∅
      · subst hemp; simp at hn; subst hn; rfl
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hfx : f x ∈ t := ht_mem x hx
        have hne : f x ≠ x := ht_ne x hx
        let t' : Finset α := (t.erase x).erase (f x)
        have hcard : t.card = t'.card + 2 := by
          have h1 : (t.erase x).card + 1 = t.card := Finset.card_erase_add_one hx
          have hfx' : f x ∈ t.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
          have h2 : t'.card + 1 = (t.erase x).card := Finset.card_erase_add_one hfx'
          omega
        have ht'_mem : ∀ y ∈ t', f y ∈ t' := by
          intro y hy
          have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
          have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hyt : y ∈ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, ht_mem y hyt⟩⟩
          · intro h; apply hy2; rw [← ht_invol y hyt, h, ht_invol x hx]
          · intro h; apply hy1; rw [← ht_invol y hyt, h]
        have ht'_invol : ∀ y ∈ t', f (f y) = y := fun y hy =>
          ht_invol y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        have ht'_ne : ∀ y ∈ t', f y ≠ y := fun y hy =>
          ht_ne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        have hsub : t'.card % 2 = 0 := ih t'.card (by omega) t' rfl ht'_mem ht'_invol ht'_ne
        omega
  have hne_even : (s.filter (fun x => f x ≠ x)).card % 2 = 0 := by
    apply heven
    · intro x hx
      have hxs := (Finset.mem_filter.mp hx).1
      have hne := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨hf_mem x hxs, ?_⟩
      rw [hf_invol x hxs]; exact hne.symm
    · intro x hx; exact hf_invol x (Finset.mem_filter.mp hx).1
    · intro x hx; exact (Finset.mem_filter.mp hx).2
  omega

private lemma part1 (n : Nat) (grp : CommGrp (Fin n)) (σ : GrpInvolution grp) :
    n % 2 = fixedCount σ % 2 ∧
    fixedCount σ % 2 = twoTorsionFixedCount grp σ % 2 ∧
    (n % 2 = 0 ↔ ∃ x : Fin n, x ≠ grp.one ∧ σ.act x = x ∧ grp.mul x x = grp.one) := by
  have hfc : fixedCount σ = (Finset.univ.filter (fun x : Fin n => σ.act x = x)).card := by
    rw [fixedCount, countBool_eq_card_filter]
    congr 1; ext x; simp
  have htc : twoTorsionFixedCount grp σ =
      (Finset.univ.filter (fun x : Fin n => σ.act x = x ∧ grp.mul x x = grp.one)).card := by
    rw [twoTorsionFixedCount, countBool_eq_card_filter]
    congr 1; ext x; simp
  have h1 : n % 2 = fixedCount σ % 2 := by
    rw [hfc]
    have h := card_parity_of_invol (Finset.univ : Finset (Fin n)) σ.act
      (fun _ _ => Finset.mem_univ _) (fun x _ => σ.act_invol x)
    simpa using h
  have h2 : fixedCount σ % 2 = twoTorsionFixedCount grp σ % 2 := by
    rw [hfc, htc]
    let s := Finset.univ.filter (fun x : Fin n => σ.act x = x)
    have h := card_parity_of_invol s grp.inv
      (fun x hx => by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [act_inv, hx])
      (fun x _ => inv_inv grp x)
    have hfilt : s.filter (fun x => grp.inv x = x) =
        Finset.univ.filter (fun x : Fin n => σ.act x = x ∧ grp.mul x x = grp.one) := by
      ext x
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hfix, hinv⟩
        exact ⟨hfix, by calc grp.mul x x = grp.mul x (grp.inv x) := by rw [hinv]
                             _ = grp.one := grp.mul_inv x⟩
      · rintro ⟨hfix, hsq⟩
        exact ⟨hfix, (inv_unique grp hsq).symm⟩
    rw [← hfilt]
    exact h
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, htc]
  let T := Finset.univ.filter (fun x : Fin n => σ.act x = x ∧ grp.mul x x = grp.one)
  have hone : grp.one ∈ T := by
    simp [T, act_one, grp.one_mul]
  constructor
  · intro heven
    have hcard_ge : 2 ≤ T.card := by
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨grp.one, hone⟩
      change T.card % 2 = 0 at heven
      omega
    have hne : (T.erase grp.one).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_erase_add_one hone
      omega
    obtain ⟨x, hx⟩ := hne
    have hx1 : x ≠ grp.one := (Finset.mem_erase.mp hx).1
    have hxT := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
    exact ⟨x, hx1, hxT.1, hxT.2⟩
  · rintro ⟨x, hx1, hxfix, hxsq⟩
    -- T is a subgroup where every non-identity element has order 2; pairing by multiplication by x shows |T| is even!
    have h := card_parity_of_invol T (fun y => grp.mul x y)
      (fun y hy => by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        refine ⟨by rw [σ.act_mul, hxfix, hy.1], ?_⟩
        calc
          grp.mul (grp.mul x y) (grp.mul x y)
              = grp.mul (grp.mul x x) (grp.mul y y) := by
                  rw [grp.mul_assoc, ← grp.mul_assoc y, grp.mul_comm y x, grp.mul_assoc,
                    ← grp.mul_assoc]
          _ = grp.one := by rw [hxsq, hy.2, grp.one_mul])
      (fun y _ => by rw [← grp.mul_assoc, hxsq, grp.one_mul])
    have hemp : T.filter (fun y => grp.mul x y = y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y _ heq
      have : x = grp.one := by
        apply mul_left_cancel grp (a := y)
        rw [grp.mul_comm, heq, mul_one]
      exact hx1 this
    rw [hemp, Finset.card_empty] at h
    exact h

-- =========================================================================
-- Part 2: Hilbert's Theorem 90 for quadratic field extensions
-- =========================================================================

private lemma part2 (L : Type) (F : FieldStruct L) (σ : QuadFieldInvolution F)
    (_h2 : F.add F.one F.one ≠ F.zero) (x : L) (hx : x ≠ F.zero) :
    F.mul x (σ.act x) = F.one ↔ ∃ y : L, y ≠ F.zero ∧ F.mul x (σ.act y) = y := by
  have add_zero : ∀ a, F.add a F.zero = a := fun a => by rw [F.add_comm, F.zero_add]
  have neg_add : ∀ a, F.add (F.neg a) a = F.zero := fun a => by rw [F.add_comm, F.add_neg]
  have add_left_cancel : ∀ a b c, F.add a b = F.add a c → b = c := fun a b c h => by
    calc
      b = F.add (F.add (F.neg a) a) b := by rw [neg_add, F.zero_add]
      _ = F.add (F.neg a) (F.add a b) := F.add_assoc _ _ _
      _ = F.add (F.neg a) (F.add a c) := by rw [h]
      _ = F.add (F.add (F.neg a) a) c := (F.add_assoc _ _ _).symm
      _ = c := by rw [neg_add, F.zero_add]
  have mul_zero : ∀ a, F.mul a F.zero = F.zero := fun a => by
    apply add_left_cancel (F.mul a F.zero)
    rw [← F.left_distrib, F.zero_add, add_zero]
  have mul_one : ∀ a, F.mul a F.one = a := fun a => by rw [F.mul_comm, F.one_mul]
  have mul_right_cancel : ∀ a b c, c ≠ F.zero → F.mul a c = F.mul b c → a = b := fun a b c hc h => by
    calc
      a = F.mul a (F.mul c (F.inv c)) := by rw [F.mul_inv_cancel c hc, mul_one]
      _ = F.mul (F.mul a c) (F.inv c) := (F.mul_assoc _ _ _).symm
      _ = F.mul (F.mul b c) (F.inv c) := by rw [h]
      _ = F.mul b (F.mul c (F.inv c)) := F.mul_assoc _ _ _
      _ = b := by rw [F.mul_inv_cancel c hc, mul_one]
  have act_zero : σ.act F.zero = F.zero := by
    apply add_left_cancel (σ.act F.zero)
    rw [← σ.act_add, F.zero_add, add_zero]
  have act_one : σ.act F.one = F.one := by
    have hne : σ.act F.one ≠ F.zero := by
      intro h0
      have := congrArg σ.act h0
      rw [σ.act_invol, act_zero] at this
      exact F.one_ne_zero this
    apply mul_right_cancel _ _ (σ.act F.one) hne
    rw [← σ.act_mul, F.one_mul, F.one_mul]
  have act_neg : ∀ a, σ.act (F.neg a) = F.neg (σ.act a) := fun a => by
    apply add_left_cancel (σ.act a)
    rw [← σ.act_add, F.add_neg, act_zero, F.add_neg]
  have mul_neg : ∀ a b, F.mul a (F.neg b) = F.neg (F.mul a b) := fun a b => by
    apply add_left_cancel (F.mul a b)
    rw [← F.left_distrib, F.add_neg, mul_zero, F.add_neg]
  have neg_neg : ∀ a, F.neg (F.neg a) = a := fun a => by
    apply add_left_cancel (F.neg a)
    rw [F.add_neg, neg_add]
  constructor
  · intro hnorm
    by_cases hx1 : F.add x F.one = F.zero
    · -- x = -1: take y = a - σ a for a with σ a ≠ a
      obtain ⟨a, ha⟩ := σ.nontrivial
      let y := F.add a (F.neg (σ.act a))
      have hy : y ≠ F.zero := by
        intro h0
        apply ha
        dsimp [y] at h0
        apply add_left_cancel (F.neg (σ.act a))
        rw [F.add_comm (F.neg (σ.act a)) (σ.act a), F.add_neg, F.add_comm, h0]
      have hx_neg1 : x = F.neg F.one := by
        apply add_left_cancel F.one
        rw [F.add_comm F.one x, hx1, F.add_neg]
      refine ⟨y, hy, ?_⟩
      have hsy : σ.act y = F.neg y := by
        dsimp [y]
        rw [σ.act_add, act_neg, σ.act_invol]
        apply add_left_cancel (F.add a (F.neg (σ.act a)))
        rw [F.add_neg]
        calc
          F.add (F.add a (F.neg (σ.act a))) (F.add (σ.act a) (F.neg a))
              = F.add (F.add a (F.neg a)) (F.add (F.neg (σ.act a)) (σ.act a)) := by
                  have hadd4 : ∀ u v w z : L, F.add (F.add u v) (F.add w z) =
                      F.add (F.add u w) (F.add v z) := fun u v w z => by
                    rw [F.add_assoc, ← F.add_assoc v, F.add_comm v w, F.add_assoc w, ← F.add_assoc]
                  rw [F.add_comm (σ.act a) (F.neg a), hadd4]
          _ = F.zero := by rw [F.add_neg, neg_add, F.zero_add]
      rw [hx_neg1, hsy, F.mul_comm, mul_neg, F.mul_comm, F.one_mul, neg_neg]
    · -- x ≠ -1: take y = x + 1 ≠ 0
      refine ⟨F.add x F.one, hx1, ?_⟩
      rw [σ.act_add, act_one, F.left_distrib, hnorm, mul_one, F.add_comm]
  · rintro ⟨y, hy, hxy⟩
    have h1 : F.mul (σ.act x) y = σ.act y := by
      have := congrArg σ.act hxy
      rw [σ.act_mul, σ.act_invol] at this
      exact this
    apply mul_right_cancel _ _ y hy
    rw [F.mul_assoc, h1, hxy, F.one_mul]

-- =========================================================================
-- Part 3: Cohomological Chevalley formula & Conner–Hurrelbrink parity criteria
-- =========================================================================

-- Subgroup predicate on a CommGrp
private structure IsSubgrp {G : Type} (grp : CommGrp G) (S : G → Prop) : Prop where
  one_mem : S grp.one
  mul_mem : ∀ {a b}, S a → S b → S (grp.mul a b)
  inv_mem : ∀ {a}, S a → S (grp.inv a)

private lemma hasIndex_unique {G : Type} (grp : CommGrp G) {S H : G → Prop}
    (hH : IsSubgrp grp H) {k₁ k₂ : Nat}
    (h1 : HasIndex grp S H k₁) (h2 : HasIndex grp S H k₂) : k₁ = k₂ := by
  rcases h1 with ⟨r1, hr1S, hr1cov, hr1inj⟩
  rcases h2 with ⟨r2, hr2S, hr2cov, hr2inj⟩
  -- Build a bijection Fin k₁ ≃ Fin k₂
  have hf : ∀ i : Fin k₁, ∃ j : Fin k₂, H (grp.mul (r1 i) (grp.inv (r2 j))) :=
    fun i => hr2cov (r1 i) (hr1S i)
  have hg : ∀ j : Fin k₂, ∃ i : Fin k₁, H (grp.mul (r2 j) (grp.inv (r1 i))) :=
    fun j => hr1cov (r2 j) (hr2S j)
  let f : Fin k₁ → Fin k₂ := fun i => (hf i).choose
  let g : Fin k₂ → Fin k₁ := fun j => (hg j).choose
  have hfg : ∀ i : Fin k₁, g (f i) = i := by
    intro i
    have h1' : H (grp.mul (r1 i) (grp.inv (r2 (f i)))) := (hf i).choose_spec
    have h2' : H (grp.mul (r2 (f i)) (grp.inv (r1 (g (f i))))) := (hg (f i)).choose_spec
    have hmul : H (grp.mul (r1 i) (grp.inv (r1 (g (f i))))) := by
      have heq : grp.mul (grp.mul (r1 i) (grp.inv (r2 (f i))))
          (grp.mul (r2 (f i)) (grp.inv (r1 (g (f i))))) =
          grp.mul (r1 i) (grp.inv (r1 (g (f i)))) := by
        rw [grp.mul_assoc, ← grp.mul_assoc (grp.inv (r2 (f i))), inv_mul, grp.one_mul]
      rw [← heq]
      exact hH.mul_mem h1' h2'
    exact (hr1inj i (g (f i)) hmul).symm
  have hgf : ∀ j : Fin k₂, f (g j) = j := by
    intro j
    have h1' : H (grp.mul (r2 j) (grp.inv (r1 (g j)))) := (hg j).choose_spec
    have h2' : H (grp.mul (r1 (g j)) (grp.inv (r2 (f (g j))))) := (hf (g j)).choose_spec
    have hmul : H (grp.mul (r2 j) (grp.inv (r2 (f (g j))))) := by
      have heq : grp.mul (grp.mul (r2 j) (grp.inv (r1 (g j))))
          (grp.mul (r1 (g j)) (grp.inv (r2 (f (g j))))) =
          grp.mul (r2 j) (grp.inv (r2 (f (g j)))) := by
        rw [grp.mul_assoc, ← grp.mul_assoc (grp.inv (r1 (g j))), inv_mul, grp.one_mul]
      rw [← heq]
      exact hH.mul_mem h1' h2'
    exact (hr2inj j (f (g j)) hmul).symm
  have e : Fin k₁ ≃ Fin k₂ := ⟨f, g, hfg, hgf⟩
  simpa using Fintype.card_congr e

private lemma hasIndex_mul {G : Type} (grp : CommGrp G) {S T H : G → Prop}
    (hS : IsSubgrp grp S) (hT : IsSubgrp grp T) (hH : IsSubgrp grp H)
    (hTS : ∀ x, T x → S x) (hHT : ∀ x, H x → T x)
    {a b : Nat} (h1 : HasIndex grp S T a) (h2 : HasIndex grp T H b) :
    HasIndex grp S H (a * b) := by
  rcases h1 with ⟨r1, hr1S, hr1cov, hr1inj⟩
  rcases h2 with ⟨r2, hr2T, hr2cov, hr2inj⟩
  let e : Fin (a * b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  refine ⟨fun idx => grp.mul (r1 (e idx).1) (r2 (e idx).2), ?_, ?_, ?_⟩
  · intro idx
    exact hS.mul_mem (hr1S _) (hTS _ (hr2T _))
  · intro x hx
    obtain ⟨i, hi⟩ := hr1cov x hx
    obtain ⟨j, hj⟩ := hr2cov (grp.mul x (grp.inv (r1 i))) hi
    refine ⟨e.symm (i, j), ?_⟩
    simp only [Equiv.apply_symm_apply]
    have heq : grp.mul x (grp.inv (grp.mul (r1 i) (r2 j))) =
        grp.mul (grp.mul x (grp.inv (r1 i))) (grp.inv (r2 j)) := by
      rw [inv_mul_eq, grp.mul_assoc]
    rw [heq]
    exact hj
  · intro idx₁ idx₂ hmem
    have hTmem : T (grp.mul (r1 (e idx₁).1) (grp.inv (r1 (e idx₂).1))) := by
      have hH_T := hHT _ hmem
      have h2 := hT.mul_mem (hr2T (e idx₂).2) (hT.inv_mem (hr2T (e idx₁).2))
      have heq : grp.mul (grp.mul (grp.mul (r1 (e idx₁).1) (r2 (e idx₁).2))
            (grp.inv (grp.mul (r1 (e idx₂).1) (r2 (e idx₂).2))))
          (grp.mul (r2 (e idx₂).2) (grp.inv (r2 (e idx₁).2))) =
          grp.mul (r1 (e idx₁).1) (grp.inv (r1 (e idx₂).1)) := by
        rw [inv_mul_eq]
        have hmul4 : ∀ x y z w : G, grp.mul (grp.mul x y) (grp.mul z w) =
            grp.mul (grp.mul x z) (grp.mul y w) := fun x y z w => by
          rw [grp.mul_assoc, ← grp.mul_assoc y, grp.mul_comm y z, grp.mul_assoc z, ← grp.mul_assoc]
        rw [hmul4 (r1 (e idx₁).1), grp.mul_assoc,
          grp.mul_comm (grp.mul (r2 (e idx₁).2) (grp.inv (r2 (e idx₂).2))),
          grp.mul_comm (r2 (e idx₁).2) (grp.inv (r2 (e idx₂).2)),
          hmul4 (r2 (e idx₂).2), grp.mul_inv, inv_mul, grp.one_mul, mul_one]
      rw [← heq]
      exact hT.mul_mem hH_T h2
    have hfst : (e idx₁).1 = (e idx₂).1 := hr1inj _ _ hTmem
    have hsnd : (e idx₁).2 = (e idx₂).2 := by
      apply hr2inj
      have heq : grp.mul (grp.mul (r1 (e idx₁).1) (r2 (e idx₁).2))
          (grp.inv (grp.mul (r1 (e idx₂).1) (r2 (e idx₂).2))) =
          grp.mul (r2 (e idx₁).2) (grp.inv (r2 (e idx₂).2)) := by
        rw [hfst, inv_mul_eq]
        calc
          grp.mul (grp.mul (r1 (e idx₂).1) (r2 (e idx₁).2))
              (grp.mul (grp.inv (r1 (e idx₂).1)) (grp.inv (r2 (e idx₂).2)))
              = grp.mul (grp.mul (r1 (e idx₂).1) (grp.inv (r1 (e idx₂).1)))
                  (grp.mul (r2 (e idx₁).2) (grp.inv (r2 (e idx₂).2))) := by
                rw [grp.mul_assoc, ← grp.mul_assoc (r2 (e idx₁).2), grp.mul_comm (r2 (e idx₁).2),
                  grp.mul_assoc, ← grp.mul_assoc]
          _ = grp.mul (r2 (e idx₁).2) (grp.inv (r2 (e idx₂).2)) := by
                rw [grp.mul_inv, grp.one_mul]
      rw [← heq]; exact hmem
    exact e.injective (Prod.ext hfst hsnd)

private lemma hasIndex_transfer {G₁ G₂ : Type} (grp₁ : CommGrp G₁) (grp₂ : CommGrp G₂)
    (f : G₁ → G₂) (hf_mul : ∀ a b, f (grp₁.mul a b) = grp₂.mul (f a) (f b))
    {S₁ H₁ : G₁ → Prop} {S₂ H₂ : G₂ → Prop}
    (hf_S : ∀ x, S₁ x → S₂ (f x))
    (hf_surj : ∀ y, S₂ y → ∃ x, S₁ x ∧ H₂ (grp₂.mul y (grp₂.inv (f x))))
    (hf_ker : ∀ x, S₁ x → (H₂ (f x) ↔ H₁ x))
    (hS₁ : IsSubgrp grp₁ S₁) (hH₂ : IsSubgrp grp₂ H₂)
    {k : Nat} (hk : HasIndex grp₁ S₁ H₁ k) :
    HasIndex grp₂ S₂ H₂ k := by
  have hf_one : f grp₁.one = grp₂.one := by
    apply mul_left_cancel grp₂ (a := f grp₁.one)
    rw [← hf_mul, grp₁.one_mul, mul_one]
  have hf_inv : ∀ a, f (grp₁.inv a) = grp₂.inv (f a) := fun a => by
    apply inv_unique grp₂
    rw [← hf_mul, grp₁.mul_inv, hf_one]
  rcases hk with ⟨reps, hS, hcov, hinj⟩
  refine ⟨fun i => f (reps i), fun i => hf_S _ (hS i), ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hxS, hxy⟩ := hf_surj y hy
    obtain ⟨i, hi⟩ := hcov x hxS
    refine ⟨i, ?_⟩
    have hfx : H₂ (grp₂.mul (f x) (grp₂.inv (f (reps i)))) := by
      rw [← hf_inv, ← hf_mul]
      exact (hf_ker _ (hS₁.mul_mem hxS (hS₁.inv_mem (hS i)))).mpr hi
    have heq : grp₂.mul (grp₂.mul y (grp₂.inv (f x))) (grp₂.mul (f x) (grp₂.inv (f (reps i)))) =
        grp₂.mul y (grp₂.inv (f (reps i))) := by
      rw [grp₂.mul_assoc, ← grp₂.mul_assoc (grp₂.inv (f x)), inv_mul, grp₂.one_mul]
    rw [← heq]
    exact hH₂.mul_mem hxy hfx
  · intro i j hij
    apply hinj
    rw [← hf_ker _ (hS₁.mul_mem (hS i) (hS₁.inv_mem (hS j))), hf_mul, hf_inv]
    exact hij

private lemma hasIndex_fin_eq_card {n : Nat} (grp : CommGrp (Fin n)) (S : Fin n → Prop)
    [DecidablePred S] :
    HasIndex grp S (fun x => x = grp.one) (Finset.univ.filter S).card := by
  let e : Fin (Finset.univ.filter S).card ≃ {x : Fin n // x ∈ Finset.univ.filter S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (Finset.univ.filter S))).symm
  refine ⟨fun i => (e i).1, ?_, ?_, ?_⟩
  · intro i
    exact (Finset.mem_filter.mp (e i).2).2
  · intro x hx
    have hmem : x ∈ Finset.univ.filter S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    refine ⟨e.symm ⟨x, hmem⟩, ?_⟩
    simp [grp.mul_inv]
  · intro i j hij
    have heq : (e i).1 = (e j).1 := (mul_inv_eq_one_iff grp _ _).mp hij
    exact e.injective (Subtype.ext heq)

private lemma isSubgrp_isFixed {G : Type} (grp : CommGrp G) (σ : GrpInvolution grp) :
    IsSubgrp grp (isFixed σ) :=
  ⟨act_one σ, fun ha hb => by change σ.act _ = _; rw [σ.act_mul, ha, hb],
   fun ha => by change σ.act _ = _; rw [act_inv, ha]⟩

private lemma part3a (E M P I : Type) (hL : Nat) (S : QuadraticIdealSystem E M P I hL)
    (h1 r k : Nat)
    (hh1 : HasIndex S.grpE (isCocycle S.grpE S.σE) (isCoboundary S.grpE S.σE) h1)
    (hr : HasIndex S.grpI (isFixed S.σI) (isBasePrincipal S) r)
    (hk : HasIndex S.grpE (isUnitFieldNorm S) (isNorm S.grpE S.σE) k) :
    fixedCount S.σC * h1 = r * k := by
  classical
  -- Subgroup helpers
  have hFixI : IsSubgrp S.grpI (isFixed S.σI) := isSubgrp_isFixed S.grpI S.σI
  have hFixP : IsSubgrp S.grpP (isFixed S.σP) := isSubgrp_isFixed S.grpP S.σP
  have hFixE : IsSubgrp S.grpE (isFixed S.σE) := isSubgrp_isFixed S.grpE S.σE
  have hFixC : IsSubgrp S.grpC (isFixed S.σC) := isSubgrp_isFixed S.grpC S.σC
  have hFixM : IsSubgrp S.grpM (isFixed S.σM) := isSubgrp_isFixed S.grpM S.σM
  have hCocE : IsSubgrp S.grpE (isCocycle S.grpE S.σE) :=
    ⟨by simp [isCocycle, act_one, S.grpE.one_mul],
     fun {a b} ha hb => by
       simp only [isCocycle] at ha hb ⊢
       rw [S.σE.act_mul]
       calc
         S.grpE.mul (S.grpE.mul a b) (S.grpE.mul (S.σE.act a) (S.σE.act b))
             = S.grpE.mul (S.grpE.mul a (S.σE.act a)) (S.grpE.mul b (S.σE.act b)) := by
               rw [S.grpE.mul_assoc, ← S.grpE.mul_assoc b, S.grpE.mul_comm b, S.grpE.mul_assoc,
                 ← S.grpE.mul_assoc]
         _ = S.grpE.one := by rw [ha, hb, S.grpE.one_mul],
     fun {a} ha => by
       simp only [isCocycle] at ha ⊢
       rw [act_inv, ← inv_mul_eq, ha, inv_one]⟩
  have hCobE : IsSubgrp S.grpE (isCoboundary S.grpE S.σE) :=
    ⟨⟨S.grpE.one, by rw [act_one, inv_one, S.grpE.one_mul]⟩,
     fun {a b} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨S.grpE.mul u v, by
       rw [hu, hv, S.σE.act_mul, inv_mul_eq]
       rw [S.grpE.mul_assoc, ← S.grpE.mul_assoc (S.grpE.inv (S.σE.act u)),
         S.grpE.mul_comm (S.grpE.inv (S.σE.act u)) v, S.grpE.mul_assoc, ← S.grpE.mul_assoc]⟩,
     fun {a} ⟨u, hu⟩ => ⟨S.grpE.inv u, by
       rw [hu, act_inv, inv_mul_eq, inv_inv]⟩⟩
  have hNormE : IsSubgrp S.grpE (isNorm S.grpE S.σE) :=
    ⟨⟨S.grpE.one, by rw [act_one, S.grpE.one_mul]⟩,
     fun {a b} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨S.grpE.mul u v, by
       rw [hu, hv, S.σE.act_mul]
       rw [S.grpE.mul_assoc, ← S.grpE.mul_assoc (S.σE.act u),
         S.grpE.mul_comm (S.σE.act u) v, S.grpE.mul_assoc, ← S.grpE.mul_assoc]⟩,
     fun {a} ⟨u, hu⟩ => ⟨S.grpE.inv u, by rw [hu, act_inv, inv_mul_eq]⟩⟩
  have hUFN : IsSubgrp S.grpE (isUnitFieldNorm S) :=
    ⟨⟨hFixE.one_mem, ⟨S.grpM.one, by
        have hιE1 : S.ιE S.grpE.one = S.grpM.one := by
          apply mul_left_cancel S.grpM (a := S.ιE S.grpE.one)
          rw [← S.ιE_mul, S.grpE.one_mul, mul_one]
        rw [hιE1, act_one, S.grpM.one_mul]⟩⟩,
     fun {a b} ⟨ha1, x, hx⟩ ⟨hb1, y, hy⟩ => ⟨hFixE.mul_mem ha1 hb1, ⟨S.grpM.mul x y, by
       rw [S.ιE_mul, hx, hy, S.σM.act_mul]
       rw [S.grpM.mul_assoc, ← S.grpM.mul_assoc (S.σM.act x),
         S.grpM.mul_comm (S.σM.act x) y, S.grpM.mul_assoc, ← S.grpM.mul_assoc]⟩⟩,
     fun {a} ⟨ha1, x, hx⟩ => ⟨hFixE.inv_mem ha1, ⟨S.grpM.inv x, by
       have hιE1 : S.ιE S.grpE.one = S.grpM.one := by
         apply mul_left_cancel S.grpM (a := S.ιE S.grpE.one)
         rw [← S.ιE_mul, S.grpE.one_mul, mul_one]
       have hιEinv : S.ιE (S.grpE.inv a) = S.grpM.inv (S.ιE a) := by
         apply inv_unique S.grpM; rw [← S.ιE_mul, S.grpE.mul_inv, hιE1]
       rw [hιEinv, hx, act_inv, inv_mul_eq]⟩⟩⟩
  -- Helper hom properties for ιE, πP, ιP, πC
  have hιE1 : S.ιE S.grpE.one = S.grpM.one := by
    apply mul_left_cancel S.grpM (a := S.ιE S.grpE.one)
    rw [← S.ιE_mul, S.grpE.one_mul, mul_one]
  have hιEinv : ∀ u, S.ιE (S.grpE.inv u) = S.grpM.inv (S.ιE u) := fun u => by
    apply inv_unique S.grpM; rw [← S.ιE_mul, S.grpE.mul_inv, hιE1]
  have hπP1 : S.πP S.grpM.one = S.grpP.one := by
    apply mul_left_cancel S.grpP (a := S.πP S.grpM.one)
    rw [← S.πP_mul, S.grpM.one_mul, mul_one]
  have hπPinv : ∀ x, S.πP (S.grpM.inv x) = S.grpP.inv (S.πP x) := fun x => by
    apply inv_unique S.grpP; rw [← S.πP_mul, S.grpM.mul_inv, hπP1]
  have hιP1 : S.ιP S.grpP.one = S.grpI.one := by
    apply mul_left_cancel S.grpI (a := S.ιP S.grpP.one)
    rw [← S.ιP_mul, S.grpP.one_mul, mul_one]
  have hιPinv : ∀ p, S.ιP (S.grpP.inv p) = S.grpI.inv (S.ιP p) := fun p => by
    apply inv_unique S.grpI; rw [← S.ιP_mul, S.grpP.mul_inv, hιP1]
  have hπC1 : S.πC S.grpI.one = S.grpC.one := by
    apply mul_left_cancel S.grpC (a := S.πC S.grpI.one)
    rw [← S.πC_mul, S.grpI.one_mul, mul_one]
  have hπCinv : ∀ a, S.πC (S.grpI.inv a) = S.grpC.inv (S.πC a) := fun a => by
    apply inv_unique S.grpC; rw [← S.πC_mul, S.grpI.mul_inv, hπC1]
  -- Define imIG (image of I^G in C^G) and prinIG (image of P^G in I^G)
  let imIG : Fin hL → Prop := fun c => ∃ a : I, isFixed S.σI a ∧ S.πC a = c
  let prinIG : I → Prop := fun a => ∃ p : P, isFixed S.σP p ∧ a = S.ιP p
  have himIG : IsSubgrp S.grpC imIG :=
    ⟨⟨S.grpI.one, hFixI.one_mem, hπC1⟩,
     fun ⟨a, ha, hac⟩ ⟨b, hb, hbc⟩ => ⟨S.grpI.mul a b, hFixI.mul_mem ha hb, by rw [S.πC_mul, hac, hbc]⟩,
     fun ⟨a, ha, hac⟩ => ⟨S.grpI.inv a, hFixI.inv_mem ha, by rw [hπCinv, hac]⟩⟩
  have hprinIG : IsSubgrp S.grpI prinIG :=
    ⟨⟨S.grpP.one, hFixP.one_mem, hιP1.symm⟩,
     fun ⟨p, hp, hpa⟩ ⟨q, hq, hqb⟩ => ⟨S.grpP.mul p q, hFixP.mul_mem hp hq, by rw [hpa, hqb, S.ιP_mul]⟩,
     fun ⟨p, hp, hpa⟩ => ⟨S.grpP.inv p, hFixP.inv_mem hp, by rw [hpa, hιPinv]⟩⟩
  have hbaseP : IsSubgrp S.grpI (isBasePrincipal S) :=
    ⟨⟨S.grpM.one, hFixM.one_mem, by rw [hπP1, hιP1]⟩,
     fun ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩ => ⟨S.grpM.mul x y, hFixM.mul_mem hx hy, by
       rw [hxa, hyb, S.πP_mul, S.ιP_mul]⟩,
     fun ⟨x, hx, hxa⟩ => ⟨S.grpM.inv x, hFixM.inv_mem hx, by rw [hxa, hπPinv, hιPinv]⟩⟩
  -- Step 1: [prinIG : isBasePrincipal S] = h1 (via coboundary map P^G → Z¹(G, E) / B¹(G, E))
  have hstep1 : HasIndex S.grpI prinIG (isBasePrincipal S) h1 := by
    -- Transfer from HasIndex grpE Z¹ B¹ h1 using Hilbert 90!
    -- For each u ∈ Z¹(G, E), ιE u ∈ Z¹(G, M) = B¹(G, M), so ιE u = m * σ(m)⁻¹.
    -- Then πP m ∈ P^G and ιP (πP m) ∈ prinIG!
    have hex_m : ∀ u : E, isCocycle S.grpE S.σE u →
        ∃ m : M, S.ιE u = S.grpM.mul m (S.grpM.inv (S.σM.act m)) := by
      intro u hu
      apply S.h90 (S.ιE u)
      show S.grpM.mul (S.ιE u) (S.σM.act (S.ιE u)) = S.grpM.one
      rw [← S.ιE_eqv, ← S.ιE_mul, hu, hιE1]
    rcases hh1 with ⟨repsE, hrepsCoc, hrepsCov, hrepsInj⟩
    let repsM : Fin h1 → M := fun i => (hex_m (repsE i) (hrepsCoc i)).choose
    have hrepsM : ∀ i, S.ιE (repsE i) = S.grpM.mul (repsM i) (S.grpM.inv (S.σM.act (repsM i))) :=
      fun i => (hex_m (repsE i) (hrepsCoc i)).choose_spec
    refine ⟨fun i => S.ιP (S.πP (repsM i)), ?_, ?_, ?_⟩
    · intro i
      refine ⟨S.πP (repsM i), ?_, rfl⟩
      show S.σP.act (S.πP (repsM i)) = S.πP (repsM i)
      rw [← S.πP_eqv]
      have h1' : S.πP (S.ιE (repsE i)) = S.grpP.one := (S.exact_EM _).mpr ⟨repsE i, rfl⟩
      rw [hrepsM i, S.πP_mul, hπPinv] at h1'
      exact ((mul_inv_eq_one_iff S.grpP _ _).mp h1').symm
    · intro a ⟨p, hp, hpa⟩
      subst hpa
      obtain ⟨m, rfl⟩ := S.πP_surj p
      have hcocM : S.πP (S.grpM.mul m (S.grpM.inv (S.σM.act m))) = S.grpP.one := by
        rw [S.πP_mul, hπPinv, S.πP_eqv, hp, S.grpP.mul_inv]
      obtain ⟨u, hu⟩ := (S.exact_EM _).mp hcocM
      have huCoc : isCocycle S.grpE S.σE u := by
        apply S.ιE_inj
        rw [S.ιE_mul, S.ιE_eqv, hu, hιE1, S.σM.act_mul, act_inv, S.σM.act_invol]
        calc
          S.grpM.mul (S.grpM.mul m (S.grpM.inv (S.σM.act m))) (S.grpM.mul (S.σM.act m) (S.grpM.inv m))
              = S.grpM.mul (S.grpM.mul m (S.grpM.inv m))
                  (S.grpM.mul (S.grpM.inv (S.σM.act m)) (S.σM.act m)) := by
                have hmul4M : ∀ x y z w : M, S.grpM.mul (S.grpM.mul x y) (S.grpM.mul z w) =
                    S.grpM.mul (S.grpM.mul x z) (S.grpM.mul y w) := fun x y z w => by
                  rw [S.grpM.mul_assoc, ← S.grpM.mul_assoc y, S.grpM.mul_comm y z,
                    S.grpM.mul_assoc z, ← S.grpM.mul_assoc]
                rw [S.grpM.mul_comm (S.σM.act m) (S.grpM.inv m), hmul4M]
          _ = S.grpM.one := by rw [S.grpM.mul_inv, inv_mul, S.grpM.one_mul]
      obtain ⟨i, ⟨v, hv⟩⟩ := hrepsCov u huCoc
      refine ⟨i, ⟨S.grpM.mul (S.grpM.mul m (S.grpM.inv (repsM i))) (S.grpM.inv (S.ιE v)), ?_, ?_⟩⟩
      · show S.σM.act _ = _
        have hrel : S.grpM.mul (S.grpM.mul m (S.grpM.inv (repsM i))) (S.grpM.inv (S.ιE v)) =
            S.σM.act (S.grpM.mul (S.grpM.mul m (S.grpM.inv (repsM i))) (S.grpM.inv (S.ιE v))) := by
          apply (mul_inv_eq_one_iff S.grpM _ _).mp
          rw [S.σM.act_mul, S.σM.act_mul, act_inv, act_inv, inv_mul_eq, inv_mul_eq, inv_inv, inv_inv]
          have hιv : S.grpM.mul (S.ιE u) (S.grpM.inv (S.ιE (repsE i))) =
              S.grpM.mul (S.ιE v) (S.grpM.inv (S.σM.act (S.ιE v))) := by
            rw [← hιEinv, ← S.ιE_mul, hv, S.ιE_mul, hιEinv, S.ιE_eqv]
          rw [hu, hrepsM i] at hιv
          -- Simplify hιv!
          have hinv_eq : S.grpM.mul (S.grpM.mul m (S.grpM.inv (S.σM.act m)))
              (S.grpM.inv (S.grpM.mul (repsM i) (S.grpM.inv (S.σM.act (repsM i))))) =
              S.grpM.mul (S.grpM.mul m (S.grpM.inv (repsM i)))
                (S.grpM.mul (S.grpM.inv (S.σM.act m)) (S.σM.act (repsM i))) := by
            rw [inv_mul_eq, inv_inv]
            rw [S.grpM.mul_assoc, ← S.grpM.mul_assoc (S.grpM.inv (S.σM.act m)),
              S.grpM.mul_comm (S.grpM.inv (S.σM.act m)), S.grpM.mul_assoc, ← S.grpM.mul_assoc]
          rw [hinv_eq] at hιv
          -- Now LHS = (m * (repsM i)⁻¹ * (ιE v)⁻¹) * ((σ m)⁻¹ * σ (repsM i) * σ (ιE v))
          -- = ((m * (repsM i)⁻¹) * ((σ m)⁻¹ * σ (repsM i))) * ((ιE v)⁻¹ * σ (ιE v))
          -- = (ιE v * (σ (ιE v))⁻¹) * ((ιE v)⁻¹ * σ (ιE v)) = 1!
          calc
            S.grpM.mul (S.grpM.mul (S.grpM.mul m (S.grpM.inv (repsM i))) (S.grpM.inv (S.ιE v)))
                (S.grpM.mul (S.grpM.mul (S.grpM.inv (S.σM.act m)) (S.σM.act (repsM i))) (S.σM.act (S.ιE v)))
                = S.grpM.mul
                    (S.grpM.mul (S.grpM.mul m (S.grpM.inv (repsM i)))
                      (S.grpM.mul (S.grpM.inv (S.σM.act m)) (S.σM.act (repsM i))))
                    (S.grpM.mul (S.grpM.inv (S.ιE v)) (S.σM.act (S.ιE v))) := by
                  have hmul4M : ∀ x y z w : M, S.grpM.mul (S.grpM.mul x y) (S.grpM.mul z w) =
                      S.grpM.mul (S.grpM.mul x z) (S.grpM.mul y w) := fun x y z w => by
                    rw [S.grpM.mul_assoc, ← S.grpM.mul_assoc y, S.grpM.mul_comm y z,
                      S.grpM.mul_assoc z, ← S.grpM.mul_assoc]
                  exact hmul4M _ _ _ _
            _ = S.grpM.mul (S.grpM.mul (S.ιE v) (S.grpM.inv (S.σM.act (S.ιE v))))
                    (S.grpM.mul (S.grpM.inv (S.ιE v)) (S.σM.act (S.ιE v))) := by rw [hιv]
            _ = S.grpM.mul (S.grpM.mul (S.ιE v) (S.grpM.inv (S.ιE v)))
                    (S.grpM.mul (S.grpM.inv (S.σM.act (S.ιE v))) (S.σM.act (S.ιE v))) := by
                  rw [S.grpM.mul_assoc, ← S.grpM.mul_assoc (S.grpM.inv (S.σM.act (S.ιE v))),
                    S.grpM.mul_comm (S.grpM.inv (S.σM.act (S.ιE v))), S.grpM.mul_assoc,
                    ← S.grpM.mul_assoc]
            _ = S.grpM.one := by rw [S.grpM.mul_inv, inv_mul, S.grpM.one_mul]
        exact hrel.symm
      · rw [S.πP_mul, S.πP_mul, hπPinv, hπPinv, (S.exact_EM _).mpr ⟨v, rfl⟩, inv_one,
          mul_one, S.ιP_mul, hιPinv]
    · intro i j ⟨m, hmFix, hmEq⟩
      apply hrepsInj
      have hPeq : S.πP (S.grpM.mul (repsM i) (S.grpM.inv (repsM j))) = S.πP m := by
        apply S.ιP_inj
        rw [S.πP_mul, hπPinv, S.ιP_mul, hιPinv, hmEq]
      have hker : S.πP (S.grpM.mul (S.grpM.mul (repsM i) (S.grpM.inv (repsM j))) (S.grpM.inv m)) =
          S.grpP.one := by
        rw [S.πP_mul, hπPinv, hPeq, S.grpP.mul_inv]
      obtain ⟨v, hv⟩ := (S.exact_EM _).mp hker
      refine ⟨v, ?_⟩
      apply S.ιE_inj
      rw [S.ιE_mul, hιEinv, S.ιE_mul, hιEinv, S.ιE_eqv, hv, hrepsM i, hrepsM j]
      rw [S.σM.act_mul, S.σM.act_mul, act_inv, act_inv, hmFix,
        inv_mul_eq, inv_mul_eq, inv_mul_eq, inv_inv, inv_inv]
      -- Both sides equal repsM i * (repsM j)⁻¹ * (σ (repsM i))⁻¹ * σ (repsM j)
      calc
        S.grpM.mul (S.grpM.mul (repsM i) (S.grpM.inv (S.σM.act (repsM i))))
            (S.grpM.mul (S.grpM.inv (repsM j)) (S.σM.act (repsM j)))
            = S.grpM.mul (S.grpM.mul (repsM i) (S.grpM.inv (repsM j)))
                (S.grpM.mul (S.grpM.inv (S.σM.act (repsM i))) (S.σM.act (repsM j))) := by
              rw [S.grpM.mul_assoc, ← S.grpM.mul_assoc (S.grpM.inv (S.σM.act (repsM i))),
                S.grpM.mul_comm (S.grpM.inv (S.σM.act (repsM i))), S.grpM.mul_assoc,
                ← S.grpM.mul_assoc]
        _ = S.grpM.mul
              (S.grpM.mul (S.grpM.mul (repsM i) (S.grpM.inv (repsM j)))
                (S.grpM.mul (S.grpM.inv (S.σM.act (repsM i))) (S.σM.act (repsM j))))
              (S.grpM.mul (S.grpM.inv m) m) := by rw [inv_mul, mul_one]
        _ = S.grpM.mul (S.grpM.mul (S.grpM.mul (repsM i) (S.grpM.inv (repsM j))) (S.grpM.inv m))
              (S.grpM.mul (S.grpM.mul (S.grpM.inv (S.σM.act (repsM i))) (S.σM.act (repsM j))) m) := by
              have hmul4M : ∀ x y z w : M, S.grpM.mul (S.grpM.mul x y) (S.grpM.mul z w) =
                  S.grpM.mul (S.grpM.mul x z) (S.grpM.mul y w) := fun x y z w => by
                rw [S.grpM.mul_assoc, ← S.grpM.mul_assoc y, S.grpM.mul_comm y z,
                  S.grpM.mul_assoc z, ← S.grpM.mul_assoc]
              exact hmul4M _ _ _ _
  -- Step 2: [C^G : imIG] = k (via coboundary map C^G → (E^G ∩ N(M)) / N(E))
  have hstep2 : HasIndex S.grpC (isFixed S.σC) imIG k := by
    -- For each u ∈ E^G ∩ N(M), ιE u = m * σ m. Then πP m ∈ Z¹(G, P), so ιP (πP m) ∈ Z¹(G, I) = B¹(G, I),
    -- so ιP (πP m) = a * σ(a)⁻¹. Then πC a ∈ C^G!
    have hex_a : ∀ u : E, isUnitFieldNorm S u →
        ∃ (m : M) (a : I), S.ιE u = S.grpM.mul m (S.σM.act m) ∧
          S.ιP (S.πP m) = S.grpI.mul a (S.grpI.inv (S.σI.act a)) := by
      rintro u ⟨_, m, hm⟩
      have hcocI : isCocycle S.grpI S.σI (S.ιP (S.πP m)) := by
        show S.grpI.mul (S.ιP (S.πP m)) (S.σI.act (S.ιP (S.πP m))) = S.grpI.one
        rw [← S.ιP_eqv, ← S.πP_eqv, ← S.ιP_mul, ← S.πP_mul, ← hm,
          (S.exact_EM _).mpr ⟨u, rfl⟩, hιP1]
      obtain ⟨a, ha⟩ := S.h1I _ hcocI
      exact ⟨m, a, hm, ha⟩
    rcases hk with ⟨repsE, hrepsU, hrepsCov, hrepsInj⟩
    let repsM : Fin k → M := fun i => (hex_a (repsE i) (hrepsU i)).choose
    let repsI : Fin k → I := fun i => (hex_a (repsE i) (hrepsU i)).choose_spec.choose
    have hrepsSpec : ∀ i,
        S.ιE (repsE i) = S.grpM.mul (repsM i) (S.σM.act (repsM i)) ∧
        S.ιP (S.πP (repsM i)) = S.grpI.mul (repsI i) (S.grpI.inv (S.σI.act (repsI i))) :=
      fun i => (hex_a (repsE i) (hrepsU i)).choose_spec.choose_spec
    refine ⟨fun i => S.πC (repsI i), ?_, ?_, ?_⟩
    · intro i
      show S.σC.act (S.πC (repsI i)) = S.πC (repsI i)
      rw [← S.πC_eqv]
      have h1' : S.πC (S.ιP (S.πP (repsM i))) = S.grpC.one := (S.exact_PI _).mpr ⟨_, rfl⟩
      rw [(hrepsSpec i).2, S.πC_mul, hπCinv] at h1'
      exact ((mul_inv_eq_one_iff S.grpC _ _).mp h1').symm
    · intro c hc
      obtain ⟨a, rfl⟩ := S.πC_surj c
      have hkerC : S.πC (S.grpI.mul a (S.grpI.inv (S.σI.act a))) = S.grpC.one := by
        rw [S.πC_mul, hπCinv, S.πC_eqv, hc, S.grpC.mul_inv]
      obtain ⟨p, hp⟩ := (S.exact_PI _).mp hkerC
      obtain ⟨m, rfl⟩ := S.πP_surj p
      have hkerP : S.πP (S.grpM.mul m (S.σM.act m)) = S.grpP.one := by
        apply S.ιP_inj
        rw [S.πP_mul, S.πP_eqv, S.ιP_mul, S.ιP_eqv, hp, hιP1, S.σI.act_mul, act_inv, S.σI.act_invol]
        calc
          S.grpI.mul (S.grpI.mul a (S.grpI.inv (S.σI.act a))) (S.grpI.mul (S.σI.act a) (S.grpI.inv a))
              = S.grpI.mul (S.grpI.mul a (S.grpI.inv a))
                  (S.grpI.mul (S.grpI.inv (S.σI.act a)) (S.σI.act a)) := by
                have hmul4I : ∀ x y z w : I, S.grpI.mul (S.grpI.mul x y) (S.grpI.mul z w) =
                    S.grpI.mul (S.grpI.mul x z) (S.grpI.mul y w) := fun x y z w => by
                  rw [S.grpI.mul_assoc, ← S.grpI.mul_assoc y, S.grpI.mul_comm y z,
                    S.grpI.mul_assoc z, ← S.grpI.mul_assoc]
                rw [S.grpI.mul_comm (S.σI.act a) (S.grpI.inv a), hmul4I]
          _ = S.grpI.one := by rw [S.grpI.mul_inv, inv_mul, S.grpI.one_mul]
      obtain ⟨u, hu⟩ := (S.exact_EM _).mp hkerP
      have huU : isUnitFieldNorm S u := by
        refine ⟨?_, ⟨m, hu⟩⟩
        apply S.ιE_inj
        rw [S.ιE_eqv, hu, S.σM.act_mul, S.σM.act_invol, S.grpM.mul_comm]
      obtain ⟨i, ⟨v, hv⟩⟩ := hrepsCov u huU
      -- Now m * (repsM i)⁻¹ * (ιE v)⁻¹ has norm 1 in M, so by H90 it is n * σ(n)⁻¹!
      -- Then a * (repsI i)⁻¹ * (ιP (πP n))⁻¹ is in I^G and maps to πC a * (πC (repsI i))⁻¹!
      have hcocM : isCocycle S.grpM S.σM
          (S.grpM.mul (S.grpM.mul m (S.grpM.inv (repsM i))) (S.grpM.inv (S.ιE v))) := by
        show S.grpM.mul _ (S.σM.act _) = S.grpM.one
        rw [S.σM.act_mul, S.σM.act_mul, act_inv, act_inv]
        have hrel : S.grpM.mul (S.grpM.mul m (S.σM.act m))
            (S.grpM.inv (S.grpM.mul (repsM i) (S.σM.act (repsM i)))) =
            S.grpM.mul (S.ιE v) (S.σM.act (S.ιE v)) := by
          rw [← hu, ← (hrepsSpec i).1, ← hιEinv, ← S.ιE_mul, hv, S.ιE_mul, S.ιE_eqv]
        rw [inv_mul_eq] at hrel
        calc
          S.grpM.mul (S.grpM.mul (S.grpM.mul m (S.grpM.inv (repsM i))) (S.grpM.inv (S.ιE v)))
              (S.grpM.mul (S.grpM.mul (S.σM.act m) (S.grpM.inv (S.σM.act (repsM i))))
                (S.grpM.inv (S.σM.act (S.ιE v))))
              = S.grpM.mul
                  (S.grpM.mul (S.grpM.mul m (S.σM.act m))
                    (S.grpM.mul (S.grpM.inv (repsM i)) (S.grpM.inv (S.σM.act (repsM i)))))
                  (S.grpM.inv (S.grpM.mul (S.ιE v) (S.σM.act (S.ιE v)))) := by
                rw [inv_mul_eq]
                have hmul4M : ∀ x y z w : M, S.grpM.mul (S.grpM.mul x y) (S.grpM.mul z w) =
                    S.grpM.mul (S.grpM.mul x z) (S.grpM.mul y w) := fun x y z w => by
                  rw [S.grpM.mul_assoc, ← S.grpM.mul_assoc y, S.grpM.mul_comm y z,
                    S.grpM.mul_assoc z, ← S.grpM.mul_assoc]
                rw [hmul4M, hmul4M m]
          _ = S.grpM.one := by rw [hrel, S.grpM.mul_inv]
      obtain ⟨n, hn⟩ := S.h90 _ hcocM
      refine ⟨i, ⟨S.grpI.mul (S.grpI.mul a (S.grpI.inv (repsI i))) (S.grpI.inv (S.ιP (S.πP n))), ?_, ?_⟩⟩
      · show S.σI.act _ = _
        have hPeq : S.ιP (S.πP (S.grpM.mul m (S.grpM.inv (repsM i)))) =
            S.ιP (S.πP (S.grpM.mul n (S.grpM.inv (S.σM.act n)))) := by
          have h1' : S.πP (S.grpM.mul (S.grpM.mul m (S.grpM.inv (repsM i))) (S.grpM.inv (S.ιE v))) =
              S.πP (S.grpM.mul m (S.grpM.inv (repsM i))) := by
            rw [S.πP_mul, hπPinv, (S.exact_EM _).mpr ⟨v, rfl⟩, inv_one, mul_one]
          rw [← h1', hn]
        rw [S.πP_mul, hπPinv, S.ιP_mul, hιPinv, hp, (hrepsSpec i).2,
          S.πP_mul, hπPinv, S.πP_eqv, S.ιP_mul, hιPinv, S.ιP_eqv] at hPeq
        symm
        apply (mul_inv_eq_one_iff S.grpI _ _).mp
        rw [S.σI.act_mul, S.σI.act_mul, act_inv, act_inv,
          inv_mul_eq, inv_mul_eq, inv_inv, inv_inv]
        have hLHS_eq : S.grpI.mul (S.grpI.mul (S.grpI.mul a (S.grpI.inv (repsI i)))
              (S.grpI.inv (S.ιP (S.πP n))))
            (S.grpI.mul (S.grpI.mul (S.grpI.inv (S.σI.act a)) (S.σI.act (repsI i)))
              (S.σI.act (S.ιP (S.πP n)))) =
            S.grpI.mul (S.grpI.mul (S.grpI.mul a (S.grpI.inv (S.σI.act a)))
                (S.grpI.inv (S.grpI.mul (repsI i) (S.grpI.inv (S.σI.act (repsI i))))))
              (S.grpI.inv (S.grpI.mul (S.ιP (S.πP n)) (S.grpI.inv (S.σI.act (S.ιP (S.πP n)))))) := by
          rw [inv_mul_eq, inv_mul_eq, inv_inv, inv_inv]
          have hmul4I : ∀ x y z w : I, S.grpI.mul (S.grpI.mul x y) (S.grpI.mul z w) =
              S.grpI.mul (S.grpI.mul x z) (S.grpI.mul y w) := fun x y z w => by
            rw [S.grpI.mul_assoc, ← S.grpI.mul_assoc y, S.grpI.mul_comm y z, S.grpI.mul_assoc z,
              ← S.grpI.mul_assoc]
          rw [hmul4I, hmul4I (a)]
        rw [hLHS_eq, hPeq, S.grpI.mul_inv]
      · rw [S.πC_mul, S.πC_mul, hπCinv, hπCinv, (S.exact_PI _).mpr ⟨_, rfl⟩, inv_one, mul_one]
    · intro i j ⟨a, haFix, haEq⟩
      apply hrepsInj
      have hkerC : S.πC (S.grpI.mul (S.grpI.mul (repsI i) (S.grpI.inv (repsI j))) (S.grpI.inv a)) =
          S.grpC.one := by
        rw [S.πC_mul, hπCinv, S.πC_mul, hπCinv, haEq, S.grpC.mul_inv]
      obtain ⟨p, hp⟩ := (S.exact_PI _).mp hkerC
      obtain ⟨n, rfl⟩ := S.πP_surj p
      have hPeq : S.πP (S.grpM.mul (S.grpM.mul (repsM i) (S.grpM.inv (repsM j)))
            (S.grpM.inv (S.grpM.mul n (S.grpM.inv (S.σM.act n))))) = S.grpP.one := by
        apply S.ιP_inj
        rw [hιP1, S.πP_mul, hπPinv, S.πP_mul, hπPinv, S.πP_mul, hπPinv, S.πP_eqv,
          S.ιP_mul, hιPinv, S.ιP_mul, hιPinv, S.ιP_mul, hιPinv, S.ιP_eqv,
          (hrepsSpec i).2, (hrepsSpec j).2, hp]
        rw [S.σI.act_mul, S.σI.act_mul, act_inv, act_inv, haFix,
          inv_mul_eq, inv_mul_eq, inv_mul_eq, inv_mul_eq, inv_inv, inv_inv, inv_inv, inv_inv]
        have hmul4I : ∀ x y z w : I, S.grpI.mul (S.grpI.mul x y) (S.grpI.mul z w) =
            S.grpI.mul (S.grpI.mul x z) (S.grpI.mul y w) := fun x y z w => by
          rw [S.grpI.mul_assoc, ← S.grpI.mul_assoc y, S.grpI.mul_comm y z, S.grpI.mul_assoc z,
            ← S.grpI.mul_assoc]
        have h2 : S.grpI.mul
            (S.grpI.mul (S.grpI.mul (S.grpI.inv (repsI i)) (repsI j)) a)
            (S.grpI.mul (S.grpI.mul (S.σI.act (repsI i)) (S.grpI.inv (S.σI.act (repsI j)))) (S.grpI.inv a))
            = S.grpI.mul (S.grpI.mul (S.grpI.inv (repsI i)) (S.σI.act (repsI i)))
                (S.grpI.mul (repsI j) (S.grpI.inv (S.σI.act (repsI j)))) := by
          rw [hmul4I, S.grpI.mul_inv, mul_one, hmul4I]
        rw [h2, hmul4I]
        rw [hmul4I (repsI i), hmul4I (S.grpI.inv (repsI j)), S.grpI.mul_inv, inv_mul, inv_mul,
          S.grpI.mul_inv, S.grpI.one_mul, S.grpI.one_mul]
      obtain ⟨v, hv⟩ := (S.exact_EM _).mp hPeq
      refine ⟨v, ?_⟩
      apply S.ιE_inj
      rw [S.ιE_mul, hιEinv, S.ιE_mul, S.ιE_eqv, hv, (hrepsSpec i).1, (hrepsSpec j).1]
      have hmul4 : ∀ a b c d : M, S.grpM.mul (S.grpM.mul a b) (S.grpM.mul c d) =
          S.grpM.mul (S.grpM.mul a c) (S.grpM.mul b d) := fun a b c d => by
        rw [S.grpM.mul_assoc, ← S.grpM.mul_assoc b, S.grpM.mul_comm b c, S.grpM.mul_assoc c,
          ← S.grpM.mul_assoc]
      have hncancel : S.grpM.mul (S.grpM.inv (S.grpM.mul n (S.grpM.inv (S.σM.act n))))
          (S.σM.act (S.grpM.inv (S.grpM.mul n (S.grpM.inv (S.σM.act n))))) = S.grpM.one := by
        rw [act_inv, S.σM.act_mul, act_inv, S.σM.act_invol, inv_mul_eq, inv_mul_eq, inv_inv, inv_inv]
        calc
          S.grpM.mul (S.grpM.mul (S.grpM.inv n) (S.σM.act n))
              (S.grpM.mul (S.grpM.inv (S.σM.act n)) n)
              = S.grpM.mul (S.grpM.mul (S.grpM.inv n) n)
                  (S.grpM.mul (S.σM.act n) (S.grpM.inv (S.σM.act n))) := by
                rw [S.grpM.mul_comm (S.grpM.inv (S.σM.act n)) n, hmul4]
          _ = S.grpM.one := by rw [inv_mul, S.grpM.mul_inv, S.grpM.one_mul]
      rw [S.σM.act_mul, S.σM.act_mul, act_inv, inv_mul_eq]
      calc
        S.grpM.mul (S.grpM.mul (repsM i) (S.σM.act (repsM i)))
            (S.grpM.mul (S.grpM.inv (repsM j)) (S.grpM.inv (S.σM.act (repsM j))))
            = S.grpM.mul
                (S.grpM.mul (S.grpM.mul (repsM i) (S.grpM.inv (repsM j)))
                  (S.grpM.mul (S.σM.act (repsM i)) (S.grpM.inv (S.σM.act (repsM j)))))
                S.grpM.one := by
              rw [mul_one, hmul4]
        _ = S.grpM.mul
              (S.grpM.mul (S.grpM.mul (repsM i) (S.grpM.inv (repsM j)))
                (S.grpM.inv (S.grpM.mul n (S.grpM.inv (S.σM.act n)))))
              (S.grpM.mul (S.grpM.mul (S.σM.act (repsM i)) (S.grpM.inv (S.σM.act (repsM j))))
                (S.σM.act (S.grpM.inv (S.grpM.mul n (S.grpM.inv (S.σM.act n)))))) := by
              rw [← hncancel, hmul4]
  -- Step 3: Let m = |imIG| = [imIG : {1}] = [I^G : prinIG]!
  let m : Nat := (Finset.univ.filter (fun c : Fin hL => imIG c)).card
  have hm_C : HasIndex S.grpC imIG (fun x => x = S.grpC.one) m :=
    hasIndex_fin_eq_card S.grpC imIG
  have hm_I : HasIndex S.grpI (isFixed S.σI) prinIG m := by
    -- Transfer from HasIndex grpC imIG {1} m back to I^G!
    rcases hm_C with ⟨repsC, hrepsIm, hrepsCov, hrepsInj⟩
    let repsI : Fin m → I := fun i => (hrepsIm i).choose
    have hrepsI : ∀ i, isFixed S.σI (repsI i) ∧ S.πC (repsI i) = repsC i :=
      fun i => (hrepsIm i).choose_spec
    refine ⟨repsI, fun i => (hrepsI i).1, ?_, ?_⟩
    · intro a ha
      obtain ⟨i, hi⟩ := hrepsCov (S.πC a) ⟨a, ha, rfl⟩
      refine ⟨i, ?_⟩
      have hker : S.πC (S.grpI.mul a (S.grpI.inv (repsI i))) = S.grpC.one := by
        rw [S.πC_mul, hπCinv, (hrepsI i).2]; exact hi
      obtain ⟨p, hp⟩ := (S.exact_PI _).mp hker
      refine ⟨p, ?_, hp.symm⟩
      apply S.ιP_inj
      rw [S.ιP_eqv, hp, S.σI.act_mul, act_inv, ha, (hrepsI i).1]
    · intro i j ⟨p, _, hp⟩
      apply hrepsInj
      rw [← (hrepsI i).2, ← (hrepsI j).2, ← hπCinv, ← S.πC_mul, hp]
      exact (S.exact_PI _).mpr ⟨p, rfl⟩
  -- Now r = m * h1 and fixedCount S.σC = k * m!
  have hr_eq : r = m * h1 :=
    hasIndex_unique S.grpI hbaseP hr
      (hasIndex_mul S.grpI hFixI hprinIG hbaseP
        (fun a ⟨p, hp, hpa⟩ => by rw [hpa]; show S.σI.act (S.ιP p) = S.ιP p; rw [← S.ιP_eqv, hp])
        (fun a ⟨x, hx, hxa⟩ => ⟨S.πP x, by show S.σP.act (S.πP x) = S.πP x; rw [← S.πP_eqv, hx], hxa⟩)
        hm_I hstep1)
  have hfc_idx : HasIndex S.grpC (isFixed S.σC) (fun x => x = S.grpC.one) (fixedCount S.σC) := by
    have hfc : fixedCount S.σC = (Finset.univ.filter (fun x : Fin hL => isFixed S.σC x)).card := by
      rw [fixedCount, countBool_eq_card_filter]
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      rfl
    rw [hfc]
    exact hasIndex_fin_eq_card S.grpC (isFixed S.σC)
  have hOneC : IsSubgrp S.grpC (fun x => x = S.grpC.one) :=
    ⟨rfl, fun {a b} ha hb => by rw [ha, hb, S.grpC.one_mul], fun {a} ha => by rw [ha, inv_one]⟩
  have hfc_eq : fixedCount S.σC = k * m :=
    hasIndex_unique S.grpC hOneC hfc_idx
      (hasIndex_mul S.grpC hFixC himIG hOneC
        (fun c ⟨a, ha, hac⟩ => by rw [← hac]; show S.σC.act (S.πC a) = S.πC a; rw [← S.πC_eqv, ha])
        (fun c hc => by rw [hc]; exact himIG.one_mem)
        hstep2 hm_C)
  rw [hr_eq, hfc_eq]
  ring

private lemma part3b (E M P I : Type) (hL : Nat) (S : QuadraticIdealSystem E M P I hL)
    (h1 r k n tFin sIdx : Nat)
    (hh1_idx : HasIndex S.grpE (isCocycle S.grpE S.σE) (isCoboundary S.grpE S.σE) h1)
    (hr_idx : HasIndex S.grpI (isFixed S.σI) (isBasePrincipal S) r)
    (hk_idx : HasIndex S.grpE (isUnitFieldNorm S) (isNorm S.grpE S.σE) k)
    (hh1_pos : 0 < h1)
    (hr_eq : r = 2 ^ tFin)
    (hHerb : HasIndex S.grpE (isFixed S.σE) (isNorm S.grpE S.σE) (2 ^ (n - 1) * h1))
    (hsIdx : HasIndex S.grpE (isFixed S.σE) (isUnitFieldNorm S) sIdx)
    (hSq : HasIndex S.grpE (isFixed S.σE) (isFixedSquare S.grpE S.σE) (2 ^ n))
    (hn : 1 ≤ n) :
    fixedCount S.σC * sIdx = 2 ^ (tFin + n - 1) ∧
    (2 ≤ tFin → hL % 2 = 0) ∧
    (tFin = 1 → (hL % 2 = 0 ↔ ∃ u : E, isUnitFieldNorm S u ∧ ¬ isFixedSquare S.grpE S.σE u)) ∧
    (n = 2 → 1 ≤ tFin →
      (∀ u : E, isUnitFieldNorm S u ↔ isFixedSquare S.grpE S.σE u) →
      (hL % 2 = 0 ↔ 2 ≤ tFin)) := by
  have hFixE : IsSubgrp S.grpE (isFixed S.σE) := isSubgrp_isFixed S.grpE S.σE
  have hNormE : IsSubgrp S.grpE (isNorm S.grpE S.σE) :=
    ⟨⟨S.grpE.one, by rw [act_one, S.grpE.one_mul]⟩,
     fun {a b} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨S.grpE.mul u v, by
       rw [hu, hv, S.σE.act_mul]
       rw [S.grpE.mul_assoc, ← S.grpE.mul_assoc (S.σE.act u),
         S.grpE.mul_comm (S.σE.act u) v, S.grpE.mul_assoc, ← S.grpE.mul_assoc]⟩,
     fun {a} ⟨u, hu⟩ => ⟨S.grpE.inv u, by rw [hu, act_inv, inv_mul_eq]⟩⟩
  have hUFN : IsSubgrp S.grpE (isUnitFieldNorm S) :=
    ⟨⟨hFixE.one_mem, ⟨S.grpM.one, by
        have hιE1 : S.ιE S.grpE.one = S.grpM.one := by
          apply mul_left_cancel S.grpM (a := S.ιE S.grpE.one)
          rw [← S.ιE_mul, S.grpE.one_mul, mul_one]
        rw [hιE1, act_one, S.grpM.one_mul]⟩⟩,
     fun {a b} ⟨ha1, x, hx⟩ ⟨hb1, y, hy⟩ => ⟨hFixE.mul_mem ha1 hb1, ⟨S.grpM.mul x y, by
       rw [S.ιE_mul, hx, hy, S.σM.act_mul]
       rw [S.grpM.mul_assoc, ← S.grpM.mul_assoc (S.σM.act x),
         S.grpM.mul_comm (S.σM.act x) y, S.grpM.mul_assoc, ← S.grpM.mul_assoc]⟩⟩,
     fun {a} ⟨ha1, x, hx⟩ => ⟨hFixE.inv_mem ha1, ⟨S.grpM.inv x, by
       have hιE1 : S.ιE S.grpE.one = S.grpM.one := by
         apply mul_left_cancel S.grpM (a := S.ιE S.grpE.one)
         rw [← S.ιE_mul, S.grpE.one_mul, mul_one]
       have hιEinv : S.ιE (S.grpE.inv a) = S.grpM.inv (S.ιE a) := by
         apply inv_unique S.grpM; rw [← S.ιE_mul, S.grpE.mul_inv, hιE1]
       rw [hιEinv, hx, act_inv, inv_mul_eq]⟩⟩⟩
  have hSqSub : IsSubgrp S.grpE (isFixedSquare S.grpE S.σE) :=
    ⟨⟨S.grpE.one, hFixE.one_mem, (S.grpE.one_mul _).symm⟩,
     fun {a b} ⟨u, hu, hua⟩ ⟨v, hv, hvb⟩ => ⟨S.grpE.mul u v, hFixE.mul_mem hu hv, by
       rw [hua, hvb, S.grpE.mul_assoc, ← S.grpE.mul_assoc u v, S.grpE.mul_comm u v, S.grpE.mul_assoc,
         ← S.grpE.mul_assoc, S.grpE.mul_comm v u]⟩,
     fun {a} ⟨u, hu, hua⟩ => ⟨S.grpE.inv u, hFixE.inv_mem hu, by rw [hua, inv_mul_eq]⟩⟩
  have hChev := part3a E M P I hL S h1 r k hh1_idx hr_idx hk_idx
  -- sIdx * k = 2 ^ (n - 1) * h1
  have hsk : 2 ^ (n - 1) * h1 = sIdx * k :=
    hasIndex_unique S.grpE hNormE hHerb
      (hasIndex_mul S.grpE hFixE hUFN hNormE
        (fun u hu => hu.1)
        (fun u ⟨v, hv⟩ => ⟨by show S.σE.act u = u; rw [hv, S.σE.act_mul, S.σE.act_invol, S.grpE.mul_comm],
          ⟨S.ιE v, by rw [hv, S.ιE_mul, S.ιE_eqv]⟩⟩)
        hsIdx hk_idx)
  have hmain : fixedCount S.σC * sIdx = 2 ^ (tFin + n - 1) := by
    have hmul : fixedCount S.σC * sIdx * h1 = 2 ^ (tFin + n - 1) * h1 := by
      calc
        fixedCount S.σC * sIdx * h1 = (fixedCount S.σC * h1) * sIdx := by ring
        _ = r * (sIdx * k) := by rw [hChev]; ring
        _ = 2 ^ tFin * (2 ^ (n - 1) * h1) := by rw [hr_eq, ← hsk]
        _ = (2 ^ tFin * 2 ^ (n - 1)) * h1 := by ring
        _ = 2 ^ (tFin + (n - 1)) * h1 := by rw [pow_add]
        _ = 2 ^ (tFin + n - 1) * h1 := by rw [Nat.add_sub_assoc hn]
    exact Nat.eq_of_mul_eq_mul_right hh1_pos hmul
  -- Also sIdx ≤ 2 ^ n (since (E^G)² ⊆ E^G ∩ N(M) ⊆ E^G)
  have hSq_le_UFN : ∀ u, isFixedSquare S.grpE S.σE u → isUnitFieldNorm S u := by
    rintro u ⟨v, hv, rfl⟩
    exact ⟨hFixE.mul_mem hv hv, ⟨S.ιE v, by rw [S.ιE_mul, ← S.ιE_eqv, hv]⟩⟩
  have hsIdx_le : sIdx ≤ 2 ^ n := by
    rcases hsIdx with ⟨r1, hr1S, _, hr1inj⟩
    rcases hSq with ⟨r2, _, hr2cov, _⟩
    let f : Fin sIdx → Fin (2 ^ n) := fun i => (hr2cov (r1 i) (hr1S i)).choose
    have hf_inj : Function.Injective f := by
      intro i j hij
      apply hr1inj
      have hi := hSq_le_UFN _ (hr2cov (r1 i) (hr1S i)).choose_spec
      have hj := hSq_le_UFN _ (hr2cov (r1 j) (hr1S j)).choose_spec
      have hmul : isUnitFieldNorm S (S.grpE.mul (S.grpE.mul (r1 i) (S.grpE.inv (r2 (f i))))
          (S.grpE.inv (S.grpE.mul (r1 j) (S.grpE.inv (r2 (f j)))))) :=
        hUFN.mul_mem hi (hUFN.inv_mem hj)
      rw [hij] at hmul
      have heq : S.grpE.mul (S.grpE.mul (r1 i) (S.grpE.inv (r2 (f j))))
          (S.grpE.inv (S.grpE.mul (r1 j) (S.grpE.inv (r2 (f j))))) =
          S.grpE.mul (r1 i) (S.grpE.inv (r1 j)) := by
        rw [inv_mul_eq, inv_inv]
        calc
          S.grpE.mul (S.grpE.mul (r1 i) (S.grpE.inv (r2 (f j))))
              (S.grpE.mul (S.grpE.inv (r1 j)) (r2 (f j)))
              = S.grpE.mul (S.grpE.mul (r1 i) (S.grpE.inv (r1 j)))
                  (S.grpE.mul (S.grpE.inv (r2 (f j))) (r2 (f j))) := by
                rw [S.grpE.mul_assoc, ← S.grpE.mul_assoc (S.grpE.inv (r2 (f j))),
                  S.grpE.mul_comm (S.grpE.inv (r2 (f j))), S.grpE.mul_assoc, ← S.grpE.mul_assoc]
          _ = S.grpE.mul (r1 i) (S.grpE.inv (r1 j)) := by rw [inv_mul, mul_one]
      rw [← heq]; exact hmul
    simpa using Fintype.card_le_of_injective f hf_inj
  have hparity : hL % 2 = fixedCount S.σC % 2 := (part1 hL S.grpC S.σC).1
  refine ⟨hmain, ?_, ?_, ?_⟩
  · intro ht
    rw [hparity]
    have hpow : 2 ^ (n + 1) ≤ 2 ^ (tFin + n - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hge2 : 2 ≤ fixedCount S.σC := by
      by_contra hlt
      have hle1 : fixedCount S.σC ≤ 1 := by omega
      have h1' : fixedCount S.σC * sIdx ≤ 1 * 2 ^ n := Nat.mul_le_mul hle1 hsIdx_le
      rw [hmain, one_mul] at h1'
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
      have : 0 < 2 ^ n := Nat.two_pow_pos n
      omega
    have hdvd : fixedCount S.σC ∣ 2 ^ (tFin + n - 1) := ⟨sIdx, hmain.symm⟩
    obtain ⟨m, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this; simp at hm; omega
    rw [hm.2, show m = (m - 1) + 1 by omega, pow_succ]
    omega
  · intro ht1
    rw [hparity]
    rw [ht1, show 1 + n - 1 = n by omega] at hmain
    constructor
    · intro heven
      have hne1 : fixedCount S.σC ≠ 1 := by omega
      have hpos : 0 < fixedCount S.σC := by
        have : 0 < 2 ^ n := Nat.two_pow_pos n
        by_contra h0; simp [show fixedCount S.σC = 0 by omega] at hmain; omega
      have hlt : sIdx < 2 ^ n := by
        have hge2 : 2 ≤ fixedCount S.σC := by omega
        have : 2 * sIdx ≤ fixedCount S.σC * sIdx := Nat.mul_le_mul_right sIdx hge2
        rw [hmain] at this
        have : 0 < sIdx := by
          by_contra hs0; simp [show sIdx = 0 by omega] at hmain
          have := Nat.two_pow_pos n; omega
        omega
      by_contra hno
      push_neg at hno
      have heq_sub : ∀ u, isUnitFieldNorm S u ↔ isFixedSquare S.grpE S.σE u :=
        fun u => ⟨hno u, hSq_le_UFN u⟩
      have hsIdx_eq : sIdx = 2 ^ n := by
        apply hasIndex_unique S.grpE hSqSub _ hSq
        rcases hsIdx with ⟨r1, hr1, hr2, hr3⟩
        exact ⟨r1, hr1, fun x hx => by obtain ⟨i, hi⟩ := hr2 x hx; exact ⟨i, (heq_sub _).mp hi⟩,
          fun i j hij => hr3 i j ((heq_sub _).mpr hij)⟩
      omega
    · rintro ⟨u, huU, huNotSq⟩
      -- If fixedCount S.σC were odd, since it divides 2^n it must be 1, so sIdx = 2^n,
      -- which forces every UFN element to be a square (contradicting u)!
      by_contra hodd
      have hdvd : fixedCount S.σC ∣ 2 ^ n := ⟨sIdx, hmain.symm⟩
      obtain ⟨m, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      have hm0 : m = 0 := by
        by_contra hne
        have : fixedCount S.σC % 2 = 0 := by
          rw [hm.2, show m = (m - 1) + 1 by omega, pow_succ]; omega
        exact hodd this
      rw [hm0, pow_zero] at hm
      rw [hm.2, one_mul] at hmain
      -- Now sIdx = 2^n. Use the pigeonhole map f : Fin sIdx → Fin (2^n) from earlier:
      -- it's injective between equal-size Fin sets, hence surjective!
      rcases hsIdx with ⟨r1, hr1S, hr1cov, hr1inj⟩
      rcases hSq with ⟨r2, hr2S, hr2cov, hr2inj⟩
      let f : Fin sIdx → Fin (2 ^ n) := fun i => (hr2cov (r1 i) (hr1S i)).choose
      have hf_inj : Function.Injective f := by
        intro i j hij
        apply hr1inj
        have hi := hSq_le_UFN _ (hr2cov (r1 i) (hr1S i)).choose_spec
        have hj := hSq_le_UFN _ (hr2cov (r1 j) (hr1S j)).choose_spec
        have hmul : isUnitFieldNorm S (S.grpE.mul (S.grpE.mul (r1 i) (S.grpE.inv (r2 (f i))))
            (S.grpE.inv (S.grpE.mul (r1 j) (S.grpE.inv (r2 (f j)))))) :=
          hUFN.mul_mem hi (hUFN.inv_mem hj)
        rw [hij] at hmul
        have heq : S.grpE.mul (S.grpE.mul (r1 i) (S.grpE.inv (r2 (f j))))
            (S.grpE.inv (S.grpE.mul (r1 j) (S.grpE.inv (r2 (f j))))) =
            S.grpE.mul (r1 i) (S.grpE.inv (r1 j)) := by
          rw [inv_mul_eq, inv_inv]
          calc
            S.grpE.mul (S.grpE.mul (r1 i) (S.grpE.inv (r2 (f j))))
                (S.grpE.mul (S.grpE.inv (r1 j)) (r2 (f j)))
                = S.grpE.mul (S.grpE.mul (r1 i) (S.grpE.inv (r1 j)))
                    (S.grpE.mul (S.grpE.inv (r2 (f j))) (r2 (f j))) := by
                  rw [S.grpE.mul_assoc, ← S.grpE.mul_assoc (S.grpE.inv (r2 (f j))),
                    S.grpE.mul_comm (S.grpE.inv (r2 (f j))), S.grpE.mul_assoc, ← S.grpE.mul_assoc]
            _ = S.grpE.mul (r1 i) (S.grpE.inv (r1 j)) := by rw [inv_mul, mul_one]
        rw [← heq]; exact hmul
      have hf_surj : Function.Surjective f :=
        (Finite.injective_iff_surjective_of_equiv (finCongr hmain)).mp hf_inj
      obtain ⟨j0, hj0⟩ := hr2cov u huU.1
      obtain ⟨j1, hj1⟩ := hr2cov S.grpE.one hFixE.one_mem
      obtain ⟨i0, hi0⟩ := hf_surj j0
      obtain ⟨i1, hi1⟩ := hf_surj j1
      have hsq0 : isFixedSquare S.grpE S.σE (S.grpE.mul (r1 i0) (S.grpE.inv (r2 j0))) := by
        rw [← hi0]; exact (hr2cov (r1 i0) (hr1S i0)).choose_spec
      have hsq1 : isFixedSquare S.grpE S.σE (S.grpE.mul (r1 i1) (S.grpE.inv (r2 j1))) := by
        rw [← hi1]; exact (hr2cov (r1 i1) (hr1S i1)).choose_spec
      -- Both r1 i0 and r1 i1 lie in UFN (since u and 1 do and the coset diffs are squares ⊆ UFN)
      have hi0_eq_i1 : i0 = i1 := by
        apply hr1inj
        have h1' : isUnitFieldNorm S (r1 i0) := by
          have := hUFN.mul_mem (hSq_le_UFN _ hsq0) (hUFN.inv_mem (hSq_le_UFN _ hj0))
          have h2' := hUFN.mul_mem this huU
          have heq : S.grpE.mul (S.grpE.mul (S.grpE.mul (r1 i0) (S.grpE.inv (r2 j0)))
              (S.grpE.inv (S.grpE.mul u (S.grpE.inv (r2 j0))))) u = r1 i0 := by
            rw [inv_mul_eq, inv_inv]
            calc
              S.grpE.mul (S.grpE.mul (S.grpE.mul (r1 i0) (S.grpE.inv (r2 j0)))
                  (S.grpE.mul (S.grpE.inv u) (r2 j0))) u
                  = S.grpE.mul (r1 i0) (S.grpE.mul (S.grpE.mul (S.grpE.inv (r2 j0)) (r2 j0))
                      (S.grpE.mul (S.grpE.inv u) u)) := by
                    simp only [S.grpE.mul_assoc]
                    congr 1
                    rw [S.grpE.mul_comm (S.grpE.inv u), S.grpE.mul_assoc,
                      S.grpE.mul_comm (r2 j0), S.grpE.mul_assoc]
                    rw [← S.grpE.mul_assoc (S.grpE.inv (r2 j0)), S.grpE.mul_comm (S.grpE.inv u)]
                    simp only [S.grpE.mul_assoc]
                    congr 1
                    rw [S.grpE.mul_comm, S.grpE.mul_assoc]
              _ = r1 i0 := by rw [inv_mul, inv_mul, S.grpE.one_mul, mul_one]
          rw [← heq]; exact h2'
        have h2' : isUnitFieldNorm S (r1 i1) := by
          have := hUFN.mul_mem (hSq_le_UFN _ hsq1) (hUFN.inv_mem (hSq_le_UFN _ hj1))
          have heq : S.grpE.mul (S.grpE.mul (r1 i1) (S.grpE.inv (r2 j1)))
              (S.grpE.inv (S.grpE.mul S.grpE.one (S.grpE.inv (r2 j1)))) = r1 i1 := by
            rw [S.grpE.one_mul, inv_inv, S.grpE.mul_assoc, inv_mul, mul_one]
          rw [← heq]; exact this
        exact hUFN.mul_mem h1' (hUFN.inv_mem h2')
      have hj0_eq_j1 : j0 = j1 := by rw [← hi0, hi0_eq_i1, hi1]
      rw [hj0_eq_j1] at hj0
      apply huNotSq
      have := hSqSub.mul_mem hj0 (hSqSub.inv_mem hj1)
      have heq : S.grpE.mul (S.grpE.mul u (S.grpE.inv (r2 j1)))
          (S.grpE.inv (S.grpE.mul S.grpE.one (S.grpE.inv (r2 j1)))) = u := by
        rw [S.grpE.one_mul, inv_inv, S.grpE.mul_assoc, inv_mul, mul_one]
      rw [← heq]; exact this
  · intro hn2 ht1 heq_sub
    rw [hparity]
    have hsIdx_eq : sIdx = 2 ^ n := by
      apply hasIndex_unique S.grpE hSqSub _ hSq
      rcases hsIdx with ⟨r1, hr1, hr2, hr3⟩
      exact ⟨r1, hr1, fun x hx => by obtain ⟨i, hi⟩ := hr2 x hx; exact ⟨i, (heq_sub _).mp hi⟩,
        fun i j hij => hr3 i j ((heq_sub _).mpr hij)⟩
    rw [hsIdx_eq, hn2] at hmain
    have hfc_eq : fixedCount S.σC = 2 ^ (tFin - 1) := by
      have hpow : 2 ^ (tFin + 2 - 1) = 2 ^ (tFin - 1) * 2 ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [hpow] at hmain
      exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2 ^ 2) hmain
    rw [hfc_eq]
    constructor
    · intro heven
      by_contra hlt
      have ht_eq : tFin = 1 := by omega
      simp [ht_eq] at heven
    · intro ht2
      rw [show tFin - 1 = (tFin - 2) + 1 by omega, pow_succ]
      omega

-- =========================================================================
-- Part 4: Explicit CM unit Herbrand quotient & concrete real quadratic fields
-- =========================================================================

private lemma part4_cm (m r : Nat) (hm : 0 < m) :
    HasIndex (cmUnitGrp m r hm)
      (isCocycle (cmUnitGrp m r hm) (cmUnitInvolution m r hm))
      (isCoboundary (cmUnitGrp m r hm) (cmUnitInvolution m r hm)) 2 ∧
    HasIndex (cmUnitGrp m r hm)
      (isFixed (cmUnitInvolution m r hm))
      (isNorm (cmUnitGrp m r hm) (cmUnitInvolution m r hm)) (2 ^ (r + 1)) := by
  let grp := cmUnitGrp m r hm
  let σ := cmUnitInvolution m r hm
  constructor
  · -- H¹(G, μ_{2m} × ℤ^r) has order 2: reps (0, 0) and (1, 0)
    let rep : Fin 2 → CMUnitMod m r := fun i =>
      (⟨i.1, by have := i.2; omega⟩, fun _ => 0)
    refine ⟨rep, ?_, ?_, ?_⟩
    · intro i
      apply Prod.ext
      · apply Fin.ext
        change (i.1 + (2 * m - i.1) % (2 * m)) % (2 * m) = 0
        have hi : i.1 < 2 * m := by have := i.2; omega
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le (Nat.le_of_lt hi),
          Nat.mod_self]
      · funext _; rfl
    · intro x hx
      have hx2 : ∀ j, x.2 j = 0 := by
        intro j
        have h := congrFun (congrArg Prod.snd hx) j
        change x.2 j + x.2 j = 0 at h
        omega
      let b : Fin 2 := ⟨x.1.1 % 2, Nat.mod_lt _ (by norm_num)⟩
      refine ⟨b, ⟨(⟨x.1.1 / 2, by have := x.1.2; omega⟩, fun _ => 0), ?_⟩⟩
      apply Prod.ext
      · apply Fin.ext
        change (x.1.1 + (2 * m - b.1) % (2 * m)) % (2 * m) =
          (x.1.1 / 2 + (2 * m - (2 * m - x.1.1 / 2) % (2 * m)) % (2 * m)) % (2 * m)
        have hx1 : x.1.1 < 2 * m := x.1.2
        have hb : b.1 = x.1.1 % 2 := rfl
        have hhalf : x.1.1 / 2 < 2 * m := by omega
        have h2 : (2 * m - (2 * m - x.1.1 / 2) % (2 * m)) % (2 * m) = x.1.1 / 2 := by
          by_cases h0 : x.1.1 / 2 = 0
          · simp [h0]
          · have hlt : 2 * m - x.1.1 / 2 < 2 * m := by omega
            rw [Nat.mod_eq_of_lt hlt, show 2 * m - (2 * m - x.1.1 / 2) = x.1.1 / 2 by omega,
              Nat.mod_eq_of_lt hhalf]
        rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : x.1.1 + (2 * m - b.1) = 2 * m + (x.1.1 / 2 + x.1.1 / 2) := by omega
        rw [heq, Nat.add_mod_left]
      · funext j
        change x.2 j + -(0 : Int) = 0 + -(0 : Int)
        simp [hx2 j]
    · intro i j ⟨v, hv⟩
      have h1 := congrArg (fun p : CMUnitMod m r => p.1.1) hv
      change (i.1 + (2 * m - j.1) % (2 * m)) % (2 * m) =
        (v.1.1 + (2 * m - (2 * m - v.1.1) % (2 * m)) % (2 * m)) % (2 * m) at h1
      have hv1 : v.1.1 < 2 * m := v.1.2
      have h2 : (2 * m - (2 * m - v.1.1) % (2 * m)) % (2 * m) = v.1.1 := by
        by_cases h0 : v.1.1 = 0
        · simp [h0]
        · have hlt : 2 * m - v.1.1 < 2 * m := by omega
          rw [Nat.mod_eq_of_lt hlt, show 2 * m - (2 * m - v.1.1) = v.1.1 by omega,
            Nat.mod_eq_of_lt hv1]
      rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h1
      have hmod2 : (i.1 + (2 * m - j.1)) % 2 = (v.1.1 + v.1.1) % 2 := by
        have hdiv : 2 ∣ 2 * m := ⟨m, rfl⟩
        have := congrArg (· % 2) h1
        rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mod_mod_of_dvd _ hdiv] at this
        exact this
      have hi := i.2
      have hj := j.2
      apply Fin.ext
      omega
  · -- [E^G : N(E)] = 2^(r + 1): reps indexed by Fin (2^(r+1)) via binary bits
    let rep : Fin (2 ^ (r + 1)) → CMUnitMod m r := fun idx =>
      (⟨(idx.1 % 2) * m, by
        have hle : idx.1 % 2 ≤ 1 := by omega
        calc idx.1 % 2 * m ≤ 1 * m := Nat.mul_le_mul_right m hle
          _ < 2 * m := by omega⟩,
       fun j => (((idx.1 / 2 ^ (j.1 + 1)) % 2 : Nat) : Int))
    refine ⟨rep, ?_, ?_, ?_⟩
    · intro idx
      apply Prod.ext
      · apply Fin.ext
        change (2 * m - idx.1 % 2 * m) % (2 * m) = idx.1 % 2 * m
        rcases Nat.mod_two_eq_zero_or_one idx.1 with h0 | h1
        · simp [h0]
        · rw [h1, one_mul, show 2 * m - m = m by omega, Nat.mod_eq_of_lt (by omega)]
      · rfl
    · intro x hx
      have hx1_eq : x.1.1 = 0 ∨ x.1.1 = m := by
        have h := congrArg (fun p : CMUnitMod m r => p.1.1) hx
        change (2 * m - x.1.1) % (2 * m) = x.1.1 at h
        have hlt : x.1.1 < 2 * m := x.1.2
        by_cases h0 : x.1.1 = 0
        · exact Or.inl h0
        · have hlt' : 2 * m - x.1.1 < 2 * m := by omega
          rw [Nat.mod_eq_of_lt hlt'] at h
          exact Or.inr (by omega)
      -- Encode (if x.1.1 = 0 then 0 else 1) and (x.2 j % 2) into Fin (2^(r+1))
      let b0 : Nat := if x.1.1 = 0 then 0 else 1
      let bRest : Fin r → Nat := fun j => Int.natAbs (x.2 j % 2)
      let code : Nat := b0 + ∑ j : Fin r, bRest j * 2 ^ (j.1 + 1)
      have hcode_lt : code < 2 ^ (r + 1) := by
        have hsum : ∀ (k : Nat) (f : Fin k → Nat), (∀ j, f j ≤ 1) →
            (∑ j : Fin k, f j * 2 ^ (j.1 + 1)) + 2 ≤ 2 ^ (k + 1) := by
          intro k
          induction k with
          | zero => intro _ _; simp
          | succ k ih =>
            intro f hf
            rw [Fin.sum_univ_castSucc]
            have h1 := ih (fun j => f j.castSucc) (fun j => hf j.castSucc)
            have h2 := hf (Fin.last k)
            have h3 : f (Fin.last k) * 2 ^ (k + 1) ≤ 1 * 2 ^ (k + 1) :=
              Nat.mul_le_mul_right _ h2
            simp only [Fin.val_last, Fin.val_castSucc, pow_succ] at h1 h3 ⊢
            omega
        have hb0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
        have hbR : ∀ j : Fin r, bRest j ≤ 1 := by
          intro j; dsimp [bRest]
          have h0 := Int.emod_nonneg (x.2 j) (by norm_num : (2 : Int) ≠ 0)
          have h1 := Int.emod_lt_of_pos (x.2 j) (by norm_num : (0 : Int) < 2)
          omega
        have := hsum r bRest hbR
        omega
      -- Helper to extract bit k from code
      have hbit0 : code % 2 = b0 := by
        dsimp [code]
        have hdvd : 2 ∣ ∑ j : Fin r, bRest j * 2 ^ (j.1 + 1) := by
          refine Finset.dvd_sum fun j _ => ?_
          rw [pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left 2 _) _
        rcases hdvd with ⟨q, hq⟩
        rw [hq, Nat.add_mul_mod_self_left]
        dsimp [b0]; split_ifs <;> simp
      have hbit : ∀ j : Fin r, (code / 2 ^ (j.1 + 1)) % 2 = bRest j := by
        intro j
        -- Split sum into < j, = j, > j
        have hlow : b0 + ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < j.1),
            bRest i * 2 ^ (i.1 + 1) < 2 ^ (j.1 + 1) := by
          have haux : ∀ k : Nat, k ≤ r →
              b0 + ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < k),
                bRest i * 2 ^ (i.1 + 1) < 2 ^ (k + 1) := by
            intro k
            induction k with
            | zero =>
              intro _
              have hemp : Finset.univ.filter (fun i : Fin r => i.1 < 0) = ∅ := by
                ext i; simp
              rw [hemp, Finset.sum_empty, add_zero]
              dsimp [b0]; split_ifs <;> omega
            | succ k ih =>
              intro hk
              have hsplit : Finset.univ.filter (fun i : Fin r => i.1 < k + 1) =
                  insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin r => i.1 < k)) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]; omega
              have hnot : (⟨k, by omega⟩ : Fin r) ∉
                  Finset.univ.filter (fun i : Fin r => i.1 < k) := by simp
              rw [hsplit, Finset.sum_insert hnot]
              have h1 := ih (by omega)
              have h2 : bRest ⟨k, by omega⟩ ≤ 1 := by
                dsimp [bRest]
                have := Int.emod_nonneg (x.2 ⟨k, by omega⟩) (by norm_num : (2 : Int) ≠ 0)
                have := Int.emod_lt_of_pos (x.2 ⟨k, by omega⟩) (by norm_num : (0 : Int) < 2)
                omega
              have h3 : bRest ⟨k, by omega⟩ * 2 ^ ((⟨k, by omega⟩ : Fin r).1 + 1) ≤
                  1 * 2 ^ (k + 1) :=
                Nat.mul_le_mul_right _ h2
              rw [pow_succ (2 : Nat) (k + 1)]
              omega
          exact haux j.1 (Nat.le_of_lt j.2)
        have hhigh : 2 ^ (j.1 + 2) ∣ ∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1),
            bRest i * 2 ^ (i.1 + 1) := by
          refine Finset.dvd_sum fun i hi => ?_
          have hlt : j.1 < i.1 := (Finset.mem_filter.mp hi).2
          exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
        have hpart : ∑ i : Fin r, bRest i * 2 ^ (i.1 + 1) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < j.1), bRest i * 2 ^ (i.1 + 1)) +
            bRest j * 2 ^ (j.1 + 1) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin r => j.1 < i.1), bRest i * 2 ^ (i.1 + 1)) := by
          have h1 : (Finset.univ : Finset (Fin r)) =
              Finset.univ.filter (fun i : Fin r => i.1 < j.1) ∪
              ({j} ∪ Finset.univ.filter (fun i : Fin r => j.1 < i.1)) := by
            ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              Finset.mem_singleton, true_and, true_iff, Fin.ext_iff]; omega
          have hd1 : Disjoint (Finset.univ.filter (fun i : Fin r => i.1 < j.1))
              ({j} ∪ Finset.univ.filter (fun i : Fin r => j.1 < i.1)) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton, Fin.ext_iff] at hi1 hi2
            omega
          have hd2 : Disjoint ({j} : Finset (Fin r))
              (Finset.univ.filter (fun i : Fin r => j.1 < i.1)) := by
            rw [Finset.disjoint_singleton_left]; simp
          conv_lhs => rw [h1]
          rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
          omega
        rcases hhigh with ⟨q, hq⟩
        have hcode_eq : code =
            (b0 + ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < j.1),
              bRest i * 2 ^ (i.1 + 1)) +
            (bRest j + 2 * q) * 2 ^ (j.1 + 1) := by
          dsimp [code]; rw [hpart, hq, pow_succ]; ring
        rw [hcode_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hlow, zero_add, Nat.add_mul_mod_self_left]
        have hbR : bRest j < 2 := by
          dsimp [bRest]
          have := Int.emod_nonneg (x.2 j) (by norm_num : (2 : Int) ≠ 0)
          have := Int.emod_lt_of_pos (x.2 j) (by norm_num : (0 : Int) < 2)
          omega
        exact Nat.mod_eq_of_lt hbR
      refine ⟨⟨code, hcode_lt⟩, ⟨(⟨0, by omega⟩, fun j => x.2 j / 2), ?_⟩⟩
      apply Prod.ext
      · apply Fin.ext
        change (x.1.1 + (2 * m - code % 2 * m) % (2 * m)) % (2 * m) =
          (0 + (2 * m - 0) % (2 * m)) % (2 * m)
        rw [hbit0, Nat.sub_zero, Nat.mod_self, add_zero, Nat.zero_mod]
        rcases hx1_eq with h0 | hm'
        · simp [b0, h0]
        · have hne : m ≠ 0 := by omega
          have hm_lt : m < 2 * m := by omega
          simp only [b0, hm', hne, ↓reduceIte, one_mul, show 2 * m - m = m by omega,
            Nat.mod_eq_of_lt hm_lt, show m + m = 2 * m by omega, Nat.mod_self]
      · funext j
        change x.2 j + -((((code / 2 ^ (j.1 + 1)) % 2 : Nat) : Int)) = x.2 j / 2 + x.2 j / 2
        rw [hbit j]
        dsimp [bRest]
        have h0 := Int.emod_nonneg (x.2 j) (by norm_num : (2 : Int) ≠ 0)
        have h1 := Int.emod_lt_of_pos (x.2 j) (by norm_num : (0 : Int) < 2)
        have hdiv := Int.mul_ediv_add_emod (x.2 j) 2
        omega
    · intro idx₁ idx₂ ⟨v, hv⟩
      have h1 := congrArg (fun p : CMUnitMod m r => p.1.1) hv
      change (idx₁.1 % 2 * m + (2 * m - idx₂.1 % 2 * m) % (2 * m)) % (2 * m) =
        (v.1.1 + (2 * m - v.1.1) % (2 * m)) % (2 * m) at h1
      have hv1 : v.1.1 < 2 * m := v.1.2
      rw [Nat.add_mod v.1.1, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_sub_of_le (Nat.le_of_lt hv1), Nat.mod_self] at h1
      have hbit0_eq : idx₁.1 % 2 = idx₂.1 % 2 := by
        rcases Nat.mod_two_eq_zero_or_one idx₁.1 with h10 | h11 <;>
          rcases Nat.mod_two_eq_zero_or_one idx₂.1 with h20 | h21
        · rw [h10, h20]
        · rw [h10, h21, zero_mul, one_mul, zero_add, show 2 * m - m = m by omega,
            Nat.mod_eq_of_lt (by omega : m < 2 * m), Nat.mod_eq_of_lt (by omega : m < 2 * m)] at h1
          omega
        · rw [h11, h20, one_mul, zero_mul, Nat.sub_zero, Nat.mod_self, add_zero,
            Nat.mod_eq_of_lt (by omega : m < 2 * m)] at h1
          omega
        · rw [h11, h21]
      have hbit_eq : ∀ j : Fin r, (idx₁.1 / 2 ^ (j.1 + 1)) % 2 = (idx₂.1 / 2 ^ (j.1 + 1)) % 2 := by
        intro j
        have hj := congrFun (congrArg Prod.snd hv) j
        change (((idx₁.1 / 2 ^ (j.1 + 1)) % 2 : Nat) : Int) +
          -((((idx₂.1 / 2 ^ (j.1 + 1)) % 2 : Nat) : Int)) = v.2 j + v.2 j at hj
        omega
      -- Two numbers < 2^(r+1) with the same bits 0..r are equal!
      have hval_eq : ∀ (k : Nat) (a b : Nat), a < 2 ^ k → b < 2 ^ k →
          (∀ j < k, (a / 2 ^ j) % 2 = (b / 2 ^ j) % 2) → a = b := by
        intro k
        induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ih =>
          intro a b ha hb hbits
          have h0 := hbits 0 (Nat.zero_lt_succ k)
          simp only [pow_zero, Nat.div_one] at h0
          have hdiv := ih (a / 2) (b / 2) (by rw [pow_succ'] at ha; omega)
            (by rw [pow_succ'] at hb; omega) (fun j hj => by
              rw [Nat.div_div_eq_div_mul, ← pow_succ']
              rw [Nat.div_div_eq_div_mul, ← pow_succ']
              exact hbits (j + 1) (by omega))
          omega
      apply Fin.ext
      apply hval_eq (r + 1) idx₁.1 idx₂.1 idx₁.2 idx₂.2
      intro j hj
      cases j with
      | zero => simpa using hbit0_eq
      | succ j => exact hbit_eq ⟨j, by omega⟩

end OMA.S_mo_272560

theorem OMA.solution : type_of% @OMA.S_mo_272560.main := by
  refine ⟨OMA.S_mo_272560.part1, OMA.S_mo_272560.part2, ?_, ⟨OMA.S_mo_272560.part4_cm, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro E M P I hL S h1 r k hh1 hr hk
    refine ⟨OMA.S_mo_272560.part3a E M P I hL S h1 r k hh1 hr hk, ?_⟩
    intro n tFin sIdx hh1_pos hr_eq hHerb hsIdx hSq hn
    exact OMA.S_mo_272560.part3b E M P I hL S h1 r k n tFin sIdx hh1 hr hk
      hh1_pos hr_eq hHerb hsIdx hSq hn
  · intro s e
    simp only [OMA.S_mo_272560.isTotallyPositiveNegNorm]
    constructor
    · rintro ⟨rfl, he⟩
      exact ⟨false, e / 2, rfl, by omega⟩
    · rintro ⟨s', e', rfl, rfl⟩
      refine ⟨by cases s' <;> rfl, by omega⟩
  · refine ⟨rfl, fun x => ?_⟩
    have h0 := Int.emod_nonneg x (by norm_num : (3 : Int) ≠ 0)
    have h1 := Int.emod_lt_of_pos x (by norm_num : (0 : Int) < 3)
    have hsq : (x * x - 2) % 3 = ((x % 3) * (x % 3) - 2) % 3 := by
      rw [Int.sub_emod, Int.mul_emod, ← Int.sub_emod]
    rw [hsq]
    have hc : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hc with h | h | h <;> simp [h]
  · refine ⟨rfl, fun x => ?_⟩
    have h0 := Int.emod_nonneg x (by norm_num : (3 : Int) ≠ 0)
    have h1 := Int.emod_lt_of_pos x (by norm_num : (0 : Int) < 3)
    have hsq : (x * x - x - 1) % 3 = ((x % 3) * (x % 3) - (x % 3) - 1) % 3 := by
      rw [Int.sub_emod, Int.sub_emod (x * x), Int.mul_emod]
      simp [Int.sub_emod]
    rw [hsq]
    have hc : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hc with h | h | h <;> simp [h]
  · exact ⟨rfl, ⟨0, 1, by decide, by decide, by decide⟩⟩
  · intro d hd
    have hd0 := Int.emod_nonneg d (by norm_num : (3 : Int) ≠ 0)
    have hd1 := Int.emod_lt_of_pos d (by norm_num : (0 : Int) < 3)
    constructor
    · rintro ⟨x, hx⟩
      have h0 := Int.emod_nonneg x (by norm_num : (3 : Int) ≠ 0)
      have h1 := Int.emod_lt_of_pos x (by norm_num : (0 : Int) < 3)
      have hsq : (x * x - d) % 3 = ((x % 3) * (x % 3) - d % 3) % 3 := by
        rw [Int.sub_emod, Int.mul_emod]
        simp [Int.sub_emod]
      rw [hsq] at hx
      have hcx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      have hcd : d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases hcx with h | h | h <;> rcases hcd with hd' | hd' <;> simp [h, hd'] at hx ⊢
    · intro hd1'
      refine ⟨1, ?_⟩
      rw [Int.sub_emod, hd1']
      norm_num

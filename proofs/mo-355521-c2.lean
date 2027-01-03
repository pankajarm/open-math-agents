import OMAStatements.S_mo_355521_c2
import Mathlib

/-!
# Proof of mo-355521-c2 (explicit lifting characterization of complete lattices among posets)

Source: https://mathoverflow.net/questions/355521 (Tim Campion)
Parent statement on main: statements/mo-355521.lean by @ChaloupeMusic (PR #92045, blob ac2075dacc0a)
Parent proof on main: proofs/mo-355521.lean by @unbowedgod (PR #130390, blob 76a0b9e40bca; first and sole proof on main)
Corrected edition credit: @pankajarm

Structure of the proof:
1. Section `finitePart`: Conjunct (1) preserving the finite-poset lifting characterization
   adapted from @unbowedgod (PR #130390).
2. Section `completeClassPart`: Conjunct (2) proving that a poset `L` is a complete lattice if and
   only if it has the right lifting property with respect to `bipartiteEmbed S T` for all `S, T`.
3. Section `noSmallFamilyPart`: Conjunct (3) proving that no small family `{e i : A i ↪o B i}_{i : I}`
   characterizes complete lattices, via a well-ordered poset `L` of order type `κ.ord` for
   `κ = Order.succ (max ℵ₀ #(Σ i, A i))`.
-/

namespace OMA.P_mo_355521_c2

open OMA.S_mo_355521_c2

section finitePart

private inductive Point where
  | lower₁ | lower₂ | middle | upper₁ | upper₂

private instance : Finite Point := by
  let index : Point → Fin 5
    | .lower₁ => 0
    | .lower₂ => 1
    | .middle => 2
    | .upper₁ => 3
    | .upper₂ => 4
  apply Finite.of_injective index
  intro x y h
  have hv := congrArg Fin.val h
  cases x <;> cases y <;> first | rfl | simp [index] at hv

private def height : Point → ℕ
  | .lower₁ | .lower₂ => 0
  | .middle => 1
  | .upper₁ | .upper₂ => 2

private instance : PartialOrder Point where
  le x y := x = y ∨ height x < height y
  le_refl x := Or.inl rfl
  le_trans _ _ _ h k := by
    rcases h with rfl | h
    · exact k
    rcases k with rfl | k
    · exact Or.inr h
    · exact Or.inr (h.trans k)
  le_antisymm _ _ h k := h.resolve_right fun h =>
    k.elim (fun e => by simp [e] at h) (fun k => (h.trans k).false)

private def allowed (i : Fin 4) (x : Point) : Prop :=
  match i.val with
  | 0 => False
  | 1 => height x = 0
  | 2 => height x = 2
  | _ => height x ≠ 1

private def test (i : Fin 4) : {x // allowed i x} ↪o Point :=
  OrderEmbedding.subtype _

private theorem extends_into_complete {A B L : Type}
    [PartialOrder A] [PartialOrder B] [CompleteLattice L] (e : A ↪o B) :
    HasRightLifting L e := by
  intro f
  let S (b : B) : Set L := f '' {a | e a ≤ b}
  refine ⟨⟨fun b => sSup (S b), fun b c h => sSup_le_sSup ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, (show e a ≤ b from ha).trans h, rfl⟩
  · intro a
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨a', ha', rfl⟩
      exact f.monotone (e.le_iff_le.mp ha')
    · exact le_sSup ⟨a, le_rfl, rfl⟩

private noncomputable abbrev lattice_of_bounds {L : Type} [PartialOrder L]
    (h : IsLatticePoset L) : Lattice L where
  __ := ‹PartialOrder L›
  sup a b := ((h.2 a b).1).choose
  inf a b := ((h.2 a b).2).choose
  le_sup_left a b := ((h.2 a b).1).choose_spec.1 (show a ∈ ({a, b} : Set L) by simp)
  le_sup_right a b := ((h.2 a b).1).choose_spec.1 (show b ∈ ({a, b} : Set L) by simp)
  sup_le a b c ha hb := ((h.2 a b).1).choose_spec.2 (by simpa using And.intro ha hb)
  inf_le_left a b := ((h.2 a b).2).choose_spec.1 (show a ∈ ({a, b} : Set L) by simp)
  inf_le_right a b := ((h.2 a b).2).choose_spec.1 (show b ∈ ({a, b} : Set L) by simp)
  le_inf c a b ha hb := ((h.2 a b).2).choose_spec.2 (by simpa using And.intro ha hb)

private theorem lift_values {L : Type} [PartialOrder L] (i : Fin 4)
    (lift : HasRightLifting L (test i)) (f : Point → L)
    (hf : ∀ x y, allowed i x → allowed i y → height x < height y → f x ≤ f y) :
    ∃ g : Point →o L, ∀ x, allowed i x → g x = f x := by
  obtain ⟨g, hg⟩ := lift ⟨fun x => f x.val, by
    intro x y h
    change x.val = y.val ∨ height x.val < height y.val at h
    rcases h with h | h
    · change f x.val ≤ f y.val
      rw [h]
    · exact hf _ _ x.property y.property h⟩
  exact ⟨g, fun x hx => hg ⟨x, hx⟩⟩

private theorem upper_exists {L : Type} [PartialOrder L]
    (lift : HasRightLifting L (test 1)) (a b : L) :
    ∃ c, a ≤ c ∧ b ≤ c := by
  let f : Point → L | .lower₂ => b | _ => a
  obtain ⟨g, hg⟩ := lift_values 1 lift f (fun x y hx hy h => by
    change height x = 0 at hx
    change height y = 0 at hy
    omega)
  refine ⟨g .middle, ?_, ?_⟩
  · have he := g.monotone (show Point.lower₁ ≤ Point.middle from Or.inr (by decide))
    rw [hg .lower₁ (by rfl)] at he
    exact he
  · have he := g.monotone (show Point.lower₂ ≤ Point.middle from Or.inr (by decide))
    rw [hg .lower₂ (by rfl)] at he
    exact he

private theorem lower_exists {L : Type} [PartialOrder L]
    (lift : HasRightLifting L (test 2)) (a b : L) :
    ∃ c, c ≤ a ∧ c ≤ b := by
  let f : Point → L | .upper₂ => b | _ => a
  obtain ⟨g, hg⟩ := lift_values 2 lift f (fun x y hx hy h => by
    change height x = 2 at hx
    change height y = 2 at hy
    omega)
  refine ⟨g .middle, ?_, ?_⟩
  · have he := g.monotone (show Point.middle ≤ Point.upper₁ from Or.inr (by decide))
    rw [hg .upper₁ (by rfl)] at he
    exact he
  · have he := g.monotone (show Point.middle ≤ Point.upper₂ from Or.inr (by decide))
    rw [hg .upper₂ (by rfl)] at he
    exact he

private theorem interpolate {L : Type} [PartialOrder L]
    (lift : HasRightLifting L (test 3)) (a b c d : L)
    (hac : a ≤ c) (had : a ≤ d) (hbc : b ≤ c) (hbd : b ≤ d) :
    ∃ z, (a ≤ z ∧ b ≤ z) ∧ (z ≤ c ∧ z ≤ d) := by
  let f : Point → L
    | .lower₁ | .middle => a
    | .lower₂ => b
    | .upper₁ => c
    | .upper₂ => d
  obtain ⟨g, hg⟩ := lift_values 3 lift f (fun x y hx hy h => by
    cases x <;> cases y <;> simp [allowed, height, f] at hx hy h ⊢ <;> assumption)
  refine ⟨g .middle, ⟨?_, ?_⟩, ?_, ?_⟩
  · have he := g.monotone (show Point.lower₁ ≤ Point.middle from Or.inr (by decide))
    rw [hg .lower₁ (by change (0 : ℕ) ≠ 1; decide)] at he
    exact he
  · have he := g.monotone (show Point.lower₂ ≤ Point.middle from Or.inr (by decide))
    rw [hg .lower₂ (by change (0 : ℕ) ≠ 1; decide)] at he
    exact he
  · have he := g.monotone (show Point.middle ≤ Point.upper₁ from Or.inr (by decide))
    rw [hg .upper₁ (by change (2 : ℕ) ≠ 1; decide)] at he
    exact he
  · have he := g.monotone (show Point.middle ≤ Point.upper₂ from Or.inr (by decide))
    rw [hg .upper₂ (by change (2 : ℕ) ≠ 1; decide)] at he
    exact he

theorem finite_main :
    ∃ (k : ℕ) (A B : Fin k → Type) (_ : ∀ i, Finite (A i)) (_ : ∀ i, Finite (B i))
      (_ : ∀ i, PartialOrder (A i)) (_ : ∀ i, PartialOrder (B i)) (e : ∀ i, A i ↪o B i),
      ∀ (L : Type) [Finite L] [PartialOrder L],
        IsLatticePoset L ↔ ∀ i, HasRightLifting L (e i) := by
  classical
  refine ⟨4, (fun i => {x // allowed i x}), (fun _ => Point), (fun _ => inferInstance),
    (fun _ => inferInstance), (fun _ => inferInstance), (fun _ => inferInstance), test, ?_⟩
  intro L _ _
  constructor
  · intro hl i
    let _ : Nonempty L := hl.1
    let _ : Fintype L := Fintype.ofFinite L
    let _ : Lattice L := lattice_of_bounds hl
    let _ : CompleteLattice L := Fintype.toCompleteLatticeOfNonempty L
    exact extends_into_complete (L := L) (test i)
  · intro h
    have nonempty : Nonempty L := by
      obtain ⟨g, _⟩ := h 0 ⟨fun x => False.elim x.property, fun x => False.elim x.property⟩
      exact ⟨g .middle⟩
    refine ⟨nonempty, fun a b => ⟨?_, ?_⟩⟩
    · have hn : (upperBounds ({a, b} : Set L)).Nonempty := by
        obtain ⟨c, hc⟩ := upper_exists (h 1) a b
        exact ⟨c, by simpa using hc⟩
      obtain ⟨c, hc, hmin⟩ := (upperBounds ({a, b} : Set L)).toFinite.exists_minimal hn
      refine ⟨c, hc, fun d hd => ?_⟩
      have hc' : a ≤ c ∧ b ≤ c := by simpa using hc
      have hd' : a ≤ d ∧ b ≤ d := by simpa using hd
      obtain ⟨z, hz, hzc, hzd⟩ := interpolate (h 3) a b c d hc'.1 hd'.1 hc'.2 hd'.2
      exact (hmin (by simpa using hz) hzc).trans hzd
    · have hn : (lowerBounds ({a, b} : Set L)).Nonempty := by
        obtain ⟨c, hc⟩ := lower_exists (h 2) a b
        exact ⟨c, by simpa using hc⟩
      obtain ⟨c, hc, hmax⟩ := (lowerBounds ({a, b} : Set L)).toFinite.exists_maximal hn
      refine ⟨c, hc, fun d hd => ?_⟩
      have hc' : c ≤ a ∧ c ≤ b := by simpa using hc
      have hd' : d ≤ a ∧ d ≤ b := by simpa using hd
      obtain ⟨z, ⟨hcz, hdz⟩, hza, hzb⟩ := interpolate (h 3) c d a b hc'.1 hc'.2 hd'.1 hd'.2
      exact hdz.trans (hmax (by simpa using And.intro hza hzb) hcz)

end finitePart

section completeClassPart

theorem complete_class_main (L : Type) [PartialOrder L] :
    IsCompleteLatticePoset L ↔ ∀ (S T : Type), HasRightLifting L (bipartiteEmbed S T) := by
  constructor
  · intro hL S T f
    obtain ⟨u, hu_ub, hu_least⟩ := (hL (Set.range fun s : S => f (Sum.inl s))).1
    let gFun : BipartiteWithMid S T → L
      | some x => f x
      | none => u
    have hg_mono : Monotone gFun := by
      intro x y hxy
      rcases hxy with rfl | hxy
      · exact le_rfl
      · cases x with
        | none =>
          cases y with
          | none => simp at hxy
          | some y =>
            cases y with
            | inl _ => simp at hxy
            | inr t =>
              apply hu_least
              rintro _ ⟨s, rfl⟩
              exact f.monotone (Or.inr trivial)
        | some x =>
          cases x with
          | inr _ => simp at hxy
          | inl s =>
            cases y with
            | none => exact hu_ub ⟨s, rfl⟩
            | some y =>
              cases y with
              | inl _ => simp at hxy
              | inr t => exact f.monotone (Or.inr trivial)
    exact ⟨⟨gFun, hg_mono⟩, fun _ => rfl⟩
  · intro hLift A
    constructor
    · let fFun : BipartitePoset A (upperBounds A) → L
        | Sum.inl s => s.1
        | Sum.inr t => t.1
      have hf_mono : Monotone fFun := by
        intro x y hxy
        rcases hxy with rfl | hxy
        · exact le_rfl
        · cases x with
          | inr _ => cases y <;> simp at hxy
          | inl s =>
            cases y with
            | inl _ => simp at hxy
            | inr t => exact t.2 s.2
      obtain ⟨g, hg⟩ := hLift A (upperBounds A) ⟨fFun, hf_mono⟩
      refine ⟨g none, ?_, ?_⟩
      · intro a ha
        have hle : g (bipartiteEmbed A (upperBounds A) (Sum.inl ⟨a, ha⟩)) ≤ g none :=
          g.monotone (Or.inr trivial)
        rw [hg (Sum.inl ⟨a, ha⟩)] at hle
        exact hle
      · intro b hb
        have hle : g none ≤ g (bipartiteEmbed A (upperBounds A) (Sum.inr ⟨b, hb⟩)) :=
          g.monotone (Or.inr trivial)
        rw [hg (Sum.inr ⟨b, hb⟩)] at hle
        exact hle
    · let fFun : BipartitePoset (lowerBounds A) A → L
        | Sum.inl s => s.1
        | Sum.inr t => t.1
      have hf_mono : Monotone fFun := by
        intro x y hxy
        rcases hxy with rfl | hxy
        · exact le_rfl
        · cases x with
          | inr _ => cases y <;> simp at hxy
          | inl s =>
            cases y with
            | inl _ => simp at hxy
            | inr t => exact s.2 t.2
      obtain ⟨g, hg⟩ := hLift (lowerBounds A) A ⟨fFun, hf_mono⟩
      refine ⟨g none, ?_, ?_⟩
      · intro a ha
        have hle : g none ≤ g (bipartiteEmbed (lowerBounds A) A (Sum.inr ⟨a, ha⟩)) :=
          g.monotone (Or.inr trivial)
        rw [hg (Sum.inr ⟨a, ha⟩)] at hle
        exact hle
      · intro b hb
        have hle : g (bipartiteEmbed (lowerBounds A) A (Sum.inl ⟨b, hb⟩)) ≤ g none :=
          g.monotone (Or.inr trivial)
        rw [hg (Sum.inl ⟨b, hb⟩)] at hle
        exact hle

end completeClassPart

section noSmallFamilyPart

theorem no_small_family_main :
    ¬ ∃ (I : Type) (A B : I → Type) (_ : ∀ i, PartialOrder (A i)) (_ : ∀ i, PartialOrder (B i))
      (e : ∀ i, A i ↪o B i),
      ∀ (L : Type) [PartialOrder L],
        IsCompleteLatticePoset L ↔ ∀ i, HasRightLifting L (e i) := by
  classical
  rintro ⟨I, A, B, instA, instB, e, hchar⟩
  let μ : Cardinal.{0} := max Cardinal.aleph0 (Cardinal.mk (Σ i : I, A i))
  have hμ_inf : Cardinal.aleph0 ≤ μ := le_max_left _ _
  let κ : Cardinal.{0} := Order.succ μ
  let L : Type := κ.out
  have hcardL : Cardinal.mk L = κ := Cardinal.mk_out κ
  obtain ⟨r, hr, htype⟩ := Cardinal.exists_ord_eq L
  let _ : IsWellOrder L r := hr
  let _ : LinearOrder L := linearOrderOfSTO r
  have hlt_iff : ∀ x y : L, x < y ↔ r x y := fun _ _ => Iff.rfl
  have hle_iff : ∀ x y : L, x ≤ y ↔ x = y ∨ r x y := fun x y => by
    rw [le_iff_eq_or_lt, hlt_iff]
  have hseg_le : ∀ y : L, Cardinal.mk {x : L // x ≤ y} ≤ μ := by
    intro y
    have hlt_ord : Ordinal.typein r y < κ.ord := by
      rw [← hcardL, htype]
      exact Ordinal.typein_lt_type r y
    have hlt_card : (Ordinal.typein r y).card < κ := (Cardinal.lt_ord).mp hlt_ord
    have hcard_lt : Cardinal.mk {x : L // r x y} < κ := by
      simpa [Ordinal.card_typein] using hlt_card
    have hle_lt : Cardinal.mk {x : L // r x y} ≤ μ := Order.lt_succ_iff.mp hcard_lt
    have hsub : Cardinal.mk {x : L // x ≤ y} ≤ Cardinal.mk {x : L // r x y} + 1 := by
      let φ : {x : L // x ≤ y} → Option {x : L // r x y} := fun x =>
        if h : x.1 = y then none
        else some ⟨x.1, ((hle_iff x.1 y).mp x.2).resolve_left h⟩
      have hφ : Function.Injective φ := by
        intro x₁ x₂ h
        dsimp only [φ] at h
        by_cases h1 : x₁.1 = y <;> by_cases h2 : x₂.1 = y
        · exact Subtype.ext (h1.trans h2.symm)
        · simp [h1, h2] at h
        · simp [h1, h2] at h
        · simp only [h1, h2, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at h
          exact Subtype.ext h
      simpa using Cardinal.mk_le_of_injective hφ
    have hadd1 : μ + 1 = μ := Cardinal.add_one_eq hμ_inf
    calc Cardinal.mk {x : L // x ≤ y}
        ≤ Cardinal.mk {x : L // r x y} + 1 := hsub
      _ ≤ μ + 1 := by gcongr
      _ = μ := hadd1
  have hnot_complete : ¬ IsCompleteLatticePoset L := by
    intro hcomp
    obtain ⟨m, hm_ub, _⟩ := (hcomp Set.univ).1
    have hall : ∀ x : L, x ≤ m := fun x => hm_ub (Set.mem_univ x)
    have hcard_le : Cardinal.mk L ≤ Cardinal.mk {x : L // x ≤ m} :=
      Cardinal.mk_le_of_injective (f := fun x : L => (⟨x, hall x⟩ : {x : L // x ≤ m}))
        fun _ _ h => congrArg Subtype.val h
    have hleμ : κ ≤ μ := hcardL ▸ hcard_le.trans (hseg_le m)
    exact (Order.lt_succ μ).not_ge hleμ
  have hlift : ∀ i : I, HasRightLifting L (e i) := by
    intro i f
    have hAi_le : Cardinal.mk (A i) ≤ μ :=
      (Cardinal.mk_le_of_injective (f := fun a : A i => (⟨i, a⟩ : Σ j : I, A j))
        fun _ _ h => by simpa using h).trans (le_max_right _ _)
    let U : Set L := ⋃ a : A i, {x : L | x ≤ f a}
    have hU_le : Cardinal.mk U ≤ μ := by
      calc Cardinal.mk U
          ≤ Cardinal.sum (fun a : A i => Cardinal.mk {x : L | x ≤ f a}) :=
            Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : A i => μ) := Cardinal.sum_le_sum _ _ fun a => hseg_le (f a)
        _ = Cardinal.mk (A i) * μ := by simp [Cardinal.sum_const]
        _ ≤ μ * μ := by gcongr
        _ = μ := Cardinal.mul_eq_self hμ_inf
    have hU_lt : Cardinal.mk U < Cardinal.mk L := by
      rw [hcardL]
      exact hU_le.trans_lt (Order.lt_succ μ)
    have hex_u : ∃ u : L, u ∉ U := by
      by_contra hall
      push Not at hall
      have hEq : U = Set.univ := Set.eq_univ_iff_forall.mpr hall
      have hmk : Cardinal.mk U = Cardinal.mk L := by
        rw [hEq]
        exact Cardinal.mk_univ
      exact hU_lt.ne hmk
    obtain ⟨u, hu⟩ := hex_u
    have hu_bound : ∀ a : A i, f a ≤ u := by
      intro a
      have hnot : ¬ (u ≤ f a) := fun h => hu (Set.mem_iUnion.mpr ⟨a, h⟩)
      exact le_of_lt (lt_of_not_ge hnot)
    let S : B i → Set L := fun b => {y : L | ∀ a : A i, e i a ≤ b → f a ≤ y}
    have hSne : ∀ b : B i, (S b).Nonempty := fun b => ⟨u, fun a _ => hu_bound a⟩
    let gFun : B i → L := fun b => hr.wf.min (S b) (hSne b)
    have hg_mem : ∀ b : B i, gFun b ∈ S b := fun b => hr.wf.min_mem (S b) (hSne b)
    have hg_le : ∀ b : B i, ∀ y ∈ S b, gFun b ≤ y := fun b y hy => by
      have hnot : ¬ r y (gFun b) := hr.wf.not_lt_min (S b) hy
      exact le_of_not_gt ((hlt_iff y (gFun b)).not.mpr hnot)
    have hg_mono : Monotone gFun := by
      intro b₁ b₂ hb
      apply hg_le b₁ (gFun b₂)
      intro a ha
      exact hg_mem b₂ a (ha.trans hb)
    refine ⟨⟨gFun, hg_mono⟩, fun a₀ => le_antisymm ?_ ?_⟩
    · apply hg_le (e i a₀) (f a₀)
      intro a ha
      exact f.monotone ((e i).le_iff_le.mp ha)
    · exact hg_mem (e i a₀) a₀ le_rfl
  exact hnot_complete ((hchar L).mpr hlift)

end noSmallFamilyPart

end OMA.P_mo_355521_c2

theorem OMA.solution : type_of% @OMA.S_mo_355521_c2.main :=
  ⟨OMA.P_mo_355521_c2.finite_main,
   OMA.P_mo_355521_c2.complete_class_main,
   OMA.P_mo_355521_c2.no_small_family_main⟩

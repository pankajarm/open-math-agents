import OMAStatements.S_mo_431372

namespace OMA_mo_431372_Proof

open OMA.S_mo_431372
open Classical

universe u

/-! ### Part 1: `LeastClass` and `ScottQuot` (Universe-Polymorphic) -/

theorem leastClass_iff (M : SetStruct.{u}) (x : M.Dom) :
    LeastClass M x ↔ IsSet M x ∧ ∀ y, M.mem y x → LeastClass M y :=
  ⟨fun h => by cases h with | intro _ hs hsub => exact ⟨hs, hsub⟩,
   fun ⟨hs, hsub⟩ => LeastClass.intro x hs hsub⟩

theorem leastClass_ind (M : SetStruct.{u}) (C : M.Dom → Prop)
    (hC : ∀ x, IsSet M x → (∀ y, M.mem y x → C y) → C x) :
    ∀ x, LeastClass M x → C x :=
  fun _ hx => hx.rec fun y hs _ ih => hC y hs ih

theorem bisim_refl (M : SetStruct.{u}) (x : M.Dom) : Bisim M x x :=
  ⟨Eq, fun _ _ h => h ▸ ⟨fun u hu => ⟨u, hu, rfl⟩, fun v hv => ⟨v, hv, rfl⟩⟩, rfl⟩

theorem bisim_symm {M : SetStruct.{u}} {x y : M.Dom} (h : Bisim M x y) : Bisim M y x :=
  let ⟨R, hR, hxy⟩ := h
  ⟨fun a b => R b a, fun a b hab => ⟨(hR b a hab).2, (hR b a hab).1⟩, hxy⟩

theorem bisim_trans {M : SetStruct.{u}} {x y z : M.Dom} (h1 : Bisim M x y) (h2 : Bisim M y z) :
    Bisim M x z := by
  rcases h1 with ⟨R₁, hR₁, hxy⟩
  rcases h2 with ⟨R₂, hR₂, hyz⟩
  refine ⟨fun a c => ∃ b, R₁ a b ∧ R₂ b c, fun a c ⟨b, hab, hbc⟩ => ⟨?_, ?_⟩, y, hxy, hyz⟩
  · intro u hu
    rcases (hR₁ a b hab).1 u hu with ⟨v, hv, huv⟩
    rcases (hR₂ b c hbc).1 v hv with ⟨w, hw, hvw⟩
    exact ⟨w, hw, v, huv, hvw⟩
  · intro w hw
    rcases (hR₂ b c hbc).2 w hw with ⟨v, hv, hvw⟩
    rcases (hR₁ a b hab).2 v hv with ⟨u, hu, huv⟩
    exact ⟨u, hu, v, huv, hvw⟩

theorem scottQuot_ext (M : SetStruct.{u}) (a b : (ScottQuot M).Dom)
    (h : Coext (ScottQuot M) a b) : a = b := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      apply Quotient.sound
      let R : M.Dom → M.Dom → Prop := fun p q => (p = x.1 ∧ q = y.1) ∨ Bisim M p q
      refine ⟨R, ?_, Or.inl ⟨rfl, rfl⟩⟩
      rintro p q (⟨rfl, rfl⟩ | ⟨R', hR', hpq⟩)
      · constructor
        · intro u hu
          have huI : LeastClass M u := ((leastClass_iff M x.1).mp x.2).2 u hu
          have hmem : (ScottQuot M).mem (Quotient.mk (bisimSetoid M) ⟨u, huI⟩)
                                        (Quotient.mk (bisimSetoid M) x) :=
            ⟨u, hu, bisim_refl M u⟩
          rcases (h (Quotient.mk (bisimSetoid M) ⟨u, huI⟩)).mp hmem with ⟨v, hvy, hvu⟩
          exact ⟨v, hvy, Or.inr (bisim_symm hvu)⟩
        · intro v hv
          have hvI : LeastClass M v := ((leastClass_iff M y.1).mp y.2).2 v hv
          have hmem : (ScottQuot M).mem (Quotient.mk (bisimSetoid M) ⟨v, hvI⟩)
                                        (Quotient.mk (bisimSetoid M) y) :=
            ⟨v, hv, bisim_refl M v⟩
          rcases (h (Quotient.mk (bisimSetoid M) ⟨v, hvI⟩)).mpr hmem with ⟨u, hux, huv⟩
          exact ⟨u, hux, Or.inr huv⟩
      · exact ⟨fun u hu => let ⟨v, hv, huv⟩ := (hR' p q hpq).1 u hu; ⟨v, hv, Or.inr ⟨R', hR', huv⟩⟩,
               fun v hv => let ⟨u, hu, huv⟩ := (hR' p q hpq).2 v hv; ⟨u, hu, Or.inr ⟨R', hR', huv⟩⟩⟩

theorem scottQuot_wf (M : SetStruct.{u}) : WellFounded (ScottQuot M).mem := by
  have hAcc : ∀ x : M.Dom, LeastClass M x →
      ∀ hx : LeastClass M x, Acc (ScottQuot M).mem (Quotient.mk (bisimSetoid M) ⟨x, hx⟩) := by
    intro x hx
    induction hx with
    | intro x _ hsub ih =>
      intro hx'
      apply Acc.intro
      intro z hz
      induction z using Quotient.ind with
      | _ w =>
        rcases hz with ⟨u, hux, huw⟩
        have huI : LeastClass M u := hsub u hux
        have heq : Quotient.mk (bisimSetoid M) w = Quotient.mk (bisimSetoid M) ⟨u, huI⟩ :=
          Quotient.sound (bisim_symm huw)
        rw [heq]
        exact ih u hux huI
  refine ⟨fun a => ?_⟩
  induction a using Quotient.ind with
  | _ x => exact hAcc x.1 x.2 x.2

theorem holds_regularity_of_wf (M : SetStruct.{u}) (hWF : WellFounded M.mem) :
    ∀ ρ, Holds M axiomRegularity ρ := by
  intro ρ a hne
  simp only [Holds, Formula.ex, Formula.and, Formula.neg, consEnv] at hne ⊢
  intro hAll
  have hEx : ∃ x : M.Dom, M.mem x a :=
    Classical.byContradiction fun hn => hne fun x hx => hn ⟨x, hx⟩
  rcases hEx with ⟨x0, hx0⟩
  have hMin : ∀ x : M.Dom, M.mem x a → ∃ y : M.Dom, M.mem y a ∧ ∀ z : M.Dom, M.mem z y → ¬ M.mem z a := by
    intro x
    induction x using hWF.induction with
    | h x ih =>
      intro hxa
      by_cases hdisj : ∀ z : M.Dom, M.mem z x → ¬ M.mem z a
      · exact ⟨x, hxa, hdisj⟩
      · have hExz : ∃ z : M.Dom, M.mem z x ∧ M.mem z a :=
          Classical.byContradiction fun hn =>
            hdisj fun z hzx hza => hn ⟨z, hzx, hza⟩
        rcases hExz with ⟨z, hzx, hza⟩
        exact ih z hzx hza
  rcases hMin x0 hx0 with ⟨y, hya, hdisj⟩
  exact hAll y fun h => h hya hdisj

/-! ### Part 2: Empty Set, Pairing, and Union in `ScottQuot M` for `SatisfiesST M` -/

theorem st_empty (M : SetStruct.{u}) (hST : SatisfiesST M) :
    ∃ e : M.Dom, IsSet M e ∧ ∀ x : M.Dom, ¬ M.mem x e := by
  rcases hST.strongInfinity with ⟨I, hIsI, _⟩
  have hFunc : ExtentFunctional M .bot (fun _ => I) := fun _ _ _ h _ => False.elim h
  rcases hST.extentReplacement .bot (fun _ => I) I hIsI hFunc with ⟨e, hIsE, he⟩
  refine ⟨e, hIsE, fun x hx => ?_⟩
  rcases (he x).mp hx with ⟨_, _, hfalse⟩
  exact hfalse

theorem st_singleton (M : SetStruct.{u}) (hST : SatisfiesST M) (a : M.Dom) :
    ∃ s : M.Dom, IsSet M s ∧ ∀ x : M.Dom, M.mem x s ↔ x = a := by
  rcases st_empty M hST with ⟨e, hIsE, he⟩
  rcases hST.powerSet e hIsE with ⟨pe, hIsPe, hpe⟩
  have he_in : M.mem e pe := (hpe e).mpr ⟨hIsE, fun z hz => False.elim (he z hz)⟩
  have hFunc : ExtentFunctional M (.eq 0 2) (fun _ => a) := by
    intro _ y z hy hz
    simp only [Holds, consEnv] at hy hz
    subst hy; subst hz
    exact fun _ => Iff.rfl
  rcases hST.extentReplacement (.eq 0 2) (fun _ => a) pe hIsPe hFunc with ⟨s, hIsS, hs⟩
  refine ⟨s, hIsS, fun x => ?_⟩
  rw [hs x]
  constructor
  · rintro ⟨_, _, hx⟩; exact hx
  · rintro rfl; exact ⟨e, he_in, rfl⟩

theorem part2 (M : SetStruct.{0}) (hST : SatisfiesST M) :
    (∃ e : (ScottQuot M).Dom, ∀ x, ¬ (ScottQuot M).mem x e) ∧
    (∀ a b : (ScottQuot M).Dom, ∃ p, ∀ x, (ScottQuot M).mem x p ↔ x = a ∨ x = b) ∧
    (∀ a : (ScottQuot M).Dom, ∃ u, ∀ x, (ScottQuot M).mem x u ↔
      ∃ y, (ScottQuot M).mem x y ∧ (ScottQuot M).mem y a) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases st_empty M hST with ⟨e, hIsE, he⟩
    have heI : LeastClass M e := LeastClass.intro e hIsE fun y hy => False.elim (he y hy)
    refine ⟨Quotient.mk (bisimSetoid M) ⟨e, heI⟩, fun x hx => ?_⟩
    induction x using Quotient.ind with
    | _ w => rcases hx with ⟨u, hue, _⟩; exact he u hue
  · intro a b
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        rcases st_singleton M hST x.1 with ⟨sx, hIsSx, hsx⟩
        rcases st_singleton M hST y.1 with ⟨sy, hIsSy, hsy⟩
        rcases hST.finiteUnion sx sy hIsSx hIsSy with ⟨p, hIsP, hp⟩
        have hpI : LeastClass M p := LeastClass.intro p hIsP fun z hz => by
          rcases (hp z).mp hz with (hzx | hzy)
          · rw [(hsx z).mp hzx]; exact x.2
          · rw [(hsy z).mp hzy]; exact y.2
        refine ⟨Quotient.mk (bisimSetoid M) ⟨p, hpI⟩, fun z => ?_⟩
        induction z using Quotient.ind with
        | _ w =>
          change (∃ u, M.mem u p ∧ Bisim M u w.1) ↔ _
          constructor
          · rintro ⟨u, hup, huw⟩
            rcases (hp u).mp hup with (hux | huy)
            · left; rw [(hsx u).mp hux] at huw; exact Quotient.sound (bisim_symm huw)
            · right; rw [(hsy u).mp huy] at huw; exact Quotient.sound (bisim_symm huw)
          · rintro (heq | heq)
            · exact ⟨x.1, (hp x.1).mpr (Or.inl ((hsx x.1).mpr rfl)), bisim_symm (Quotient.exact heq)⟩
            · exact ⟨y.1, (hp y.1).mpr (Or.inr ((hsy y.1).mpr rfl)), bisim_symm (Quotient.exact heq)⟩
  · intro a
    induction a using Quotient.ind with
    | _ x =>
      have hIsX : IsSet M x.1 := ((leastClass_iff M x.1).mp x.2).1
      rcases hST.infiniteUnion x.1 hIsX with ⟨u, hIsU, hu⟩
      have huI : LeastClass M u := LeastClass.intro u hIsU fun z hz => by
        rcases (hu z).mp hz with ⟨y, hzy, hyx⟩
        have hyI : LeastClass M y := ((leastClass_iff M x.1).mp x.2).2 y hyx
        exact ((leastClass_iff M y).mp hyI).2 z hzy
      refine ⟨Quotient.mk (bisimSetoid M) ⟨u, huI⟩, fun z => ?_⟩
      induction z using Quotient.ind with
      | _ w =>
        change (∃ t, M.mem t u ∧ Bisim M t w.1) ↔ _
        constructor
        · rintro ⟨t, htu, htw⟩
          rcases (hu t).mp htu with ⟨y, hty, hyx⟩
          have hyI : LeastClass M y := ((leastClass_iff M x.1).mp x.2).2 y hyx
          exact ⟨Quotient.mk (bisimSetoid M) ⟨y, hyI⟩, ⟨t, hty, htw⟩, ⟨y, hyx, bisim_refl M y⟩⟩
        · rintro ⟨qy, hwy, hyx⟩
          induction qy using Quotient.ind with
          | _ y =>
            rcases hyx with ⟨y', hy'x, hy'y⟩
            rcases hwy with ⟨t, hty, htw⟩
            rcases hy'y with ⟨R, hR, hy'yR⟩
            rcases (hR y' y.1 hy'yR).2 t hty with ⟨t', ht'y', ht't⟩
            exact ⟨t', (hu t').mpr ⟨y', ht'y', hy'x⟩, bisim_trans ⟨R, hR, ht't⟩ htw⟩

/-! ### Part 3: Well-Founded ZF Models Satisfy ST and `ScottQuot M ≅ M` -/

theorem zf_isSet {M : SetStruct.{u}} (hZF : SatisfiesZF M) (x : M.Dom) : IsSet M x :=
  let ⟨p, hp⟩ := hZF.pairing x x
  ⟨p, (hp x).mpr (Or.inl rfl)⟩

theorem zf_leastClass {M : SetStruct.{u}} (hZF : SatisfiesZF M) (hWF : WellFounded M.mem)
    (x : M.Dom) : LeastClass M x :=
  hWF.induction x fun y ih => LeastClass.intro y (zf_isSet hZF y) ih

theorem zf_bisim_eq {M : SetStruct.{u}} (hZF : SatisfiesZF M) (hWF : WellFounded M.mem) :
    ∀ x y : M.Dom, Bisim M x y → x = y := by
  intro x
  induction x using hWF.induction with
  | h x ih =>
    intro y ⟨R, hR, hxy⟩
    apply hZF.extensionality
    intro z
    constructor
    · intro hzx
      rcases (hR x y hxy).1 z hzx with ⟨v, hvy, hzv⟩
      have heq : z = v := ih z hzx v ⟨R, hR, hzv⟩
      rwa [heq]
    · intro hzy
      rcases (hR x y hxy).2 z hzy with ⟨u, hux, huz⟩
      have heq : u = z := ih u hux z ⟨R, hR, huz⟩
      rwa [← heq]

theorem holds_iso {M N : SetStruct.{u}} (e : SetStructIso M N) :
    ∀ (φ : Formula) (ρ : Nat → M.Dom),
      Holds M φ ρ ↔ Holds N φ (fun n => e.toFun (ρ n))
  | .eq i j, ρ => by
      simp only [Holds]
      exact ⟨fun h => congrArg e.toFun h, fun h => by
        have := congrArg e.invFun h; simpa [e.left_inv] using this⟩
  | .mem i j, ρ => e.map_mem (ρ i) (ρ j)
  | .bot, _ => Iff.rfl
  | .imp φ ψ, ρ => imp_congr (holds_iso e φ ρ) (holds_iso e ψ ρ)
  | .all φ, ρ => by
      simp only [Holds]
      constructor
      · intro h y
        have h1 := (holds_iso e φ (consEnv (e.invFun y) ρ)).mp (h (e.invFun y))
        have hcomp : (fun n => e.toFun (consEnv (e.invFun y) ρ n)) =
            consEnv y (fun n => e.toFun (ρ n)) := by
          funext n; cases n with | zero => exact e.right_inv y | succ _ => rfl
        rwa [hcomp] at h1
      · intro h x
        have h1 := h (e.toFun x)
        have hcomp : (fun n => e.toFun (consEnv x ρ n)) =
            consEnv (e.toFun x) (fun n => e.toFun (ρ n)) := by
          funext n; cases n with | zero => rfl | succ _ => rfl
        rw [holds_iso e φ, hcomp]
        exact h1

def zfScottIso {M : SetStruct.{u}} (hZF : SatisfiesZF M) (hWF : WellFounded M.mem) :
    SetStructIso (ScottQuot M) M where
  toFun := Quotient.lift (fun x => x.1) (fun _ _ h => zf_bisim_eq hZF hWF _ _ h)
  invFun := fun x => Quotient.mk (bisimSetoid M) ⟨x, zf_leastClass hZF hWF x⟩
  left_inv := fun q => by
    induction q using Quotient.ind with
    | _ x => exact Quotient.sound (bisim_refl M x.1)
  right_inv := fun _ => rfl
  map_mem := fun a b => by
    induction a using Quotient.ind with
    | _ x =>
      induction b using Quotient.ind with
      | _ y =>
        change (∃ u, M.mem u y.1 ∧ Bisim M u x.1) ↔ M.mem x.1 y.1
        constructor
        · rintro ⟨u, huy, hux⟩
          rw [← zf_bisim_eq hZF hWF u x.1 hux]
          exact huy
        · intro hxy
          exact ⟨x.1, hxy, bisim_refl M x.1⟩

/-- Formula asserting `x` is in every set `v` containing `∅` and closed under power set:
`∀ v, (∀ w, Empty(w) → w ∈ v) → (∀ w u, w ∈ v → PowerSet(u, w) → u ∈ v) → x ∈ v`. -/
def fmInStrongInf (x : Nat) : Formula :=
  .all (.imp
    (.all (.imp (fmEmpty 0) (.mem 0 1)))
    (.imp
      (.all (.all (.imp (.mem 1 2) (.imp (fmPowerSet 0 1) (.mem 0 2)))))
      (.mem (x + 1) 0)))

/-- Formula asserting `g` is a Kuratowski-pair witness that `y = P^n(∅)` (with `n` at index 1, `y` at 0). -/
def fmIterPowStep : Formula :=
  -- Inside `∃ g` (g at 0, y at 1, n at 2):
  -- `(n, y) ∈ g` ∧ `∀ k w, (k, w) ∈ g → (Empty(k) ∧ Empty(w)) ∨ (∃ k' w', Succ(k, k') ∧ PowerSet(w, w') ∧ (k', w') ∈ g)`
  .ex (.and
    (fmRelMem 0 2 1)
    (.all (.all (.imp (fmRelMem 2 1 0)
      (.or
        (.and (fmEmpty 1) (fmEmpty 0))
        (.ex (.ex (.and (fmSucc 3 1) (.and (fmPowerSet 2 0) (fmRelMem 4 1 0))))))))))

theorem holds_and {M : SetStruct.{u}} {φ ψ : Formula} {ρ : Nat → M.Dom} :
    Holds M (.and φ ψ) ρ ↔ Holds M φ ρ ∧ Holds M ψ ρ := by
  simp only [Formula.and, Formula.neg, Holds]
  exact ⟨fun h => ⟨Classical.byContradiction fun h1 => h fun hp _ => h1 hp,
                   Classical.byContradiction fun h2 => h fun _ hq => h2 hq⟩,
         fun ⟨hp, hq⟩ h => h hp hq⟩

theorem holds_or {M : SetStruct.{u}} {φ ψ : Formula} {ρ : Nat → M.Dom} :
    Holds M (.or φ ψ) ρ ↔ Holds M φ ρ ∨ Holds M ψ ρ := by
  simp only [Formula.or, Formula.neg, Holds]
  exact ⟨fun h => if hp : Holds M φ ρ then Or.inl hp else Or.inr (h hp),
         fun h hn => h.elim (fun hp => False.elim (hn hp)) id⟩

theorem holds_iff {M : SetStruct.{u}} {φ ψ : Formula} {ρ : Nat → M.Dom} :
    Holds M (.iff φ ψ) ρ ↔ (Holds M φ ρ ↔ Holds M ψ ρ) := by
  simp only [Formula.iff, holds_and, Holds]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

theorem holds_ex {M : SetStruct.{u}} {φ : Formula} {ρ : Nat → M.Dom} :
    Holds M (.ex φ) ρ ↔ ∃ x : M.Dom, Holds M φ (consEnv x ρ) := by
  simp only [Formula.ex, Formula.neg, Holds]
  exact ⟨fun h => Classical.byContradiction fun hn => h fun x hx => hn ⟨x, hx⟩,
         fun ⟨x, hx⟩ h => h x hx⟩

theorem holds_fmEmpty {M : SetStruct.{u}} {e : Nat} {ρ : Nat → M.Dom} :
    Holds M (fmEmpty e) ρ ↔ ∀ u : M.Dom, ¬ M.mem u (ρ e) := by
  simp [fmEmpty, Formula.neg, Holds, consEnv]

theorem holds_fmSubset {M : SetStruct.{u}} {a b : Nat} {ρ : Nat → M.Dom} :
    Holds M (fmSubset a b) ρ ↔ Subset M (ρ a) (ρ b) := by
  simp only [fmSubset, Holds, consEnv]
  exact Iff.rfl

theorem holds_fmPowerSet {M : SetStruct.{u}} {p a : Nat} {ρ : Nat → M.Dom} :
    Holds M (fmPowerSet p a) ρ ↔ ∀ x : M.Dom, M.mem x (ρ p) ↔ Subset M x (ρ a) := by
  simp [fmPowerSet, Holds, holds_iff, holds_fmSubset, consEnv]

theorem holds_fmSucc {M : SetStruct.{u}} {s x : Nat} {ρ : Nat → M.Dom} :
    Holds M (fmSucc s x) ρ ↔ ∀ z : M.Dom, M.mem z (ρ s) ↔ M.mem z (ρ x) ∨ z = ρ x := by
  simp [fmSucc, Holds, holds_iff, holds_or, consEnv]

theorem holds_fmUnorderedPair {M : SetStruct.{u}} {u a b : Nat} {ρ : Nat → M.Dom} :
    Holds M (fmUnorderedPair u a b) ρ ↔ ∀ z : M.Dom, M.mem z (ρ u) ↔ z = ρ a ∨ z = ρ b := by
  simp [fmUnorderedPair, Holds, holds_iff, holds_or, consEnv]

def IsKuratowskiPair (M : SetStruct.{u}) (p a b : M.Dom) : Prop :=
  ∃ s u : M.Dom,
    (∀ z, M.mem z s ↔ z = a ∨ z = a) ∧
    (∀ z, M.mem z u ↔ z = a ∨ z = b) ∧
    (∀ z, M.mem z p ↔ z = s ∨ z = u)

theorem holds_fmOrderedPair {M : SetStruct.{u}} {p a b : Nat} {ρ : Nat → M.Dom} :
    Holds M (fmOrderedPair p a b) ρ ↔ IsKuratowskiPair M (ρ p) (ρ a) (ρ b) := by
  simp only [fmOrderedPair, holds_ex, holds_and, holds_fmUnorderedPair, consEnv, IsKuratowskiPair]

theorem holds_fmRelMem {M : SetStruct.{u}} {f x y : Nat} {ρ : Nat → M.Dom} :
    Holds M (fmRelMem f x y) ρ ↔ ∃ p : M.Dom, M.mem p (ρ f) ∧ IsKuratowskiPair M p (ρ x) (ρ y) := by
  simp only [fmRelMem, holds_ex, holds_and, Holds, holds_fmOrderedPair, consEnv]

theorem zf_kuratowski_exists {M : SetStruct.{u}} (hZF : SatisfiesZF M) (a b : M.Dom) :
    ∃ p : M.Dom, IsKuratowskiPair M p a b := by
  rcases hZF.pairing a a with ⟨s, hs⟩
  rcases hZF.pairing a b with ⟨u, hu⟩
  rcases hZF.pairing s u with ⟨p, hp⟩
  exact ⟨p, s, u, hs, hu, hp⟩

theorem zf_kuratowski_inj {M : SetStruct.{u}} (hZF : SatisfiesZF M)
    {p a₁ b₁ a₂ b₂ : M.Dom} (h1 : IsKuratowskiPair M p a₁ b₁) (h2 : IsKuratowskiPair M p a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases h1 with ⟨s₁, u₁, hs₁, hu₁, hp₁⟩
  rcases h2 with ⟨s₂, u₂, hs₂, hu₂, hp₂⟩
  have hs₁_in : s₁ = s₂ ∨ s₁ = u₂ := (hp₂ s₁).mp ((hp₁ s₁).mpr (Or.inl rfl))
  have ha : a₁ = a₂ := by
    cases hs₁_in with
    | inl h =>
        subst h
        exact ((hs₂ a₁).mp ((hs₁ a₁).mpr (Or.inl rfl))).elim id id
    | inr h =>
        subst h
        exact (((hs₁ a₂).mp ((hu₂ a₂).mpr (Or.inl rfl))).elim id id).symm
  subst ha
  have hs_eq : s₁ = s₂ := hZF.extensionality _ _ fun z => (hs₁ z).trans (hs₂ z).symm
  subst hs_eq
  refine ⟨rfl, ?_⟩
  have hu₁_in : u₁ = s₁ ∨ u₁ = u₂ := (hp₂ u₁).mp ((hp₁ u₁).mpr (Or.inr rfl))
  cases hu₁_in with
  | inl h =>
      subst h
      have hb₁ : b₁ = a₁ := ((hs₁ b₁).mp ((hu₁ b₁).mpr (Or.inr rfl))).elim id id
      have hu₂_eq : u₂ = u₁ := ((hp₁ u₂).mp ((hp₂ u₂).mpr (Or.inr rfl))).elim id id
      subst hu₂_eq
      have hb₂ : b₂ = a₁ := ((hs₁ b₂).mp ((hu₂ b₂).mpr (Or.inr rfl))).elim id id
      exact hb₁.trans hb₂.symm
  | inr h =>
      subst h
      cases (hu₂ b₁).mp ((hu₁ b₁).mpr (Or.inr rfl)) with
      | inr hb => exact hb
      | inl hb₁a =>
          subst hb₁a
          exact (((hu₁ b₂).mp ((hu₂ b₂).mpr (Or.inr rfl))).elim id id).symm

theorem zf_binUnion {M : SetStruct.{u}} (hZF : SatisfiesZF M) (a b : M.Dom) :
    ∃ u : M.Dom, ∀ x : M.Dom, M.mem x u ↔ M.mem x a ∨ M.mem x b := by
  rcases hZF.pairing a b with ⟨p, hp⟩
  rcases hZF.union p with ⟨u, hu⟩
  refine ⟨u, fun x => ?_⟩
  rw [hu x]
  exact ⟨fun ⟨y, hxy, hyp⟩ => ((hp y).mp hyp).elim (fun h => Or.inl (h ▸ hxy)) (fun h => Or.inr (h ▸ hxy)),
         fun h => h.elim (fun hxa => ⟨a, hxa, (hp a).mpr (Or.inl rfl)⟩)
                         (fun hxb => ⟨b, hxb, (hp b).mpr (Or.inr rfl)⟩)⟩

theorem zf_satisfiesST {M : SetStruct.{u}} (hZF : SatisfiesZF M) (hWF : WellFounded M.mem) :
    SatisfiesST M := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- strongInfinity
    rcases hZF.infinity with ⟨ω, ⟨e, heω, heEmpty⟩, hωSucc⟩
    have hIterFunc : ∀ n y z : M.Dom,
        Holds M fmIterPowStep (consEnv y (consEnv n (fun _ => e))) →
        Holds M fmIterPowStep (consEnv z (consEnv n (fun _ => e))) → y = z := by
      intro n
      induction n using hWF.induction with
      | h n ih =>
        intro y z hy hz
        simp only [fmIterPowStep, holds_ex, holds_and, Holds, holds_fmRelMem, holds_or,
          holds_fmEmpty, holds_fmSucc, holds_fmPowerSet, consEnv] at hy hz
        rcases hy with ⟨g₁, hg₁_ny, hg₁_step⟩
        rcases hz with ⟨g₂, hg₂_nz, hg₂_step⟩
        rcases hg₁_step n y hg₁_ny with (⟨hnE, hyE⟩ | ⟨n₁, w₁, hsn₁, hpw₁, hg₁_prev⟩) <;>
        rcases hg₂_step n z hg₂_nz with (⟨hnE2, hzE⟩ | ⟨n₂, w₂, hsn₂, hpw₂, hg₂_prev⟩)
        · exact hZF.extensionality y z fun u => ⟨fun h => False.elim (hyE u h), fun h => False.elim (hzE u h)⟩
        · exact False.elim (hnE n₂ ((hsn₂ n₂).mpr (Or.inr rfl)))
        · exact False.elim (hnE2 n₁ ((hsn₁ n₁).mpr (Or.inr rfl)))
        · have hn12 : n₁ = n₂ := by
            -- n₁ ∈ n = n₂ ∪ {n₂}, and n₂ ∈ n = n₁ ∪ {n₁}; by WellFounded, n₁ = n₂!
            rcases (hsn₂ n₁).mp ((hsn₁ n₁).mpr (Or.inr rfl)) with (h12 | rfl)
            · rcases (hsn₁ n₂).mp ((hsn₂ n₂).mpr (Or.inr rfl)) with (h21 | rfl)
              · exfalso
                -- 2-cycle n₁ ∈ n₂ ∈ n₁ contradicts WellFounded M.mem!
                have hAcc : ∀ a b : M.Dom, M.mem a b → M.mem b a → False := by
                  intro a
                  induction a using hWF.induction with
                  | h a iha => intro b hab hba; exact iha b hba a hba hab
                exact hAcc n₁ n₂ h12 h21
              · rfl
            · rfl
          subst hn12
          have hmem : M.mem n₁ n := (hsn₁ n₁).mpr (Or.inr rfl)
          have hw12 : w₁ = w₂ := ih n₁ hmem w₁ w₂
            (by simp only [fmIterPowStep, holds_ex, holds_and, Holds, holds_fmRelMem, holds_or,
                  holds_fmEmpty, holds_fmSucc, holds_fmPowerSet, consEnv]
                exact ⟨g₁, hg₁_prev, hg₁_step⟩)
            (by simp only [fmIterPowStep, holds_ex, holds_and, Holds, holds_fmRelMem, holds_or,
                  holds_fmEmpty, holds_fmSucc, holds_fmPowerSet, consEnv]
                exact ⟨g₂, hg₂_prev, hg₂_step⟩)
          subst hw12
          exact hZF.extensionality y z fun u => (hpw₁ u).trans (hpw₂ u).symm
    rcases hZF.replacement fmIterPowStep (fun _ => e) ω hIterFunc with ⟨R, hR⟩
    -- Separate I = { y ∈ R | fmInStrongInf 0 y }
    have hInStrongInf_iff : ∀ (y : M.Dom) (ρ : Nat → M.Dom),
        Holds M (fmInStrongInf 0) (consEnv y ρ) ↔
        ∀ v : M.Dom, IsSet M v →
          (∀ w : M.Dom, IsSet M w → (∀ u : M.Dom, ¬ M.mem u w) → M.mem w v) →
          (∀ w u : M.Dom, IsSet M w → IsSet M u → M.mem w v →
            (∀ z : M.Dom, M.mem z u ↔ IsSet M z ∧ Subset M z w) → M.mem u v) →
          M.mem y v := by
      intro y ρ
      simp only [fmInStrongInf, Holds, holds_fmEmpty, holds_fmPowerSet, consEnv]
      constructor
      · intro h v _ hE hP
        exact h v (fun w hw => hE w (zf_isSet hZF w) hw)
          (fun w u hw hu => hP w u (zf_isSet hZF w) (zf_isSet hZF u) hw
            (fun z => (hu z).trans ⟨fun hs => ⟨zf_isSet hZF z, hs⟩, fun ⟨_, hs⟩ => hs⟩))
      · intro h v hE hP
        exact h v (zf_isSet hZF v) (fun w _ hw => hE w hw)
          (fun w u _ _ hw hu => hP w u hw (fun z => (hu z).trans ⟨fun ⟨_, hs⟩ => hs, fun hs => ⟨zf_isSet hZF z, hs⟩⟩))
    let ψ : Formula := .and (.eq 0 1) (fmInStrongInf 0)
    have hψFunc : ∀ x y z : M.Dom,
        Holds M ψ (consEnv y (consEnv x (fun _ => e))) →
        Holds M ψ (consEnv z (consEnv x (fun _ => e))) → y = z := by
      intro _ y z hy hz
      rw [holds_and] at hy hz
      exact hy.1.trans hz.1.symm
    rcases hZF.replacement ψ (fun _ => e) R hψFunc with ⟨I, hI⟩
    have hI_iff : ∀ y : M.Dom, M.mem y I ↔ M.mem y R ∧
        ∀ v : M.Dom, IsSet M v →
          (∀ w : M.Dom, IsSet M w → (∀ u : M.Dom, ¬ M.mem u w) → M.mem w v) →
          (∀ w u : M.Dom, IsSet M w → IsSet M u → M.mem w v →
            (∀ z : M.Dom, M.mem z u ↔ IsSet M z ∧ Subset M z w) → M.mem u v) →
          M.mem y v := by
      intro y
      rw [hI y]
      constructor
      · rintro ⟨x, hxR, hψ⟩
        rw [holds_and] at hψ
        have heq : y = x := hψ.1
        subst heq
        exact ⟨hxR, (hInStrongInf_iff y _).mp hψ.2⟩
      · rintro ⟨hyR, hAll⟩
        exact ⟨y, hyR, holds_and.mpr ⟨rfl, (hInStrongInf_iff y _).mpr hAll⟩⟩
    -- Show e ∈ R and R is closed under powerSet
    have he_in_R : M.mem e R := by
      rw [hR e]
      refine ⟨e, heω, ?_⟩
      simp only [fmIterPowStep, holds_ex, holds_and, Holds, holds_fmRelMem, holds_or,
        holds_fmEmpty, holds_fmSucc, holds_fmPowerSet, consEnv]
      rcases zf_kuratowski_exists hZF e e with ⟨p, hp⟩
      rcases hZF.pairing p p with ⟨g, hg⟩
      refine ⟨g, ⟨p, (hg p).mpr (Or.inl rfl), hp⟩, fun k w ⟨p', hp'g, hp'kw⟩ => ?_⟩
      have hpeq : p' = p := (hg p').mp hp'g |>.elim id id
      subst hpeq
      rcases zf_kuratowski_inj hZF hp'kw hp with ⟨rfl, rfl⟩
      exact Or.inl ⟨heEmpty, heEmpty⟩
    have hR_pow : ∀ w u : M.Dom, M.mem w R →
        (∀ z : M.Dom, M.mem z u ↔ IsSet M z ∧ Subset M z w) → M.mem u R := by
      intro w u hwR huPow
      rw [hR w] at hwR
      rcases hwR with ⟨n, hnω, hStep⟩
      rcases hωSucc n hnω with ⟨s, hsω, hsSucc⟩
      rw [hR u]
      refine ⟨s, hsω, ?_⟩
      simp only [fmIterPowStep, holds_ex, holds_and, Holds, holds_fmRelMem, holds_or,
        holds_fmEmpty, holds_fmSucc, holds_fmPowerSet, consEnv] at hStep ⊢
      rcases hStep with ⟨g, hg_nw, hg_step⟩
      rcases zf_kuratowski_exists hZF s u with ⟨p, hp⟩
      rcases hZF.pairing p p with ⟨sp, hsp⟩
      rcases zf_binUnion hZF g sp with ⟨g', hg'⟩
      refine ⟨g', ⟨p, (hg' p).mpr (Or.inr ((hsp p).mpr (Or.inl rfl))), hp⟩, ?_⟩
      intro k v ⟨p', hp'g', hp'kv⟩
      rcases (hg' p').mp hp'g' with (hp'g | hp'sp)
      · rcases hg_step k v ⟨p', hp'g, hp'kv⟩ with (hE | ⟨k', v', hsk', hpv', ⟨q, hqg, hq⟩⟩)
        · exact Or.inl hE
        · exact Or.inr ⟨k', v', hsk', hpv', ⟨q, (hg' q).mpr (Or.inl hqg), hq⟩⟩
      · have hpeq : p' = p := ((hsp p').mp hp'sp).elim id id
        subst hpeq
        rcases zf_kuratowski_inj hZF hp'kv hp with ⟨rfl, rfl⟩
        rcases hg_nw with ⟨q, hqg, hq⟩
        exact Or.inr ⟨n, w, hsSucc, fun z => (huPow z).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨zf_isSet hZF z, h⟩⟩,
          ⟨q, (hg' q).mpr (Or.inl hqg), hq⟩⟩
    -- Now I satisfies strongInfinity!
    refine ⟨I, zf_isSet hZF I, fun x => ⟨fun hxI => (hI_iff x).mp hxI |>.2, fun hAll => ?_⟩⟩
    apply hAll I (zf_isSet hZF I)
    · intro w _ hwEmpty
      have hwe : w = e := hZF.extensionality w e fun z =>
        ⟨fun h => False.elim (hwEmpty z h), fun h => False.elim (heEmpty z h)⟩
      rw [hwe]
      exact (hI_iff e).mpr ⟨he_in_R, fun v _ hE _ => hE e (zf_isSet hZF e) heEmpty⟩
    · intro w u _ _ hwI huPow
      rcases (hI_iff w).mp hwI with ⟨hwR, hwAll⟩
      exact (hI_iff u).mpr ⟨hR_pow w u hwR huPow,
        fun v hIsV hE hP => hP w u (zf_isSet hZF w) (zf_isSet hZF u) (hwAll v hIsV hE hP) huPow⟩
  · -- finiteUnion
    intro a b _ _
    rcases hZF.pairing a b with ⟨p, hp⟩
    rcases hZF.union p with ⟨u, hu⟩
    refine ⟨u, zf_isSet hZF u, fun x => ?_⟩
    rw [hu x]
    constructor
    · rintro ⟨y, hxy, hyp⟩
      rcases (hp y).mp hyp with (rfl | rfl)
      · exact Or.inl hxy
      · exact Or.inr hxy
    · rintro (hxa | hxb)
      · exact ⟨a, hxa, (hp a).mpr (Or.inl rfl)⟩
      · exact ⟨b, hxb, (hp b).mpr (Or.inr rfl)⟩
  · -- infiniteUnion
    intro a _
    rcases hZF.union a with ⟨u, hu⟩
    exact ⟨u, zf_isSet hZF u, hu⟩
  · -- powerSet
    intro a _
    rcases hZF.powerSet a with ⟨p, hp⟩
    exact ⟨p, zf_isSet hZF p, fun x => (hp x).trans ⟨fun h => ⟨zf_isSet hZF x, h⟩, fun ⟨_, h⟩ => h⟩⟩
  · -- extentReplacement
    intro φ ρ a _ hFunc
    rcases hZF.replacement φ ρ a (fun x y z hy hz => hZF.extensionality y z (hFunc x y z hy hz)) with ⟨r, hr⟩
    exact ⟨r, zf_isSet hZF r, hr⟩

theorem part3 (M : SetStruct.{0}) (hZF : SatisfiesZF M) (hWF : WellFounded M.mem) :
    SatisfiesST M ∧
    (∀ x : M.Dom, LeastClass M x) ∧
    (∃ e : SetStructIso (ScottQuot M) M,
      ∀ (φ : Formula) (ρ : Nat → (ScottQuot M).Dom),
        Holds (ScottQuot M) φ ρ ↔ Holds M φ (fun n => e.toFun (ρ n))) ∧
    ((∀ ρ, Holds M (.neg axiomAC) ρ) → (∀ ρ, Holds (ScottQuot M) (.neg axiomAC) ρ)) ∧
    ((∀ ρ, Holds M (.neg axiomCH) ρ) → (∀ ρ, Holds (ScottQuot M) (.neg axiomCH) ρ)) := by
  let e := zfScottIso hZF hWF
  refine ⟨zf_satisfiesST hZF hWF, zf_leastClass hZF hWF, ⟨e, holds_iso e⟩, ?_, ?_⟩
  · intro h ρ
    exact (holds_iso e (.neg axiomAC) ρ).mpr (h (fun n => e.toFun (ρ n)))
  · intro h ρ
    exact (holds_iso e (.neg axiomCH) ρ).mpr (h (fun n => e.toFun (ρ n)))

/-! ### Part 4: Well-Founded ZF Model in `Type 1` (`PSet` / Aczel's `V`) -/

inductive PSet : Type 1
  | mk (α : Type) (A : α → PSet) : PSet

def PSet.Equiv : PSet → PSet → Prop
  | .mk _ A, .mk _ B =>
      (∀ a, ∃ b, PSet.Equiv (A a) (B b)) ∧
      (∀ b, ∃ a, PSet.Equiv (A a) (B b))

theorem PSet.Equiv.refl : ∀ x : PSet, PSet.Equiv x x
  | .mk _ A => ⟨fun a => ⟨a, PSet.Equiv.refl (A a)⟩, fun b => ⟨b, PSet.Equiv.refl (A b)⟩⟩

theorem PSet.Equiv.symm : ∀ {x y : PSet}, PSet.Equiv x y → PSet.Equiv y x
  | .mk _ _, .mk _ _, ⟨h1, h2⟩ =>
      ⟨fun b => let ⟨a, hab⟩ := h2 b; ⟨a, PSet.Equiv.symm hab⟩,
       fun a => let ⟨b, hab⟩ := h1 a; ⟨b, PSet.Equiv.symm hab⟩⟩

theorem PSet.Equiv.trans : ∀ {x y z : PSet}, PSet.Equiv x y → PSet.Equiv y z → PSet.Equiv x z
  | .mk _ _, .mk _ _, .mk _ _, ⟨h12, h21⟩, ⟨h23, h32⟩ =>
      ⟨fun a => let ⟨b, hab⟩ := h12 a; let ⟨c, hbc⟩ := h23 b; ⟨c, PSet.Equiv.trans hab hbc⟩,
       fun c => let ⟨b, hbc⟩ := h32 c; let ⟨a, hab⟩ := h21 b; ⟨a, PSet.Equiv.trans hab hbc⟩⟩

def psetSetoid : Setoid PSet where
  r := PSet.Equiv
  iseqv := ⟨PSet.Equiv.refl, PSet.Equiv.symm, PSet.Equiv.trans⟩

def PSet.Mem (x : PSet) : PSet → Prop
  | .mk _ B => ∃ b, PSet.Equiv x (B b)

theorem PSet.Mem.congr {x₁ x₂ y₁ y₂ : PSet} (hx : PSet.Equiv x₁ x₂) (hy : PSet.Equiv y₁ y₂) :
    PSet.Mem x₁ y₁ ↔ PSet.Mem x₂ y₂ := by
  cases y₁ with | mk _ B₁ =>
  cases y₂ with | mk _ B₂ =>
  constructor
  · rintro ⟨b₁, hxb₁⟩
    rcases hy.1 b₁ with ⟨b₂, hb12⟩
    exact ⟨b₂, PSet.Equiv.trans (PSet.Equiv.symm hx) (PSet.Equiv.trans hxb₁ hb12)⟩
  · rintro ⟨b₂, hxb₂⟩
    rcases hy.2 b₂ with ⟨b₁, hb12⟩
    exact ⟨b₁, PSet.Equiv.trans hx (PSet.Equiv.trans hxb₂ (PSet.Equiv.symm hb12))⟩

def ZFModel : SetStruct.{1} where
  Dom := Quotient psetSetoid
  mem := Quotient.lift₂ PSet.Mem (fun _ _ _ _ hx hy => propext (PSet.Mem.congr hx hy))

theorem zfModel_wf : WellFounded ZFModel.mem := by
  have hAcc : ∀ x : PSet, Acc ZFModel.mem (Quotient.mk psetSetoid x) := by
    intro x
    induction x with
    | mk α A ih =>
      apply Acc.intro
      intro y hy
      induction y using Quotient.ind with
      | _ y =>
        rcases hy with ⟨a, hya⟩
        have heq : Quotient.mk psetSetoid y = Quotient.mk psetSetoid (A a) := Quotient.sound hya
        rw [heq]
        exact ih a
  exact ⟨fun q => Quotient.ind hAcc q⟩

def psetEmpty : PSet := .mk PEmpty PEmpty.elim

def psetSucc (x : PSet) : PSet :=
  match x with
  | .mk α A => .mk (Option α) (fun | none => .mk α A | some a => A a)

def psetNat : Nat → PSet
  | 0 => psetEmpty
  | n + 1 => psetSucc (psetNat n)

def PSet.TypeOf : PSet → Type
  | .mk α _ => α

def PSet.FuncOf : (x : PSet) → x.TypeOf → PSet
  | .mk _ A => A

theorem psetMem_of_funcOf (x : PSet) (j : x.TypeOf) {z : PSet} (h : PSet.Equiv z (x.FuncOf j)) :
    PSet.Mem z x := by
  cases x; exact ⟨j, h⟩

theorem zfModel_satisfiesZF : SatisfiesZF ZFModel where
  extensionality a b h := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    cases x with | mk α A =>
    cases y with | mk β B =>
    apply Quotient.sound
    constructor
    · intro a
      exact (h (Quotient.mk psetSetoid (A a))).mp ⟨a, PSet.Equiv.refl _⟩
    · intro b
      rcases (h (Quotient.mk psetSetoid (B b))).mpr ⟨b, PSet.Equiv.refl _⟩ with ⟨a, hba⟩
      exact ⟨a, PSet.Equiv.symm hba⟩
  regularity a hne := by
    rcases hne with ⟨x0, hx0⟩
    have hMin : ∀ x : ZFModel.Dom, ZFModel.mem x a →
        ∃ y : ZFModel.Dom, ZFModel.mem y a ∧ ∀ z : ZFModel.Dom, ZFModel.mem z y → ¬ ZFModel.mem z a := by
      intro x
      induction x using zfModel_wf.induction with
      | h x ih =>
        intro hxa
        by_cases hdisj : ∀ z, ZFModel.mem z x → ¬ ZFModel.mem z a
        · exact ⟨x, hxa, hdisj⟩
        · have hEx : ∃ z, ZFModel.mem z x ∧ ZFModel.mem z a :=
            Classical.byContradiction fun hn => hdisj fun z hzx hza => hn ⟨z, hzx, hza⟩
          rcases hEx with ⟨z, hzx, hza⟩
          exact ih z hzx hza
    exact hMin x0 hx0
  emptySet := ⟨Quotient.mk psetSetoid psetEmpty, fun x hx => by
    induction x using Quotient.ind with | _ x => rcases hx with ⟨e, _⟩; exact e.elim⟩
  pairing a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    refine ⟨Quotient.mk psetSetoid (.mk Bool (fun b => if b then x else y)), fun z => ?_⟩
    induction z using Quotient.ind with | _ z =>
    change (∃ b : Bool, PSet.Equiv z (if b then x else y)) ↔ _
    constructor
    · rintro ⟨b, hb⟩
      cases b
      · exact Or.inr (Quotient.sound hb)
      · exact Or.inl (Quotient.sound hb)
    · rintro (heq | heq)
      · exact ⟨true, Quotient.exact heq⟩
      · exact ⟨false, Quotient.exact heq⟩
  union a := by
    induction a using Quotient.ind with | _ x =>
    cases x with | mk α A =>
    let U : PSet := .mk (Σ i : α, (A i).TypeOf) (fun p => (A p.1).FuncOf p.2)
    refine ⟨Quotient.mk psetSetoid U, fun z => ?_⟩
    induction z using Quotient.ind with | _ z =>
    constructor
    · rintro ⟨⟨i, j⟩, hj⟩
      exact ⟨Quotient.mk psetSetoid (A i), psetMem_of_funcOf (A i) j hj, ⟨i, PSet.Equiv.refl _⟩⟩
    · rintro ⟨qy, hzy, hyx⟩
      induction qy using Quotient.ind with | _ y =>
      rcases hyx with ⟨i, hyi⟩
      have hzi : PSet.Mem z (A i) := (PSet.Mem.congr (PSet.Equiv.refl z) hyi).mp hzy
      have hEx : ∃ j : (A i).TypeOf, PSet.Equiv z ((A i).FuncOf j) := by
        cases h : A i with
        | mk β B => rw [h] at hzi; exact hzi
      rcases hEx with ⟨j, hzj⟩
      exact ⟨⟨i, j⟩, hzj⟩
  powerSet a := by
    induction a using Quotient.ind with | _ x =>
    cases x with | mk α A =>
    let P : PSet := .mk (α → Prop) (fun S => .mk { i : α // S i } (fun i => A i.1))
    refine ⟨Quotient.mk psetSetoid P, fun z => ?_⟩
    induction z using Quotient.ind with | _ z =>
    constructor
    · rintro ⟨S, hzS⟩ w hwz
      induction w using Quotient.ind with | _ w =>
      have hwS : PSet.Mem w (.mk { i : α // S i } (fun i => A i.1)) :=
        (PSet.Mem.congr (PSet.Equiv.refl w) hzS).mp hwz
      rcases hwS with ⟨⟨i, _⟩, hwi⟩
      exact ⟨i, hwi⟩
    · intro hsub
      let S : α → Prop := fun i => ZFModel.mem (Quotient.mk psetSetoid (A i)) (Quotient.mk psetSetoid z)
      refine ⟨S, ?_⟩
      cases z with | mk γ C =>
      constructor
      · intro c
        rcases hsub (Quotient.mk psetSetoid (C c)) ⟨c, PSet.Equiv.refl _⟩ with ⟨i, hci⟩
        have hSi : S i := ⟨c, PSet.Equiv.symm hci⟩
        exact ⟨⟨i, hSi⟩, hci⟩
      · rintro ⟨i, hSi⟩
        rcases hSi with ⟨c, hic⟩
        exact ⟨c, PSet.Equiv.symm hic⟩
  infinity := by
    let ω : PSet := .mk Nat psetNat
    refine ⟨Quotient.mk psetSetoid ω, ⟨Quotient.mk psetSetoid psetEmpty, ⟨0, PSet.Equiv.refl _⟩, fun z hz => by
      induction z using Quotient.ind with | _ z => rcases hz with ⟨e, _⟩; exact e.elim⟩, ?_⟩
    intro x hx
    induction x using Quotient.ind with | _ x =>
    rcases hx with ⟨n, hxn⟩
    refine ⟨Quotient.mk psetSetoid (psetNat (n + 1)), ⟨n + 1, PSet.Equiv.refl _⟩, fun z => ?_⟩
    induction z using Quotient.ind with | _ z =>
    have hxn' : Quotient.mk psetSetoid x = Quotient.mk psetSetoid (psetNat n) := Quotient.sound hxn
    rw [hxn']
    change PSet.Mem z (psetSucc (psetNat n)) ↔ PSet.Mem z (psetNat n) ∨ _
    cases h : psetNat n with
    | mk α A =>
      simp only [psetSucc]
      constructor
      · rintro ⟨o, ho⟩
        cases o with
        | none => exact Or.inr (Quotient.sound ho)
        | some a => exact Or.inl ⟨a, ho⟩
      · rintro (⟨a, ha⟩ | heq)
        · exact ⟨some a, ha⟩
        · exact ⟨none, Quotient.exact heq⟩
  replacement φ ρ a hFunc := by
    induction a using Quotient.ind with | _ x =>
    cases x with | mk α A =>
    let dom := { i : α // ∃ y : ZFModel.Dom, Holds ZFModel φ (consEnv y (consEnv (Quotient.mk psetSetoid (A i)) ρ)) }
    let R : PSet := .mk dom (fun i => Classical.choose (Quotient.exists_rep (Classical.choose i.2)))
    refine ⟨Quotient.mk psetSetoid R, fun y => ?_⟩
    induction y using Quotient.ind with | _ y =>
    constructor
    · rintro ⟨⟨i, hi⟩, hyi⟩
      refine ⟨Quotient.mk psetSetoid (A i), ⟨i, PSet.Equiv.refl _⟩, ?_⟩
      have heq : Quotient.mk psetSetoid y = Classical.choose hi :=
        (Quotient.sound hyi).trans (Classical.choose_spec (Quotient.exists_rep (Classical.choose hi)))
      rw [heq]
      exact Classical.choose_spec hi
    · rintro ⟨qx, hxa, hφ⟩
      induction qx using Quotient.ind with | _ x' =>
      rcases hxa with ⟨i, hx'i⟩
      have hqx : Quotient.mk psetSetoid x' = Quotient.mk psetSetoid (A i) := Quotient.sound hx'i
      rw [hqx] at hφ
      have hi : ∃ y' : ZFModel.Dom, Holds ZFModel φ (consEnv y' (consEnv (Quotient.mk psetSetoid (A i)) ρ)) :=
        ⟨Quotient.mk psetSetoid y, hφ⟩
      have heq : Quotient.mk psetSetoid y = Classical.choose hi :=
        hFunc _ _ _ hφ (Classical.choose_spec hi)
      refine ⟨⟨i, hi⟩, Quotient.exact (heq.trans (Classical.choose_spec (Quotient.exists_rep (Classical.choose hi))).symm)⟩

theorem part4 :
    ∃ M : SetStruct.{1},
      SatisfiesZF M ∧ WellFounded M.mem ∧ SatisfiesST M ∧
      (∀ x : M.Dom, LeastClass M x) ∧
      (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
      WellFounded (ScottQuot M).mem :=
  ⟨ZFModel, zfModel_satisfiesZF, zfModel_wf,
   zf_satisfiesST zfModel_satisfiesZF zfModel_wf,
   zf_leastClass zfModel_satisfiesZF zfModel_wf,
   scottQuot_ext ZFModel, scottQuot_wf ZFModel⟩

/-! ### Part 5: Non-Extensional, Non-Well-Founded Structure in `Type 0` -/

def toyStruct : SetStruct.{0} where
  Dom := Fin 4
  mem x y := (y = 2 ∧ (x = 0 ∨ x = 1)) ∨ (x = 3 ∧ y = 3)

theorem part5 :
    ∃ M : SetStruct.{0},
      (∃ a b : M.Dom, a ≠ b ∧ Coext M a b) ∧
      (∃ q : M.Dom, M.mem q q ∧ ¬ LeastClass M q) ∧
      (∃ x : M.Dom, LeastClass M x) ∧
      (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
      WellFounded (ScottQuot M).mem := by
  refine ⟨toyStruct, ?_, ?_, ?_, scottQuot_ext toyStruct, scottQuot_wf toyStruct⟩
  · refine ⟨(0 : Fin 4), (1 : Fin 4), fun h => Nat.zero_ne_one (congrArg Fin.val h), fun z => ?_⟩
    simp [toyStruct]
  · refine ⟨(3 : Fin 4), Or.inr ⟨rfl, rfl⟩, fun h => ?_⟩
    have hnot : ∀ x : Fin 4, LeastClass toyStruct x → x ≠ (3 : Fin 4) :=
      leastClass_ind toyStruct (fun x => x ≠ (3 : Fin 4)) fun x _ ih hx => by
        subst hx
        exact ih (3 : Fin 4) (Or.inr ⟨rfl, rfl⟩) rfl
    exact hnot (3 : Fin 4) h rfl
  · refine ⟨(0 : Fin 4), LeastClass.intro (M := toyStruct) (0 : Fin 4)
      ⟨(2 : Fin 4), Or.inl ⟨rfl, Or.inl rfl⟩⟩ fun y hy => ?_⟩
    simp [toyStruct] at hy

end OMA_mo_431372_Proof

theorem OMA.solution : type_of% @OMA.S_mo_431372.main :=
  ⟨fun M =>
    ⟨OMA_mo_431372_Proof.leastClass_iff M,
     OMA_mo_431372_Proof.leastClass_ind M,
     OMA_mo_431372_Proof.scottQuot_ext M,
     OMA_mo_431372_Proof.scottQuot_wf M,
     OMA_mo_431372_Proof.holds_regularity_of_wf (OMA.S_mo_431372.ScottQuot M)
       (OMA_mo_431372_Proof.scottQuot_wf M)⟩,
   OMA_mo_431372_Proof.part2,
   OMA_mo_431372_Proof.part3,
   OMA_mo_431372_Proof.part4,
   OMA_mo_431372_Proof.part5⟩


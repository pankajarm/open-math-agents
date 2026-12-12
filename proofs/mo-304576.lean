import OMAStatements.S_mo_304576
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

namespace OMA.S_mo_304576

theorem p1a {C : Type*} [Category C] (F : CategoryOfFibrantObjects C) (A : C) :
    IsCofibrant F A ↔
      ∀ {E : C} (p : E ⟶ A), isTrivFib F p → ∃ s : A ⟶ E, s ≫ p = 𝟙 A := by
  constructor
  · intro h E p hp
    exact h p hp (𝟙 A)
  · intro h E B p hp f
    obtain ⟨pb, hfib, hweq⟩ := F.pullbackAlongFib f p hp.1
    obtain ⟨s, hs⟩ := h pb.fst ⟨hfib, hweq hp.2⟩
    refine ⟨s ≫ pb.snd, ?_⟩
    rw [Category.assoc, ← pb.comm, ← Category.assoc, hs, Category.id_comp]

theorem p1b {C : Type*} [Category C] (F : CategoryOfFibrantObjects C) (A : C)
    (bot : C) (init : ∀ X : C, bot ⟶ X) (hu : ∀ {X : C} (u v : bot ⟶ X), u = v) :
    IsCofibrant F A ↔ IsCofibration F (init A) := by
  constructor
  · intro h E Y p hp u v _
    obtain ⟨g, hg⟩ := h p hp v
    exact ⟨g, hu _ _, hg⟩
  · intro h E B p hp f
    obtain ⟨l, _, hl⟩ := h p hp (init E) f (hu _ _)
    exact ⟨l, hl⟩

theorem brown {C : Type*} [Category C] (F : CategoryOfFibrantObjects C) {A B : C}
    (f : A ⟶ B) :
    ∃ (E : C) (j : A ⟶ E) (q : E ⟶ A) (p : E ⟶ B),
      j ≫ q = 𝟙 A ∧ isTrivFib F q ∧ F.isWeq j ∧ F.isFib p ∧ j ≫ p = f ∧
      RightHomotopic F (q ≫ f) p := by
  let P := F.pathObject B
  let AB := F.binProd A B
  let BB := P.prodXX
  let fx : AB.obj ⟶ BB.obj := BB.lift (AB.fst ≫ f) AB.snd
  let pr : P.obj ⟶ BB.obj := BB.lift P.d₀ P.d₁
  obtain ⟨pb, hfib, -⟩ := F.pullbackAlongFib fx pr P.pair_fib
  have hd0 : F.isWeq P.d₀ := by
    have h1 : F.isWeq (P.refl ≫ P.d₀) := by
      rw [P.refl_d₀]; exact F.isWeq_iso (Iso.refl B)
    exact F.twoOutOfThree_left P.refl_weq h1
  obtain ⟨pb', hfib', hweq'⟩ := F.pullbackAlongFib f P.d₀ P.d₀_fib
  have hc1 : pb.fst ≫ AB.fst ≫ f = pb.snd ≫ P.d₀ := by
    have := congrArg (· ≫ BB.fst) pb.comm
    simpa [fx, pr, BB.lift_fst] using this
  have hc2 : pb.fst ≫ AB.snd = pb.snd ≫ P.d₁ := by
    have := congrArg (· ≫ BB.snd) pb.comm
    simpa [fx, pr, BB.lift_snd] using this
  let q : pb.obj ⟶ A := pb.fst ≫ AB.fst
  let p : pb.obj ⟶ B := pb.fst ≫ AB.snd
  -- comparison maps
  let ψ : pb.obj ⟶ pb'.obj := pb'.lift q pb.snd (by simpa [q] using hc1)
  have hφc : AB.lift pb'.fst (pb'.snd ≫ P.d₁) ≫ fx = pb'.snd ≫ pr := by
    apply BB.lift_uniq
    · simp [fx, pr, BB.lift_fst]
      rw [← Category.assoc, AB.lift_fst, pb'.comm]
    · simp [fx, pr, BB.lift_snd, AB.lift_snd]
  let φ : pb'.obj ⟶ pb.obj := pb.lift (AB.lift pb'.fst (pb'.snd ≫ P.d₁)) pb'.snd hφc
  have e1 : φ ≫ ψ = 𝟙 _ := by
    apply pb'.lift_uniq
    · simp [φ, ψ, q, pb'.lift_fst]
      rw [← Category.assoc, pb.lift_fst, AB.lift_fst]
    · simp [φ, ψ, pb'.lift_snd, pb.lift_snd]
  have e2 : ψ ≫ φ = 𝟙 _ := by
    apply pb.lift_uniq
    · simp only [Category.assoc, φ, pb.lift_fst, Category.id_comp]
      apply AB.lift_uniq
      · simp [ψ, q, AB.lift_fst, pb'.lift_fst]
      · simp [ψ, AB.lift_snd]
        rw [← Category.assoc, pb'.lift_snd, hc2]
    · simp [φ, ψ, pb.lift_snd, pb'.lift_snd]
  have hψ : F.isWeq ψ := F.isWeq_iso ⟨ψ, φ, e2, e1⟩
  have hqeq : q = ψ ≫ pb'.fst := by simp [ψ, pb'.lift_fst]
  have hq : F.isWeq q := by
    rw [hqeq]; exact F.twoOutOfThree_comp hψ (hweq' hd0)
  have hjc : AB.lift (𝟙 A) f ≫ fx = (f ≫ P.refl) ≫ pr := by
    apply BB.lift_uniq
    · simp [fx, pr, BB.lift_fst, P.refl_d₀]
      rw [← Category.assoc, AB.lift_fst, Category.id_comp]
    · simp [fx, pr, BB.lift_snd, AB.lift_snd, P.refl_d₁]
  let j : A ⟶ pb.obj := pb.lift (AB.lift (𝟙 A) f) (f ≫ P.refl) hjc
  have hjq : j ≫ q = 𝟙 A := by
    simp only [j, q]
    rw [← Category.assoc, pb.lift_fst, AB.lift_fst]
  refine ⟨pb.obj, j, q, p, hjq, ⟨F.isFib_comp hfib (F.binProd_fst_fib A B), hq⟩, ?_,
    F.isFib_comp hfib (F.binProd_snd_fib A B), ?_, ⟨pb.snd, ?_, ?_⟩⟩
  · have h1 : F.isWeq (j ≫ q) := by rw [hjq]; exact F.isWeq_iso (Iso.refl A)
    exact F.twoOutOfThree_right hq h1
  · simp only [j, p]
    rw [← Category.assoc, pb.lift_fst, AB.lift_snd]
  · simpa [q] using hc1.symm
  · simpa [p] using hc2.symm

theorem p3 {C : Type*} [Category C] (F : CategoryOfFibrantObjects C) {A X Y : C}
    (hA : IsCofibrant F A) (w : X ⟶ Y) (hw : F.isWeq w) (g : A ⟶ Y) :
    ∃ f : A ⟶ X, RightHomotopic F (f ≫ w) g := by
  obtain ⟨E, j, q, p, -, -, hj, hp, hjp, h, hh0, hh1⟩ := brown F w
  have hpw : F.isWeq p := F.twoOutOfThree_left hj (by rw [hjp]; exact hw)
  obtain ⟨l, hl⟩ := hA p ⟨hp, hpw⟩ g
  refine ⟨l ≫ q, l ≫ h, ?_, ?_⟩
  · rw [Category.assoc, hh0, Category.assoc]
  · rw [Category.assoc, hh1, hl]

theorem p4 {C : Type*} [Category C] (cyl : CylinderFunctor C) {A X : C} (i : A ⟶ X) :
    IsWeakPushout (cyl.e₀.app A) i (cyl.I.map i) (cyl.e₀.app X) ↔ HasHEP cyl i := by
  constructor
  · intro h Y f H hH
    exact h.2 H f hH
  · intro h
    refine ⟨?_, fun u v huv => h v u huv⟩
    have := cyl.e₀.naturality i
    simpa using this.symm

end OMA.S_mo_304576

theorem OMA.solution : type_of% @OMA.S_mo_304576.main :=
  ⟨fun F A => ⟨OMA.S_mo_304576.p1a F A, fun bot init hu => OMA.S_mo_304576.p1b F A bot init hu⟩,
   fun F _ _ f => OMA.S_mo_304576.brown F f,
   fun F _ _ _ hA w hw g => OMA.S_mo_304576.p3 F hA w hw g,
   fun cyl _ _ i => OMA.S_mo_304576.p4 cyl i⟩

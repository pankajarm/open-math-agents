import OMAStatements.S_mo_404337

open OMA.S_mo_404337

private lemma satisfies_genSubframe {F : KripkeFrame.{1}} (w : F.World)
    (V : Nat → F.World → Prop) (x : (genSubframe F w).World) (φ : ModalFormula) :
    satisfies (genSubframe F w) (fun n y => V n y.1) x φ ↔ satisfies F V x.1 φ := by
  induction φ generalizing x with
  | var n => rfl
  | bot => rfl
  | imp φ ψ ih₁ ih₂ =>
    simp only [satisfies, ih₁, ih₂]
  | box φ ih =>
    simp only [satisfies]
    constructor
    · intro h v hv
      exact (ih ⟨v, x.2.tail hv⟩).mp (h ⟨v, x.2.tail hv⟩ hv)
    · intro h v hv
      exact (ih v).mpr (h v.1 hv)

private lemma frameValid_iff_genSubframe (F : KripkeFrame.{1}) (φ : ModalFormula) :
    frameValid F φ ↔ ∀ w : F.World, frameValid (genSubframe F w) φ := by
  constructor
  · intro hF w V x
    classical
    let V' : Nat → F.World → Prop := fun n y =>
      if h : Relation.ReflTransGen F.rel w y then V n ⟨y, h⟩ else False
    have hV : (fun n (y : (genSubframe F w).World) => V' n y.1) = V := by
      funext n ⟨y, hy⟩
      simp [V', hy]
    rw [← hV, satisfies_genSubframe]
    exact hF V' x.1
  · intro hgen V w
    exact (satisfies_genSubframe w V ⟨w, Relation.ReflTransGen.refl⟩ φ).mp
      (hgen w (fun n y => V n y.1) ⟨w, Relation.ReflTransGen.refl⟩)

private lemma satisfies_disjointUnion {I : Type} (F : I → KripkeFrame.{0})
    (V : Nat → (disjointUnion F).World → Prop) (i : I) (w : (F i).World) (φ : ModalFormula) :
    satisfies (disjointUnion F) V ⟨i, w⟩ φ ↔ satisfies (F i) (fun n x => V n ⟨i, x⟩) w φ := by
  induction φ generalizing w with
  | var n => rfl
  | bot => rfl
  | imp φ ψ ih₁ ih₂ =>
    simp only [satisfies, ih₁, ih₂]
  | box φ ih =>
    simp only [satisfies, disjointUnion]
    constructor
    · intro h v hv
      exact (ih v).mp (h ⟨i, v⟩ ⟨rfl, hv⟩)
    · rintro h ⟨j, v⟩ ⟨hij, hv⟩
      dsimp only at hij hv
      subst hij
      exact (ih v).mpr (h v hv)

private lemma frameValid_disjointUnion (I : Type) (F : I → KripkeFrame.{0}) (φ : ModalFormula) :
    frameValid (disjointUnion F) φ ↔ ∀ i : I, frameValid (F i) φ := by
  constructor
  · intro h i V w
    classical
    let V' : Nat → (disjointUnion F).World → Prop := fun n p =>
      if hEq : p.1 = i then V n (hEq ▸ p.2) else False
    have hV : (fun n (x : (F i).World) => V' n ⟨i, x⟩) = V := by
      funext n x
      simp [V']
    rw [← hV, ← satisfies_disjointUnion]
    exact h V' ⟨i, w⟩
  · rintro h V ⟨i, w⟩
    exact (satisfies_disjointUnion F V i w φ).mpr (h i (fun n x => V n ⟨i, x⟩) w)

private lemma satisfies_boundedMorphism {F₁ : KripkeFrame.{1}} {F₂ : KripkeFrame.{0}}
    (f : BoundedMorphism F₁ F₂) (V : Nat → F₂.World → Prop) (x : F₁.World) (φ : ModalFormula) :
    satisfies F₁ (fun n y => V n (f.toFun y)) x φ ↔ satisfies F₂ V (f.toFun x) φ := by
  induction φ generalizing x with
  | var n => rfl
  | bot => rfl
  | imp φ ψ ih₁ ih₂ =>
    simp only [satisfies, ih₁, ih₂]
  | box φ ih =>
    simp only [satisfies]
    constructor
    · intro h y' hy'
      obtain ⟨y, hxy, rfl⟩ := f.back x y' hy'
      exact (ih y).mp (h y hxy)
    · intro h y hxy
      exact (ih y).mpr (h (f.toFun y) (f.forth x y hxy))

private def reachPair (F : KripkeFrame.{1}) (w : F.World) : ℕ → Σ T : Type 1, T → F.World
  | 0 => ⟨PUnit.{2}, fun _ => w⟩
  | n + 1 =>
    ⟨Σ x : (reachPair F w n).1, { y : F.World // F.rel ((reachPair F w n).2 x) y },
     fun p => p.2.1⟩

private lemma reachPair_mem (F : KripkeFrame.{1}) (w : F.World) :
    ∀ (n : ℕ) (x : (reachPair F w n).1), Relation.ReflTransGen F.rel w ((reachPair F w n).2 x)
  | 0, _ => Relation.ReflTransGen.refl
  | n + 1, ⟨x, y⟩ => (reachPair_mem F w n x).tail y.2

private lemma exists_reachPair (F : KripkeFrame.{1}) (w : F.World) {y : F.World}
    (h : Relation.ReflTransGen F.rel w y) :
    ∃ (n : ℕ) (x : (reachPair F w n).1), (reachPair F w n).2 x = y := by
  induction h with
  | refl => exact ⟨0, PUnit.unit, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨n, x, rfl⟩ := ih
    exact ⟨n + 1, ⟨x, ⟨_, hstep⟩⟩, rfl⟩

private lemma small_reachPair (F : KripkeFrame.{1})
    (hloc : ∀ v : F.World, Small.{0} {x : F.World // F.rel v x}) (w : F.World) :
    ∀ n : ℕ, Small.{0} (reachPair F w n).1
  | 0 => ⟨PUnit.{1}, ⟨Equiv.punitEquivPUnit⟩⟩
  | n + 1 =>
    have : Small.{0} (reachPair F w n).1 := small_reachPair F hloc w n
    have : ∀ x : (reachPair F w n).1, Small.{0} { y : F.World // F.rel ((reachPair F w n).2 x) y } :=
      fun x => hloc _
    small_sigma (fun x : (reachPair F w n).1 => { y : F.World // F.rel ((reachPair F w n).2 x) y })

private lemma small_genSubframe (F : KripkeFrame.{1})
    (hloc : ∀ v : F.World, Small.{0} {x : F.World // F.rel v x}) (w : F.World) :
    Small.{0} (genSubframe F w).World := by
  have : ∀ n : ℕ, Small.{0} (reachPair F w n).1 := small_reachPair F hloc w
  let f : (Σ n : ℕ, (reachPair F w n).1) → (genSubframe F w).World :=
    fun ⟨n, x⟩ => ⟨(reachPair F w n).2 x, reachPair_mem F w n x⟩
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨n, x, rfl⟩ := exists_reachPair F w hy
    exact ⟨⟨n, x⟩, rfl⟩
  exact small_of_surjective hf

private noncomputable def shrinkFrame (F : KripkeFrame.{1}) [Small.{0} F.World] :
    KripkeFrame.{0} where
  World := Shrink.{0} F.World
  rel x y := F.rel ((equivShrink F.World).symm x) ((equivShrink F.World).symm y)

private lemma satisfies_shrinkFrame (F : KripkeFrame.{1}) [Small.{0} F.World]
    (V : Nat → (shrinkFrame F).World → Prop) (x : F.World) (φ : ModalFormula) :
    satisfies F (fun n y => V n (equivShrink F.World y)) x φ ↔
      satisfies (shrinkFrame F) V (equivShrink F.World x) φ := by
  induction φ generalizing x with
  | var n => rfl
  | bot => rfl
  | imp φ ψ ih₁ ih₂ =>
    simp only [satisfies, ih₁, ih₂]
  | box φ ih =>
    simp only [satisfies]
    constructor
    · intro h v hv
      change F.rel ((equivShrink F.World).symm (equivShrink F.World x)) ((equivShrink F.World).symm v) at hv
      rw [Equiv.symm_apply_apply] at hv
      have h1 := (ih ((equivShrink F.World).symm v)).mp (h _ hv)
      exact (Equiv.apply_symm_apply (equivShrink F.World) v) ▸ h1
    · intro h v hv
      refine (ih v).mpr (h (equivShrink F.World v) ?_)
      change F.rel ((equivShrink F.World).symm (equivShrink F.World x))
        ((equivShrink F.World).symm (equivShrink F.World v))
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma frameValid_shrinkFrame (F : KripkeFrame.{1}) [Small.{0} F.World]
    (φ : ModalFormula) :
    frameValid (shrinkFrame F) φ ↔ frameValid F φ := by
  constructor
  · intro h V x
    let V' : Nat → (shrinkFrame F).World → Prop := fun n y => V n ((equivShrink F.World).symm y)
    have hV : (fun n y => V' n (equivShrink F.World y)) = V := by
      funext n y; simp [V']
    rw [← hV, satisfies_shrinkFrame F V' x φ]
    exact h V' (equivShrink F.World x)
  · intro h V x
    have h1 := (satisfies_shrinkFrame F V ((equivShrink F.World).symm x) φ).mp
      (h (fun n y => V n (equivShrink F.World y)) ((equivShrink F.World).symm x))
    exact (Equiv.apply_symm_apply (equivShrink F.World) x) ▸ h1

theorem OMA.solution : type_of% @OMA.S_mo_404337.main := by
  refine ⟨frameValid_iff_genSubframe, frameValid_disjointUnion, ?_, ?_⟩
  · intro F₁ F₂ f hsurj φ hF₁ V w₂
    obtain ⟨w₁, rfl⟩ := hsurj w₂
    exact (satisfies_boundedMorphism f V w₁ φ).mp (hF₁ (fun n x => V n (f.toFun x)) w₁)
  · intro F hloc
    let I : Type := { φ : ModalFormula // ¬ frameValid F φ }
    have hch : ∀ p : I, ∃ w : F.World, ¬ frameValid (genSubframe F w) p.1 := by
      intro p
      have h := p.2
      rw [frameValid_iff_genSubframe] at h
      push Not at h
      exact h
    choose w hw using hch
    have : ∀ p : I, Small.{0} (genSubframe F (w p)).World := fun p => small_genSubframe F hloc (w p)
    let G : KripkeFrame.{0} := disjointUnion (fun p : I => shrinkFrame (genSubframe F (w p)))
    refine ⟨G, fun φ => ?_⟩
    rw [frameValid_disjointUnion]
    constructor
    · intro hG
      by_contra hnot
      let p : I := ⟨φ, hnot⟩
      exact hw p ((frameValid_shrinkFrame (genSubframe F (w p)) φ).mp (hG p))
    · intro hF p
      exact (frameValid_shrinkFrame (genSubframe F (w p)) φ).mpr
        ((frameValid_iff_genSubframe F φ).mp hF (w p))

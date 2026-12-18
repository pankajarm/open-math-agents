import OMAStatements.S_mo_476353

namespace MO476353Proof

open OMA.S_mo_476353

section General

variable (T : TopSpace) (D : DeRhamComplex T) (N : T.X → Prop)

private lemma add_zero (k : Nat) (a : D.Form k) : D.add k a (D.zero k) = a := by
  rw [D.add_comm, D.zero_add]

private lemma neg_add_cancel (k : Nat) (a : D.Form k) : D.add k (D.neg k a) a = D.zero k := by
  rw [D.add_comm, D.add_neg_cancel]

private lemma neg_zero (k : Nat) : D.neg k (D.zero k) = D.zero k := by
  have h := D.add_neg_cancel k (D.zero k)
  rw [D.zero_add] at h
  exact h

private lemma neg_neg (k : Nat) (a : D.Form k) : D.neg k (D.neg k a) = a := by
  calc D.neg k (D.neg k a)
      = D.add k (D.zero k) (D.neg k (D.neg k a)) := (D.zero_add k _).symm
    _ = D.add k (D.add k a (D.neg k a)) (D.neg k (D.neg k a)) := by rw [D.add_neg_cancel]
    _ = D.add k a (D.add k (D.neg k a) (D.neg k (D.neg k a))) := D.add_assoc k _ _ _
    _ = D.add k a (D.zero k) := by rw [D.add_neg_cancel]
    _ = a := add_zero T D k a

private lemma neg_add (k : Nat) (a b : D.Form k) :
    D.neg k (D.add k a b) = D.add k (D.neg k b) (D.neg k a) := by
  have h : D.add k (D.add k a b) (D.add k (D.neg k b) (D.neg k a)) = D.zero k := by
    calc D.add k (D.add k a b) (D.add k (D.neg k b) (D.neg k a))
        = D.add k a (D.add k b (D.add k (D.neg k b) (D.neg k a))) := D.add_assoc k _ _ _
      _ = D.add k a (D.add k (D.add k b (D.neg k b)) (D.neg k a)) := by rw [D.add_assoc]
      _ = D.add k a (D.add k (D.zero k) (D.neg k a)) := by rw [D.add_neg_cancel]
      _ = D.add k a (D.neg k a) := by rw [D.zero_add]
      _ = D.zero k := D.add_neg_cancel k a
  calc D.neg k (D.add k a b)
      = D.add k (D.neg k (D.add k a b)) (D.zero k) := (add_zero T D k _).symm
    _ = D.add k (D.neg k (D.add k a b))
          (D.add k (D.add k a b) (D.add k (D.neg k b) (D.neg k a))) := by rw [h]
    _ = D.add k (D.add k (D.neg k (D.add k a b)) (D.add k a b))
          (D.add k (D.neg k b) (D.neg k a)) := (D.add_assoc k _ _ _).symm
    _ = D.add k (D.zero k) (D.add k (D.neg k b) (D.neg k a)) := by rw [neg_add_cancel]
    _ = D.add k (D.neg k b) (D.neg k a) := D.zero_add k _

private lemma vanishes_zero_nbhd (k : Nat) : VanishesNearNbhd T D N k (D.zero k) :=
  ⟨fun _ => True, ⟨T.isOpen_univ, fun _ _ => trivial⟩, D.vanishes_zero k _⟩

private lemma vanishes_add_nbhd (k : Nat) (ω₁ ω₂ : D.Form k)
    (h₁ : VanishesNearNbhd T D N k ω₁) (h₂ : VanishesNearNbhd T D N k ω₂) :
    VanishesNearNbhd T D N k (D.add k ω₁ ω₂) := by
  rcases h₁ with ⟨U₁, ⟨hU₁o, hU₁N⟩, hV₁⟩
  rcases h₂ with ⟨U₂, ⟨hU₂o, hU₂N⟩, hV₂⟩
  refine ⟨fun x => U₁ x ∧ U₂ x, ⟨T.isOpen_inter U₁ U₂ hU₁o hU₂o, fun x hx => ⟨hU₁N x hx, hU₂N x hx⟩⟩, ?_⟩
  exact D.vanishes_add k ω₁ ω₂ _
    (D.vanishes_mono k ω₁ U₁ _ (fun _ h => h.1) hV₁)
    (D.vanishes_mono k ω₂ U₂ _ (fun _ h => h.2) hV₂)

private lemma vanishes_neg_nbhd (k : Nat) (ω : D.Form k)
    (h : VanishesNearNbhd T D N k ω) :
    VanishesNearNbhd T D N k (D.neg k ω) := by
  rcases h with ⟨U, hU, hV⟩
  exact ⟨U, hU, D.vanishes_neg k ω U hV⟩

private lemma vanishes_d_nbhd (k : Nat) (ω : D.Form k)
    (h : VanishesNearNbhd T D N k ω) :
    VanishesNearNbhd T D N (k + 1) (D.d k ω) := by
  rcases h with ⟨U, ⟨hUo, hUN⟩, hV⟩
  exact ⟨U, ⟨hUo, hUN⟩, D.vanishes_d k ω U hUo hV⟩

private lemma germRel_refl (k : Nat) (a : D.Form k) : GermRel T D N k a a := by
  unfold GermRel
  rw [D.add_neg_cancel]
  exact vanishes_zero_nbhd T D N k

private lemma germRel_symm (k : Nat) {a b : D.Form k} (h : GermRel T D N k a b) :
    GermRel T D N k b a := by
  unfold GermRel at h ⊢
  have hneg := vanishes_neg_nbhd T D N k _ h
  rw [neg_add, neg_neg] at hneg
  exact hneg

private lemma germRel_trans (k : Nat) {a b c : D.Form k}
    (h₁ : GermRel T D N k a b) (h₂ : GermRel T D N k b c) :
    GermRel T D N k a c := by
  unfold GermRel at h₁ h₂ ⊢
  have hsum := vanishes_add_nbhd T D N k _ _ h₁ h₂
  have heq : D.add k (D.add k a (D.neg k b)) (D.add k b (D.neg k c)) = D.add k a (D.neg k c) := by
    calc D.add k (D.add k a (D.neg k b)) (D.add k b (D.neg k c))
        = D.add k a (D.add k (D.neg k b) (D.add k b (D.neg k c))) := D.add_assoc k _ _ _
      _ = D.add k a (D.add k (D.add k (D.neg k b) b) (D.neg k c)) := by rw [D.add_assoc]
      _ = D.add k a (D.add k (D.zero k) (D.neg k c)) := by rw [neg_add_cancel]
      _ = D.add k a (D.neg k c) := by rw [D.zero_add]
  rw [heq] at hsum
  exact hsum

private lemma germRel_of_quot_eq (k : Nat) {a b : D.Form k}
    (h : Quot.mk (GermRel T D N k) a = Quot.mk (GermRel T D N k) b) :
    GermRel T D N k a b := by
  let P : GermForm T D N k → Prop :=
    Quot.lift (GermRel T D N k a) (fun x y hxy =>
      propext ⟨fun hax => germRel_trans T D N k hax hxy,
               fun hay => germRel_trans T D N k hay (germRel_symm T D N k hxy)⟩)
  have ha : P (Quot.mk (GermRel T D N k) a) := germRel_refl T D N k a
  rw [h] at ha
  exact ha

private lemma short_exact (k : Nat) :
    IsShortExact (Subtype.val : RelForm T D N k → D.Form k)
      (Quot.mk (GermRel T D N k)) (D.zero k) := by
  refine ⟨fun x y h => Subtype.ext h, ?_, ?_⟩
  · intro c
    induction c using Quot.ind with
    | _ b => exact ⟨b, rfl⟩
  · intro b
    constructor
    · intro hq
      have hrel := germRel_of_quot_eq T D N k hq
      unfold GermRel at hrel
      rw [neg_zero, add_zero] at hrel
      exact ⟨⟨b, hrel⟩, rfl⟩
    · rintro ⟨⟨ω, hω⟩, rfl⟩
      apply Quot.sound
      unfold GermRel
      rw [neg_zero, add_zero]
      exact hω

end General

private def witnessTop : TopSpace where
  X := Bool
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial

private def witnessForm : Nat → Type
  | 0 => Bool → Int
  | _ + 1 => Unit

private def witnessZero : ∀ k, witnessForm k
  | 0 => fun _ => 0
  | _ + 1 => ()

private def witnessAdd : ∀ k, witnessForm k → witnessForm k → witnessForm k
  | 0, f, g => fun b => f b + g b
  | _ + 1, _, _ => ()

private def witnessNeg : ∀ k, witnessForm k → witnessForm k
  | 0, f => fun b => -f b
  | _ + 1, _ => ()

private def witnessVanishes : ∀ k, witnessForm k → (Bool → Prop) → Prop
  | 0, f, U => ∀ b, U b → f b = 0
  | _ + 1, _, _ => True

private def witnessComplex : DeRhamComplex witnessTop where
  Form := witnessForm
  zero := witnessZero
  add := witnessAdd
  neg := witnessNeg
  add_assoc := fun k a b c => by
    cases k with
    | zero => funext x; exact Int.add_assoc (a x) (b x) (c x)
    | succ _ => rfl
  add_comm := fun k a b => by
    cases k with
    | zero => funext x; exact Int.add_comm (a x) (b x)
    | succ _ => rfl
  zero_add := fun k a => by
    cases k with
    | zero => funext x; exact Int.zero_add (a x)
    | succ _ => rfl
  add_neg_cancel := fun k a => by
    cases k with
    | zero => funext x; exact Int.add_right_neg (a x)
    | succ _ => rfl
  d := fun _ _ => ()
  d_add := fun _ _ _ => rfl
  d_neg := fun _ _ => rfl
  d_comp := fun _ _ => rfl
  VanishesOn := witnessVanishes
  vanishes_zero := fun k U => by
    cases k with
    | zero => intro _ _; rfl
    | succ _ => trivial
  vanishes_add := fun k a b U ha hb => by
    cases k with
    | zero =>
      intro x hx
      show a x + b x = 0
      rw [ha x hx, hb x hx]
      rfl
    | succ _ => trivial
  vanishes_neg := fun k a U ha => by
    cases k with
    | zero =>
      intro x hx
      show -a x = 0
      rw [ha x hx]
      rfl
    | succ _ => trivial
  vanishes_mono := fun k a U V hsub ha => by
    cases k with
    | zero => intro x hx; exact ha x (hsub x hx)
    | succ _ => trivial
  vanishes_d := fun _ _ _ _ _ => trivial

theorem main_proof : type_of% @OMA.S_mo_476353.main := by
  refine ⟨?_, ?_⟩
  · intro T D N k
    refine ⟨vanishes_zero_nbhd T D N k,
      vanishes_add_nbhd T D N k,
      vanishes_neg_nbhd T D N k,
      vanishes_d_nbhd T D N k,
      ?_,
      short_exact T D N k,
      ?_⟩
    · refine ⟨fun m x => ⟨D.d m x.1, vanishes_d_nbhd T D N m x.1 x.2⟩,
        fun _ _ => rfl,
        fun m x => D.d_comp m x.1⟩
    · refine ⟨fun m => Quot.lift (fun ω => Quot.mk (GermRel T D N (m + 1)) (D.d m ω))
        (fun a b hab => by
          apply Quot.sound
          unfold GermRel at hab ⊢
          have hd := vanishes_d_nbhd T D N m _ hab
          rw [D.d_add, D.d_neg] at hd
          exact hd),
        fun _ _ => rfl,
        fun m z => by
          induction z using Quot.ind with
          | _ ω => exact congrArg (Quot.mk (GermRel T D N (m + 2))) (D.d_comp m ω)⟩
  · refine ⟨witnessTop, witnessComplex, fun b => b = true, ?_, ?_⟩
    · let ω : witnessComplex.Form 0 := fun b => if b then 0 else 1
      have hvan : VanishesNearNbhd witnessTop witnessComplex (fun b => b = true) 0 ω :=
        ⟨fun b => b = true, ⟨trivial, fun _ h => h⟩, fun b hb => by subst hb; rfl⟩
      refine ⟨⟨ω, hvan⟩, fun h => ?_⟩
      have h0 : ω false = witnessComplex.zero 0 false := congrFun h false
      exact absurd h0 (by decide)
    · refine ⟨fun _ => 1, fun ⟨U, ⟨_, hUN⟩, hV⟩ => ?_⟩
      have h1 : (1 : Int) = 0 := hV true (hUN true rfl)
      exact absurd h1 (by decide)

end MO476353Proof

theorem OMA.solution : type_of% @OMA.S_mo_476353.main := MO476353Proof.main_proof

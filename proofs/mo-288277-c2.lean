import OMAStatements.S_mo_288277_c2
import Mathlib

open OMA.S_mo_288277_c2

namespace KottwitzArrow

/-- `q ↦ exp (2 π i q)`. -/
noncomputable def expHom : ℚ →+ Additive ℂˣ where
  toFun q := Additive.ofMul (Units.mk0 (Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I))) (Complex.exp_ne_zero _))
  map_zero' := by
    apply Additive.toMul.injective; ext; simp
  map_add' a b := by
    apply Additive.toMul.injective; ext; simp [add_mul, Complex.exp_add]

lemma expHom_eq_zero {q : ℚ} (h : expHom q = 0) : ∃ n : ℤ, q = n := by
  have h1 : Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    congrArg (fun u : Additive ℂˣ => ((Additive.toMul u : ℂˣ) : ℂ)) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨n, ?_⟩
  have := mul_right_cancel₀ Complex.two_pi_I_ne_zero hn
  exact_mod_cast this

/-- Characters with values in `ℂˣ` separate points of an abelian group. -/
lemma separate {A : Type} [AddCommGroup A] {a : A} (ha : a ≠ 0) : ∃ f : A →+ Additive ℂˣ, f a ≠ 0 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ha
  let j : AddCircle (1 : ℚ) →+ Additive ℂˣ := QuotientAddGroup.lift _ expHom (by
    intro x hx
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    apply Additive.toMul.injective; ext
    show Complex.exp _ = 1
    exact Complex.exp_eq_one_iff.2 ⟨n, by simp⟩)
  refine ⟨j.comp c, fun h => hc ?_⟩
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (c a)
  have h1 : j (c a) = 0 := h
  rw [← hq] at h1 ⊢
  obtain ⟨n, hn⟩ := expHom_eq_zero h1
  refine (QuotientAddGroup.eq_zero_iff q).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp [hn]⟩)

variable {I : Type} [Group I]

def rel (D : Datum I) : AddSubgroup D.Y :=
  AddSubgroup.closure (Set.range D.P.coroot ∪ {u | ∃ (γ : I) (x : D.Y), u = γ • x - x})

lemma ev_zero_iff (D : Datum I) (y : D.Y) : ev D y = 0 ↔ y ∈ rel D := by
  constructor
  · intro h
    by_contra hy
    obtain ⟨f, hf⟩ := separate (A := D.Y ⧸ rel D) (a := QuotientAddGroup.mk y)
      (fun h0 => hy ((QuotientAddGroup.eq_zero_iff y).1 h0))
    have hz : f.comp (QuotientAddGroup.mk' (rel D)) ∈ centerFix D := by
      constructor
      · intro i
        have : (QuotientAddGroup.mk (D.P.coroot i) : D.Y ⧸ rel D) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inl ⟨i, rfl⟩))
        show f (QuotientAddGroup.mk _) = 0
        rw [this, map_zero]
      · intro γ x
        have : (QuotientAddGroup.mk (γ • x - x) : D.Y ⧸ rel D) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inr ⟨γ, x, rfl⟩))
        show f (QuotientAddGroup.mk _) = f (QuotientAddGroup.mk _)
        rw [QuotientAddGroup.mk_sub, sub_eq_zero] at this
        rw [this]
    exact hf (DFunLike.congr_fun h ⟨_, hz⟩)
  · intro h
    ext z
    have : rel D ≤ z.1.ker := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro u (⟨i, rfl⟩ | ⟨γ, x, rfl⟩)
      · exact z.2.1 i
      · show z.1 _ = 0
        rw [map_sub, z.2.2, sub_self]
    have h2 : z.1 y = 0 := this h
    exact congrArg _ h2

lemma rel_lift {D' D : Datum I} (E : ZExt D' D) : rel D ≤ (rel D').map E.p := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro u (⟨i, rfl⟩ | ⟨γ, x, rfl⟩)
  · exact ⟨D'.P.coroot (E.e.symm i), AddSubgroup.subset_closure (Or.inl ⟨_, rfl⟩), by simp [E.coroot]⟩
  · obtain ⟨x', rfl⟩ := E.surj x
    exact ⟨γ • x' - x', AddSubgroup.subset_closure (Or.inr ⟨γ, x', rfl⟩), by simp [E.equiv]⟩

/-- The inclusion of centres. -/
def res {D' D : Datum I} (E : ZExt D' D) : centerFix D →+ centerFix D' where
  toFun z := ⟨z.1.comp E.p, fun i => by simp [E.coroot, z.2.1], fun γ y => by simp [E.equiv, z.2.2]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The vertical arrow. -/
def arrow {D' D : Datum I} (E : ZExt D' D) : charGroup D' →+ charGroup D where
  toFun χ := ⟨χ.1.comp (res E), by obtain ⟨y, hy⟩ := χ.2; exact ⟨E.p y, by rw [← hy]; rfl⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

end KottwitzArrow

open KottwitzArrow in
theorem OMA.solution : type_of% @OMA.S_mo_288277_c2.main := by
  intro I _ D' D E
  refine ⟨res E, fun _ _ => rfl, ?_, ⟨arrow E, fun _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩, ev_zero_iff D⟩
  · intro z z' h
    ext y
    obtain ⟨y', rfl⟩ := E.surj y
    have := DFunLike.congr_fun (congrArg Subtype.val h) y'
    exact congrArg _ this
  · rintro ⟨_, y, rfl⟩
    obtain ⟨y', rfl⟩ := E.surj y
    exact ⟨⟨ev D' y', y', rfl⟩, rfl⟩
  · rintro ⟨_, y', rfl⟩
    constructor
    · intro h
      have h1 : ev D (E.p y') = 0 := congrArg Subtype.val h
      obtain ⟨r, hr, hr2⟩ := rel_lift E ((ev_zero_iff D _).1 h1)
      refine ⟨y' - r, by rw [map_sub, hr2, sub_self], ?_⟩
      refine DFunLike.ext _ _ fun z => ?_
      have h0 : z.1 r = 0 := DFunLike.congr_fun ((ev_zero_iff D' r).2 hr) z
      show z.1 y' = z.1 (y' - r)
      rw [map_sub, h0, sub_zero]
    · rintro ⟨t, ht, h⟩
      refine Subtype.ext ?_
      have h1 : ev D' y' = ev D' t := h
      show (ev D' y').comp (res E) = 0
      rw [h1]
      show ev D (E.p t) = 0
      rw [ht, map_zero]

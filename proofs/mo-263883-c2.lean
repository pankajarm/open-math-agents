import OMAStatements.S_mo_263883_c2
import Mathlib

namespace MO263883
open Cardinal Tropical OMA.S_mo_263883_c2

noncomputable abbrev sf (S : Subfield ℝ) : Semifield (Tropical (WithTop S)) :=
  { (inferInstance : CommSemiring (Tropical (WithTop S))) with
    inv := fun x => trop (-untrop x)
    div := fun x y => x * trop (-untrop y)
    div_eq_mul_inv := fun _ _ => rfl
    exists_pair_ne := ⟨0, 1, zero_ne_one⟩
    mul_inv_cancel := fun x hx => by
      apply untrop_injective
      change untrop x + -untrop x = 0
      exact LinearOrderedAddCommGroupWithTop.add_neg_cancel_of_ne_top
        (fun h => hx (untrop_injective h))
    inv_zero := by
      apply untrop_injective
      exact WithTop.LinearOrderedAddCommGroup.neg_top
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl }

noncomputable def el {S : Subfield ℝ} (a : S) : Tropical (WithTop S) := trop (a : WithTop S)

lemma el_add {S : Subfield ℝ} (a b : S) : el a + el b = el a ↔ a ≤ b := by
  rw [Tropical.add_eq_left_iff]; exact WithTop.coe_le_coe

lemma el_pow {S : Subfield ℝ} (a : S) (n : ℕ) : el a ^ n = el (n • a) := by
  apply untrop_injective
  rw [untrop_pow]; exact (WithTop.coe_nsmul a n).symm

lemma cut (S : Subfield ℝ) (F : Type) [Semifield F] (f : @RingHom (Tropical (WithTop S)) F
    (sf S).toNonAssocSemiring _) (hf : Function.Injective f) (a : S) (p q : ℕ) :
    f (el 1) ^ p + f (el a) ^ q = f (el 1) ^ p ↔ (p : ℝ) ≤ q * (a : ℝ) := by
  let _ := sf S
  have : f (el 1) ^ p + f (el a) ^ q = f (el 1 ^ p + el a ^ q) := by rw [map_add, map_pow, map_pow]
  have h2 : f (el 1) ^ p = f (el 1 ^ p) := by rw [map_pow]
  rw [this, h2, hf.eq_iff]
  have : (el (1:S) ^ p + el a ^ q = el 1 ^ p) ↔ p • (1:S) ≤ q • a := by
    rw [← el_add, ← el_pow, ← el_pow]
  refine this.trans ?_
  rw [← Subtype.coe_le_coe]; simp

lemma sep {a b : ℝ} (ha : 0 < a) (h : ∀ p q : ℕ, (p : ℝ) ≤ q * a ↔ (p : ℝ) ≤ q * b) : b ≤ a := by
  by_contra hc
  push Not at hc
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn hc
  have r0 : (0:ℚ) < r := by exact_mod_cast ha.trans h1
  have d : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have e : (r : ℝ) * r.den = r.num.toNat := by
    have : (r : ℚ) * r.den = r.num := Rat.mul_den_eq_num r
    have n0 : ((r.num.toNat : ℤ) : ℚ) = r.num := by
      rw [Int.toNat_of_nonneg (Rat.num_pos.2 r0).le]
    have t : r * r.den = (r.num.toNat : ℚ) := by rw [this, ← n0]; exact Int.cast_natCast _
    exact_mod_cast t
  have := (h r.num.toNat r.den).2 (by rw [← e]; nlinarith)
  rw [← e] at this
  nlinarith

lemma key (F : Type) [Semifield F] [Infinite F] (hF : #F < 𝔠) :
    ∃ (F' : Type) (_ : Semifield F'), CharOne F' ∧ Selective F' ∧ #F' = #F ∧
      ∀ f : F' →+* F, ¬ Function.Injective f := by
  obtain ⟨e⟩ : Nonempty (F ↪ ℝ) := by
    rw [← Cardinal.le_def, Cardinal.mk_real]; exact hF.le
  let S : ℝ → Subfield ℝ := fun a => Subfield.closure (insert a (Set.range e))
  have mem : ∀ a, a ∈ S a := fun a => Subfield.subset_closure (Set.mem_insert _ _)
  have cS : ∀ a, #(Tropical (WithTop (S a))) = #F := fun a => by
    have i0 : Infinite (Set.range e) := Set.infinite_coe_iff.2 (Set.infinite_range_of_injective e.injective)
    have i1 : Infinite (insert a (Set.range e) : Set ℝ) :=
      Set.infinite_coe_iff.2 ((Set.infinite_range_of_injective e.injective).mono (Set.subset_insert _ _))
    have c1 : #(S a) = #(insert a (Set.range e) : Set ℝ) := Subfield.cardinalMk_closure _
    have c2 : #(Set.range e) = #F := Cardinal.mk_range_eq _ e.injective
    have c3 : #(insert a (Set.range e) : Set ℝ) = #F := by
      apply le_antisymm
      · refine (Cardinal.mk_insert_le).trans ?_
        rw [c2, Cardinal.add_one_eq (Cardinal.aleph0_le_mk F)]
      · rw [← c2]; exact Cardinal.mk_le_mk_of_subset (Set.subset_insert _ _)
    have c4 : #(Tropical (WithTop (S a))) = #(Option (S a)) :=
      Cardinal.mk_congr Tropical.tropEquiv.symm
    have : ℵ₀ ≤ #(S a) := by rw [c1, c3]; exact Cardinal.aleph0_le_mk F
    rw [c4, Cardinal.mk_option, Cardinal.add_one_eq this, c1, c3]
  by_contra hcon
  push Not at hcon
  have H : ∀ a : Set.Ioi (0:ℝ), ∃ z : F × F, ∀ p q : ℕ,
      z.1 ^ p + z.2 ^ q = z.1 ^ p ↔ (p : ℝ) ≤ q * (a : ℝ) := fun a => by
    obtain ⟨f, hf⟩ := hcon (Tropical (WithTop (S a))) (sf (S a)) (Tropical.add_self (1 : Tropical (WithTop (S a))))
      (fun x y => by
        rcases le_total x y with h | h
        · left; exact Tropical.add_eq_left h
        · right; exact Tropical.add_eq_right h) (cS a)
    exact ⟨(f (el 1), f (el ⟨a, mem a⟩)), fun p q => cut (S a) F f hf ⟨a, mem a⟩ p q⟩
  choose z hz using H
  have inj : Function.Injective z := fun a b hab => by
    apply Subtype.ext
    have h : ∀ p q : ℕ, (p : ℝ) ≤ q * (a : ℝ) ↔ (p : ℝ) ≤ q * (b : ℝ) := fun p q => by
      rw [← hz a, hab, hz b]
    exact le_antisymm (sep b.2 fun p q => (h p q).symm) (sep a.2 h)
  have := Cardinal.mk_le_of_injective inj
  rw [Cardinal.mk_Ioi_real, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk F)] at this
  exact absurd hF (not_lt.2 (by simpa using this))

end MO263883

theorem OMA.solution : type_of% @OMA.S_mo_263883_c2.main := by
  refine ⟨fun F _ _ hF hU => ?_, fun F _ _ hF => MO263883.key F hF⟩
  obtain ⟨F', i, h1, -, h3, h4⟩ := MO263883.key F hF
  obtain ⟨f, hf⟩ := hU.2 F' h1 h3
  exact h4 f hf

import OMAStatements.S_mo_217540_c2
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert

open OMA.S_mo_217540_c2

variable {R S : Type} [CommRing R] [CommRing S] [IsDomain S]

private theorem allJets (π : R) (f : R →+* S) (r : residue π f) (n : ℕ) :
    (∀ x, f π ^ n ∣ f x ↔ π ^ n ∣ x) ∧
    ∀ z : S, ∃ x, f π ^ n ∣ z - f x := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    constructor
    · intro x
      constructor
      · intro hx
        have h₁ : f π ∣ f x := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hx
        obtain ⟨y,rfl⟩ := (r.2.1 _).mp h₁
        rw [map_mul,pow_succ'] at hx
        obtain ⟨t,ht⟩ := hx
        rw [mul_assoc] at ht
        have hy : f π ^ n ∣ f y := ⟨t,mul_left_cancel₀ r.1 ht⟩
        obtain ⟨z,hz⟩ := (ih.1 _).mp hy
        exact ⟨z,by rw [hz,pow_succ',mul_assoc]⟩
      · rintro ⟨y,rfl⟩
        exact ⟨f y, by rw [map_mul,map_pow]⟩
    intro z
    obtain ⟨x,a,ha⟩ := r.2.2.1 z
    obtain ⟨u,v,hv⟩ := ih.2 a
    refine ⟨x+π*u,v,?_⟩
    rw [map_add,map_mul,pow_succ',mul_assoc,← hv,← sub_sub,ha]
    ring

private theorem compareOne (π : R) (f : R →+* S) (r : residue π f) :
    compares π f := by
  have reflect (n : ℕ) (x y : R) : f π ^ n ∣ f x - f y ↔ π ^ n ∣ x-y := by
    rw [← map_sub]
    exact (allJets π f r n).1 _
  have lift (n : ℕ) (z : S) (hz : IsUnit z) :
      ∃ x, IsUnit x ∧ f π ^ (n+1) ∣ z - f x := by
    obtain ⟨x,hx⟩ := (allJets π f r (n+1)).2 z
    refine ⟨x,r.2.2.2.1 _ ?_,hx⟩
    intro h
    have h₁ : f π ∣ z-f x := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hx
    apply r.2.2.2.2 z hz
    simpa using dvd_add h₁ ((r.2.1 _).mpr h)
  refine ⟨fun n => ⟨reflect n,(allJets π f r n).2⟩,lift,?_⟩
  intro z iz hz
  choose x ux hx using fun n => lift n (z n) (iz n)
  refine ⟨x,ux,?_,hx,?_⟩
  · intro n
    apply (reflect _ _ _).mp
    have h₁ := dvd_trans (pow_dvd_pow (f π) (Nat.le_succ (n+1))) (hx (n+1))
    convert dvd_add (dvd_sub (hz n) h₁) (hx n) using 1
    ring
  · intro y hy n
    apply (reflect _ _ _).mp
    convert dvd_sub (hx n) (hy n) using 1
    ring

theorem OMA.solution : type_of% @OMA.S_mo_217540_c2.main := by
  intro R _ H C _ _ _ _ π f g r s
  refine ⟨compareOne _ _ r, compareOne _ _ s,compareOne _ _ ?_⟩
  refine ⟨s.1,fun x => (s.2.1 _).trans (r.2.1 _),?_,r.2.2.2.1,s.2.2.2.2⟩
  intro z
  obtain ⟨y,hy⟩ := s.2.2.1 z
  obtain ⟨x,hx⟩ := r.2.2.1 y
  have h := (s.2.1 _).mpr hx
  rw [map_sub] at h
  exact ⟨x, by simpa only [RingHom.comp_apply, sub_add_sub_cancel] using dvd_add hy h⟩

import OMAStatements.S_mo_341313_c2
import Mathlib

open OMA.S_mo_341313_c2

namespace MO341313C2

/-- The reflection parameter of a dihedral element (`0` on rotations). -/
def arg {p : ℕ} : DihedralGroup p → ZMod p
  | DihedralGroup.r _ => 0
  | DihedralGroup.sr a => a

theorem conj_sr {p : ℕ} (a b : ZMod p) :
    DihedralGroup.sr a * DihedralGroup.sr b * (DihedralGroup.sr a)⁻¹
      = DihedralGroup.sr (2 * a - b) := by
  simp [DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]
  ring

variable {p n m : ℕ} {cr : Fin m → Fin n × Fin n × Fin n}

/-- The Wirtinger relation at a crossing. -/
theorem rel (k : Fin m) : (PresentedGroup.of (cr k).2.2 : WirtingerGroup cr) =
    PresentedGroup.of (cr k).1 * PresentedGroup.of (cr k).2.1 *
      (PresentedGroup.of (cr k).1)⁻¹ := by
  have h := PresentedGroup.one_of_mem (rels := wirtingerRels cr) ⟨k, rfl⟩
  simp only [map_mul, map_inv] at h
  exact (mul_inv_eq_one.mp h).symm

/-- A coloring defines a homomorphism to the dihedral group. -/
def toHom (c : Fin n → ZMod p) (hc : IsColoring p cr c) :
    WirtingerGroup cr →* DihedralGroup p :=
  PresentedGroup.toGroup (f := fun i => DihedralGroup.sr (c i)) (by
    rintro _ ⟨k, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [conj_sr, mul_inv_eq_one]
    exact congrArg _ (by linear_combination hc k))

theorem toHom_of (c : Fin n → ZMod p) (hc : IsColoring p cr c) (i : Fin n) :
    toHom c hc (PresentedGroup.of i) = DihedralGroup.sr (c i) :=
  PresentedGroup.toGroup.of _

/-- The rotations form a subgroup. -/
def rot (p : ℕ) : Subgroup (DihedralGroup p) where
  carrier := {x | ∃ a, x = DihedralGroup.r a}
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by simp⟩

theorem not_rot_iff {x : DihedralGroup p} : x ∉ rot p ↔ ∃ a, x = DihedralGroup.sr a := by
  cases x with
  | r a => exact ⟨fun h => (h ⟨a, rfl⟩).elim, fun ⟨b, hb⟩ => by cases hb⟩
  | sr a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ ⟨b, hb⟩ => by cases hb⟩

theorem conj_mem_rot (x y : DihedralGroup p) : x * y * x⁻¹ ∈ rot p ↔ y ∈ rot p := by
  cases x <;> cases y <;> simp [rot, DihedralGroup.sr_mul_sr]

/-- If a homomorphism hits a reflection then it sends every meridian generator to one. -/
theorem all_refl (h1 : OneComponent cr) (φ : WirtingerGroup cr →* DihedralGroup p)
    (hφ : ∃ g a, φ g = DihedralGroup.sr a) (i : Fin n) :
    ∃ a, φ (PresentedGroup.of i) = DihedralGroup.sr a := by
  rw [← not_rot_iff]
  intro hi
  have step : ∀ a b : Fin n,
      Relation.EqvGen (fun a b => ∃ k, (cr k).2.1 = a ∧ (cr k).2.2 = b) a b →
      (φ (PresentedGroup.of a) ∈ rot p ↔ φ (PresentedGroup.of b) ∈ rot p) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      obtain ⟨k, rfl, rfl⟩ := h
      rw [rel k, map_mul, map_mul, map_inv, conj_mem_rot]
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have hall : ∀ g, g ∈ (rot p).comap φ := by
    intro g
    exact PresentedGroup.generated_by _ _
      (fun j => (step i j (h1.2 i j)).mp hi) g
  obtain ⟨g, a, hg⟩ := hφ
  exact not_rot_iff.mpr ⟨a, hg⟩ (hall g)

/-- The coloring read off from a homomorphism that hits a reflection. -/
theorem arg_spec (h1 : OneComponent cr) (φ : ReflectionHom p (WirtingerGroup cr)) (i : Fin n) :
    φ.1 (PresentedGroup.of i) = DihedralGroup.sr (arg (φ.1 (PresentedGroup.of i))) := by
  obtain ⟨a, ha⟩ := all_refl h1 φ.1 φ.2 i
  rw [ha]
  rfl

theorem arg_coloring (h1 : OneComponent cr) (φ : ReflectionHom p (WirtingerGroup cr)) :
    IsColoring p cr fun i => arg (φ.1 (PresentedGroup.of i)) := by
  intro k
  have h := congrArg φ.1 (rel (cr := cr) k)
  rw [map_mul, map_mul, map_inv, arg_spec h1 φ (cr k).2.2, arg_spec h1 φ (cr k).1,
    arg_spec h1 φ (cr k).2.1, conj_sr] at h
  have h' := DihedralGroup.sr.inj h
  linear_combination -h'

/-- Colorings are the homomorphisms to the dihedral group that hit a reflection. -/
def equiv (h1 : OneComponent cr) :
    {c // IsColoring p cr c} ≃ ReflectionHom p (WirtingerGroup cr) where
  toFun c := ⟨toHom c.1 c.2, PresentedGroup.of ⟨0, h1.1⟩, _, toHom_of c.1 c.2 _⟩
  invFun φ := ⟨fun i => arg (φ.1 (PresentedGroup.of i)), arg_coloring h1 φ⟩
  left_inv c := by
    apply Subtype.ext
    funext i
    show arg (toHom c.1 c.2 (PresentedGroup.of i)) = c.1 i
    rw [toHom_of]
    rfl
  right_inv φ := by
    apply Subtype.ext
    apply PresentedGroup.ext
    intro i
    show toHom _ (arg_coloring h1 φ) (PresentedGroup.of i) = φ.1 (PresentedGroup.of i)
    rw [toHom_of]
    exact (arg_spec h1 φ i).symm

/-- Hitting a reflection is invariant under isomorphism of the source group. -/
def homCongr {G H : Type} [Group G] [Group H] (θ : G ≃* H) :
    ReflectionHom p G ≃ ReflectionHom p H where
  toFun φ := ⟨φ.1.comp θ.symm.toMonoidHom, by
    obtain ⟨g, a, h⟩ := φ.2
    exact ⟨θ g, a, by simpa using h⟩⟩
  invFun φ := ⟨φ.1.comp θ.toMonoidHom, by
    obtain ⟨g, a, h⟩ := φ.2
    exact ⟨θ.symm g, a, by simpa using h⟩⟩
  left_inv φ := by
    apply Subtype.ext
    ext x
    simp
  right_inv φ := by
    apply Subtype.ext
    ext x
    simp

/-- For an odd prime, a subgroup with two different reflections is everything. -/
theorem eq_top_of_two (hp : p.Prime) (H : Subgroup (DihedralGroup p)) {a b : ZMod p}
    (hab : a ≠ b) (ha : DihedralGroup.sr a ∈ H) (hb : DihedralGroup.sr b ∈ H) (x) : x ∈ H := by
  have : Fact p.Prime := ⟨hp⟩
  have hr : DihedralGroup.r (b - a) ∈ H := by
    have := H.mul_mem ha hb
    rwa [DihedralGroup.sr_mul_sr] at this
  have hrot : ∀ t : ZMod p, DihedralGroup.r t ∈ H := by
    intro t
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have := H.pow_mem hr (t / (b - a)).val
    rw [DihedralGroup.r_pow, ZMod.natCast_zmod_val, mul_div_cancel₀ _ hne] at this
    exact this
  cases x with
  | r t => exact hrot t
  | sr t =>
    have := H.mul_mem ha (hrot (t - a))
    rwa [DihedralGroup.sr_mul_r, add_sub_cancel] at this

theorem surj_iff (hp : p.Prime) (h2 : p ≠ 2) (h1 : OneComponent cr) :
    (∃ c, IsColoring p cr c ∧ ∃ i j, c i ≠ c j) ↔
      ∃ φ : WirtingerGroup cr →* DihedralGroup p, Function.Surjective φ := by
  constructor
  · rintro ⟨c, hc, i, j, hij⟩
    refine ⟨toHom c hc, fun x => ?_⟩
    exact eq_top_of_two hp (toHom c hc).range hij ⟨_, toHom_of c hc i⟩ ⟨_, toHom_of c hc j⟩ x
  · rintro ⟨φ, hφ⟩
    obtain ⟨g, hg⟩ := hφ (DihedralGroup.sr 0)
    let ψ : ReflectionHom p (WirtingerGroup cr) := ⟨φ, g, 0, hg⟩
    refine ⟨_, arg_coloring h1 ψ, ?_⟩
    by_contra hcon
    push Not at hcon
    set i0 : Fin n := ⟨0, h1.1⟩
    set s : DihedralGroup p := φ (PresentedGroup.of i0) with hs
    have hall : ∀ x : WirtingerGroup cr, x ∈ (Subgroup.zpowers s).comap φ := by
      refine PresentedGroup.generated_by _ _ fun j => ?_
      have : φ (PresentedGroup.of j) = s := by
        rw [hs]
        have e1 := arg_spec h1 ψ j
        have e2 := arg_spec h1 ψ i0
        rw [hcon j i0] at e1
        exact e1.trans e2.symm
      show φ (PresentedGroup.of j) ∈ Subgroup.zpowers s
      rw [this]
      exact Subgroup.mem_zpowers s
    have hcomm : IsMulCommutative (DihedralGroup p) := by
      refine ⟨⟨fun x y => ?_⟩⟩
      obtain ⟨x, rfl⟩ := hφ x
      obtain ⟨y, rfl⟩ := hφ y
      obtain ⟨a, ha⟩ := hall x
      obtain ⟨b, hb⟩ := hall y
      simp only at ha hb
      rw [← ha, ← hb, ← zpow_add, ← zpow_add, add_comm]
    exact DihedralGroup.not_commutative hp.ne_one h2 hcomm

end MO341313C2

theorem OMA.solution : type_of% @OMA.S_mo_341313_c2.main := by
  refine ⟨fun p n m cr h1 => ⟨MO341313C2.equiv h1, fun c i => MO341313C2.toHom_of c.1 c.2 i⟩,
    ?_, fun p n m cr hp h2 h1 => MO341313C2.surj_iff hp h2 h1⟩
  rintro n m n' m' cr cr' h h' ⟨θ⟩ p
  exact Nat.card_congr
    (((MO341313C2.equiv h).trans (MO341313C2.homCongr θ)).trans (MO341313C2.equiv h').symm)

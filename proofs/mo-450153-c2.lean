import OMAStatements.S_mo_450153_c2
import Mathlib

/-! Full and faithful by reading off the values on one period; essentially surjective because every cut is a rotation of the standard one. -/

namespace CyclicSlice
open CategoryTheory OMA.S_mo_450153_c2

/-- Rotation by `r`. -/
def rotMap (n : ℕ) (r : ℤ) : CycMap n n := ⟨fun i => i + r, fun _ _ h => by simpa using h, fun i q => by ring⟩

def rot (n : ℕ) (r : ℤ) : (⟨n⟩ : Lam) ≅ ⟨n⟩ where
  hom := (⟦rotMap n r⟧ : Quotient (shift n n))
  inv := (⟦rotMap n (-r)⟧ : Quotient (shift n n))
  hom_inv_id := Quotient.sound ⟨0, fun i => by change i = i + r + -r + _; ring⟩
  inv_hom_id := Quotient.sound ⟨0, fun i => by change i = i + -r + r + _; ring⟩

lemma cut_rot (n : ℕ) (c : (⟨n⟩ : Lam) ⟶ pt) : ∃ r, (rot n r).hom ≫ cut n = c := by
  induction c using Quotient.inductionOn with
  | h f =>
  have hper : ∀ i q : ℤ, f.f (i + q * (n + 1)) = f.f i + q := fun i q => by
    have := f.per i q; simpa [pt] using this
  have hex : ∃ i : ℕ, f.f 0 < f.f i := ⟨n + 1, by have := hper 0 1; push_cast; simp at this; omega⟩
  classical
  have h1 := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have h2 : f.f ((Nat.find hex : ℤ) - 1) ≤ f.f 0 := by
    have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    rw [not_lt] at this
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  set j : ℤ := (Nat.find hex : ℤ) with hj
  refine ⟨-j, Quotient.sound ⟨f.f j, fun i => ?_⟩⟩
  change f.f i = (i + -j) / (n + 1) + f.f j * ((0 : ℕ) + 1)
  have hn : (0 : ℤ) < n + 1 := by positivity
  have e := Int.emod_add_mul_ediv (i + -j) (n + 1)
  have r0 := Int.emod_nonneg (i + -j) hn.ne'
  have r1 := Int.emod_lt_of_pos (i + -j) hn
  have e1 : i = j + (i + -j) % (n + 1) + (i + -j) / (n + 1) * (n + 1) := by linarith
  have h3 : f.f (j + (i + -j) % (n + 1)) = f.f j := by
    apply le_antisymm
    · have h4 := f.mono (show j + (i + -j) % (n + 1) ≤ (j - 1) + 1 * (n + 1) by omega)
      rw [hper] at h4; omega
    · exact f.mono (by omega)
  conv_lhs => rw [e1, hper, h3]
  push_cast; ring

instance : toSlice.Faithful where
  map_injective {a b g g'} h := by
    have h1 := congrArg CommaMorphism.left h
    obtain ⟨k, hk⟩ := Quotient.exact h1
    have hv : ∀ x : Fin (a.len + 1), ((g'.toOrderHom x : ℕ) : ℤ) = (g.toOrderHom x : ℕ) + k * (b.len + 1) := fun x => by
      have h2 := hk (x : ℕ)
      have lt : ((x : ℕ) : ℤ) < a.len + 1 := by exact_mod_cast x.is_lt
      simp only [extend, Int.emod_eq_of_lt (Int.natCast_nonneg _) lt, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) lt,
        Int.toNat_natCast, Fin.eta, zero_mul, add_zero] at h2
      exact h2
    have hk0 : k = 0 := by
      have h2 := hv 0
      have l1 : ((g.toOrderHom 0 : ℕ) : ℤ) < b.len + 1 := by exact_mod_cast (g.toOrderHom 0).is_lt
      have l2 : ((g'.toOrderHom 0 : ℕ) : ℤ) < b.len + 1 := by exact_mod_cast (g'.toOrderHom 0).is_lt
      have p : (0 : ℤ) < b.len + 1 := by positivity
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · nlinarith
      · nlinarith
    ext x : 3
    refine Fin.ext ?_
    have := hv x
    rw [hk0] at this
    change (g.toOrderHom x : ℕ) = (g'.toOrderHom x : ℕ)
    omega

instance : toSlice.Full where
  map_surjective {a b} φ := by
    obtain ⟨f, hf⟩ := Quotient.exists_rep φ.left
    have hw := Over.w φ
    rw [← hf] at hw
    obtain ⟨k, hk⟩ := Quotient.exact hw
    have hk' : ∀ i : ℤ, i / (a.len + 1) = f.f i / (b.len + 1) + k := fun i => by
      have := hk i
      change i / _ = f.f i / _ + k * ((0 : ℕ) + 1) at this
      simpa using this
    have pb : (0 : ℤ) < b.len + 1 := by positivity
    have hv : ∀ x : Fin (a.len + 1), 0 ≤ f.f (x : ℕ) + k * (b.len + 1) ∧ f.f (x : ℕ) + k * (b.len + 1) < b.len + 1 := fun x => by
      have lt : ((x : ℕ) : ℤ) < a.len + 1 := by exact_mod_cast x.is_lt
      have h1 := hk' (x : ℕ)
      rw [Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) lt] at h1
      have h2 : (f.f (x : ℕ) + k * (b.len + 1)) / (b.len + 1) = 0 := by rw [Int.add_mul_ediv_right _ _ pb.ne']; omega
      have e := Int.emod_add_mul_ediv (f.f (x : ℕ) + k * (b.len + 1)) (b.len + 1)
      rw [h2, mul_zero, add_zero] at e
      rw [← e]
      exact ⟨Int.emod_nonneg _ pb.ne', Int.emod_lt_of_pos _ pb⟩
    let g : Fin (a.len + 1) →o Fin (b.len + 1) :=
      ⟨fun x => ⟨(f.f (x : ℕ) + k * (b.len + 1)).toNat, by have := hv x; omega⟩, fun x y h => by
        have := f.mono (show ((x : ℕ) : ℤ) ≤ (y : ℕ) by exact_mod_cast h)
        exact Int.toNat_le_toNat (by omega)⟩
    refine ⟨SimplexCategory.Hom.mk g, ?_⟩
    ext1
    rw [← hf]
    refine Quotient.sound ⟨-k, fun i => ?_⟩
    have pa : (0 : ℤ) < a.len + 1 := by positivity
    have r0 := Int.emod_nonneg i pa.ne'
    have r1 := Int.emod_lt_of_pos i pa
    have e := Int.emod_add_mul_ediv i (a.len + 1)
    have h1 := hv ⟨(i % (a.len + 1)).toNat, by omega⟩
    simp only [Int.toNat_of_nonneg r0] at h1
    change f.f i = (((f.f ((i % (a.len + 1)).toNat : ℕ) + k * (b.len + 1)).toNat : ℕ) : ℤ) + i / (a.len + 1) * (b.len + 1) + -k * (b.len + 1)
    rw [Int.toNat_of_nonneg r0, Int.toNat_of_nonneg h1.1]
    have h2 : f.f (i % (a.len + 1) + i / (a.len + 1) * (a.len + 1)) = f.f (i % (a.len + 1)) + i / (a.len + 1) * (b.len + 1) :=
      f.per (i % (a.len + 1)) (i / (a.len + 1))
    rw [show i % (a.len + 1) + i / (a.len + 1) * (a.len + 1) = i by linarith] at h2
    rw [h2]; ring

/-- Every object of the slice is isomorphic to a standard one. -/
noncomputable def std (n : ℕ) (c : (⟨n⟩ : Lam) ⟶ pt) : Over.mk c ≅ toSlice.obj (SimplexCategory.mk n) :=
  Over.isoMk (rot n (cut_rot n c).choose) (cut_rot n c).choose_spec

instance : toSlice.EssSurj where
  mem_essImage X := by
    obtain ⟨⟨n⟩, ⟨⟩, c⟩ := X
    exact ⟨SimplexCategory.mk n, ⟨(std n c).symm⟩⟩

lemma uniq (n : ℕ) (c c' : (⟨n⟩ : Lam) ⟶ pt) (e e' : Over.mk c' ≅ Over.mk c) : e = e' := by
  have h : ∀ u : toSlice.obj (SimplexCategory.mk n) ≅ toSlice.obj (SimplexCategory.mk n), u = Iso.refl _ := fun u => by
    have h1 := SimplexCategory.eq_id_of_isIso (toSlice.preimageIso u).hom
    ext1
    rw [Iso.refl_hom, ← toSlice.map_id, ← h1]
    simp
  have h1 := (h ((std n c').symm ≪≫ e ≪≫ std n c)).trans (h ((std n c').symm ≪≫ e' ≪≫ std n c)).symm
  have h2 := congrArg Iso.hom h1
  simp only [Iso.trans_hom, Iso.symm_hom] at h2
  ext1
  rwa [Iso.cancel_iso_inv_left, Iso.cancel_iso_hom_right] at h2

end CyclicSlice

open CyclicSlice OMA.S_mo_450153_c2 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_450153_c2.main := by
  refine ⟨{ }, fun n c c' => ?_⟩
  let e := std n c' ≪≫ (std n c).symm
  refine ⟨(Over.forget pt).mapIso e, Over.w e.hom, fun φ hφ => ?_⟩
  have := uniq n c c' (Over.isoMk φ hφ) e
  rw [← this]
  ext1; rfl

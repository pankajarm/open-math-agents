import OMAStatements.S_mo_442843
import Mathlib

namespace OMA.S_mo_442843

lemma bit_ne : (bit : Bit) ≠ 1 := by decide

lemma bit_cases (u : Bit) : u = 1 ∨ u = bit := by
  revert u; decide

lemma probe_ne {n m : ℕ} (u v : Bit) (h : ¬ (u = 1 ∧ v = 1)) : (probe u v : Ambient n m) ≠ 1 := by
  intro h1
  apply h
  simp only [probe, Prod.ext_iff] at h1
  exact ⟨h1.2.1, h1.2.2⟩

lemma card_vec (m : ℕ) : Nat.card (Vec m) = 2 ^ m := by
  rw [Nat.card_eq_fintype_card]
  simp [Vec]

lemma card_bit : Nat.card Bit = 2 := by
  rw [Nat.card_eq_fintype_card]; simp [Bit]

lemma part1 (n m : ℕ) (hn : Odd n) (H : Subgroup (Ambient n m)) (hH : Nat.card H = 2 ^ (m+2)) :
    (probe bit 1 : Ambient n m) ∈ H ∨ (probe 1 bit : Ambient n m) ∈ H ∨
      (probe bit bit : Ambient n m) ∈ H := by
  by_contra hc
  push_neg at hc
  obtain ⟨h1, h2, h3⟩ := hc
  have key : ∀ x : Ambient n m, x ∈ H → x.1 = 1 → x = 1 := by
    intro x hx hx1
    obtain ⟨a, u, v⟩ := x
    simp only at hx1
    subst hx1
    rcases bit_cases u with rfl | rfl <;> rcases bit_cases v with rfl | rfl
    · rfl
    · exact absurd hx h2
    · exact absurd hx h1
    · exact absurd hx h3
  let φ : H →* Base n m := (MonoidHom.fst _ _).comp H.subtype
  have hinj : Function.Injective φ := by
    intro a b hab
    have : (a⁻¹ * b : H) = 1 := by
      apply Subtype.ext
      apply key _ (a⁻¹ * b).2
      simp [φ] at hab
      simp [hab]
    exact (inv_mul_eq_one.mp this)
  have hd := Subgroup.card_dvd_of_injective φ hinj
  rw [hH, Nat.card_prod, DihedralGroup.nat_card, card_vec] at hd
  obtain ⟨k, hk⟩ := hn
  rw [pow_succ, pow_succ] at hd
  have : 2 ^ m * 2 * 2 = (2 ^ m * 2) * 2 := rfl
  have h4 : 4 ∣ 2 * n := by
    have := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ m)
      (show 2 ^ m * (2 * 2) ∣ 2 ^ m * (2 * n) by
        have e1 : 2 ^ m * (2 * 2) = 2 ^ m * 2 * 2 := by ring
        have e2 : 2 ^ m * (2 * n) = 2 * n * 2 ^ m := by ring
        rw [e1, e2]; exact hd)
    simpa using this
  omega


lemma card_prod_sub {A B : Type} [Group A] [Group B] (P : Subgroup A) (Q : Subgroup B) :
    Nat.card (P.prod Q) = Nat.card P * Nat.card Q := by
  rw [Nat.card_congr (Subgroup.prodEquiv P Q).toEquiv, Nat.card_prod]

def bigH {n : ℕ} (m : ℕ) (K : Subgroup (DihedralGroup n)) : Subgroup (Ambient n m) :=
  (K.prod ⊤).prod ((⊤ : Subgroup Bit).prod ⊥)

lemma mem_bigH {n m : ℕ} (K : Subgroup (DihedralGroup n)) (x : Ambient n m) :
    x ∈ bigH m K ↔ x.1.1 ∈ K ∧ x.2.2 = 1 := by
  simp [bigH, Subgroup.mem_prod]

lemma part2 (n m : ℕ) (K : Subgroup (DihedralGroup n)) (hK : Nat.card K = 2)
    (Y : Type) (f : DihedralGroup n → Y) (hf : Hides f K) :
    ∃ H : Subgroup (Ambient n m), Nat.card H = 2 ^ (m+2) ∧
          Hides (liftOracle m f) H ∧
          ∀ S : Finset (Ambient n m), Subgroup.closure (S : Set (Ambient n m)) = H →
            Subgroup.closure ((fun x : Ambient n m => x.1.1) '' (S : Set (Ambient n m))) = K ∧
            m ≤ S.card := by
  refine ⟨bigH m K, ?_, ?_, ?_⟩
  · simp only [bigH]
    rw [card_prod_sub, card_prod_sub, card_prod_sub, hK, Subgroup.card_top, Subgroup.card_top,
      Subgroup.card_bot, card_vec, card_bit]
    ring
  · intro x y
    rw [mem_bigH]
    simp only [liftOracle, Prod.ext_iff, hf x.1.1 y.1.1]
    simp [inv_mul_eq_one]
  · intro S hS
    constructor
    · let p1 : Ambient n m →* DihedralGroup n := (MonoidHom.fst _ _).comp (MonoidHom.fst _ _)
      show Subgroup.closure (p1 '' (S : Set (Ambient n m))) = K
      rw [← MonoidHom.map_closure, hS]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ((mem_bigH K y).mp hy).1
      · intro hx
        exact ⟨((x, 1), 1, 1), (mem_bigH K _).mpr ⟨hx, rfl⟩, rfl⟩
    · let p2 : Ambient n m →* Vec m := (MonoidHom.snd _ _).comp (MonoidHom.fst _ _)
      let T : Finset (Fin m → ZMod 2) := S.image (fun x => Multiplicative.toAdd (p2 x))
      have hspan : Submodule.span (ZMod 2) (T : Set (Fin m → ZMod 2)) = ⊤ := by
        rw [eq_top_iff]
        intro v _
        have hv : Multiplicative.ofAdd v ∈ Subgroup.closure (p2 '' (S : Set (Ambient n m))) := by
          rw [← MonoidHom.map_closure, hS]
          exact ⟨((1, Multiplicative.ofAdd v), 1, 1), (mem_bigH K _).mpr ⟨one_mem _, rfl⟩, rfl⟩
        have hle : Subgroup.closure (p2 '' (S : Set (Ambient n m))) ≤
            AddSubgroup.toSubgroup (Submodule.span (ZMod 2) (T : Set (Fin m → ZMod 2))).toAddSubgroup := by
          rw [Subgroup.closure_le]
          rintro _ ⟨x, hx, rfl⟩
          rw [SetLike.mem_coe, Multiplicative.mem_toSubgroup]
          apply Submodule.subset_span
          simp only [T, Finset.coe_image]
          exact ⟨x, hx, rfl⟩
        have := hle hv
        rw [Multiplicative.mem_toSubgroup] at this
        exact this
      have h1 := finrank_span_finset_le_card (R := ZMod 2) T
      unfold Set.finrank at h1
      rw [hspan, finrank_top, Module.finrank_fin_fun] at h1
      exact h1.trans Finset.card_image_le

end OMA.S_mo_442843

open OMA.S_mo_442843 in
theorem OMA.solution : type_of% @OMA.S_mo_442843.main := by
  intro n m hn
  refine ⟨?_, fun K hK Y f hf => OMA.S_mo_442843.part2 n m K hK Y f hf⟩
  intro H hH Y _ f hf

  have e1 : f 1 = f (probe bit 1) ↔ (probe bit 1 : Ambient n m) ∈ H := by
    rw [hf]; simp
  have e2 : f 1 = f (probe 1 bit) ↔ (probe 1 bit : Ambient n m) ∈ H := by
    rw [hf]; simp
  have hp := part1 n m hn H hH
  simp only [pick]
  split_ifs with ha hb
  · exact ⟨probe_ne _ _ (fun h => bit_ne h.1), e1.mp ha⟩
  · exact ⟨probe_ne _ _ (fun h => bit_ne h.2), e2.mp hb⟩
  · refine ⟨probe_ne _ _ (fun h => bit_ne h.1), ?_⟩
    rcases hp with h | h | h
    · exact absurd (e1.mpr h) ha
    · exact absurd (e2.mpr h) hb
    · exact h

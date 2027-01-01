import OMAStatements.S_arxiv_2410_22037_c2
import Mathlib

namespace KA2410
open OMA.S_arxiv_2410_22037_c2 Polynomial

section
variable {K : Type} [Field K] [Finite K]

lemma roots_le (p : K[X]) (hp : p ≠ 0) {n : ℕ} (hn : p.natDegree ≤ n) (S : Set K)
    (hS : ∀ x ∈ S, p.eval x = 0) : Nat.card S ≤ n := by
  classical
  have : Fintype K := Fintype.ofFinite K
  rw [Nat.card_coe_set_eq]
  have h1 : S ⊆ (p.roots.toFinset : Set K) := by
    intro x hx
    simp [hp, hS x hx]
  calc S.ncard ≤ (p.roots.toFinset : Set K).ncard := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
    _ = p.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ p.roots.card := p.roots.toFinset_card_le
    _ ≤ n := (card_roots' p).trans hn

lemma q_data {q : ℕ} (hq : Nat.card K = q ^ 2) :
    2 ≤ q ∧ (∀ x : K, (x ^ q) ^ q = x) ∧ ∀ x y : K, (x + y) ^ q = x ^ q + y ^ q := by
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨p, hp⟩ := CharP.exists K
  have hpp : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  obtain ⟨n, hn, hc⟩ := FiniteField.card K p
  have hc' : q ^ 2 = p ^ (n : ℕ) := by rw [← hq, Nat.card_eq_fintype_card, hc]
  have h2 : q ∣ p ^ (n : ℕ) := ⟨q, by rw [← hc']; ring⟩
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hpp.out).mp h2
  refine ⟨?_, fun x => ?_, fun x y => ?_⟩
  · have h1 : 1 < Nat.card K := Finite.one_lt_card
    rw [hq] at h1
    by_contra h
    have : q = 0 ∨ q = 1 := by omega
    rcases this with h | h <;> simp [h] at h1
  · rw [← pow_mul, ← sq, ← hq, Nat.card_eq_fintype_card, FiniteField.pow_card]
  · rw [hk]; exact add_pow_char_pow x y p k

/-- the trace-like map -/
def T {q : ℕ} (hq : Nat.card K = q ^ 2) : K →+ K where
  toFun y := y ^ q + y
  map_zero' := by
    have := (q_data hq).1
    simp [show q ≠ 0 by omega]
  map_add' x y := by rw [(q_data hq).2.2]; ring

lemma T_data {q : ℕ} (hq : Nat.card K = q ^ 2) :
    Nat.card (T hq).ker = q ∧ ∀ c : K, c ∈ (T hq).range ↔ c ^ q = c := by
  obtain ⟨h2, hf, ha⟩ := q_data hq
  have k1 : Nat.card (T hq).ker ≤ q := by
    apply roots_le (X ^ q + X) (n := q)
    · intro h
      have := congrArg (fun p => coeff p 1) h
      simp [coeff_X_pow, show (1 : ℕ) ≠ q by omega] at this
    · apply (natDegree_add_le _ _).trans; simp; omega
    · intro x hx
      have : x ^ q + x = 0 := hx
      simpa using this
  have f1 : Nat.card {c : K | c ^ q = c} ≤ q := by
    apply roots_le (X ^ q - X) (n := q)
    · intro h
      have := congrArg (fun p => coeff p 1) h
      simp [coeff_X_pow, show (1 : ℕ) ≠ q by omega] at this
    · apply (natDegree_sub_le _ _).trans; simp; omega
    · intro x hx
      have : x ^ q = x := hx
      simp [this]
  have hsub : ((T hq).range : Set K) ⊆ {c : K | c ^ q = c} := by
    rintro c ⟨y, rfl⟩
    show (y ^ q + y) ^ q = y ^ q + y
    rw [ha, hf]; ring
  have hle : Nat.card (T hq).range ≤ Nat.card {c : K | c ^ q = c} :=
    Nat.card_mono (Set.toFinite _) hsub
  have hmul : Nat.card (T hq).ker * Nat.card (T hq).range = q * q := by
    rw [← sq, ← hq, ← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
  have hr : Nat.card (T hq).range ≤ q := hle.trans f1
  have e1 : Nat.card (T hq).ker = q := by
    by_contra h
    have : Nat.card (T hq).ker < q := lt_of_le_of_ne k1 h
    have := Nat.mul_lt_mul_of_lt_of_le this hr (by omega)
    omega
  have e2 : Nat.card (T hq).range = q := by
    rw [e1] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  refine ⟨e1, fun c => ?_⟩
  have : ((T hq).range : Set K) = {c : K | c ^ q = c} := by
    apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact f1.trans e2.ge
  exact Set.ext_iff.mp this c

lemma fiber {q : ℕ} (hq : Nat.card K = q ^ 2) (c : K) [Decidable (c ^ q = c)] :
    Nat.card {y : K // y ^ q + y = c} = if c ^ q = c then q else 0 := by
  obtain ⟨h1, h2⟩ := T_data hq
  split
  · rename_i h
    obtain ⟨y0, hy0⟩ := (h2 c).mpr h
    conv_rhs => rw [← h1]
    refine Nat.card_congr ⟨fun y => ⟨y.1 - y0, ?_⟩, fun y => ⟨y.1 + y0, ?_⟩, fun y => ?_, fun y => ?_⟩
    · rw [AddMonoidHom.mem_ker, map_sub, hy0]
      exact sub_eq_zero.mpr y.2
    · have h3 : T hq (y.1 + y0) = c := by rw [map_add, hy0, AddMonoidHom.mem_ker.mp y.2, zero_add]
      exact h3
    · simp
    · simp
  · rename_i h
    rw [Nat.card_eq_zero]
    left
    exact ⟨fun y => h ((h2 c).mp ⟨y.1, y.2⟩)⟩

lemma base {q m : ℕ} (hq : Nat.card K = q ^ 2) (hm : 1 ≤ m) :
    Nat.card {x : K // (x ^ m) ^ q = x ^ m} = 1 + (q - 1) * Nat.gcd m (q + 1) := by
  have h2 := (q_data hq).1
  have e : {x : K | (x ^ m) ^ q = x ^ m} =
      insert 0 (Units.val '' ((powMonoidHom (m * (q - 1)) : Kˣ →* Kˣ).ker : Set Kˣ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, SetLike.mem_coe,
      MonoidHom.mem_ker, powMonoidHom_apply]
    have hmq : m * q = m * (q - 1) + m := by
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      simp; ring
    constructor
    · intro h
      by_cases hx : x = 0
      · exact Or.inl hx
      · right
        refine ⟨Units.mk0 x hx, ?_, rfl⟩
        rw [← pow_mul, hmq, pow_add] at h
        have := mul_right_cancel₀ (pow_ne_zero m hx) (h.trans (one_mul _).symm)
        ext; simpa using this
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · simp [show m ≠ 0 by omega, show q ≠ 0 by omega]
      · have hu' : (u : K) ^ (m * (q - 1)) = 1 := by
          have := congrArg Units.val hu
          simpa using this
        rw [← pow_mul, hmq, pow_add, hu', one_mul]
  have e2 : Nat.card {x : K // (x ^ m) ^ q = x ^ m} = ({x : K | (x ^ m) ^ q = x ^ m}).ncard :=
    Nat.card_coe_set_eq _
  rw [e2, e, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_image_of_injective _ Units.val_injective, ← Nat.card_coe_set_eq]
  have h3 : Nat.card (powMonoidHom (m * (q - 1)) : Kˣ →* Kˣ).ker = (Nat.card Kˣ).gcd (m * (q - 1)) :=
    IsCyclic.card_powMonoidHom_ker _ _
  have h4 : Nat.card Kˣ = (q + 1) * (q - 1) := by
    rw [Nat.card_units, hq]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp
    have : (r + 1) ^ 2 = (r + 1 + 1) * r + 1 := by ring
    omega
  change Nat.card (powMonoidHom (m * (q - 1)) : Kˣ →* Kˣ).ker + 1 = _
  rw [h3, h4, Nat.gcd_mul_right, Nat.gcd_comm]
  ring

lemma count {q m : ℕ} (hq : Nat.card K = q ^ 2) (hm : 1 ≤ m) :
    affinePoints K q m = q + q * (q - 1) * Nat.gcd m (q + 1) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  unfold affinePoints
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun x y : K => y ^ q + y = x ^ m)),
    Nat.card_sigma]
  simp only [fiber hq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have := base hq hm
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [this]; ring
end

end KA2410

open KA2410 OMA.S_arxiv_2410_22037_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_22037_c2.main := by
  intro K _ _ q m hq hm
  have h2 := (q_data hq).1
  have hc := count hq hm
  refine ⟨hc, ?_, ?_⟩
  · rw [hc]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hr : 0 < (r + 1) * r := Nat.mul_pos (by omega) (by omega)
    constructor
    · intro h
      have h1 : (r + 1) * r * Nat.gcd (k + 1) (r + 1 + 1) = (r + 1) * r * (k + 1) := by nlinarith
      have h3 := Nat.eq_of_mul_eq_mul_left hr h1
      rw [← h3]; exact Nat.gcd_dvd_right _ _
    · intro h
      rw [Nat.gcd_eq_left h]; ring
  · rintro ⟨k, hk⟩ h1 h3
    have hk3 : 3 ≤ k := by
      by_contra h
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    have h3m : 3 * m ≤ q + 1 := by rw [hk]; nlinarith
    constructor
    · rcases Nat.even_or_odd q with he | ho
      · have hmo : Odd m := by
          have : Odd (m * k) := by rw [← hk]; exact he.add_one
          exact (Nat.odd_mul.mp this).1
        obtain ⟨j, rfl⟩ := hmo
        exact Dvd.dvd.mul_left (by simp) _
      · obtain ⟨j, rfl⟩ := ho
        exact Dvd.dvd.mul_right (by simp) _
    · obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have e : (r + 1) ^ 2 - (r + 1) = r * r + r := by
        have : (r + 1) ^ 2 = r * r + r + (r + 1) := by ring
        omega
      rw [e]
      have h5 : 3 * (r * j) ≤ r * r - r := by
        have h6 : 3 * j + 1 ≤ r := by omega
        have h7 := Nat.mul_le_mul_left r h6
        have h8 : r * (3 * j + 1) = 3 * (r * j) + r := by ring
        omega
      have h9 : r ≤ r * r := Nat.le_mul_self r
      have hr1 : 1 ≤ r := by omega
      omega

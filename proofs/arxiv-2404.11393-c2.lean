import OMAStatements.S_arxiv_2404_11393_c2
import Mathlib

namespace ArtinAux
open OMA.S_arxiv_2404_11393_c2

lemma map_alt {G H : Type} [Group G] [Group H] (f : G →* H) (n : ℕ) : ∀ a b : G,
    f (alt a b n) = alt (f a) (f b) n := by
  induction n with
  | zero => intro a b; simp [alt]
  | succ n ih => intro a b; simp [alt, ih]

/-! ### Alternating products of transvections -/

noncomputable def PR (κ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 => let P := (PR κ k).1 + 1 - κ * (PR κ k).2
             (P, (PR κ k).2 + P)

lemma PR_closed (θ : ℝ) (k : ℕ) :
    Real.sin (2 * θ) * (PR (4 * Real.cos θ ^ 2) k).1 = -(-1) ^ k * Real.sin (2 * k * θ) ∧
    Real.sin θ * (1 - 4 * Real.cos θ ^ 2 * (PR (4 * Real.cos θ ^ 2) k).2) = (-1) ^ k * Real.sin (2 * k * θ + θ) := by
  induction k with
  | zero => simp [PR]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : 2 * ((k + 1 : ℕ) : ℝ) * θ = 2 * k * θ + 2 * θ := by push_cast; ring
    have hP : Real.sin (2 * θ) * (PR (4 * Real.cos θ ^ 2) (k + 1)).1 =
        -(-1) ^ (k + 1) * Real.sin (2 * ((k + 1 : ℕ) : ℝ) * θ) := by
      have : (PR (4 * Real.cos θ ^ 2) (k + 1)).1 = (PR (4 * Real.cos θ ^ 2) k).1 +
        (1 - 4 * Real.cos θ ^ 2 * (PR (4 * Real.cos θ ^ 2) k).2) := by simp only [PR]; ring
      rw [this, mul_add, h1, e1]
      have h3 : Real.sin (2 * θ) * (1 - 4 * Real.cos θ ^ 2 * (PR (4 * Real.cos θ ^ 2) k).2) =
        2 * Real.cos θ * ((-1) ^ k * Real.sin (2 * k * θ + θ)) := by rw [← h2, Real.sin_two_mul]; ring
      rw [h3, Real.sin_add, Real.sin_add, Real.sin_two_mul θ, Real.cos_two_mul θ, pow_succ]; ring
    refine ⟨hP, ?_⟩
    have : (PR (4 * Real.cos θ ^ 2) (k + 1)).2 = (PR (4 * Real.cos θ ^ 2) k).2 +
        (PR (4 * Real.cos θ ^ 2) (k + 1)).1 := by simp only [PR]
    rw [this]
    have h3 : Real.sin θ * (1 - 4 * Real.cos θ ^ 2 * ((PR (4 * Real.cos θ ^ 2) k).2 + (PR (4 * Real.cos θ ^ 2) (k + 1)).1))
      = (-1) ^ k * Real.sin (2 * k * θ + θ) - 2 * Real.cos θ * (Real.sin (2 * θ) * (PR (4 * Real.cos θ ^ 2) (k + 1)).1) := by
      rw [← h2, Real.sin_two_mul]; ring
    rw [h3, hP, e1, show 2 * (k : ℝ) * θ + 2 * θ + θ = (2 * k * θ + θ) + 2 * θ by ring,
      show 2 * (k : ℝ) * θ + 2 * θ = (2 * k * θ + θ) + θ by ring]
    generalize 2 * (k : ℝ) * θ + θ = φ
    rw [Real.sin_add φ θ, Real.sin_add φ (2 * θ), Real.sin_two_mul θ, Real.cos_two_mul θ, pow_succ]; ring

section Alg
variable {A : Type} [Ring A] [Algebra ℝ A]

/-- the unit `1 + r E` for `E * E = 0` -/
def tv (E : A) (h : E * E = 0) (r : ℝ) : Aˣ where
  val := 1 + r • E
  inv := 1 - r • E
  val_inv := by simp [mul_sub, add_mul, h]
  inv_val := by simp [mul_add, sub_mul, h]

lemma tv_zpow (E : A) (h : E * E = 0) (n : ℤ) : tv E h 1 ^ n = tv E h n := by
  have hadd : ∀ r r', tv E h (r + r') = tv E h r * tv E h r' := by
    intro r r'; ext; simp [tv, mul_add, add_mul, h, add_smul]; abel
  let f : Multiplicative ℝ →* Aˣ :=
    { toFun := fun r => tv E h r.toAdd
      map_one' := by ext; simp [tv]
      map_mul' := fun r r' => by simpa using hadd _ _ }
  have := map_zpow f (Multiplicative.ofAdd 1) n
  have e2 : (Multiplicative.ofAdd (1 : ℝ)) ^ n = Multiplicative.ofAdd (n : ℝ) := by
    rw [← ofAdd_zsmul]; simp
  rw [e2] at this
  exact this.symm

lemma alt_even_odd {κ : ℝ} (k : ℕ) : ∀ (E F : A) (hE : E * E = 0) (hF : F * F = 0), E * F * E = -(κ • E) → F * E * F = -(κ • F) →
    ((alt (tv E hE 1) (tv F hF 1) (2 * k + 1) : Aˣ) : A) =
      1 + (PR κ (k + 1)).1 • E + (PR κ k).1 • F + (PR κ k).2 • (E * F + F * E) ∧
    ((alt (tv E hE 1) (tv F hF 1) (2 * k + 2) : Aˣ) : A) =
      1 + (PR κ (k + 1)).1 • (E + F) + (PR κ (k + 1)).2 • (E * F) + (PR κ k).2 • (F * E) := by
  have step : ∀ (E F : A) (hE : E * E = 0), E * F * E = -(κ • E) → ∀ a b c d : ℝ,
      ((tv E hE 1 : Aˣ) : A) * (1 + a • F + b • E + c • (F * E) + d • (E * F)) =
      1 + (b + 1 - κ * c) • E + a • F + (d + a) • (E * F) + c • (F * E) := by
    intro E F hE h a b c d
    have h1 : E * (F * E) = -(κ • E) := by rw [← mul_assoc, h]
    have h2 : E * (E * F) = 0 := by rw [← mul_assoc, hE, zero_mul]
    simp only [tv, one_smul, add_mul, one_mul, mul_add, mul_one, mul_smul_comm, hE, h1, h2, smul_zero]
    module
  have even_step : ∀ (k : ℕ), (∀ (E F : A) (hE : E * E = 0) (hF : F * F = 0), E * F * E = -(κ • E) → F * E * F = -(κ • F) →
      ((alt (tv E hE 1) (tv F hF 1) (2 * k + 1) : Aˣ) : A) =
      1 + (PR κ (k + 1)).1 • E + (PR κ k).1 • F + (PR κ k).2 • (E * F + F * E)) →
      ∀ (E F : A) (hE : E * E = 0) (hF : F * F = 0), E * F * E = -(κ • E) → F * E * F = -(κ • F) →
      ((alt (tv E hE 1) (tv F hF 1) (2 * k + 2) : Aˣ) : A) =
      1 + (PR κ (k + 1)).1 • (E + F) + (PR κ (k + 1)).2 • (E * F) + (PR κ k).2 • (F * E) := by
    intro k ih E F hE hF h1 h2
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, alt, Units.val_mul, ih F E hF hE h2 h1]
    have := step E F hE h1 (PR κ (k + 1)).1 (PR κ k).1 (PR κ k).2 (PR κ k).2
    rw [show (1 + (PR κ (k + 1)).1 • F + (PR κ k).1 • E + (PR κ k).2 • (F * E + E * F) : A) =
      1 + (PR κ (k + 1)).1 • F + (PR κ k).1 • E + (PR κ k).2 • (F * E) + (PR κ k).2 • (E * F) by module, this]
    have e1 : (PR κ (k + 1)).1 = (PR κ k).1 + 1 - κ * (PR κ k).2 := by simp only [PR]
    have e2 : (PR κ (k + 1)).2 = (PR κ k).2 + (PR κ (k + 1)).1 := by simp only [PR]
    rw [← e1, ← e2]; module
  induction k with
  | zero =>
    have : ∀ (E F : A) (hE : E * E = 0) (hF : F * F = 0), E * F * E = -(κ • E) → F * E * F = -(κ • F) →
      ((alt (tv E hE 1) (tv F hF 1) (2 * 0 + 1) : Aˣ) : A) =
      1 + (PR κ (0 + 1)).1 • E + (PR κ 0).1 • F + (PR κ 0).2 • (E * F + F * E) := by
      intro E F hE hF _ _; simp [alt, PR, tv]
    intro E F hE hF h1 h2
    exact ⟨this E F hE hF h1 h2, even_step 0 this E F hE hF h1 h2⟩
  | succ k ih =>
    have : ∀ (E F : A) (hE : E * E = 0) (hF : F * F = 0), E * F * E = -(κ • E) → F * E * F = -(κ • F) →
      ((alt (tv E hE 1) (tv F hF 1) (2 * (k + 1) + 1) : Aˣ) : A) =
      1 + (PR κ (k + 1 + 1)).1 • E + (PR κ (k + 1)).1 • F + (PR κ (k + 1)).2 • (E * F + F * E) := by
      intro E F hE hF h1 h2
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, alt, Units.val_mul, (ih F E hF hE h2 h1).2]
      have := step E F hE h1 (PR κ (k + 1)).1 (PR κ (k + 1)).1 (PR κ (k + 1)).2 (PR κ k).2
      rw [show (1 + (PR κ (k + 1)).1 • (F + E) + (PR κ (k + 1)).2 • (F * E) + (PR κ k).2 • (E * F) : A) =
        1 + (PR κ (k + 1)).1 • F + (PR κ (k + 1)).1 • E + (PR κ (k + 1)).2 • (F * E) + (PR κ k).2 • (E * F) by module, this]
      have e1 : (PR κ (k + 1 + 1)).1 = (PR κ (k + 1)).1 + 1 - κ * (PR κ (k + 1)).2 := by simp only [PR]
      have e2 : (PR κ (k + 1)).2 = (PR κ k).2 + (PR κ (k + 1)).1 := by simp only [PR]
      rw [← e1, ← e2]; module
    intro E F hE hF h1 h2
    exact ⟨this E F hE hF h1 h2, even_step (k + 1) this E F hE hF h1 h2⟩

lemma braid (m : ℕ) (hm : 3 ≤ m) (E F : A) (hE : E * E = 0) (hF : F * F = 0)
    (h1 : E * F * E = -((4 * Real.cos (Real.pi / m) ^ 2) • E)) (h2 : F * E * F = -((4 * Real.cos (Real.pi / m) ^ 2) • F)) :
    alt (tv E hE 1) (tv F hF 1) m = alt (tv F hF 1) (tv E hE 1) m := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hθ : (Real.pi / m) * m = Real.pi := by field_simp
  have t1 : 0 < Real.pi / m := by positivity
  have t2 : 2 * (Real.pi / m) < Real.pi := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have s1 : Real.sin (Real.pi / m) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi t1 (by linarith)).ne'
  have s2 : Real.sin (2 * (Real.pi / m)) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) t2).ne'
  ext
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' m
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have c := (PR_closed (Real.pi / m) (j + 1)).1
    have : 2 * ((j + 1 : ℕ) : ℝ) * (Real.pi / m) = Real.pi := by
      have e : 2 * ((j + 1 : ℕ) : ℝ) = m := by exact_mod_cast hk.symm
      rw [e, mul_comm, hθ]
    rw [this, Real.sin_pi, mul_zero] at c
    have P0 := (mul_eq_zero.1 c).resolve_left s2
    have e2 : (PR (4 * Real.cos (Real.pi / m) ^ 2) (j + 1)).2 = (PR (4 * Real.cos (Real.pi / m) ^ 2) j).2 +
      (PR (4 * Real.cos (Real.pi / m) ^ 2) (j + 1)).1 := by simp only [PR]
    have a1 := (alt_even_odd j E F hE hF h1 h2).2
    have a2 := (alt_even_odd j F E hF hE h2 h1).2
    rw [show 2 * j + 2 = m by omega] at a1 a2
    rw [a1, a2, e2, P0]; module
  · have c := (PR_closed (Real.pi / m) k).2
    have : 2 * (k : ℝ) * (Real.pi / m) + Real.pi / m = Real.pi := by
      have e : 2 * (k : ℝ) + 1 = m := by exact_mod_cast hk.symm
      rw [← add_one_mul, e, mul_comm, hθ]
    rw [this, Real.sin_pi, mul_zero] at c
    have P0 := (mul_eq_zero.1 c).resolve_left s1
    have e1 : (PR (4 * Real.cos (Real.pi / m) ^ 2) (k + 1)).1 = (PR (4 * Real.cos (Real.pi / m) ^ 2) k).1 +
      (1 - 4 * Real.cos (Real.pi / m) ^ 2 * (PR (4 * Real.cos (Real.pi / m) ^ 2) k).2) := by simp only [PR]; ring
    have a1 := (alt_even_odd k E F hE hF h1 h2).1
    have a2 := (alt_even_odd k F E hF hE h2 h1).1
    rw [← hk] at a1 a2
    rw [a1, a2, e1, P0]; module
end Alg

/-! ### The representation -/
section Rep
variable {B : Type} (M : CoxeterMatrix B)

/-- a skew-symmetrised cosine matrix -/
noncomputable def co (a b : B) : ℝ := by
  classical
  exact if a = b then 0 else (if WellOrderingRel a b then 2 else -2) * Real.cos (Real.pi / M a b)

lemma co_self (a : B) : co M a a = 0 := by simp [co]
lemma co_mul (a b : B) (h : a ≠ b) : co M a b * co M b a = -(4 * Real.cos (Real.pi / M a b) ^ 2) := by
  classical
  unfold co
  rw [if_neg h, if_neg h.symm, M.symmetric b a]
  rcases trichotomous_of WellOrderingRel a b with h1 | h1 | h1
  · rw [if_pos h1, if_neg (asymm h1)]; ring
  · exact absurd h1 h
  · rw [if_pos h1, if_neg (asymm h1)]; ring

abbrev V (B : Type) : Type := B →₀ ℝ

noncomputable def EE (a : B) : Module.End ℝ (V B) :=
  (Finsupp.linearCombination ℝ (co M a)).smulRight (Finsupp.single a 1)

lemma EE_apply (a : B) (x : V B) : EE M a x = Finsupp.linearCombination ℝ (co M a) x • Finsupp.single a 1 := rfl
lemma EE_mul (a b : B) : EE M a * EE M b * EE M a = (co M a b * co M b a) • EE M a := by
  refine LinearMap.ext fun x => ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply, EE_apply, map_smul, Finsupp.linearCombination_single,
    smul_eq_mul, one_mul, smul_smul]
  congr 1; ring
lemma EE_sq (a : B) : EE M a * EE M a = 0 := by
  ext x; simp [EE_apply, co_self]

noncomputable def TT (a : B) : (Module.End ℝ (V B))ˣ := tv (EE M a) (EE_sq M a) 1

lemma rel2 (s t : B) (h2 : M s t = 2) : TT M s * TT M t = TT M t * TT M s := by
  have hc : Real.cos (Real.pi / M s t) = 0 := by rw [h2]; simp
  have hc' : Real.cos (Real.pi / M t s) = 0 := by rw [M.symmetric t s]; exact hc
  have c1 : co M s t = 0 := by simp [co, hc]
  have c2 : co M t s = 0 := by simp [co, hc']
  have z1 : EE M s * EE M t = 0 := by ext x; simp [EE_apply, c1]
  have z2 : EE M t * EE M s = 0 := by ext x; simp [EE_apply, c2]
  apply Units.ext
  simp only [TT, tv, one_smul, Units.val_mul, add_mul, mul_add, one_mul, mul_one, z1, z2]; abel

lemma rel3 (s t : B) (h : s ≠ t) (h3 : 3 ≤ M s t) : alt (TT M s) (TT M t) (M s t) = alt (TT M t) (TT M s) (M s t) := by
  have a1 : EE M s * EE M t * EE M s = -((4 * Real.cos (Real.pi / M s t) ^ 2) • EE M s) := by
    rw [EE_mul, co_mul M s t h]; exact neg_smul (R := ℝ) (M := Module.End ℝ (V B)) _ _
  have a2 : EE M t * EE M s * EE M t = -((4 * Real.cos (Real.pi / M s t) ^ 2) • EE M t) := by
    rw [EE_mul, mul_comm, co_mul M s t h]; exact neg_smul (R := ℝ) (M := Module.End ℝ (V B)) _ _
  exact braid (M s t) h3 (EE M s) (EE M t) (EE_sq M s) (EE_sq M t) a1 a2

lemma alt_self {G : Type} [Group G] (a b : G) (m : ℕ) (h : a = b) : alt a b m = alt b a m := by rw [h]
lemma alt_two {G : Type} [Group G] (a b : G) (h : a * b = b * a) : alt a b 2 = alt b a 2 := by simpa [alt] using h

lemma rel (s t : B) : alt (TT M s) (TT M t) (M s t) = alt (TT M t) (TT M s) (M s t) := by
  by_cases h : s = t
  · exact alt_self _ _ _ (congrArg _ h)
  have h1 : M s t ≠ 1 := M.off_diagonal s t h
  by_cases h0 : M s t = 0
  · rw [h0]; simp only [alt]
  by_cases h2 : M s t = 2
  · have := alt_two _ _ (rel2 M s t h2)
    rw [h2]; exact this
  · exact rel3 M s t h (by omega)

noncomputable def rho : Artin M →* (Module.End ℝ (V B))ˣ :=
  PresentedGroup.toGroup (f := TT M) (by
    rintro r ⟨s, t, rfl⟩
    rw [map_mul, map_inv, map_alt, map_alt, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, rel, mul_inv_cancel])

lemma rho_gen (s : B) : rho M (gen M s) = TT M s := PresentedGroup.toGroup.of _

/-- word length -/
def len : Artin M →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1) (by
    rintro r ⟨s, t, rfl⟩
    rw [map_mul, map_inv, map_alt, map_alt, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, mul_inv_cancel])
lemma len_gen (s : B) : len M (gen M s) = Multiplicative.ofAdd 1 := PresentedGroup.toGroup.of _

lemma gen_inj (s : B) : Function.Injective fun n : ℤ => gen M s ^ n := by
  intro a b h
  have := congrArg (len M) h
  simp only [map_zpow, len_gen, ← ofAdd_zsmul, smul_eq_mul, mul_one] at this
  exact Multiplicative.ofAdd.injective this

lemma mem_single {s : B} {x : Artin M} (h : x ∈ parabolic M {s}) : ∃ n : ℤ, gen M s ^ n = x := by
  rw [parabolic, Set.image_singleton] at h
  exact Subgroup.mem_closure_singleton.1 h

lemma part2 (s t : B) (h : s ≠ t) (hm : M s t ≠ 2) :
    parabolic M {s} ⊓ conjSubgroup (gen M t) (parabolic M {s}) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx1, y, hy, hxy⟩
  obtain ⟨i, hi⟩ := mem_single M hx1
  obtain ⟨j, hj⟩ := mem_single M hy
  have e : gen M s ^ i * gen M t = gen M t * gen M s ^ j := by
    rw [hi, hj, ← hxy]; simp
  have e2 := congrArg (rho M) e
  rw [map_mul, map_mul, map_zpow, map_zpow, rho_gen, rho_gen, TT, tv_zpow, tv_zpow] at e2
  have e3 := congrArg (fun u : (Module.End ℝ (V B))ˣ => (u : Module.End ℝ (V B)) (Finsupp.single t 1) t) e2
  have hne : co M s t * co M t s ≠ 0 := by
    rw [co_mul M s t h]
    have : Real.cos (Real.pi / M s t) ≠ 0 := by
      have h1 : M s t ≠ 1 := M.off_diagonal s t h
      rcases Nat.eq_zero_or_pos (M s t) with h0 | h0
      · rw [h0]; simp
      · have h3 : (3 : ℝ) ≤ M s t := by exact_mod_cast (show 3 ≤ M s t by omega)
        refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
        · have : 0 < Real.pi / M s t := by positivity
          linarith [Real.pi_pos]
        · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
    simpa using this
  have j0 : j = 0 := by
    simp [TT, tv, EE_apply, co_self, h.symm] at e3
    have : (j : ℝ) * (co M s t * co M t s) = 0 := by
      rw [← Finsupp.single_mul, Finsupp.linearCombination_single, smul_eq_mul] at e3
      rw [← e3]; ring
    exact_mod_cast (mul_eq_zero.1 this).resolve_right hne
  rw [Subgroup.mem_bot, ← hxy, ← hj, j0]; simp

lemma part3 (T : Set B) (hT : ContainsFactor M T) : ¬ WeaklyMalnormal (parabolic M T) := by
  obtain ⟨C, hCT, ⟨c, hc⟩, hC⟩ := hT
  rintro ⟨g, hg⟩
  have hn : ∀ g : Artin M, g ∈ Subgroup.normalizer (parabolic M C : Set (Artin M)) := by
    have top : Subgroup.normalizer (parabolic M C : Set (Artin M)) = ⊤ := by
      rw [eq_top_iff, ← PresentedGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨t, rfl⟩
      by_cases ht : t ∈ C
      · exact Subgroup.le_normalizer (show gen M t ∈ parabolic M C from Subgroup.subset_closure ⟨t, ht, rfl⟩)
      · have hcent : gen M t ∈ Subgroup.centralizer (parabolic M C : Set (Artin M)) := by
          rw [parabolic, Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
          rintro _ ⟨s, hs, rfl⟩
          have h2 := hC s hs t ht
          have h3 : gen M s * gen M t * (gen M t * gen M s)⁻¹ = 1 := by
            have := PresentedGroup.one_of_mem (rels := {r : FreeGroup B | ∃ s t : B,
              r = alt (FreeGroup.of s) (FreeGroup.of t) (M s t) * (alt (FreeGroup.of t) (FreeGroup.of s) (M s t))⁻¹})
              ⟨s, t, rfl⟩
            rw [h2] at this
            simpa [alt, gen, PresentedGroup.of] using this
          exact mul_inv_eq_one.1 h3
        exact Subgroup.centralizer_le_normalizer _ hcent
    intro g; rw [top]; trivial
  have hle : parabolic M C ≤ parabolic M T := Subgroup.closure_mono (Set.image_mono hCT)
  refine Set.not_infinite.2 hg ((Set.infinite_range_of_injective (gen_inj M c)).mono ?_)
  rintro _ ⟨n, rfl⟩
  have m0 : gen M c ∈ parabolic M C := Subgroup.subset_closure ⟨c, hc, rfl⟩
  have m1 : gen M c ^ n ∈ parabolic M C := Subgroup.zpow_mem _ m0 n
  refine ⟨hle m1, g⁻¹ * gen M c ^ n * g, hle ?_, by simp; group⟩
  have := (Subgroup.mem_normalizer_iff.1 (hn g⁻¹) (gen M c ^ n)).1 m1
  simpa using this
end Rep
end ArtinAux

open ArtinAux OMA.S_arxiv_2404_11393_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11393_c2.main := by
  intro B M
  refine ⟨fun s => ⟨fun h h' => part3 M _ h' h, fun h => ?_⟩, part2 M, part3 M⟩
  have : ∃ t, s ≠ t ∧ M s t ≠ 2 := by
    by_contra hh; push Not at hh
    exact h ⟨{s}, subset_rfl, ⟨s, rfl⟩, by rintro _ rfl t ht; exact hh t (fun h => ht h.symm)⟩
  obtain ⟨t, h1, h2⟩ := this
  exact ⟨gen M t, by rw [part2 M s t h1 h2]; simp⟩

import OMAStatements.S_mo_146931
import Mathlib
-- Credit: @pankajarm

namespace X198w6A

open MvPolynomial

variable {n : ℕ}

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℚ

theorem dvd_lem (i j : Fin n) (f : P n) :
    (X i - X j : P n) ∣ f - rename (Equiv.swap i j) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p k hp =>
    rw [map_mul, rename_X]
    have hk : (X i - X j : P n) ∣ X k - X (Equiv.swap i j k) := by
      by_cases hki : k = i
      · subst hki; simp
      · by_cases hkj : k = j
        · subst hkj
          rw [Equiv.swap_apply_right]; exact ⟨-1, by ring⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, sub_self]; exact dvd_zero _
    have : p * X k - rename (Equiv.swap i j) p * X (Equiv.swap i j k) =
        (p - rename (Equiv.swap i j) p) * X k +
          rename (Equiv.swap i j) p * (X k - X (Equiv.swap i j k)) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hk _)

noncomputable def Dd (i j : Fin n) (f : P n) : P n := Classical.choose (dvd_lem i j f)

theorem Dd_spec (i j : Fin n) (f : P n) :
    (X i - X j) * Dd i j f = f - rename (Equiv.swap i j) f :=
  (Classical.choose_spec (dvd_lem i j f)).symm

theorem ne_zero {i j : Fin n} (h : i ≠ j) : (X i - X j : P n) ≠ 0 := by
  intro h0
  exact h (X_injective (sub_eq_zero.1 h0))

theorem uniq {i j : Fin n} (h : i ≠ j) {a b : P n} (hab : (X i - X j) * a = (X i - X j) * b) :
    a = b := mul_left_cancel₀ (ne_zero h) hab

theorem Dd_eq {i j : Fin n} (h : i ≠ j) {f g : P n}
    (hg : (X i - X j) * g = f - rename (Equiv.swap i j) f) : Dd i j f = g :=
  uniq h (by rw [Dd_spec, hg])

theorem swap_swap_rename (i j : Fin n) (f : P n) :
    rename (Equiv.swap i j) (rename (Equiv.swap i j) f) = f := by
  rw [rename_rename]
  have : (⇑(Equiv.swap i j) ∘ ⇑(Equiv.swap i j)) = id := by
    funext x; simp
  rw [this, rename_id_apply]

theorem cov {i j : Fin n} (h : i ≠ j) (τ : Equiv.Perm (Fin n)) (f : P n) :
    rename τ (Dd i j f) = Dd (τ i) (τ j) (rename τ f) := by
  symm
  apply Dd_eq (fun e => h (τ.injective e))
  have := congrArg (rename τ) (Dd_spec i j f)
  rw [map_mul, map_sub, rename_X, rename_X, map_sub, rename_rename] at this
  rw [this, rename_rename, ← τ.injective.swap_comp]

theorem symm_D {i j : Fin n} (h : i ≠ j) (f : P n) :
    rename (Equiv.swap i j) (Dd i j f) = Dd i j f := by
  rw [cov h, Equiv.swap_apply_left, Equiv.swap_apply_right]
  apply Dd_eq h.symm
  have := Dd_spec i j f
  rw [Equiv.swap_comm j i, swap_swap_rename]
  linear_combination (-1 : P n) * this

theorem nil {i j : Fin n} (h : i ≠ j) (f : P n) : Dd i j (Dd i j f) = 0 :=
  Dd_eq h (by rw [symm_D h, mul_zero, sub_self])

theorem leib {i j : Fin n} (h : i ≠ j) (f g : P n) :
    Dd i j (f * g) = Dd i j f * g + rename (Equiv.swap i j) f * Dd i j g := by
  apply Dd_eq h
  have h1 := Dd_spec i j f
  have h2 := Dd_spec i j g
  rw [map_mul]
  linear_combination g * h1 + rename (Equiv.swap i j) f * h2


theorem braidL {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (f : P n) :
    (X i - X j) * (X i - X k) * (X j - X k) * Dd i j (Dd j k (Dd i j f)) =
      f - rename (Equiv.swap i j) f - rename (Equiv.swap j k) f - rename (Equiv.swap i k) f +
        rename (Equiv.swap i k) (rename (Equiv.swap j k) f) +
        rename (Equiv.swap j k) (rename (Equiv.swap i k) f) := by
  have e1 := Dd_spec i j f
  have e2 := Dd_spec j k (Dd i j f)
  have e3 := Dd_spec i j (Dd j k (Dd i j f))
  have hsg2 : rename (Equiv.swap i j) (Dd j k (Dd i j f)) = Dd i k (Dd i j f) := by
    rw [cov hjk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
      symm_D hij]
  have e4 := Dd_spec i k (Dd i j f)
  have htg1 : rename (Equiv.swap j k) (Dd i j f) = Dd i k (rename (Equiv.swap j k) f) := by
    rw [cov hij, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij hik]
  have e5 := Dd_spec i k (rename (Equiv.swap j k) f)
  have hug1 : rename (Equiv.swap i k) (Dd i j f) = Dd k j (rename (Equiv.swap i k) f) := by
    rw [cov hij, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij.symm hjk]
  have e6 := Dd_spec k j (rename (Equiv.swap i k) f)
  rw [Equiv.swap_comm k j] at e6
  rw [hsg2] at e3
  rw [htg1] at e2
  rw [hug1] at e4
  linear_combination (X i - X k) * (X j - X k) * e3 + (X i - X k) * e2 - (X j - X k) * e4 + e1 - e5 - e6

theorem braidR {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (f : P n) :
    (X i - X j) * (X i - X k) * (X j - X k) * Dd j k (Dd i j (Dd j k f)) =
      f - rename (Equiv.swap j k) f - rename (Equiv.swap i j) f - rename (Equiv.swap i k) f +
        rename (Equiv.swap i k) (rename (Equiv.swap i j) f) +
        rename (Equiv.swap i j) (rename (Equiv.swap i k) f) := by
  have r1 := Dd_spec j k f
  have r2 := Dd_spec i j (Dd j k f)
  have r3 := Dd_spec j k (Dd i j (Dd j k f))
  have hth2 : rename (Equiv.swap j k) (Dd i j (Dd j k f)) = Dd i k (Dd j k f) := by
    rw [cov hij, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij hik, symm_D hjk]
  have r4 := Dd_spec i k (Dd j k f)
  have hsh1 : rename (Equiv.swap i j) (Dd j k f) = Dd i k (rename (Equiv.swap i j) f) := by
    rw [cov hjk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  have r5 := Dd_spec i k (rename (Equiv.swap i j) f)
  have huh1 : rename (Equiv.swap i k) (Dd j k f) = Dd j i (rename (Equiv.swap i k) f) := by
    rw [cov hjk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij.symm hjk]
  have r6 := Dd_spec j i (rename (Equiv.swap i k) f)
  rw [Equiv.swap_comm j i] at r6
  rw [hth2] at r3
  rw [hsh1] at r2
  rw [huh1] at r4
  linear_combination (X i - X j) * (X i - X k) * r3 + (X i - X k) * r2 - (X i - X j) * r4 + r1 - r5 - r6

theorem perm1 {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (f : P n) :
    rename (Equiv.swap i k) (rename (Equiv.swap j k) f) =
      rename (Equiv.swap i j) (rename (Equiv.swap i k) f) := by
  rw [rename_rename, rename_rename]
  congr 2
  funext x
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

theorem perm2 {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (f : P n) :
    rename (Equiv.swap j k) (rename (Equiv.swap i k) f) =
      rename (Equiv.swap i k) (rename (Equiv.swap i j) f) := by
  rw [rename_rename, rename_rename]
  congr 2
  funext x
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

theorem braid {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (f : P n) :
    Dd i j (Dd j k (Dd i j f)) = Dd j k (Dd i j (Dd j k f)) := by
  have hV : (X i - X j) * (X i - X k) * (X j - X k) ≠ (0 : P n) :=
    mul_ne_zero (mul_ne_zero (ne_zero hij) (ne_zero hik)) (ne_zero hjk)
  apply mul_left_cancel₀ hV
  rw [braidL hij hjk hik, braidR hij hjk hik, perm1 hij hjk hik, perm2 hij hjk hik]
  ring

end X198w6A

theorem OMA.solution : type_of% @OMA.S_mo_146931.main := by
  intro n
  exact ⟨X198w6A.Dd, fun i j _ f => X198w6A.Dd_spec i j f,
    fun i j h f => X198w6A.nil h f, fun i j h f g => X198w6A.leib h f g,
    fun i j k hij hjk hik f => X198w6A.braid hij hjk hik f⟩

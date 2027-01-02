import OMAStatements.S_mo_510782_c2
import Mathlib

namespace P510782c2
open OMA.S_mo_510782_c2 Term

/-! The twelve-element algebra of Burris and Yeats. Its elements `1, 2, 3, 4, a, ..., h` are numbered `0, ..., 11`, and
each operation table is stored as one number whose base-12 digits are the entries, row by row. -/

def look (T : ℕ) (x y : Fin 12) : Fin 12 := Fin.ofNat 12 (T / 12 ^ (12 * x.val + y.val))

def A : Fin 12 → Fin 12 → Fin 12 := look 68837961396192758751273478905803211780323231291157224617724919833145627643006299467978843727004185885317929160805238406570518406700457047679173921643851529

def M : Fin 12 → Fin 12 → Fin 12 := look 68837961396419247117197981982237008019081157654737336848298029160766524494218319132292743933658875779301151916454629442609975183969749362062785934309258604

def E : Fin 12 → Fin 12 → Fin 12 := look 68837961396420808918084517337394508992137747368221058117738126677886369127842750190480771856554361697193342398035532491214471235280993263892339350986293248

lemma a_comm : ∀ x y, A x y = A y x := by decide +kernel
lemma a_assoc : ∀ x y z, A (A x y) z = A x (A y z) := by decide +kernel
lemma m_one : ∀ x, M x 0 = x := by decide +kernel
lemma m_comm : ∀ x y, M x y = M y x := by decide +kernel
lemma m_assoc : ∀ x y z, M (M x y) z = M x (M y z) := by decide +kernel
lemma m_add : ∀ x y z, M x (A y z) = A (M x y) (M x z) := by decide +kernel
lemma one_e : ∀ x, E 0 x = 0 := by decide +kernel
lemma e_one : ∀ x, E x 0 = x := by decide +kernel
lemma e_add : ∀ x y z, E x (A y z) = M (E x y) (E x z) := by decide +kernel
lemma m_e : ∀ x y z, E (M x y) z = M (E x z) (E y z) := by decide +kernel
lemma e_e : ∀ x y z, E (E x y) z = E x (M y z) := by decide +kernel

/-- The value of a term in the algebra. -/
def ev (v : ℕ → Fin 12) : Term → Fin 12
  | one => 0
  | var i => v i
  | add s t => A (ev v s) (ev v t)
  | mul s t => M (ev v s) (ev v t)
  | pow s t => E (ev v s) (ev v t)

/-- The eleven identities hold in the algebra, hence so does everything derivable. -/
lemma sound {s t : Term} (h : Der s t) (v : ℕ → Fin 12) : ev v s = ev v t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | congr_add _ _ h1 h2 => exact congrArg₂ A h1 h2
  | congr_mul _ _ h1 h2 => exact congrArg₂ M h1 h2
  | congr_pow _ _ h1 h2 => exact congrArg₂ E h1 h2
  | add_comm => exact a_comm _ _
  | add_assoc => exact a_assoc _ _ _
  | mul_one => exact m_one _
  | mul_comm => exact m_comm _ _
  | mul_assoc => exact m_assoc _ _ _
  | mul_add => exact m_add _ _ _
  | one_pow => exact one_e _
  | pow_one => exact e_one _
  | pow_add => exact e_add _ _ _
  | mul_pow => exact m_e _ _ _
  | pow_pow => exact e_e _ _ _

lemma soundNat {s t : Term} (h : Der s t) (v : ℕ → ℕ) : val v s = val v t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | congr_add _ _ h1 h2 => exact congrArg₂ (· + ·) h1 h2
  | congr_mul _ _ h1 h2 => exact congrArg₂ (· * ·) h1 h2
  | congr_pow _ _ h1 h2 => exact congrArg₂ (· ^ ·) h1 h2
  | add_comm => exact Nat.add_comm _ _
  | add_assoc => exact Nat.add_assoc _ _ _
  | mul_one => exact Nat.mul_one _
  | mul_comm => exact Nat.mul_comm _ _
  | mul_assoc => exact Nat.mul_assoc _ _ _
  | mul_add => exact Nat.mul_add _ _ _
  | one_pow => exact Nat.one_pow _
  | pow_one => exact Nat.pow_one _
  | pow_add => exact Nat.pow_add _ _ _
  | mul_pow => exact Nat.mul_pow _ _ _
  | pow_pow => exact (Nat.pow_mul _ _ _).symm

/-- The common cofactor `x ^ 2 - x + 1`, as a natural number. -/
lemma cofactor (x : ℕ) : ∃ c, 1 + x ^ 3 = (1 + x) * c ∧ 1 + x ^ 2 + x ^ 4 = (1 + x + x ^ 2) * c := by
  cases x with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ n => exact ⟨n ^ 2 + n + 1, by ring, by ring⟩

lemma wilkie (x y z : ℕ) :
    ((1 + x) ^ y + (1 + x + x ^ 2) ^ y) ^ z * ((1 + x ^ 3) ^ z + (1 + x ^ 2 + x ^ 4) ^ z) ^ y =
      ((1 + x) ^ z + (1 + x + x ^ 2) ^ z) ^ y * ((1 + x ^ 3) ^ y + (1 + x ^ 2 + x ^ 4) ^ y) ^ z := by
  obtain ⟨c, h1, h2⟩ := cofactor x
  rw [h1, h2]
  simp only [_root_.mul_pow, ← _root_.add_mul, ← _root_.pow_mul]
  rw [Nat.mul_comm z y]
  ring

end P510782c2

open P510782c2 OMA.S_mo_510782_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_510782_c2.main := by
  refine ⟨fun s t h v => soundNat h v, fun x y z v => wilkie (val v x) (val v y) (val v z), fun h => ?_, fun h => ?_⟩
  · have h1 := sound h (fun i => if i = 2 then 8 else 4)
    revert h1
    decide +kernel
  · have h1 := sound h (fun _ => 4)
    revert h1
    decide +kernel

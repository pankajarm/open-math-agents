import OMAStatements.S_mo_501370_c2
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_501370_c2

open Polynomial

section
variable {K : Type} [Field K] {k : ℕ} {f : K → K → K → K}

private lemma substBound (h : Weighted k f) (s : ℕ) (a b c : K[X])
    (ha : s * a.natDegree ≤ 2) (hb : s * b.natDegree ≤ 4) (hc : s * c.natDegree ≤ 6) :
    ∃ P : K[X], s * P.natDegree ≤ k ∧ ∀ x, P.eval x = f (a.eval x) (b.eval x) (c.eval x) := by
  induction h with
  | zero k => exact ⟨0, by simp, by simp⟩
  | const t => exact ⟨C t, by simp, by simp⟩
  | a => exact ⟨a,ha,fun _ => rfl⟩
  | b => exact ⟨b,hb,fun _ => rfl⟩
  | c => exact ⟨c,hc,fun _ => rfl⟩
  | add _ _ u v =>
    obtain ⟨p,hp,ep⟩ := u
    obtain ⟨q,hq,eq⟩ := v
    refine ⟨p+q, ?_, fun t => by rw [eval_add,ep,eq]⟩
    exact (Nat.mul_le_mul_left _ (natDegree_add_le _ _)).trans
      (by rw [mul_max_of_nonneg _ _ (Nat.zero_le s)]; exact max_le hp hq)
  | mul _ _ u v =>
    obtain ⟨p,hp,ep⟩ := u
    obtain ⟨q,hq,eq⟩ := v
    refine ⟨p*q, ?_, fun t => by rw [eval_mul,ep,eq]⟩
    exact (Nat.mul_le_mul_left _ natDegree_mul_le).trans
      (by rw [mul_add]; exact add_le_add hp hq)

private lemma scale (h : Weighted k f) (u a b c : K) :
    f (u ^ 2 * a) (u ^ 4 * b) (u ^ 6 * c) = u ^ k * f a b c := by
  induction h with
  | zero k => simp
  | const t => simp
  | a | b | c => rfl
  | add _ _ u v => dsimp only; rw [u,v,mul_add]
  | mul _ _ u v => dsimp only; rw [u,v,pow_add]; ring

private lemma jet (u : (PowerSeries K)ˣ) (n : ℕ) (P : K[X])
    (h : PowerSeries.X ^ n ∣ aeval (PowerSeries.X * (u : PowerSeries K)) P)
    (hd : P.natDegree < n) : P = 0 := by
  induction n generalizing P with
  | zero => omega
  | succ n ih =>
    have hC : PowerSeries.constantCoeff (aeval (PowerSeries.X * (u : PowerSeries K)) P) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact PowerSeries.X_pow_dvd_iff.mp h 0 (by omega)
    have step (Q : K[X]) : PowerSeries.constantCoeff
        (aeval (PowerSeries.X * (u : PowerSeries K)) Q) = Q.coeff 0 := by
      induction Q using Polynomial.induction_on' with
      | monomial n x =>
        rw [← C_mul_X_pow_eq_monomial]
        cases n <;> simp [pow_succ]
      | add p q hp hq =>
        rw [map_add,map_add,hp,hq,coeff_add]
    rw [step] at hC
    obtain ⟨Q,rfl⟩ := X_dvd_iff.mpr hC
    by_cases hz : Q = 0
    · rw [hz,mul_zero]
    rw [map_mul,aeval_X,mul_assoc,PowerSeries.X_pow_dvd_iff] at h
    have h' : PowerSeries.X ^ n ∣ (u : PowerSeries K) *
        aeval (PowerSeries.X * (u : PowerSeries K)) Q := by
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro i hi
      rw [← PowerSeries.coeff_succ_X_mul]
      exact h (i+1) (by omega)
    rw [u.isUnit.dvd_mul_left] at h'
    rw [natDegree_X_mul hz] at hd
    exact (hz (ih Q h' (by omega))).elim

private lemma zeroByRestriction [Infinite K] (hw : Weighted k f) (hi : invariant f)
    (h : ∀ t, f 1 0 t = 0) (a b c : K) : f a b c = 0 := by
  have van (u : K) (hu : u ≠ 0) : f (u^2) b c = 0 := by
    rw [← hi _ _ _ (b / (u ^ 2))]
    have he : b - u^2 * (b/u^2) = 0 := by field_simp; ring
    rw [he]
    generalize c + b * _ + _ + _ = t
    have s := scale hw u 1 0 (t / u^6)
    rw [mul_one,mul_zero,mul_div_cancel₀ _ (pow_ne_zero _ hu),h,mul_zero] at s
    exact s
  obtain ⟨P,-,hp⟩ := substBound hw 0 X (C b) (C c) (by simp) (by simp) (by simp)
  simp only [eval_X,eval_C] at hp
  have hh : X * P.comp (X ^ 2) = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_X,eval_comp, eval_X_pow, hp,eval_zero]
    by_cases ht : t = 0
    · rw [ht,zero_mul]
    · rw [van t ht,mul_zero]
  have hc := (mul_eq_zero.mp hh).resolve_left X_ne_zero
  have h0 := congrArg Polynomial.natDegree hc
  rw [natDegree_comp,natDegree_X_pow,natDegree_zero] at h0
  have cp := eq_C_of_natDegree_eq_zero (p := P) (by omega)
  have h1 := van 1 one_ne_zero
  rw [← hp,cp,eval_C] at h1
  rw [← hp,cp,eval_C,h1]

private lemma bound [Infinite K] [CharP K 3] (hw : Weighted k f) (hi : invariant f)
    (P : K[X]) (hP : ∀ t, P.eval t = f 1 0 t) : 12 * P.natDegree ≤ k := by
  obtain ⟨Q,hq,eq⟩ := substBound hw 4 1 X 0 (by simp) (by simp) (by simp)
  have em : Q = P.comp (X ^ 3 - X ^ 2) := by
    apply Polynomial.funext
    intro x
    rw [eq,eval_comp,eval_sub,eval_X_pow,eval_X_pow,hP,eval_one,eval_zero,eval_X]
    have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
    have h1 := hi 1 x 0 x
    have h2 : 0 + x*x + 1*x^2 + x^3 = x^3 - x^2 := by
      calc
        _ = x^3 - x^2 + 3 * x^2 := by ring
        _ = _ := by rw [h3,zero_mul,add_zero]
    rw [one_mul,sub_self,h2] at h1
    exact h1.symm
  rw [em,natDegree_comp,natDegree_sub_eq_left_of_natDegree_lt
    (by simp only [natDegree_X_pow]; decide),natDegree_X_pow] at hq
  omega

end

theorem OMA.solution : type_of% @OMA.S_mo_501370_c2.main := by
  intro K _ _ _ k f hw hi
  obtain ⟨P,-,hp⟩ := substBound hw 0 1 0 X (by simp) (by simp) (by simp)
  simp only [eval_one,eval_zero,eval_X] at hp
  have hd := bound hw hi P hp
  refine ⟨P,hp,hd,?_⟩
  intro u h
  have hz := jet u (k / 12 + 1) P
    (PowerSeries.X_pow_dvd_iff.mpr (fun n hn => h n (by omega))) (by omega)
  exact zeroByRestriction hw hi fun t => by rw [← hp,hz,eval_zero]

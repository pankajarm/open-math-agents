import OMAStatements.S_oeis_a113571_c2
import Mathlib

namespace WG113571
open OMA.S_oeis_a113571_c2

instance (d n : ℕ) : Decidable (DividesPart d n) := by unfold DividesPart; infer_instance

lemma hpos {n : ℕ} (hn : 1 ≤ n) : 0 < harmonic n := harmonic_pos (by omega)

lemma ge1 {n : ℕ} (hn : 1 ≤ n) : 1 ≤ harmonic n := by
  induction n, hn using Nat.le_induction with
  | base => simp [harmonic]
  | succ n _ ih => rw [harmonic_succ]; have : (0:ℚ) ≤ ((n+1:ℕ):ℚ)⁻¹ := by positivity
                   linarith

lemma val {n : ℕ} (hn : 1 ≤ n) : (numer n : ℚ) = harmonic n * (harmonic n).den := by
  have h : ((harmonic n).num.natAbs : ℤ) = (harmonic n).num := Int.natAbs_of_nonneg (Rat.num_pos.2 (hpos hn)).le
  have h2 := Rat.mul_den_eq_num (harmonic n)
  rw [h2, numer, ← h]; simp

lemma den_le {n : ℕ} (hn : 1 ≤ n) : (harmonic n).den ≤ numer n := by
  have h := val hn
  have h1 := ge1 hn
  have : ((harmonic n).den : ℚ) ≤ numer n := by
    rw [h]; exact le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  exact_mod_cast this

lemma numer_pos {n : ℕ} (hn : 1 ≤ n) : 0 < numer n := lt_of_lt_of_le (harmonic n).den_pos (den_le hn)

lemma c1 {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (hd : d ∈ New n) : d ≤ numer n := by
  rcases hd.1 with h | h
  · exact Nat.le_of_dvd (numer_pos hn) h
  · exact (Nat.le_of_dvd (harmonic n).den_pos h).trans (den_le hn)

lemma mono {m n : ℕ} (h : m < n) : harmonic m < harmonic n := by
  induction n, h using Nat.le_induction with
  | base => rw [harmonic_succ]; have : (0:ℚ) < ((m+1:ℕ):ℚ)⁻¹ := by positivity
            linarith
  | succ n _ ih => rw [harmonic_succ]; have : (0:ℚ) < ((n+1:ℕ):ℚ)⁻¹ := by positivity
                   linarith

lemma integral (m L : ℕ) (h : ∀ i, 1 ≤ i → i ≤ m → i ∣ L) : ∃ K : ℕ, harmonic m * L = K := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih fun i h1 h2 => h i h1 (by omega)
    obtain ⟨c, hc⟩ := h (m+1) (by omega) le_rfl
    refine ⟨K + c, ?_⟩
    rw [harmonic_succ, add_mul, hK, hc]
    have : ((m+1:ℕ):ℚ) ≠ 0 := by positivity
    push_cast at *
    field_simp

lemma c2 {n : ℕ} (hn : 1 ≤ n) (hL : (harmonic n).den = (Finset.Icc 1 n).lcm id) : numer n ∈ New n := by
  refine ⟨Or.inl dvd_rfl, fun m h1 h2 => ?_⟩
  have hd : ∀ i, 1 ≤ i → i ≤ m → i ∣ (harmonic n).den := fun i a b => by
    rw [hL]; exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨a, by omega⟩)
  obtain ⟨K, hK⟩ := integral m _ hd
  have hv := val hn
  have hvm := val h1
  have dpos : (0:ℚ) < (harmonic n).den := by exact_mod_cast (harmonic n).den_pos
  have Klt : K < numer n := by
    have : (K:ℚ) < numer n := by rw [← hK, hv]; exact mul_lt_mul_of_pos_right (mono h2) dpos
    exact_mod_cast this
  have Kpos : 0 < K := by
    have : (0:ℚ) < K := by rw [← hK]; exact mul_pos (hpos h1) dpos
    exact_mod_cast this
  have cross : numer m * (harmonic n).den = K * (harmonic m).den := by
    have : (numer m : ℚ) * (harmonic n).den = K * (harmonic m).den := by rw [hvm, ← hK]; ring
    exact_mod_cast this
  have copm : Nat.Coprime (numer m) (harmonic m).den := (harmonic m).reduced
  have copn : Nat.Coprime (numer n) (harmonic n).den := (harmonic n).reduced
  rintro (h | h)
  · have d1 : numer m ∣ K := copm.dvd_of_dvd_mul_right (Dvd.intro _ cross)
    have := Nat.le_of_dvd Kpos (dvd_trans h d1)
    omega
  · have d1 : (harmonic m).den ∣ (harmonic n).den := copm.symm.dvd_of_dvd_mul_left (Dvd.intro_left _ cross.symm)
    have d2 : numer n ∣ (harmonic n).den := dvd_trans h d1
    have := Nat.Coprime.eq_one_of_dvd copn d2
    omega

lemma gr {n : ℕ} (hn : 1 ≤ n) (h : numer n ∈ New n) : IsGreatest (New n) (numer n) := ⟨h, fun d hd => c1 hn d hd⟩

lemma c3 : ∀ n < 41, 1 ≤ n → ∀ m < n, 1 ≤ m → ¬ DividesPart (numer n) m := by decide +kernel

lemma least (n a : ℕ) (h1 : DividesPart a n) (h2 : ∀ m < n, 1 ≤ m → ¬ DividesPart a m)
    (h3 : ∀ d < a, ¬ (DividesPart d n ∧ ∀ m < n, 1 ≤ m → ¬ DividesPart d m)) : IsLeast (New n) a := by
  refine ⟨⟨h1, fun m a b => h2 m b a⟩, fun d hd => ?_⟩
  by_contra hc
  exact h3 d (not_le.1 hc) ⟨hd.1, fun m a b => hd.2 m b a⟩

end WG113571

theorem OMA.solution : type_of% @OMA.S_oeis_a113571_c2.main := by
  refine ⟨fun n hn => WG113571.c1 hn, fun n hn h => WG113571.gr hn (WG113571.c2 hn h), fun n hn h =>
    WG113571.gr hn ⟨Or.inl dvd_rfl, fun m h1 h2 => WG113571.c3 n (by omega) hn m h2 h1⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  exact WG113571.least _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

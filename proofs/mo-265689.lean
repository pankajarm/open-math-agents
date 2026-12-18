import OMAStatements.S_mo_265689

namespace OMA_mo_265689

open OMA.S_mo_265689

private lemma sumFin_dvd (m : Int) : ∀ (n : Nat) (f : Fin n → Int),
    (∀ i, m ∣ f i) → m ∣ sumFin n f
  | 0, _, _ => ⟨0, by simp [sumFin]⟩
  | n + 1, f, hf => by
    simp only [sumFin]
    exact Int.dvd_add (sumFin_dvd m n (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last n))

private lemma sumFin_zero : ∀ (n : Nat) (f : Fin n → Int),
    (∀ i, f i = 0) → sumFin n f = 0
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    simp only [sumFin, hf (Fin.last n), sumFin_zero n (fun i => f i.castSucc) (fun i => hf i.castSucc)]
    rfl

private lemma sumFin_single : ∀ (n : Nat) (j : Fin n) (g : Fin n → Int),
    sumFin n (fun k => g k * (if k = j then 1 else 0)) = g j
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, g => by
    simp only [sumFin]
    by_cases hj : j = Fin.last n
    · subst hj
      have h0 : sumFin n (fun i : Fin n => g i.castSucc * (if i.castSucc = Fin.last n then 1 else 0)) = 0 := by
        apply sumFin_zero
        intro i
        have hne : i.castSucc ≠ Fin.last n := Fin.ne_of_lt i.is_lt
        simp [hne]
      simp [h0]
    · have hlt : j.val < n := by
        have h1 := j.is_lt
        have h2 : j.val ≠ n := fun h => hj (Fin.ext h)
        omega
      let j' : Fin n := ⟨j.val, hlt⟩
      have hjeq : j'.castSucc = j := Fin.ext rfl
      have hlast : (if Fin.last n = j then (1 : Int) else 0) = 0 := by
        have hne : Fin.last n ≠ j := fun h => hj h.symm
        simp [hne]
      rw [hlast, Int.mul_zero, Int.add_zero]
      have hfun : (fun i : Fin n => g i.castSucc * (if i.castSucc = j then 1 else 0)) =
          (fun i : Fin n => g i.castSucc * (if i = j' then 1 else 0)) := by
        funext i
        have hiff : i.castSucc = j ↔ i = j' := by
          constructor
          · intro h; have hv := congrArg Fin.val h; exact Fin.ext hv
          · intro h; subst h; exact hjeq
        by_cases hi : i = j'
        · simp [hi, hjeq]
        · have hi' : i.castSucc ≠ j := fun h => hi (hiff.mp h)
          simp [hi, hi']
      rw [hfun, sumFin_single n j' (fun i => g i.castSucc), hjeq]

private lemma part1 (n m : Nat) (F : Fin n → Fin n → Int) (_hm : m ≥ 1) :
    ((∃ Ψ : Fin n → Fin n → Int, matScale (m : Int) Ψ = F) ↔
     (∀ (v : Fin n → Int) (i : Fin n), (m : Int) ∣ matVec F v i)) ∧
    ((∃ Ψ : Fin n → Fin n → Int, matScale (m : Int) Ψ = F) ↔
     (∀ i j : Fin n, (m : Int) ∣ F i j)) := by
  have h12 : (∃ Ψ : Fin n → Fin n → Int, matScale (m : Int) Ψ = F) ↔
      (∀ i j : Fin n, (m : Int) ∣ F i j) := by
    constructor
    · rintro ⟨Ψ, rfl⟩ i j
      exact ⟨Ψ i j, rfl⟩
    · intro hdvd
      refine ⟨fun i j => F i j / (m : Int), ?_⟩
      funext i j
      exact Int.mul_ediv_cancel' (hdvd i j)
  constructor
  · constructor
    · intro h v i
      have hdvd := h12.mp h
      apply sumFin_dvd
      intro j
      exact Int.dvd_trans (hdvd i j) (Int.dvd_mul_right (F i j) (v j))
    · intro hvec
      apply h12.mpr
      intro i j
      have h := hvec (fun k => if k = j then 1 else 0) i
      unfold matVec at h
      rw [sumFin_single n j (fun k => F i k)] at h
      exact h
  · exact h12

private lemma bezout_nat : ∀ (a b : Nat), ∃ x y : Int, (Nat.gcd a b : Int) = x * a + y * b
  | 0, b => ⟨0, 1, by simp⟩
  | a + 1, b => by
    have hlt : b % (a + 1) < a + 1 := Nat.mod_lt b (Nat.succ_pos a)
    obtain ⟨x, y, hxy⟩ := bezout_nat (b % (a + 1)) (a + 1)
    refine ⟨y - x * (b / (a + 1) : Nat), x, ?_⟩
    have hgcd : Nat.gcd (a + 1) b = Nat.gcd (b % (a + 1)) (a + 1) := Nat.gcd_rec (a + 1) b
    rw [hgcd, hxy]
    have hmod : ((b % (a + 1) : Nat) : Int) = (b : Int) - (a + 1 : Nat) * (b / (a + 1) : Nat) := by
      have hdiv := Nat.div_add_mod b (a + 1)
      omega
    rw [hmod]
    grind

private lemma coprime_mul_dvd_int {m1 m2 : Nat} (hgcd : Nat.gcd m1 m2 = 1) {z : Int}
    (h1 : (m1 : Int) ∣ z) (h2 : (m2 : Int) ∣ z) : ((m1 * m2 : Nat) : Int) ∣ z := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  obtain ⟨x, y, hxy⟩ := bezout_nat m1 m2
  rw [hgcd] at hxy
  refine ⟨x * k2 + y * k1, ?_⟩
  grind

private lemma part2 (n m1 m2 : Nat) (F : Fin n → Fin n → Int)
    (hm1 : m1 ≥ 1) (hm2 : m2 ≥ 1) (hgcd : Nat.gcd m1 m2 = 1) :
    ((∃ Ψ, matScale ((m1 * m2 : Nat) : Int) Ψ = F) ↔
     (∃ Ψ1, matScale (m1 : Int) Ψ1 = F) ∧
     (∃ Ψ2, matScale (m2 : Int) Ψ2 = F)) := by
  have hm12 : m1 * m2 ≥ 1 := Nat.mul_pos hm1 hm2
  rw [(part1 n (m1 * m2) F hm12).2, (part1 n m1 F hm1).2, (part1 n m2 F hm2).2]
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · obtain ⟨k, hk⟩ := h i j
      exact ⟨(m2 : Int) * k, by grind⟩
    · obtain ⟨k, hk⟩ := h i j
      exact ⟨(m1 : Int) * k, by grind⟩
  · rintro ⟨h1, h2⟩ i j
    exact coprime_mul_dvd_int hgcd (h1 i j) (h2 i j)

private lemma part3 (P : Mat2) (t q : Int)
    (hP : Mat2.add (Mat2.sub (Mat2.mul P P) (Mat2.smul t P)) (Mat2.smul q Mat2.one) = Mat2.zero) :
    let V := Mat2.sub (Mat2.smul t Mat2.one) P
    Mat2.mul P V = Mat2.smul q Mat2.one ∧
    Mat2.mul V P = Mat2.smul q Mat2.one ∧
    (∀ (a m t' q' : Int) (Ψ : Mat2), m ≥ 1 →
      t - 2 * a = m * t' →
      a * a - t * a + q = m * m * q' →
      Mat2.smul m Ψ = Mat2.sub P (Mat2.smul a Mat2.one) →
      Mat2.add (Mat2.sub (Mat2.mul Ψ Ψ) (Mat2.smul t' Ψ)) (Mat2.smul q' Mat2.one) = Mat2.zero) := by
  cases P with | mk p11 p12 p21 p22 =>
  have h11 : p11 * p11 + p12 * p21 - t * p11 + q = 0 := by
    have := congrArg Mat2.a11 hP; simp [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero] at this; exact this
  have h12 : p11 * p12 + p12 * p22 - t * p12 = 0 := by
    have := congrArg Mat2.a12 hP; simp [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero] at this; exact this
  have h21 : p21 * p11 + p22 * p21 - t * p21 = 0 := by
    have := congrArg Mat2.a21 hP; simp [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero] at this; exact this
  have h22 : p21 * p12 + p22 * p22 - t * p22 + q = 0 := by
    have := congrArg Mat2.a22 hP; simp [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero] at this; exact this
  refine ⟨?_, ?_, ?_⟩
  · simp [Mat2.mul, Mat2.sub, Mat2.smul, Mat2.one]; grind
  · simp [Mat2.mul, Mat2.sub, Mat2.smul, Mat2.one]; grind
  · intro a m t' q' Ψ hm ht' hq' hΨ
    cases Ψ with | mk w11 w12 w21 w22 =>
    have hw11 : m * w11 = p11 - a := by
      have := congrArg Mat2.a11 hΨ; simp [Mat2.smul, Mat2.sub, Mat2.one] at this; exact this
    have hw12 : m * w12 = p12 := by
      have := congrArg Mat2.a12 hΨ; simp [Mat2.smul, Mat2.sub, Mat2.one] at this; exact this
    have hw21 : m * w21 = p21 := by
      have := congrArg Mat2.a21 hΨ; simp [Mat2.smul, Mat2.sub, Mat2.one] at this; exact this
    have hw22 : m * w22 = p22 - a := by
      have := congrArg Mat2.a22 hΨ; simp [Mat2.smul, Mat2.sub, Mat2.one] at this; exact this
    have hmne : m * m ≠ 0 := by
      intro h0
      rcases Int.mul_eq_zero.mp h0 with h | h <;> omega
    have hcancel : ∀ x : Int, m * m * x = 0 → x = 0 := fun x hx =>
      (Int.mul_eq_zero.mp hx).elim (fun h => False.elim (hmne h)) id
    simp [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero]
    refine ⟨hcancel _ ?_, hcancel _ ?_, hcancel _ ?_, hcancel _ ?_⟩
    · have e : m * m * (w11 * w11 + w12 * w21 - t' * w11 + q') =
          (m * w11) * (m * w11) + (m * w12) * (m * w21) - (m * t') * (m * w11) + m * m * q' := by grind
      rw [e, hw11, hw12, hw21, ← ht', ← hq']; grind
    · have e : m * m * (w11 * w12 + w12 * w22 - t' * w12) =
          (m * w11) * (m * w12) + (m * w12) * (m * w22) - (m * t') * (m * w12) := by grind
      rw [e, hw11, hw12, hw22, ← ht']; grind
    · have e : m * m * (w21 * w11 + w22 * w21 - t' * w21) =
          (m * w21) * (m * w11) + (m * w22) * (m * w21) - (m * t') * (m * w21) := by grind
      rw [e, hw11, hw21, hw22, ← ht']; grind
    · have e : m * m * (w21 * w12 + w22 * w22 - t' * w22 + q') =
          (m * w21) * (m * w12) + (m * w22) * (m * w22) - (m * t') * (m * w22) + m * m * q' := by grind
      rw [e, hw12, hw21, hw22, ← ht', ← hq']; grind

private lemma part4 :
    Mat2.add (Mat2.sub (Mat2.mul frobE1 frobE1) (Mat2.smul 2 frobE1)) (Mat2.smul 5 Mat2.one) = Mat2.zero ∧
    Mat2.add (Mat2.sub (Mat2.mul frobE2 frobE2) (Mat2.smul 2 frobE2)) (Mat2.smul 5 Mat2.one) = Mat2.zero ∧
    (∃ Ψ : Mat2, Mat2.smul 2 Ψ = Mat2.sub frobE1 Mat2.one ∧
      Mat2.mul Ψ Ψ = Mat2.smul (-1) Mat2.one) ∧
    (¬ ∃ Ψ : Mat2, Mat2.smul 2 Ψ = Mat2.sub frobE2 Mat2.one) := by
  refine ⟨rfl, rfl, ⟨⟨0, -1, 1, 0⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨⟨a, b, c, d⟩, h⟩
  have h11 := congrArg Mat2.a11 h
  simp [Mat2.smul, Mat2.sub, frobE2, Mat2.one] at h11
  omega

end OMA_mo_265689

theorem OMA.solution : type_of% @OMA.S_mo_265689.main :=
  ⟨OMA_mo_265689.part1, OMA_mo_265689.part2, OMA_mo_265689.part3, OMA_mo_265689.part4⟩

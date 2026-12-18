import OMAStatements.S_mo_221745

open OMA.S_mo_221745

namespace OMA.P_mo_221745

/-! ### Part 1: 2-adic factorization -/

private lemma v2_oddPart_aux (n : Nat) :
    1 ≤ n → 2 ^ v2Nat n * oddPartNat n = n ∧ oddPartNat n % 2 = 1 := by
  refine Nat.strongRecOn n fun n ih hn => ?_
  by_cases hodd : n % 2 = 1
  · have hv : v2Nat n = 0 := by rw [v2Nat]; simp [hodd]
    have ho : oddPartNat n = n := by rw [oddPartNat]; simp [hodd]
    rw [hv, ho]
    exact ⟨by simp, hodd⟩
  · have hcond : ¬ (n = 0 ∨ n % 2 = 1) := by omega
    have hv : v2Nat n = 1 + v2Nat (n / 2) := by rw [v2Nat]; simp [hcond]
    have ho : oddPartNat n = oddPartNat (n / 2) := by rw [oddPartNat]; simp [hcond]
    have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
    have hge1 : 1 ≤ n / 2 := by omega
    rcases ih (n / 2) hlt hge1 with ⟨hmul, hmod⟩
    rw [hv, ho]
    refine ⟨?_, hmod⟩
    rw [Nat.add_comm, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc, hmul]
    omega

private lemma v2_oddPart_unique (n v m : Nat) (hn : 1 ≤ n) (h : 2 ^ v * m = n) (hm : m % 2 = 1) :
    v = v2Nat n ∧ m = oddPartNat n := by
  rcases v2_oddPart_aux n hn with ⟨hmul, hodd⟩
  have heq : 2 ^ v * m = 2 ^ v2Nat n * oddPartNat n := by rw [h, hmul]
  have hv : v = v2Nat n := by
    rcases Nat.lt_trichotomy v (v2Nat n) with hlt | heqv | hgt
    · exfalso
      have h1 : 2 ^ v * m = 2 ^ v * (2 ^ (v2Nat n - v) * oddPartNat n) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
        exact heq
      have h2 : m = 2 ^ (v2Nat n - v) * oddPartNat n :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h1
      have hsub : v2Nat n - v = (v2Nat n - v - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ 2] at h2
      omega
    · exact heqv
    · exfalso
      have h1 : 2 ^ v2Nat n * (2 ^ (v - v2Nat n) * m) = 2 ^ v2Nat n * oddPartNat n := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
        exact heq
      have h2 : 2 ^ (v - v2Nat n) * m = oddPartNat n :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h1
      have hsub : v - v2Nat n = (v - v2Nat n - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ 2] at h2
      omega
  subst hv
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) heq⟩

private lemma natSum_map_v2 (xs : List Nat) (hxs : ∀ a ∈ xs, 1 ≤ a) :
    natSum (xs.map (fun a => 2 ^ v2Nat a * oddPartNat a)) = natSum xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, natSum]
    rw [(v2_oddPart_aux a (hxs a (by simp))).1, ih (fun b hb => hxs b (by simp [hb]))]

/-! ### Part 2: Mod-2 reduction homomorphism -/

private lemma redInt2_add (x y : Int) : redInt2 (x + y) = xor (redInt2 x) (redInt2 y) := by
  simp only [redInt2]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have h : (x + y) % 2 = 0 := by omega
    simp [hx, hy, h]
  · have h : (x + y) % 2 = 1 := by omega
    simp [hx, hy, h]
  · have h : (x + y) % 2 = 1 := by omega
    simp [hx, hy, h]
  · have h : (x + y) % 2 = 0 := by omega
    simp [hx, hy, h]

private lemma redInt2_sub (x y : Int) : redInt2 (x - y) = xor (redInt2 x) (redInt2 y) := by
  simp only [redInt2]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have h : (x - y) % 2 = 0 := by omega
    simp [hx, hy, h]
  · have h : (x - y) % 2 = 1 := by omega
    simp [hx, hy, h]
  · have h : (x - y) % 2 = 1 := by omega
    simp [hx, hy, h]
  · have h : (x - y) % 2 = 0 := by omega
    simp [hx, hy, h]

private lemma redInt2_mul (x y : Int) : redInt2 (x * y) = (redInt2 x && redInt2 y) := by
  simp only [redInt2]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have hmul : (x * y) % 2 = ((x % 2) * (y % 2)) % 2 := Int.mul_emod x y 2
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    rw [hx, hy] at hmul <;> simp [hx, hy, hmul]

private lemma mat2F2_conj :
    ∀ P Q A : Mat2F2, mat2F2Mul P Q = mat2F2Id →
      mat2F2Tr (mat2F2Mul (mat2F2Mul P A) Q) = mat2F2Tr A ∧
      mat2F2Det (mat2F2Mul (mat2F2Mul P A) Q) = mat2F2Det A := by
  rintro ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩ ⟨a1, a2, a3, a4⟩ h
  cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;>
    cases q1 <;> cases q2 <;> cases q3 <;> cases q4 <;>
    first | contradiction | (cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide)

/-! ### Part 3 & Part 4: Finite `GL_2(F_2)` classification -/

private lemma part3 :
    ∀ M : Mat2F2, mat2F2Det M = true →
      (mat2F2Tr M = false → mat2F2Mul M M = mat2F2Id) ∧
      (mat2F2Tr M = true → M ≠ mat2F2Id ∧ mat2F2Pow M 3 = mat2F2Id) ∧
      mat2F2Pow M 6 = mat2F2Id := by
  rintro ⟨m1, m2, m3, m4⟩
  cases m1 <;> cases m2 <;> cases m3 <;> cases m4 <;> decide

private lemma mat2F2_comm_of_even_tr :
    ∀ A B : Mat2F2,
      mat2F2Det A = true → mat2F2Det B = true →
      mat2F2Tr A = false → mat2F2Tr B = false →
      mat2F2Tr (mat2F2Mul A B) = false →
      mat2F2Mul A B = mat2F2Mul B A := by
  rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

end OMA.P_mo_221745

theorem OMA.solution : type_of% @OMA.S_mo_221745.main := by
  refine ⟨⟨?_, ?_⟩, ⟨rfl, ?_, ?_, OMA.P_mo_221745.mat2F2_conj⟩, OMA.P_mo_221745.part3, ?_⟩
  · intro n hn
    rcases OMA.P_mo_221745.v2_oddPart_aux n hn with ⟨hmul, hodd⟩
    exact ⟨hmul, hodd, fun v m h hm => OMA.P_mo_221745.v2_oddPart_unique n v m hn h hm⟩
  · intro as bs has hbs hsum
    rw [OMA.P_mo_221745.natSum_map_v2 as has, OMA.P_mo_221745.natSum_map_v2 bs hbs, hsum]
  · rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    simp [redMat2, mat2ZMul, mat2F2Mul, OMA.P_mo_221745.redInt2_add, OMA.P_mo_221745.redInt2_mul]
  · rintro ⟨a1, a2, a3, a4⟩
    simp [redMat2, mat2ZTr, mat2F2Tr, mat2ZDet, mat2F2Det,
      OMA.P_mo_221745.redInt2_add, OMA.P_mo_221745.redInt2_sub, OMA.P_mo_221745.redInt2_mul]
  · intro G mulG rhoBar hmul hdet
    refine ⟨fun heven => ⟨fun g => (OMA.P_mo_221745.part3 (rhoBar g) (hdet g)).1 (heven g),
      fun g h => OMA.P_mo_221745.mat2F2_comm_of_even_tr (rhoBar g) (rhoBar h)
        (hdet g) (hdet h) (heven g) (heven h) (by rw [← hmul]; exact heven (mulG g h))⟩,
      fun g htr => (OMA.P_mo_221745.part3 (rhoBar g) (hdet g)).2.1 htr⟩

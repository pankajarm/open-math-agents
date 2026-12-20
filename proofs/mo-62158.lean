import OMAStatements.S_mo_62158
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_62158

namespace OMA.X62158

def nsm (C : CommRingData) : ℕ → C.R → C.R
  | 0, _ => C.zero
  | n + 1, a => C.add (nsm C n a) a

def zsm (C : CommRingData) : ℤ → C.R → C.R
  | Int.ofNat n, a => nsm C n a
  | Int.negSucc n, a => C.neg (nsm C (n + 1) a)

abbrev CR (C : CommRingData) : CommRing C.R :=
  have add_zero : ∀ a : C.R, C.add a C.zero = a := fun a => by rw [C.add_comm]; exact C.zero_add a
  have mul_one : ∀ a : C.R, C.mul a C.one = a := fun a => by rw [C.mul_comm]; exact C.one_mul a
  have rd : ∀ a b c : C.R, C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := fun a b c => by
    rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]
  have mul_zero : ∀ a : C.R, C.mul a C.zero = C.zero := fun a => by
    have k1 : C.add (C.mul a C.zero) (C.mul a C.zero) = C.mul a C.zero := by
      rw [← C.left_distrib, C.zero_add]
    have k2 := congrArg (fun t => C.add t (C.neg (C.mul a C.zero))) k1
    rw [C.add_assoc, C.add_neg, add_zero] at k2
    exact k2
  { zero := C.zero
    one := C.one
    add := C.add
    neg := C.neg
    mul := C.mul
    add_assoc := C.add_assoc
    zero_add := C.zero_add
    add_zero := add_zero
    add_comm := C.add_comm
    neg_add_cancel := fun a => by
      show C.add (C.neg a) a = C.zero
      rw [C.add_comm]; exact C.add_neg a
    mul_assoc := C.mul_assoc
    one_mul := C.one_mul
    mul_one := mul_one
    mul_comm := C.mul_comm
    left_distrib := C.left_distrib
    right_distrib := rd
    zero_mul := fun a => by
      show C.mul C.zero a = C.zero
      rw [C.mul_comm]; exact mul_zero a
    mul_zero := mul_zero
    nsmul := nsm C
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := zsm C
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl }


theorem core {R : Type} [CommRing R] (h2 : ∀ u : R, u + u = 0 → u = 0)
    (a b c d e f g h : R)
    (i11 : a * a + b * c = -1) (i12 : a * b + b * d = 0) (i21 : c * a + d * c = 0)
    (i22 : c * b + d * d = -1)
    (j11 : e * e + f * g = -1) (j12 : e * f + f * h = 0) (j21 : g * e + h * g = 0)
    (j22 : g * f + h * h = -1)
    (k11 : a * e + b * g + (e * a + f * c) = 0) (k12 : a * f + b * h + (e * b + f * d) = 0)
    (k21 : c * e + d * g + (g * a + h * c) = 0) (k22 : c * f + d * h + (g * b + h * d) = 0) :
    d = -a ∧ h = -e ∧ c * c + g * g + (c * e - a * g) * (c * e - a * g) = 0 ∧
      (c = 0 → g = 0 → a * a = -1 ∧ e * e = -1 ∧ a * e + a * e = 0) := by
  have ht : a + d = 0 := by
    set t := a + d with ht
    have tb : t * b = 0 := by rw [ht]; linear_combination i12
    have tc : t * c = 0 := by rw [ht]; linear_combination i21
    have tad : t * d = t * a := by rw [ht]; linear_combination i22 - i11
    have e1 : 2 * t * a * e = 0 := by linear_combination t * k11 - g * tb - f * tc
    have e2 : 2 * t * a * f = 0 := by linear_combination t * k12 - f * tad - h * tb - e * tb
    have e3 : 2 * t * a * g = 0 := by linear_combination t * k21 - g * tad - e * tc - h * tc
    have e4 : 2 * t * a * h = 0 := by linear_combination t * k22 - 2 * h * tad - f * tc - g * tb
    have e5 : 2 * t * a = 0 := by linear_combination 2 * t * a * j11 - e * e1 - g * e2
    have e6 : t + t = 0 := by linear_combination (-a) * e5 - 2 * c * tb + 2 * t * i11
    exact h2 t e6
  have hs : e + h = 0 := by
    set t := e + h with ht
    have tb : t * f = 0 := by rw [ht]; linear_combination j12
    have tc : t * g = 0 := by rw [ht]; linear_combination j21
    have tad : t * h = t * e := by rw [ht]; linear_combination j22 - j11
    have e1 : 2 * t * e * a = 0 := by linear_combination t * k11 - c * tb - b * tc
    have e2 : 2 * t * e * b = 0 := by linear_combination t * k12 - b * tad - d * tb - a * tb
    have e3 : 2 * t * e * c = 0 := by linear_combination t * k21 - c * tad - a * tc - d * tc
    have e5 : 2 * t * e = 0 := by linear_combination 2 * t * e * i11 - a * e1 - c * e2
    have e6 : t + t = 0 := by linear_combination (-e) * e5 - 2 * g * tb + 2 * t * j11
    exact h2 t e6
  have hd : d = -a := by linear_combination ht
  have hh : h = -e := by linear_combination hs
  refine ⟨hd, hh, ?_, ?_⟩
  · subst hd hh
    linear_combination g * g * i11 + c * c * j11 - c * g * k11
  · intro hc hg
    subst hc hg hd hh
    refine ⟨by linear_combination i11, by linear_combination j11, by linear_combination k11⟩

theorem extractZ (C : CommRingData) (F : QuatZToMat2Hom C) :
    letI := CR C
    ∃ a b c d e f g h : C.R,
    (a * a + b * c = -1) ∧ (a * b + b * d = 0) ∧ (c * a + d * c = 0) ∧
    (c * b + d * d = -1) ∧
    (e * e + f * g = -1) ∧ (e * f + f * h = 0) ∧ (g * e + h * g = 0) ∧
    (g * f + h * h = -1) ∧
    (a * e + b * g + (e * a + f * c) = 0) ∧ (a * f + b * h + (e * b + f * d) = 0) ∧
    (c * e + d * g + (g * a + h * c) = 0) ∧ (c * f + d * h + (g * b + h * d) = 0) := by
  letI := CR C
  have self0 : ∀ x : C.R, x = x + x → x = 0 := fun x hx => by linear_combination -hx
  have h00 := F.map_add (⟨0, 0, 0, 0⟩ : Quat ℤ) (⟨0, 0, 0, 0⟩ : Quat ℤ)
  have q00 : Quat.add intCommRing (⟨0, 0, 0, 0⟩ : Quat ℤ) (⟨0, 0, 0, 0⟩ : Quat ℤ) = (⟨0, 0, 0, 0⟩ : Quat ℤ) := rfl
  rw [q00] at h00
  have z11 : (F.toFun (⟨0, 0, 0, 0⟩ : Quat ℤ)).a11 = 0 := self0 _ (congrArg Mat2.a11 h00)
  have z12 : (F.toFun (⟨0, 0, 0, 0⟩ : Quat ℤ)).a12 = 0 := self0 _ (congrArg Mat2.a12 h00)
  have z21 : (F.toFun (⟨0, 0, 0, 0⟩ : Quat ℤ)).a21 = 0 := self0 _ (congrArg Mat2.a21 h00)
  have z22 : (F.toFun (⟨0, 0, 0, 0⟩ : Quat ℤ)).a22 = 0 := self0 _ (congrArg Mat2.a22 h00)
  have hone := F.map_one
  have q1 : Quat.one intCommRing = (⟨1, 0, 0, 0⟩ : Quat ℤ) := rfl
  rw [q1] at hone
  have hm1 := F.map_add (⟨1, 0, 0, 0⟩ : Quat ℤ) (⟨-1, 0, 0, 0⟩ : Quat ℤ)
  have qm1 : Quat.add intCommRing (⟨1, 0, 0, 0⟩ : Quat ℤ) (⟨-1, 0, 0, 0⟩ : Quat ℤ) = (⟨0, 0, 0, 0⟩ : Quat ℤ) := rfl
  rw [qm1, hone] at hm1
  have n11 : (F.toFun (⟨-1, 0, 0, 0⟩ : Quat ℤ)).a11 = -1 := by
    have := congrArg Mat2.a11 hm1
    change _ = (1 : C.R) + (F.toFun (⟨-1, 0, 0, 0⟩ : Quat ℤ)).a11 at this
    rw [z11] at this; linear_combination -this
  have n12 : (F.toFun (⟨-1, 0, 0, 0⟩ : Quat ℤ)).a12 = 0 := by
    have := congrArg Mat2.a12 hm1
    change _ = (0 : C.R) + (F.toFun (⟨-1, 0, 0, 0⟩ : Quat ℤ)).a12 at this
    rw [z12] at this; linear_combination -this
  have n21 : (F.toFun (⟨-1, 0, 0, 0⟩ : Quat ℤ)).a21 = 0 := by
    have := congrArg Mat2.a21 hm1
    change _ = (0 : C.R) + (F.toFun (⟨-1, 0, 0, 0⟩ : Quat ℤ)).a21 at this
    rw [z21] at this; linear_combination -this
  have n22 : (F.toFun (⟨-1, 0, 0, 0⟩ : Quat ℤ)).a22 = -1 := by
    have := congrArg Mat2.a22 hm1
    change _ = (1 : C.R) + (F.toFun (⟨-1, 0, 0, 0⟩ : Quat ℤ)).a22 at this
    rw [z22] at this; linear_combination -this
  have hk := F.map_add (⟨0, 0, 0, 1⟩ : Quat ℤ) (⟨0, 0, 0, -1⟩ : Quat ℤ)
  have qk : Quat.add intCommRing (⟨0, 0, 0, 1⟩ : Quat ℤ) (⟨0, 0, 0, -1⟩ : Quat ℤ) = (⟨0, 0, 0, 0⟩ : Quat ℤ) := rfl
  rw [qk] at hk
  have hii := F.map_mul (⟨0, 1, 0, 0⟩ : Quat ℤ) (⟨0, 1, 0, 0⟩ : Quat ℤ)
  have qii : Quat.mul intCommRing (⟨0, 1, 0, 0⟩ : Quat ℤ) (⟨0, 1, 0, 0⟩ : Quat ℤ) = (⟨-1, 0, 0, 0⟩ : Quat ℤ) := rfl
  have hjj := F.map_mul (⟨0, 0, 1, 0⟩ : Quat ℤ) (⟨0, 0, 1, 0⟩ : Quat ℤ)
  have qjj : Quat.mul intCommRing (⟨0, 0, 1, 0⟩ : Quat ℤ) (⟨0, 0, 1, 0⟩ : Quat ℤ) = (⟨-1, 0, 0, 0⟩ : Quat ℤ) := rfl
  have hij := F.map_mul (⟨0, 1, 0, 0⟩ : Quat ℤ) (⟨0, 0, 1, 0⟩ : Quat ℤ)
  have qij : Quat.mul intCommRing (⟨0, 1, 0, 0⟩ : Quat ℤ) (⟨0, 0, 1, 0⟩ : Quat ℤ) = (⟨0, 0, 0, 1⟩ : Quat ℤ) := rfl
  have hji := F.map_mul (⟨0, 0, 1, 0⟩ : Quat ℤ) (⟨0, 1, 0, 0⟩ : Quat ℤ)
  have qji : Quat.mul intCommRing (⟨0, 0, 1, 0⟩ : Quat ℤ) (⟨0, 1, 0, 0⟩ : Quat ℤ) = (⟨0, 0, 0, -1⟩ : Quat ℤ) := rfl
  rw [qii] at hii
  rw [qjj] at hjj
  rw [qij] at hij
  rw [qji] at hji
  rw [hij, hji] at hk
  set I := F.toFun (⟨0, 1, 0, 0⟩ : Quat ℤ)
  set J := F.toFun (⟨0, 0, 1, 0⟩ : Quat ℤ)
  refine ⟨I.a11, I.a12, I.a21, I.a22, J.a11, J.a12, J.a21, J.a22, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [← n11, hii]; rfl
  · rw [← n12, hii]; rfl
  · rw [← n21, hii]; rfl
  · rw [← n22, hii]; rfl
  · rw [← n11, hjj]; rfl
  · rw [← n12, hjj]; rfl
  · rw [← n21, hjj]; rfl
  · rw [← n22, hjj]; rfl
  · rw [← z11, hk]; rfl
  · rw [← z12, hk]; rfl
  · rw [← z21, hk]; rfl
  · rw [← z22, hk]; rfl


def toZ (C : CommRingData) (F : QuatQToMat2Hom C) : QuatZToMat2Hom C where
  toFun q := F.toFun ⟨(q.q0 : ℚ), (q.q1 : ℚ), (q.q2 : ℚ), (q.q3 : ℚ)⟩
  map_one := by
    rw [← F.map_one]; congr 1
  map_add x y := by
    refine (congrArg F.toFun ?_).trans (F.map_add _ _)
    simp only [Quat.add, intCommRing, ratCommRing, Int.cast_add]
  map_mul x y := by
    refine (congrArg F.toFun ?_).trans (F.map_mul _ _)
    simp only [Quat.mul, intCommRing, ratCommRing, Int.cast_add, Int.cast_mul, Int.cast_neg]

theorem domain_result {R : Type} [CommRing R] (hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    (h2 : (1 : R) + 1 ≠ 0)
    (H : ∃ a b c d e f g h : R,
    (a * a + b * c = -1) ∧ (a * b + b * d = 0) ∧ (c * a + d * c = 0) ∧
    (c * b + d * d = -1) ∧
    (e * e + f * g = -1) ∧ (e * f + f * h = 0) ∧ (g * e + h * g = 0) ∧
    (g * f + h * h = -1) ∧
    (a * e + b * g + (e * a + f * c) = 0) ∧ (a * f + b * h + (e * b + f * d) = 0) ∧
    (c * e + d * g + (g * a + h * c) = 0) ∧ (c * f + d * h + (g * b + h * d) = 0)) :
    ∃ x y z : R, z ≠ 0 ∧ x * x + y * y + z * z = 0 := by
  obtain ⟨a, b, c, d, e, f, g, h, i11, i12, i21, i22, j11, j12, j21, j22, k11, k12, k21, k22⟩ := H
  have h2' : ∀ u : R, u + u = 0 → u = 0 := fun u hu => by
    have : (1 + 1) * u = 0 := by linear_combination hu
    rcases hdom _ _ this with h | h
    · exact absurd h h2
    · exact h
  obtain ⟨-, -, hsum, hzero⟩ := core h2' a b c d e f g h i11 i12 i21 i22 j11 j12 j21 j22 k11 k12 k21 k22
  by_cases hc : c = 0
  · by_cases hg : g = 0
    · exfalso
      obtain ⟨ha, he, hae⟩ := hzero hc hg
      have hae0 : a * e = 0 := h2' _ hae
      have : (1 : R) = 0 := by linear_combination (a * e) * hae0 - e * e * ha + he
      exact h2 (by rw [this]; ring)
    · exact ⟨c, c * e - a * g, g, hg, by linear_combination hsum⟩
  · exact ⟨g, c * e - a * g, c, hc, by linear_combination hsum⟩

theorem part1b (D : DomainCharNe2) (hF : Nonempty (QuatZToMat2Hom D.toCommRingData)) :
    ∃ x y z : D.R, z ≠ D.zero ∧
          D.add (D.add (D.mul x x) (D.mul y y)) (D.mul z z) = D.zero := by
  letI := CR D.toCommRingData
  obtain ⟨F⟩ := hF
  exact domain_result (R := D.R) D.mul_eq_zero D.two_ne_zero (extractZ D.toCommRingData F)

theorem part1c (K : OrderedFieldData) : ¬ Nonempty (QuatQToMat2Hom K.toCommRingData) := by
  rintro ⟨F⟩
  letI := CR K.toCommRingData
  have key : ∀ u : K.R, K.pos u → u = 0 → False := fun u hu h0 => by
    rw [h0] at hu; exact K.not_pos_zero hu
  have pm : ∀ u : K.R, K.pos u → K.pos (-u) → ∀ v : K.R, K.pos v ∨ K.pos (-v) → v = 0 → False := by
    intro u _ _ v hv h0
    rcases hv with hv | hv
    · exact key v hv h0
    · exact key (-v) hv (by rw [h0]; ring)
  have hdom : ∀ a b : K.R, a * b = 0 → a = 0 ∨ b = 0 := by
    intro a b hab
    by_contra hne
    push Not at hne
    have ta := K.pos_trichotomy a
    have tb := K.pos_trichotomy b
    rcases ta with ha | ha | ha
    · rcases tb with hb | hb | hb
      · exact key (a * b) (K.pos_mul a b ha hb) hab
      · exact hne.2 hb
      · exact key (a * -b) (K.pos_mul a (-b) ha hb) (by linear_combination -hab)
    · exact hne.1 ha
    · rcases tb with hb | hb | hb
      · exact key (-a * b) (K.pos_mul (-a) b ha hb) (by linear_combination -hab)
      · exact hne.2 hb
      · exact key (-a * -b) (K.pos_mul (-a) (-b) ha hb) (by linear_combination hab)
  have h2 : (1 : K.R) + 1 ≠ 0 := fun h => key _ (K.pos_add _ _ K.pos_one K.pos_one) h
  obtain ⟨x, y, z, hz, hs⟩ :=
    domain_result (R := K.R) hdom h2 (extractZ K.toCommRingData (toZ K.toCommRingData F))
  have sqp : ∀ u : K.R, u ≠ 0 → K.pos (u * u) := by
    intro u hu
    rcases K.pos_trichotomy u with h | h | h
    · exact K.pos_mul u u h h
    · exact absurd h hu
    · have : K.pos (-u * -u) := K.pos_mul _ _ h h
      have e : -u * -u = u * u := by ring
      rw [e] at this; exact this
  have sq0 : ∀ u : K.R, K.pos (u * u) ∨ u * u = 0 := by
    intro u
    by_cases hu : u = 0
    · right; rw [hu]; ring
    · left; exact sqp u hu
  have hz2 := sqp z hz
  have step : ∀ p q : K.R, K.pos p ∨ p = 0 → K.pos q → K.pos (p + q) := by
    intro p q hp hq
    rcases hp with hp | hp
    · exact K.pos_add _ _ hp hq
    · rw [hp, zero_add]; exact hq
  have hxy : K.pos (x * x + y * y) ∨ x * x + y * y = 0 := by
    rcases sq0 x with hx | hx
    · left
      rcases sq0 y with hy | hy
      · exact K.pos_add _ _ hx hy
      · rw [hy, add_zero]; exact hx
    · rw [hx, zero_add]; exact sq0 y
  exact key (x * x + y * y + z * z) (step _ _ hxy hz2) hs


def phi (n : ℕ) (a : Z2) : ZMod (2 ^ n) := (a.seq n : ZMod (2 ^ n))

theorem phi_add (n : ℕ) (a b : Z2) : phi n (Z2.add a b) = phi n a + phi n b := by
  simp only [phi, Z2.add, ZMod.natCast_mod, Nat.cast_add]

theorem phi_mul (n : ℕ) (a b : Z2) : phi n (Z2.mul a b) = phi n a * phi n b := by
  simp only [phi, Z2.mul, ZMod.natCast_mod, Nat.cast_mul]

theorem phi_ofNat (n m : ℕ) : phi n (Z2.ofNat m) = (m : ZMod (2 ^ n)) := by
  simp only [phi, Z2.ofNat, ZMod.natCast_mod]

theorem z2_ext (a b : Z2) (h : ∀ n, a.seq n = b.seq n) : a = b := by
  obtain ⟨s1, _, _⟩ := a
  obtain ⟨s2, _, _⟩ := b
  have : s1 = s2 := funext h
  subst this; rfl

theorem seq_mod (a : Z2) (n : ℕ) : ∀ k, a.seq (n + k) % 2 ^ n = a.seq n := by
  intro k
  induction k with
  | zero => exact Nat.mod_eq_of_lt (a.lt_pow n)
  | succ k ih =>
    have hd : 2 ^ n ∣ 2 ^ (n + k) := pow_dvd_pow 2 (by omega)
    rw [← Nat.add_assoc, ← Nat.mod_mod_of_dvd _ hd, a.compat (n + k), ih]

theorem z2_cancel (a : Z2) (k : ℕ) (h : ∀ N, 2 ^ N ∣ 2 ^ k * a.seq N) : a = Z2.zero := by
  apply z2_ext
  intro n
  have h1 := h (n + k)
  rw [show 2 ^ (n + k) = 2 ^ k * 2 ^ n by rw [pow_add, mul_comm]] at h1
  have h2 : 2 ^ n ∣ a.seq (n + k) := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
  rw [← seq_mod a n k]
  exact Nat.mod_eq_zero_of_dvd h2


theorem mod4_even : ∀ x y z : ZMod 4, x ^ 2 + y ^ 2 + z ^ 2 = 0 → 2 * x = 0 ∧ 2 * y = 0 ∧ 2 * z = 0 := by
  decide

theorem two_dvd_of (a : ℕ) (h : ((2 * a : ℕ) : ZMod 4) = 0) : 2 ∣ a := by
  rw [ZMod.natCast_eq_zero_iff] at h
  omega

theorem descent (n : ℕ) : ∀ a b c : ℕ, 4 ^ n ∣ a ^ 2 + b ^ 2 + c ^ 2 →
    2 ^ n ∣ a ∧ 2 ^ n ∣ b ∧ 2 ^ n ∣ c := by
  induction n with
  | zero => intro a b c _; simp
  | succ n ih =>
    intro a b c h
    have h4 : 4 ∣ a ^ 2 + b ^ 2 + c ^ 2 := (dvd_pow_self 4 (by omega)).trans h
    have hz : ((a ^ 2 + b ^ 2 + c ^ 2 : ℕ) : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h4
    push_cast at hz
    obtain ⟨ha, hb, hc⟩ := mod4_even _ _ _ hz
    obtain ⟨a', rfl⟩ := two_dvd_of a (by push_cast; exact ha)
    obtain ⟨b', rfl⟩ := two_dvd_of b (by push_cast; exact hb)
    obtain ⟨c', rfl⟩ := two_dvd_of c (by push_cast; exact hc)
    have h' : 4 ^ n ∣ a' ^ 2 + b' ^ 2 + c' ^ 2 := by
      have e : (2 * a') ^ 2 + (2 * b') ^ 2 + (2 * c') ^ 2 = 4 * (a' ^ 2 + b' ^ 2 + c' ^ 2) := by ring
      rw [e, pow_succ, mul_comm] at h
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h
    obtain ⟨ha', hb', hc'⟩ := ih a' b' c' h'
    refine ⟨?_, ?_, ?_⟩ <;> rw [pow_succ, mul_comm] <;> exact Nat.mul_dvd_mul_left 2 ‹_›

theorem z2_mul_zero (u : Z2) : Z2.mul u Z2.zero = Z2.zero := by
  apply z2_ext; intro n; show (u.seq n * 0) % 2 ^ n = 0; simp

theorem z2_cancel' (a : Z2) (k : ℕ) (h : Z2.mul (Z2.ofNat (2 ^ k)) a = Z2.zero) : a = Z2.zero := by
  apply z2_cancel a k
  intro N
  have := congrArg (phi N) h
  rw [phi_mul, phi_ofNat] at this
  have e : phi N Z2.zero = 0 := by simp [phi, Z2.zero]
  rw [e] at this
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast at this ⊢
  exact this

def isZ : Q2 → Prop :=
  Quot.lift (fun p : Z2 × ℕ => p.1 = Z2.zero) (by
    intro p q hpq
    apply propext
    unfold Q2Rel at hpq
    constructor
    · intro hp
      rw [hp, z2_mul_zero] at hpq
      exact z2_cancel' _ _ hpq.symm
    · intro hq
      rw [hq, z2_mul_zero] at hpq
      exact z2_cancel' _ _ hpq)

theorem q2_zero_iff (x : Q2) : x = q2CommRing.zero ↔ isZ x := by
  constructor
  · rintro rfl; rfl
  · refine Quot.inductionOn x (fun p => ?_)
    intro hp
    change p.1 = Z2.zero at hp
    apply Quot.sound
    show Z2.mul (Z2.ofNat (2 ^ 0)) p.1 = Z2.mul (Z2.ofNat (2 ^ p.2)) Z2.zero
    rw [hp, z2_mul_zero, z2_mul_zero]

theorem q2_aniso (x y z : Q2)
    (h : q2CommRing.add (q2CommRing.add (q2CommRing.mul x x) (q2CommRing.mul y y))
          (q2CommRing.mul z z) = q2CommRing.zero) :
    x = q2CommRing.zero ∧ y = q2CommRing.zero ∧ z = q2CommRing.zero := by
  revert h
  refine Quot.inductionOn x (fun p => Quot.inductionOn y (fun q => Quot.inductionOn z (fun r => ?_)))
  intro h
  obtain ⟨a, i⟩ := p
  obtain ⟨b, j⟩ := q
  obtain ⟨c, l⟩ := r
  have hS : Z2.add (Z2.mul (Z2.ofNat (2 ^ (l + l)))
      (Z2.add (Z2.mul (Z2.ofNat (2 ^ (j + j))) (Z2.mul a a))
        (Z2.mul (Z2.ofNat (2 ^ (i + i))) (Z2.mul b b))))
      (Z2.mul (Z2.ofNat (2 ^ (i + i + (j + j)))) (Z2.mul c c)) = Z2.zero :=
    (q2_zero_iff _).mp h
  have key : ∀ n, a.seq n = 0 ∧ b.seq n = 0 ∧ c.seq n = 0 := by
    intro n
    set s := i + j + l
    set N := 2 * (n + s)
    have hN := congrArg (phi N) hS
    simp only [phi_add, phi_mul, phi_ofNat, Nat.cast_pow, Nat.cast_ofNat] at hN
    have e0 : phi N Z2.zero = 0 := by simp [phi, Z2.zero]
    rw [e0] at hN
    have hE : (((2 ^ (l + j) * a.seq N) ^ 2 + (2 ^ (l + i) * b.seq N) ^ 2 +
        (2 ^ (i + j) * c.seq N) ^ 2 : ℕ) : ZMod (2 ^ N)) = 0 := by
      unfold phi at hN
      push_cast
      linear_combination hN
    rw [ZMod.natCast_eq_zero_iff] at hE
    have h4 : 2 ^ N = 4 ^ (n + s) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4] at hE
    obtain ⟨ha, hb, hc⟩ := descent _ _ _ _ hE
    have fin : ∀ (x : Z2) (e : ℕ), e ≤ s → 2 ^ (n + s) ∣ 2 ^ e * x.seq N → x.seq n = 0 := by
      intro x e he hd
      rw [show n + s = e + (n + (s - e)) by omega, pow_add] at hd
      have hd2 : 2 ^ (n + (s - e)) ∣ x.seq N := Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
      have hd3 : 2 ^ n ∣ x.seq N := (pow_dvd_pow 2 (by omega)).trans hd2
      rw [← seq_mod x n (N - n), show n + (N - n) = N by omega]
      exact Nat.mod_eq_zero_of_dvd hd3
    exact ⟨fin a (l + j) (by omega) ha, fin b (l + i) (by omega) hb, fin c (i + j) (by omega) hc⟩
  refine ⟨(q2_zero_iff _).mpr ?_, (q2_zero_iff _).mpr ?_, (q2_zero_iff _).mpr ?_⟩
  · exact z2_ext _ _ (fun n => (key n).1)
  · exact z2_ext _ _ (fun n => (key n).2.1)
  · exact z2_ext _ _ (fun n => (key n).2.2)

theorem q2_two (u : Q2) (h : q2CommRing.add u u = q2CommRing.zero) : u = q2CommRing.zero := by
  revert h
  refine Quot.inductionOn u (fun p => ?_)
  intro h
  obtain ⟨a, k⟩ := p
  have hS : Z2.add (Z2.mul (Z2.ofNat (2 ^ k)) a) (Z2.mul (Z2.ofNat (2 ^ k)) a) = Z2.zero :=
    (q2_zero_iff _).mp h
  apply (q2_zero_iff _).mpr
  show a = Z2.zero
  apply z2_cancel a (k + 1)
  intro N
  have hN := congrArg (phi N) hS
  simp only [phi_add, phi_mul, phi_ofNat, Nat.cast_pow, Nat.cast_ofNat] at hN
  have e0 : phi N Z2.zero = 0 := by simp [phi, Z2.zero]
  rw [e0] at hN
  rw [← ZMod.natCast_eq_zero_iff]
  unfold phi at hN
  push_cast
  linear_combination hN

theorem q2_one_ne : q2CommRing.one ≠ q2CommRing.zero := by
  intro h
  have h1 : Z2.one = Z2.zero := (q2_zero_iff _).mp h
  have := congrArg (fun t => t.seq 1) h1
  simp [Z2.one, Z2.zero] at this

theorem part2b : ¬ Nonempty (QuatQToMat2Hom q2CommRing) := by
  rintro ⟨F⟩
  letI := CR q2CommRing
  obtain ⟨a, b, c, d, e, f, g, h, i11, i12, i21, i22, j11, j12, j21, j22, k11, k12, k21, k22⟩ :=
    extractZ q2CommRing (toZ q2CommRing F)
  obtain ⟨-, -, hsum, hzero⟩ := core (R := q2CommRing.R) q2_two a b c d e f g h i11 i12 i21 i22 j11 j12 j21 j22
    k11 k12 k21 k22
  obtain ⟨hc, hg, -⟩ := q2_aniso c g (c * e - a * g) hsum
  obtain ⟨ha, -, -⟩ := hzero hc hg
  have h3 : a * a + 1 * 1 + 0 * 0 = (0 : q2CommRing.R) := by linear_combination ha
  obtain ⟨-, h1, -⟩ := q2_aniso a (1 : q2CommRing.R) (0 : q2CommRing.R) h3
  exact q2_one_ne h1


theorem part1a (x : Quat ℚ) (hx : x ≠ Quat.zero ratCommRing) :
    ∃ y : Quat ℚ, Quat.mul ratCommRing x y = Quat.one ratCommRing ∧
      Quat.mul ratCommRing y x = Quat.one ratCommRing := by
  obtain ⟨a, b, c, d⟩ := x
  have hN : a * a + b * b + c * c + d * d ≠ 0 := by
    intro h0
    apply hx
    have ha : a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
    have hb : b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
    have hc : c = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
    have hd : d = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
    subst ha hb hc hd; rfl
  set N := a * a + b * b + c * c + d * d
  refine ⟨⟨a / N, -b / N, -c / N, -d / N⟩, ?_, ?_⟩ <;>
  · simp only [Quat.mul, Quat.one, ratCommRing, Quat.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

def linI {n : ℕ} (M : QuatModQ n) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun := M.opI
  map_add' u v := funext (M.opI_add u v)
  map_smul' c u := funext (M.opI_smul c u)

def linJ {n : ℕ} (M : QuatModQ n) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun := M.opJ
  map_add' u v := funext (M.opJ_add u v)
  map_smul' c u := funext (M.opJ_smul c u)

theorem no_odd (n : ℕ) (hn : n % 2 = 1) (M : QuatModQ n) : False := by
  have hLL : linI M ∘ₗ linI M = (-1 : ℚ) • LinearMap.id := by
    apply LinearMap.ext; intro u; funext k
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    show M.opI (M.opI u) k = _
    rw [M.opI_sq]; simp
  have := congrArg LinearMap.det hLL
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun] at this
  have hp : (-1 : ℚ) ^ n = -1 := by
    rw [← Nat.div_add_mod n 2, hn, pow_add, pow_mul]; norm_num
  rw [hp] at this
  nlinarith [mul_self_nonneg (LinearMap.det (linI M))]

theorem no_two (M : QuatModQ 2) : False := by
  set A := LinearMap.toMatrix' (linI M)
  set B := LinearMap.toMatrix' (linJ M)
  have hAA : A * A = -1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : linI M ∘ₗ linI M = -LinearMap.id := by
      apply LinearMap.ext; intro u; funext k
      show M.opI (M.opI u) k = _
      rw [M.opI_sq]; simp
    rw [this]; simp
  have hBB : B * B = -1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : linJ M ∘ₗ linJ M = -LinearMap.id := by
      apply LinearMap.ext; intro u; funext k
      show M.opJ (M.opJ u) k = _
      rw [M.opJ_sq]; simp
    rw [this]; simp
  have hAB : A * B + B * A = 0 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, ← map_add]
    have : linI M ∘ₗ linJ M + linJ M ∘ₗ linI M = 0 := by
      apply LinearMap.ext; intro u; funext k
      show M.opI (M.opJ u) k + M.opJ (M.opI u) k = _
      rw [M.opIJ_anti]; simp
    rw [this]; simp
  have e : ∀ (X Y : Matrix (Fin 2) (Fin 2) ℚ) i j, (X * Y) i j = X i 0 * Y 0 j + X i 1 * Y 1 j := by
    intro X Y i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have g := fun i j => congrFun (congrFun hAA i) j
  have g2 := fun i j => congrFun (congrFun hBB i) j
  have g3 := fun i j => congrFun (congrFun hAB i) j
  simp only [Matrix.add_apply, e] at g g2 g3
  obtain ⟨x, y, z, hz, hs⟩ := domain_result (R := ℚ) (fun a b h => mul_eq_zero.mp h) (by norm_num)
    ⟨A 0 0, A 0 1, A 1 0, A 1 1, B 0 0, B 0 1, B 1 0, B 1 1,
      by simpa using g 0 0, by simpa using g 0 1, by simpa using g 1 0, by simpa using g 1 1,
      by simpa using g2 0 0, by simpa using g2 0 1, by simpa using g2 1 0, by simpa using g2 1 1,
      by simpa using g3 0 0, by simpa using g3 0 1, by simpa using g3 1 0, by simpa using g3 1 1⟩
  have := mul_self_pos.mpr hz
  nlinarith [mul_self_nonneg x, mul_self_nonneg y]

def quat4 : QuatModQ 4 where
  opI u := ![-u 1, u 0, -u 3, u 2]
  opJ u := ![-u 2, u 3, u 0, -u 1]
  opI_add u v k := by fin_cases k <;> simp <;> ring
  opI_smul c u k := by fin_cases k <;> simp
  opJ_add u v k := by fin_cases k <;> simp <;> ring
  opJ_smul c u k := by fin_cases k <;> simp
  opI_sq u k := by fin_cases k <;> simp
  opJ_sq u k := by fin_cases k <;> simp
  opIJ_anti u k := by fin_cases k <;> simp


def isoOf (C : CommRingData) (half : C.R) (hhalf : C.mul half (C.add C.one C.one) = C.one) :
    QuatMat2Iso (adjOmegaRing C) :=
  letI := CR (adjOmegaRing C)
  letI := CR C
  let w : (adjOmegaRing C).R := (C.zero, C.one)
  let h : (adjOmegaRing C).R := (half, C.zero)
  have hw : w * w + w + 1 = 0 := by
    show (adjOmegaRing C).add ((adjOmegaRing C).add ((adjOmegaRing C).mul w w) w) (adjOmegaRing C).one
      = (adjOmegaRing C).zero
    have hadd : ∀ x y : C.R, C.add x y = x + y := fun _ _ => rfl
    have hmul : ∀ x y : C.R, C.mul x y = x * y := fun _ _ => rfl
    have hneg : ∀ x : C.R, C.neg x = -x := fun _ => rfl
    have h0 : C.zero = 0 := rfl
    have h1 : C.one = 1 := rfl
    simp only [adjOmegaRing, w, hadd, hmul, hneg, h0, h1, Prod.mk.injEq]
    constructor <;> ring
  have hh : (1 + 1) * h = 1 := by
    show (adjOmegaRing C).mul ((adjOmegaRing C).add (adjOmegaRing C).one (adjOmegaRing C).one) h
      = (adjOmegaRing C).one
    have hadd : ∀ x y : C.R, C.add x y = x + y := fun _ _ => rfl
    have hmul : ∀ x y : C.R, C.mul x y = x * y := fun _ _ => rfl
    have hneg : ∀ x : C.R, C.neg x = -x := fun _ => rfl
    have h0 : C.zero = 0 := rfl
    have h1 : C.one = 1 := rfl
    have hh' : half * (1 + 1) = 1 := hhalf
    simp only [adjOmegaRing, h, hadd, hmul, hneg, h0, h1, Prod.mk.injEq]
    constructor
    · linear_combination hh'
    · ring
  have hA : ∀ x y : (adjOmegaRing C).R, (adjOmegaRing C).add x y = x + y := fun _ _ => rfl
  have hM : ∀ x y : (adjOmegaRing C).R, (adjOmegaRing C).mul x y = x * y := fun _ _ => rfl
  have hN : ∀ x : (adjOmegaRing C).R, (adjOmegaRing C).neg x = -x := fun _ => rfl
  have hZ : (adjOmegaRing C).zero = 0 := rfl
  have hO : (adjOmegaRing C).one = 1 := rfl
  { toFun := fun q => ⟨q.q0 + q.q2 * (w + 1) - q.q3 * w, -q.q1 + q.q2 * w + q.q3 * (w + 1),
      q.q1 + q.q2 * w + q.q3 * (w + 1), q.q0 - q.q2 * (w + 1) + q.q3 * w⟩
    invFun := fun M => ⟨h * (M.a11 + M.a22), h * (M.a21 - M.a12),
      -((w + 1) * (h * (M.a11 - M.a22)) + w * (h * (M.a12 + M.a21))),
      w * (h * (M.a11 - M.a22)) - (w + 1) * (h * (M.a12 + M.a21))⟩
    left_inv := by
      rintro ⟨q0, q1, q2, q3⟩
      simp only [Quat.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination (q0) * hh
      · linear_combination (q1) * hh
      · linear_combination (-4*h*q2) * hw + (q2) * hh
      · linear_combination (-4*h*q3) * hw + (q3) * hh
    right_inv := by
      rintro ⟨m11, m12, m21, m22⟩
      simp only [Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination (-2*h*m11 + 2*h*m22) * hw + (m11) * hh
      · linear_combination (-2*h*m12 - 2*h*m21) * hw + (m12) * hh
      · linear_combination (-2*h*m12 - 2*h*m21) * hw + (m21) * hh
      · linear_combination (2*h*m11 - 2*h*m22) * hw + (m22) * hh
    map_one := by
      simp only [Quat.one, Mat2.one, hZ, hO, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    map_add := by
      rintro ⟨q0, q1, q2, q3⟩ ⟨r0, r1, r2, r3⟩
      simp only [Quat.add, Mat2.add, hA, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    map_mul := by
      rintro ⟨q0, q1, q2, q3⟩ ⟨r0, r1, r2, r3⟩
      simp only [Quat.mul, Mat2.mul, hA, hM, hN, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination (-2*q2*r2 - 2*q3*r3) * hw
      · linear_combination (-2*q2*r3 + 2*q3*r2) * hw
      · linear_combination (2*q2*r3 - 2*q3*r2) * hw
      · linear_combination (-2*q2*r2 - 2*q3*r3) * hw
    map_smul := by
      rintro c ⟨q0, q1, q2, q3⟩
      simp only [Quat.smul, Mat2.smul, hM, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring }

def homOf (C : CommRingData) (x y : C.R)
    (hxy : C.add (C.add (C.mul x x) (C.mul y y)) C.one = C.zero) : QuatZToMat2Hom C :=
  letI := CR C
  have hxy' : x * x + y * y + 1 = 0 := hxy
  have hA : ∀ x y : C.R, C.add x y = x + y := fun _ _ => rfl
  have hM : ∀ x y : C.R, C.mul x y = x * y := fun _ _ => rfl
  have hZ : C.zero = 0 := rfl
  have hO : C.one = 1 := rfl
  { toFun := fun q => ⟨(q.q0 : C.R) + (q.q2 : C.R) * x - (q.q3 : C.R) * y,
      -(q.q1 : C.R) + (q.q2 : C.R) * y + (q.q3 : C.R) * x,
      (q.q1 : C.R) + (q.q2 : C.R) * y + (q.q3 : C.R) * x,
      (q.q0 : C.R) - (q.q2 : C.R) * x + (q.q3 : C.R) * y⟩
    map_one := by
      simp only [Quat.one, Mat2.one, hZ, hO, Mat2.mk.injEq, intCommRing]
      push_cast
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    map_add := by
      rintro ⟨q0, q1, q2, q3⟩ ⟨r0, r1, r2, r3⟩
      change ℤ at q0 q1 q2 q3 r0 r1 r2 r3
      simp only [Quat.add, Mat2.add, hA, Mat2.mk.injEq, intCommRing]
      push_cast
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    map_mul := by
      rintro ⟨q0, q1, q2, q3⟩ ⟨r0, r1, r2, r3⟩
      change ℤ at q0 q1 q2 q3 r0 r1 r2 r3
      simp only [Quat.mul, Mat2.mul, hA, hM, Mat2.mk.injEq, intCommRing]
      push_cast
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination (-(r2 : C.R)*q2 - (q3 : C.R)*r3) * hxy'
      · linear_combination (-(q2 : C.R)*r3 + (q3 : C.R)*r2) * hxy'
      · linear_combination ((q2 : C.R)*r3 - (q3 : C.R)*r2) * hxy'
      · linear_combination (-(q2 : C.R)*r2 - (q3 : C.R)*r3) * hxy' }

theorem part5 (p : ℕ) (hp : IsOddPrime p) (hp0 : 0 < p) :
    (∃ x y : Nat, x < p ∧ y < p ∧ (x * x + y * y + 1) % p = 0) ∧
      Nonempty (QuatZToMat2Hom (zModCommRing p hp0)) := by
  have hprime : p.Prime := by
    rw [Nat.prime_def_lt']
    refine ⟨by have := hp.1; omega, ?_⟩
    intro m hm1 hm2 hd
    exact hp.2 m hm1 hm2 (Nat.mod_eq_zero_of_dvd hd)
  haveI : Fact p.Prime := ⟨hprime⟩
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  have hx : ∃ x y : Nat, x < p ∧ y < p ∧ (x * x + y * y + 1) % p = 0 := by
    refine ⟨a.val, b.val, ZMod.val_lt a, ZMod.val_lt b, ?_⟩
    apply Nat.mod_eq_zero_of_dvd
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    linear_combination hab
  refine ⟨hx, ?_⟩
  obtain ⟨x, y, hxp, hyp, hm⟩ := hx
  refine ⟨homOf (zModCommRing p hp0) ⟨x, hxp⟩ ⟨y, hyp⟩ ?_⟩
  apply Fin.ext
  show ((x * x % p + y * y % p) % p + 1 % p) % p = 0
  rw [← Nat.add_mod]
  rw [← hm]
  exact Nat.ModEq.add_right 1 (Nat.ModEq.add (Nat.mod_modEq _ _) (Nat.mod_modEq _ _))


theorem z2_eq_of_phi (x y : Z2) (h : ∀ n, phi n x = phi n y) : x = y := by
  apply z2_ext
  intro n
  have := h n
  unfold phi at this
  rw [ZMod.natCast_eq_natCast_iff'] at this
  rwa [Nat.mod_eq_of_lt (x.lt_pow n), Nat.mod_eq_of_lt (y.lt_pow n)] at this

theorem phi_one (n : ℕ) : phi n Z2.one = 1 := by
  simp only [phi, Z2.one, ZMod.natCast_mod, Nat.cast_one]

theorem q2_half : q2CommRing.mul (Quot.mk Q2Rel (Z2.one, 1))
    (q2CommRing.add q2CommRing.one q2CommRing.one) = q2CommRing.one := by
  apply Quot.sound
  show Z2.mul (Z2.ofNat (2 ^ 0)) (Z2.mul Z2.one (Z2.add (Z2.mul (Z2.ofNat (2 ^ 0)) Z2.one)
    (Z2.mul (Z2.ofNat (2 ^ 0)) Z2.one))) = Z2.mul (Z2.ofNat (2 ^ (1 + (0 + 0)))) Z2.one
  apply z2_eq_of_phi
  intro n
  simp only [phi_mul, phi_add, phi_ofNat, phi_one]
  push_cast
  ring

theorem rat_half : ratCommRing.mul ((1 : ℚ) / 2) (ratCommRing.add ratCommRing.one ratCommRing.one) =
    ratCommRing.one := by
  show (1 / 2 : ℚ) * (1 + 1) = 1
  norm_num

end OMA.X62158

theorem OMA.solution : type_of% @OMA.S_mo_62158.main := by
  refine ⟨⟨OMA.X62158.part1a, OMA.X62158.part1b, OMA.X62158.part1c, OMA.X62158.part1c _⟩,
    ⟨OMA.X62158.q2_aniso, OMA.X62158.part2b⟩,
    ⟨fun ⟨M⟩ => OMA.X62158.no_odd 1 rfl M, fun ⟨M⟩ => OMA.X62158.no_two M,
      fun ⟨M⟩ => OMA.X62158.no_odd 3 rfl M, ⟨OMA.X62158.quat4⟩⟩,
    ⟨⟨OMA.X62158.isoOf ratCommRing ((1 : ℚ) / 2) OMA.X62158.rat_half⟩,
      ⟨OMA.X62158.isoOf q2CommRing _ OMA.X62158.q2_half⟩⟩,
    fun p hp => OMA.X62158.part5 p hp _⟩

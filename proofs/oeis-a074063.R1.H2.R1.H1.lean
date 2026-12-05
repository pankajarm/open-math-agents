import OMAReductions.R_oeis_a074063_R1_H2_R1

/-!
The path is Bas van Dorst’s Puzzle 189 certificate
(https://github.com/basvandorst/praime/blob/main/writeup/data/189.txt).
The certificate checker below specializes the Lean proof by @hafidh561
(upstream PR #137358) to the 200-vertex base of @Alewawa’s reduction.
It checks the path directly against the factorial primality certificate.
-/

namespace A074063Certificate

def factorialBound : ℕ := 376126480979725789473555530142638166690581228426513876455907645298567695396574246336346215607001569345428223549846038269831484149033011998761391686067344749089888550536766341892437811900165386821230544431497043302092891450973270358548676314019194335263698042262901389134862665643734568425728178814046912396138238046021937976310131702712758439558786774399486053667208781408430908723694345214837386955995431035682537836486934885885422461852101646988198363358482517962908862697467470871582567453295120482304000000000000000000000000000000000000000000000000000000000000000000000

/-- Certificates only test coprimality with a fixed factorial, after handling smaller primes. -/
def primeCertificate (p : ℕ) : Prop :=
  2 ≤ p ∧ p ≤ 80089 ∧
    (if p ≤ 283 then p.Prime else p.gcd factorialBound = 1)

set_option maxRecDepth 10000 in
theorem factorial_eq : factorialBound = (283 : ℕ).factorial := by decide +kernel

theorem prime_of_certificate {p : ℕ} (h : primeCertificate p) : p.Prime := by
  rcases h with ⟨h2, hbound, h⟩
  by_cases hs : p ≤ 283
  · simpa only [if_pos hs] using h
  · rw [if_neg hs] at h
    have hlt : p.sqrt < 284 := Nat.sqrt_lt.mpr (by omega)
    have hroot : p.sqrt ≤ 283 := by omega
    refine Nat.prime_def_le_sqrt.mpr ⟨h2, fun d hd hds hdp => ?_⟩
    have hdF := Nat.dvd_factorial (show 0 < d by omega) (hds.trans hroot)
    rw [← factorial_eq] at hdF
    have hd1 := Nat.dvd_gcd hdp hdF
    rw [h] at hd1
    exact (by omega : d ≠ 1) (Nat.dvd_one.mp hd1)

def vertices : List ℕ → ℕ
  | [] => 0
  | a :: xs => 2 ^ a ||| vertices xs

theorem testBit_vertices (xs : List ℕ) (a : ℕ) :
    (vertices xs).testBit a = decide (a ∈ xs) := by
  induction xs with
  | nil => simp [vertices]
  | cons b xs ih =>
    simp [vertices, Nat.testBit_or, Nat.testBit_two_pow, ih, eq_comm]


private def adjacent (a b : ℕ) : Prop :=
  primeCertificate (a + 1 + (b + 1)) ∧ primeCertificate ((a + 1) ^ 2 + (b + 1) ^ 2)

def valid (n : ℕ) (xs : List ℕ) : Prop :=
  xs.length = n ∧ vertices xs = 2 ^ n - 1 ∧ (∀ x ∈ xs, x < n) ∧
    xs.IsChain adjacent

theorem arrangement {n : ℕ} {xs : List ℕ} (h : valid n xs) :
    OMA.S_oeis_a074063.Exists n := by
  rcases h with ⟨hlen, hvertices, hbound, hchain⟩
  subst n
  let f (i : Fin xs.length) : Fin xs.length :=
    ⟨xs.get i, hbound _ (List.get_mem xs i)⟩
  have hsurj : Function.Surjective f := by
    intro j
    have hm : j.val ∈ xs := by
      have hbit := testBit_vertices xs j.val
      rw [hvertices, Nat.testBit_two_pow_sub_one, decide_eq_true j.isLt] at hbit
      exact of_decide_eq_true hbit.symm
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    exact ⟨i, Fin.ext hi⟩
  refine ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj), ?_⟩
  intro i j hij
  have hj : i.val + 1 < xs.length := hij ▸ j.isLt
  have hc := List.isChain_iff_getElem.mp hchain i.val hj
  have heq : j = ⟨i.val + 1, hj⟩ := Fin.ext hij
  rw [heq]
  exact ⟨prime_of_certificate hc.1, prime_of_certificate hc.2⟩

/-- The zero-based order of vertices from the 200-vertex certificate. -/
private def path : List ℕ := [
  0, 125, 130, 35, 100, 65, 70, 179, 166, 71, 156, 149, 46, 61, 136, 41,
  96, 101, 6, 191, 76, 161, 106, 91, 16, 121, 146, 1, 176, 51, 36, 111,
  66, 21, 86, 141, 126, 11, 154, 113, 78, 83, 178, 193, 88, 143, 148, 23,
  198, 93, 168, 183, 108, 53, 118, 103, 128, 153, 18, 173, 138, 33, 158, 133,
  38, 43, 188, 163, 68, 13, 58, 119, 186, 69, 152, 87, 162, 117, 92, 37,
  142, 167, 102, 177, 72, 137, 172, 107, 82, 139, 190, 115, 94, 127, 104, 57,
  122, 67, 182, 27, 42, 59, 28, 73, 8, 3, 98, 9, 12, 197, 112, 199,
  196, 181, 56, 81, 54, 123, 14, 31, 116, 49, 62, 159, 120, 155, 180, 45,
  150, 185, 40, 89, 60, 105, 144, 131, 24, 77, 114, 63, 164, 171, 84, 195,
  74, 147, 44, 165, 90, 189, 48, 29, 192, 17, 22, 7, 34, 47, 132, 39,
  32, 79, 160, 175, 64, 97, 52, 157, 4, 95, 174, 5, 30, 135, 134, 15,
  194, 75, 20, 129, 50, 145, 110, 19, 2, 187, 124, 151, 184, 85, 10, 25,
  170, 55, 80, 99, 26, 109, 140, 169]

end A074063Certificate

open A074063Certificate in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a074063_R1_H2_R1.H1 := by
  apply arrangement (xs := path)
  unfold valid adjacent primeCertificate
  decide +kernel

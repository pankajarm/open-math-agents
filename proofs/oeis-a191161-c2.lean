import OMAStatements.S_oeis_a191161_c2
import Mathlib

/-!
Route.
* First conjunct: the earlier edition's proof now on the upstream default branch (@heitorefernandes, batch pull
  request 335170, merged 2027-01-01; it replaced the first proof by @caa1982, pull request 35302),
  reproduced with credit
  as `parent`.
* Second conjunct: each sequence is turned into an arithmetic function (value 0 at 0) and each
  defining recursion into an identity in the commutative ring of arithmetic functions over ℤ, with
  Z the constant function 1 (zeta) and 1 the Dirichlet unit: H Z + 1 = 2H (A074206), a Z + sigma =
  2a, c Z + id = 2c, g Z + (sigma - id) = 2g, D (2 id - sigma) = 1, id Z = sigma, phi Z = id,
  id * id = n tau(n), A007429 = sigma Z, A060640 = (n tau(n)) Z (from the product formula by
  multiplicativity), and for chains: the chains with largest element m number K(m) with
  K(m) = 1 + Sum_{d|m, d<m} K(d), and A253249 = K Z. Then a = sigma H, c = id H, g = (sigma - id) H,
  K = Z H, D id = H, and the identities are ring computations; identity 6 uses Z mu = 1.
-/

namespace OMA.P_oeis_a191161_c2

open OMA.S_oeis_a191161_c2 ArithmeticFunction Nat Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- The earlier edition's result (proof by @heitorefernandes, pull request 335170, reproduced). -/
theorem parent :∀ a B H e : ℕ → ℤ,
      (∀ n : ℕ, 1 ≤ n →
        a n = (ArithmeticFunction.sigma 1 n : ℤ) + ∑ d ∈ n.properDivisors, a d) →
      (B 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → B n = 1 + ∑ d ∈ n.properDivisors, B d) →
      (H 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → H n = ∑ d ∈ n.properDivisors, H d) →
      (e 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
        e n = -∑ d ∈ n.properDivisors,
          (2 * (Nat.totient (n / d) : ℤ) - ((n / d : ℕ) : ℤ)) * e d) →
      ∀ n : ℕ, 1 ≤ n →
        a n = ∑ d ∈ n.divisors, (d : ℤ) * B (n / d) ∧
        a n = ∑ d ∈ n.divisors, (ArithmeticFunction.sigma 1 d : ℤ) * H (n / d) ∧
        a n = ∑ d ∈ n.divisors, ((d : ℤ) * (d.divisors.card : ℤ)) * e (n / d) := by
  intro a B H e _ ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩
  let A (f : ℕ → ℤ) : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else f n, rfl⟩
  have m f g h p : A f * A g + A p = A h + A h ↔ ∀ n ≠ 0, ∑ d ∈ n.divisors, f d * g (n / d) + p n = 2 * h n := by
    simp only [ArithmeticFunction.ext_iff, ArithmeticFunction.add_apply, ArithmeticFunction.mul_apply]
    congr! with n
    rw [sum_divisorsAntidiagonal fun x y => A f x * A g y, sum_congr rfl fun d k => show _ = f d * g (n / d) by
      simp [A]
      grind [divisor_le k, pos_of_mem_divisors k]]
    cases n <;> simp [A, two_mul]
  have q {n} (h : n ≠ 0) (f : ℕ → ℤ) : ∑ d ∈ n.divisors, f d = f n + ∑ d ∈ n.properDivisors, f d := by
    simp [← cons_self_properDivisors h]
  let o n : ℤ := if n = 1 then 1 else 0
  let w n : ℤ := 2 * φ n - n
  let s n : ℤ := sigma 1 n
  let t (n : ℕ) : ℤ := n * #n.divisors
  have u : A o = 1 := by ext n; simp [A, o, one_apply]; grind
  have h1 := (m a 1 a s).2 fun n h => by
    simp [q h, s]
    grind
  have h2 := (m B 1 B 1).2 fun n h => by
    simp [q h]
    grind [properDivisors_one]
  have h3 := (m H 1 H o).2 fun n h => by
    simp [q h, o]
    grind [properDivisors_one]
  have h4 := (m e w o o).2 fun n h => by
    rw [q h]
    grind [properDivisors_one, Nat.div_self, totient_one]
  have h5 := (m w 1 (↑) s).2 (by
    simp [w, s, sigma_one_apply, ← mul_sum]
    norm_cast
    simp [sum_totient])
  have h6 := (m (↑) 1 s s).2 (by simp [s, sigma_one_apply, two_mul])
  have h7 := (m (↑) (↑) t t).2 fun n h => by
    rw [sum_eq_card_nsmul (b := (n : ℤ)) fun d k => mod_cast Nat.mul_div_cancel' (by simp_all)]
    simp [t]
    ring
  have := (m (↑) B a a).1
  have := (m s H a a).1
  have := (m t e a a).1
  grind

/-- A function on ℕ as an arithmetic function (value 0 at 0). -/
def Af (f : ℕ → ℤ) : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else f n, rfl⟩

theorem Af_apply (f : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) : Af f n = f n := by
  simp [Af, hn]

-- The translation lemma of the earlier edition's proof (@heitorefernandes), as a standalone lemma.
theorem Af_add (f g : ℕ → ℤ) : Af (fun n => f n + g n) = Af f + Af g := by
  ext n
  rw [ArithmeticFunction.add_apply]
  rcases eq_or_ne n 0 with rfl | h
  · simp
  · rw [Af_apply _ h, Af_apply _ h, Af_apply _ h]

theorem m_iff (f g h p : ℕ → ℤ) : Af f * Af g + Af p = Af h + Af h ↔
    ∀ n ≠ 0, ∑ d ∈ n.divisors, f d * g (n / d) + p n = 2 * h n := by
  simp only [ArithmeticFunction.ext_iff, ArithmeticFunction.add_apply,
    ArithmeticFunction.mul_apply]
  congr! with n
  rw [sum_divisorsAntidiagonal fun x y => Af f x * Af g y, sum_congr rfl fun d k => show _ = f d * g (n / d) by
    simp [Af]
    grind [divisor_le k, pos_of_mem_divisors k]]
  cases n <;> simp [Af, two_mul]

theorem q {n : ℕ} (h : n ≠ 0) (f : ℕ → ℤ) :
    ∑ d ∈ n.divisors, f d = f n + ∑ d ∈ n.properDivisors, f d := by
  simp [← cons_self_properDivisors h]

/-- The nonempty chains of divisors of m whose largest element is m. -/
def K (m : ℕ) : ℕ :=
  (m.divisors.powerset.filter fun S : Finset ℕ =>
    m ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x ∣ y ∨ y ∣ x).card

theorem count_nonempty (U : Finset ℕ) (hU0 : ∀ x ∈ U, 0 < x)
    (hU : ∀ x ∈ U, ∀ d, d ∣ x → d ∈ U) :
    (U.powerset.filter fun S : Finset ℕ =>
      S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, x ∣ y ∨ y ∣ x).card = ∑ m ∈ U, K m := by
  rw [card_eq_sum_card_fiberwise (f := fun S : Finset ℕ => if h : S.Nonempty then S.max' h else 0)
    (t := U)]
  · refine sum_congr rfl fun m hm => ?_
    unfold K
    refine card_bij (fun S _ => S) ?_ (fun _ _ _ _ h => h) ?_
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      obtain ⟨⟨hSU, hne, hch⟩, hmax⟩ := hS
      rw [dif_pos hne] at hmax
      have hmS : m ∈ S := hmax ▸ S.max'_mem hne
      refine ⟨fun x hx => ?_, hmS, hch⟩
      have hm0 : 0 < m := hU0 m (hSU hmS)
      rw [Nat.mem_divisors]
      refine ⟨?_, hm0.ne'⟩
      rcases hch x hx m hmS with h | h
      · exact h
      · have h1 : x ≤ m := hmax ▸ S.le_max' x hx
        have h2 : m ≤ x := Nat.le_of_dvd (hU0 x (hSU hx)) h
        rw [le_antisymm h1 h2]
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      obtain ⟨hSd, hmS, hch⟩ := hS
      refine ⟨S, ?_, rfl⟩
      simp only [mem_filter, mem_powerset]
      have hne : S.Nonempty := ⟨m, hmS⟩
      refine ⟨⟨fun x hx => hU m hm x (Nat.dvd_of_mem_divisors (hSd hx)), hne, hch⟩, ?_⟩
      rw [dif_pos hne]
      refine le_antisymm (S.max'_le hne _ fun x hx => ?_) (S.le_max' m hmS)
      exact Nat.divisor_le (hSd hx)
  · intro S hS
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
    obtain ⟨hSU, hne, -⟩ := hS
    show (if h : S.Nonempty then S.max' h else 0) ∈ (U : Set ℕ)
    rw [dif_pos hne, mem_coe]
    exact hSU (S.max'_mem hne)

theorem chains_eq (n : ℕ) (hn : n ≠ 0) : chains n = ∑ m ∈ n.divisors, K m :=
  count_nonempty _ (fun x hx => Nat.pos_of_mem_divisors hx)
    (fun x hx d hd => Nat.mem_divisors.2 ⟨hd.trans (Nat.dvd_of_mem_divisors hx), hn⟩)

theorem K_rec (m : ℕ) (hm : m ≠ 0) : K m = 1 + ∑ d ∈ m.properDivisors, K d := by
  have hpd := count_nonempty m.properDivisors (fun x hx => Nat.pos_of_mem_properDivisors hx)
    (fun x hx d hd => by
      rw [Nat.mem_properDivisors] at hx ⊢
      have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx.1 (Nat.pos_of_ne_zero hm) |>.trans_le le_rfl
      exact ⟨hd.trans hx.1, lt_of_le_of_lt (Nat.le_of_dvd hx0 hd) hx.2⟩)
  rw [← hpd]
  have hall : (m.properDivisors.powerset.filter fun S : Finset ℕ =>
        ∀ x ∈ S, ∀ y ∈ S, x ∣ y ∨ y ∣ x).card =
      1 + (m.properDivisors.powerset.filter fun S : Finset ℕ =>
        S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, x ∣ y ∨ y ∣ x).card := by
    have := card_filter_add_card_filter_not (s := m.properDivisors.powerset.filter
      fun S : Finset ℕ => ∀ x ∈ S, ∀ y ∈ S, x ∣ y ∨ y ∣ x) (p := fun S => S.Nonempty)
    rw [← this, filter_filter, filter_filter, add_comm]
    congr 1
    · rw [card_eq_one]
      refine ⟨∅, ?_⟩
      ext S
      simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
      constructor
      · rintro ⟨-, -, h⟩; exact h
      · rintro rfl; simp
    · congr 1; ext S; simp [and_comm]
  rw [← hall]
  unfold K
  refine card_bij (fun S _ => S.erase m) ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS ⊢
    obtain ⟨hSd, hmS, hch⟩ := hS
    refine ⟨fun x hx => ?_, fun x hx y hy => hch x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩
    rw [mem_erase] at hx
    rw [Nat.mem_properDivisors]
    have hxd := Nat.dvd_of_mem_divisors (hSd hx.2)
    exact ⟨hxd, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hxd) hx.1⟩
  · intro S hS T hT h
    simp only [mem_filter, mem_powerset] at hS hT
    rw [← insert_erase hS.2.1, ← insert_erase hT.2.1]
    exact congrArg (insert m) h
  · intro T hT
    simp only [mem_filter, mem_powerset] at hT
    obtain ⟨hTp, hch⟩ := hT
    have hmT : m ∉ T := fun h => by
      have := hTp h; rw [Nat.mem_properDivisors] at this; omega
    refine ⟨insert m T, ?_, erase_insert hmT⟩
    simp only [mem_filter, mem_powerset, mem_insert_self, true_and]
    refine ⟨insert_subset (Nat.mem_divisors_self m hm) fun x hx =>
      Nat.mem_divisors.2 ⟨(Nat.mem_properDivisors.1 (hTp hx)).1, hm⟩, ?_⟩
    intro x hx y hy
    rw [mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact Or.inl dvd_rfl
    · exact Or.inr (Nat.mem_properDivisors.1 (hTp hy)).1
    · exact Or.inl (Nat.mem_properDivisors.1 (hTp hx)).1
    · exact hch x hx y hy


theorem A060640_eq (n : ℕ) (hn : n ≠ 0) :
    A060640 n = ∑ d ∈ n.divisors, (d : ℤ) * (d.divisors.card : ℤ) := by
  let f : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (ArithmeticFunction.sigma 0)) * ArithmeticFunction.zeta
  have hf : f.IsMultiplicative :=
    (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta
  have happ : ∀ m, f m = ∑ d ∈ m.divisors, d * d.divisors.card := by
    intro m
    simp only [f, mul_zeta_apply, pmul_apply, id_apply, sigma_zero_apply]
  have hpp : ∀ p k, p.Prime → f (p ^ k) = ∑ i ∈ range (k + 1), (i + 1) * p ^ i := by
    intro p k hp
    rw [happ, Nat.divisors_prime_pow hp, sum_map]
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.Embedding.coeFn_mk]
    rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]
    ring
  have key : (f n : ℤ) = A060640 n := by
    rw [hf.multiplicative_factorization f hn, Nat.prod_factorization_eq_prod_primeFactors]
    unfold A060640
    push_cast
    refine prod_congr rfl fun p hp => ?_
    rw [hpp p _ (Nat.prime_of_mem_primeFactors hp)]
    push_cast
    rfl
  rw [← key, happ]
  push_cast
  rfl


theorem newpart : ∀ a H c g D : ℕ → ℤ,
      (∀ n : ℕ, 1 ≤ n →
        a n = (ArithmeticFunction.sigma 1 n : ℤ) + ∑ d ∈ n.properDivisors, a d) →
      (H 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → H n = ∑ d ∈ n.properDivisors, H d) →
      (c 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → c n = (n : ℤ) + ∑ d ∈ n.properDivisors, c d) →
      (∀ n : ℕ, 1 ≤ n → g n = ∑ d ∈ n.properDivisors, (g d + d)) →
      (D 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
        D n = -∑ d ∈ n.properDivisors,
          (2 * ((n / d : ℕ) : ℤ) - (ArithmeticFunction.sigma 1 (n / d) : ℤ)) * D d) →
      ∀ n : ℕ, 1 ≤ n →
        a n = c n + g n ∧
        a n = 2 * c n - n ∧
        a n = ∑ d ∈ n.divisors, c d ∧
        (a n : ℚ) = ∑ d ∈ n.divisors, (A007429 d : ℚ) *
          (((H (n / d) : ℚ) + (ArithmeticFunction.moebius (n / d) : ℚ)) / 2) ∧
        a n = ∑ d ∈ n.divisors, (Nat.totient d : ℤ) * (chains (n / d) : ℤ) ∧
        a n = ∑ d ∈ n.divisors, A060640 d * D (n / d) := by
  intro a H c g D ha ⟨hH1, hH⟩ ⟨hc1, hc⟩ hg ⟨hD1, hD⟩ n hn
  let o n : ℤ := if n = 1 then 1 else 0
  let s n : ℤ := sigma 1 n
  let i (n : ℕ) : ℤ := n
  let t (n : ℕ) : ℤ := n * #n.divisors
  let df (n : ℕ) : ℤ := 2 * (n : ℤ) - sigma 1 n
  let Kz (n : ℕ) : ℤ := K n
  let chz (n : ℕ) : ℤ := chains n
  let ph (n : ℕ) : ℤ := φ n
  let mu (n : ℕ) : ℤ := μ n
  let Z := Af 1
  have u : Af o = 1 := by ext n; simp [Af, o, one_apply]; grind
  have zero : Af 0 = 0 := by ext n; simp [Af]
  have Ea := (m_iff a 1 a s).2 fun n h => by
    have := ha n (by omega)
    simp [q h, s]
    grind
  have EH := (m_iff H 1 H o).2 fun n h => by
    simp [q h, o]
    grind [properDivisors_one]
  have EH' : Af H * Z + 1 = Af H + Af H := u ▸ EH
  have Ec := (m_iff c 1 c i).2 fun n h => by
    simp only [q h, i, Pi.one_apply, mul_one]
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · simp [hc1]
    · rw [hc n h2]; ring
  have hsp : ∀ n ≠ 0, ∑ d ∈ n.properDivisors, ((d : ℕ) : ℤ) = s n - n := by
    intro n h
    have := q h (fun d : ℕ => (d : ℤ))
    simp only [s, sigma_one_apply]
    push_cast
    linarith
  have Eg := (m_iff g 1 g (fun n => s n - i n)).2 fun n h => by
    have h1 := hg n (by omega)
    rw [sum_add_distrib, hsp n h] at h1
    simp only [q h, i, Pi.one_apply, mul_one]
    linarith
  have hsi : Af (fun n => s n - i n) + Af i = Af s := by
    rw [← Af_add]; congr 1; funext n; ring
  have Eg' : Af g * Af 1 + (Af s - Af i) = Af g + Af g := by linear_combination Eg - hsi
  have Es : Af i * Af 1 + Af s = Af s + Af s :=
    (m_iff (↑) 1 s s).2 (by simp [s, sigma_one_apply, two_mul])
  have Ephi := (m_iff ph 1 i i).2 fun n h => by
    simp only [ph, i, Pi.one_apply, mul_one]
    have := sum_totient n
    have h' : ∑ d ∈ n.divisors, (φ d : ℤ) = n := by exact_mod_cast this
    rw [h']; ring
  have df1 : df 1 = 1 := by simp [df]
  have ED := (m_iff D df o o).2 fun n h => by
    rw [q h (fun d => D d * df (n / d)), Nat.div_self (Nat.pos_of_ne_zero h), df1]
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · simp [hD1, o]
    · have hsw : ∑ d ∈ n.properDivisors, D d * df (n / d) =
          ∑ d ∈ n.properDivisors, (2 * ((n / d : ℕ) : ℤ) - (sigma 1 (n / d) : ℤ)) * D d :=
        sum_congr rfl fun d _ => by simp only [df]; ring
      rw [hsw, hD n h2]
      simp only [o, if_neg (show n ≠ 1 by omega)]
      ring
  rw [u] at ED
  have Edf : Af df + Af s = Af i + Af i := by
    rw [← Af_add, ← Af_add]; congr 1; funext n; simp only [df, s, i]; ring
  have Et : Af i * Af i + Af t = Af t + Af t := (m_iff (↑) (↑) t t).2 fun n h => by
    rw [sum_eq_card_nsmul (b := (n : ℤ)) fun d k => mod_cast Nat.mul_div_cancel' (by simp_all)]
    simp [t]
    ring
  have E60 := (m_iff t 1 A060640 A060640).2 fun n h => by
    simp only [t, Pi.one_apply, mul_one]
    rw [A060640_eq n h]; ring
  have E74 := (m_iff s 1 A007429 A007429).2 fun n h => by
    simp only [s, Pi.one_apply, mul_one, A007429]; ring
  have EK := (m_iff Kz 1 Kz 1).2 fun n h => by
    simp only [q h, Kz, Pi.one_apply, mul_one]
    rw [K_rec n h]; push_cast; ring
  have Ech := (m_iff Kz 1 chz chz).2 fun n h => by
    simp only [Kz, chz, Pi.one_apply, mul_one]
    rw [chains_eq n h]; push_cast; ring
  have hZ : Z = (ζ : ArithmeticFunction ℤ) := by
    ext n; simp only [Z, Af, ArithmeticFunction.coe_mk, natCoe_apply, zeta_apply]
    split_ifs <;> simp
  have hmu : Af mu = (μ : ArithmeticFunction ℤ) := by
    ext n; simp only [Af, ArithmeticFunction.coe_mk, intCoe_apply, mu]
    split_ifs with h0 <;> simp [h0]
  have Emu : Z * Af mu = 1 := by rw [hZ, hmu]; exact coe_zeta_mul_coe_moebius
  -- ring computations
  have aH : Af a = Af s * Af H := by linear_combination Af a * EH' - Af H * Ea
  have cH : Af c = Af i * Af H := by linear_combination Af c * EH' - Af H * Ec
  have gH : Af g = (Af s - Af i) * Af H := by linear_combination Af g * EH' - Af H * Eg'
  have ZH : Z * Af H = Af H + Af H - 1 := by linear_combination EH'
  have iZ : Af i * Z = Af s := by linear_combination Es
  have phZ : Af ph * Z = Af i := by linear_combination Ephi
  have KH : Af Kz = Z * Af H := by linear_combination Af Kz * EH' - Af H * EK
  have chK : Af chz = Af Kz * Z := by linear_combination -Ech
  have t_eq : Af i * Af i = Af t := by linear_combination Et
  have e60 : Af A060640 = Af t * Z := by linear_combination -E60
  have e74 : Af A007429 = Af s * Z := by linear_combination -E74
  have dfEq : Af df = Af i + Af i - Af s := by linear_combination Edf
  rw [dfEq] at ED
  have DiH : Af D * Af i = Af H := by
    linear_combination (Af D * Af i) * EH' + Af H * ED - (Af H * Af D) * iZ
  have G1 : Af a = Af c + Af g := by rw [aH, cH, gH]; ring
  have G2 : Af a + Af i = Af c + Af c := by rw [aH, cH, ← iZ]; linear_combination Af i * ZH
  have G3 : Af c * Z + Af a = Af a + Af a := by rw [aH, cH, ← iZ]; ring
  have G6 : Af A007429 * Af (fun n => H n + mu n) + Af 0 = Af a + Af a := by
    have hsum : Af (fun n => H n + mu n) = Af H + Af mu := Af_add H mu
    rw [hsum, zero, e74, aH]
    linear_combination Af s * ZH + Af s * Emu
  have G7 : Af ph * Af chz + Af a = Af a + Af a := by
    rw [chK, KH, aH]
    linear_combination (Af H * Z) * phZ + Af H * iZ
  have G9 : Af A060640 * Af D + Af a = Af a + Af a := by
    rw [e60, ← t_eq, aH]
    linear_combination (Af i * Z) * DiH + Af H * iZ
  have hn0 : n ≠ 0 := by omega
  have ev : ∀ {F G : ArithmeticFunction ℤ}, F = G → F n = G n := fun h => by rw [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := ev G1
    rw [ArithmeticFunction.add_apply, Af_apply _ hn0, Af_apply _ hn0, Af_apply _ hn0] at this
    exact this
  · have := ev G2
    rw [ArithmeticFunction.add_apply, ArithmeticFunction.add_apply, Af_apply _ hn0,
      Af_apply _ hn0, Af_apply _ hn0] at this
    simp only [i] at this
    linarith
  · have := (m_iff c 1 a a).1 G3 n hn0
    simp only [Pi.one_apply, mul_one] at this
    linarith
  · have h6 := (m_iff A007429 (fun n => H n + mu n) a 0).1 G6 n hn0
    simp only [Pi.zero_apply, add_zero, mu] at h6
    have h6' : (2 * a n : ℚ) = ∑ d ∈ n.divisors, (A007429 d : ℚ) *
        ((H (n / d) : ℚ) + (μ (n / d) : ℚ)) := by exact_mod_cast h6.symm
    rw [show ∑ d ∈ n.divisors, (A007429 d : ℚ) *
        (((H (n / d) : ℚ) + (μ (n / d) : ℚ)) / 2) = (∑ d ∈ n.divisors, (A007429 d : ℚ) *
        ((H (n / d) : ℚ) + (μ (n / d) : ℚ))) / 2 by rw [sum_div]; congr 1; ext; ring]
    linarith
  · have := (m_iff ph chz a a).1 G7 n hn0
    simp only [ph, chz] at this
    linarith
  · have := (m_iff A060640 D a a).1 G9 n hn0
    linarith

end OMA.P_oeis_a191161_c2

open OMA.P_oeis_a191161_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a191161_c2.main :=
  ⟨parent, newpart⟩

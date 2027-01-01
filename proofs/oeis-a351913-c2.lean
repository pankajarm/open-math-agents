import OMAStatements.S_oeis_a351913_c2
import Mathlib

/-
Parent part (namespace A351913Proof and the theorem Lane2A351913.parent_thm): copied from the
parent proof proofs/oeis-a351913.lean now on the upstream default branch (git blob
ef47efa6a3d21e22945bf8e9450080f330cf1142), filed by @keeperxy in PR 250643, which edited the proof
of @Kiyan1929 (PR 108844, blob 070e8424). Changes: the statement
namespace is the _c2 one, the final theorem is renamed, the private keyword is dropped, and the
two options that raised the recursion and heartbeat limits of blocks_verified are removed: its
45 decide +kernel checks are split into the lemmas blk0 to blk44. Schott's formula (namespace Lane2A351913) is new.
-/

namespace A351913Proof

def weight (p : ℕ) : ℕ :=
  if p = 2 then 41 else if p = 3 then 10 else if p = 5 then 4 else
  if p = 7 then 3 else if p = 11 then 2 else if p = 13 then 2 else 1

theorem grow (p c : ℕ) (hp : 2 ≤ p)
    (base : ∀ i : Fin 6, (i.val + 1)^4 ≤ c * p^i.val) :
    ∀ e : ℕ, (e + 1)^4 ≤ c * p^e := by
  intro e
  induction e with
  | zero => exact base 0
  | succ e ih =>
    by_cases h : e + 1 < 6
    · exact base ⟨_, h⟩
    · obtain ⟨j, rfl⟩ : ∃ j, e = 5 + j := ⟨e-5, by omega⟩
      have step : (5+j+1+1)^4 ≤ 2*(5+j+1)^4 := by ring_nf; omega
      calc
        _ ≤ 2*(5+j+1)^4 := step
        _ ≤ p*(c*p^(5+j)) := Nat.mul_le_mul hp ih
        _ = _ := by rw [pow_succ]; ring

theorem prime_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (e+1)^4 ≤ weight p * p^e := by
  by_cases h : 16 ≤ p
  · have hw : weight p = 1 := by unfold weight; split_ifs <;> omega
    rw [hw]
    exact (grow 16 1 (by decide) (by decide) e).trans
      (Nat.mul_le_mul_left 1 (Nat.pow_le_pow_left h _))
  · have hlt : p ≤ 15 := by omega
    interval_cases p <;> first | exact False.elim ((by decide : ¬ Nat.Prime _) hp) | skip
    all_goals exact grow _ _ (by decide) (by decide) e

def small : Finset ℕ := {2,3,5,7,11,13}

theorem product_weight (s : Finset ℕ) : s.prod weight ≤ 19680 := by
  have hr : (s ∩ small).prod weight = s.prod weight := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hx
    have h : p ∉ small := fun hh => hx (Finset.mem_inter.mpr ⟨hp,hh⟩)
    simp [small] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    simp [weight, h1, h2, h3, h4, h5, h6]
  rw [← hr]
  calc
    _ ≤ small.prod weight := by
      apply Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right
      intro p _ _
      unfold weight
      split_ifs <;> decide
    _ = 19680 := by decide

theorem divisor_bound {k : ℕ} (hk : k ≠ 0) :
    k.divisors.card^4 ≤ 19680*k := by
  rw [Nat.card_divisors hk, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ k.primeFactors, weight p * p^(k.factorization p) := by
      apply Finset.prod_le_prod
      · intros; positivity
      · intro p hp
        exact prime_bound (Nat.prime_of_mem_primeFactors hp) _
    _ = k.primeFactors.prod weight * k := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hk]
    _ ≤ _ := Nat.mul_le_mul_right k (product_weight _)

theorem candidates {t d k : ℕ} (ht : 0 < t) (hd : 0 < d) (hk : 0 < k) (hdk : d ≤ k)
    (hnum : ((1 : ℚ)/d - 1/k).num = (t : ℤ)) :
    ∃ h : ℕ, h ∣ d*d ∧ k = d+t*h ∧ Nat.Coprime t (d*k/h) := by
  let q : ℚ := 1/(d : ℚ) - 1/(k : ℚ)
  change q.num = (t : ℤ) at hnum
  have hq : (t : ℚ)/(q.den : ℚ) = 1/(d : ℚ) - 1/(k : ℚ) := by
    calc
      _ = (q.num : ℚ)/q.den := by rw [hnum]; norm_num
      _ = q := Rat.num_div_den _
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hdc : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hkc : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have he : (t : ℚ)*((d : ℚ)*k) = ((k-d : ℕ) : ℚ)*q.den := by
    rw [Nat.cast_sub hdk]
    field_simp [hden,hdc,hkc] at hq
    linarith only [hq]
  have eqn : t*(d*k) = (k-d)*q.den := by exact_mod_cast he
  have cop : Nat.Coprime t q.den := by
    have h := q.reduced
    grind
  have dvd : t ∣ k-d := cop.dvd_of_dvd_mul_right ⟨d*k, eqn.symm⟩
  obtain ⟨h, hdiff⟩ := dvd
  have hform : k = d+t*h := by omega
  rw [hdiff, Nat.mul_assoc] at eqn
  have prod : d*k = h*q.den := Nat.eq_of_mul_eq_mul_left ht eqn
  have hpos : 0 < h := by nlinarith
  have hdvd : h ∣ d*d := by
    have htotal : h ∣ d*k := ⟨_,prod⟩
    rw [hform, Nat.mul_add] at htotal
    exact (Nat.dvd_add_iff_left (show h ∣ d*(t*h) by
      exact dvd_mul_of_dvd_right (dvd_mul_left h t) d)).mpr htotal
  refine ⟨h,hdvd,hform,?_⟩
  rwa [prod, Nat.mul_div_cancel_left _ hpos]

-- Trial division uses an explicit recursion bound so the kernel can evaluate it.
def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | f+1, j => if n < j*j then n else if n % j = 0 then j else trial n f (j+2)

theorem trial_spec (n f j : ℕ) (bound : n < (j+2*f)^2) :
    trial n f j = Nat.minFacAux n j := by
  induction f generalizing j with
  | zero =>
    have hj : n < j*j := by grind
    rw [trial,Nat.minFacAux]; simp [hj]
  | succ f ih =>
    rw [trial,Nat.minFacAux]
    by_cases hj : n < j*j
    · simp [hj]
    by_cases hd : j ∣ n
    · simp [hj, hd, Nat.mod_eq_zero_of_dvd hd]
    · have hm : n % j ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hd
      simp only [hj,hd,hm,if_false]
      apply ih
      convert bound using 1; ring

def trialFuel (n : ℕ) : ℕ :=
  if n < 100 then 5 else if n < 10000 then 50 else if n < 1000000 then 500 else
  if n < 100000000 then 5000 else 10000

theorem trialFuel_bound {n : ℕ} (hn : n < 2^28) : n < (3+2*trialFuel n)^2 := by
  unfold trialFuel
  split_ifs <;> omega

def factorList : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _+1, 0 => []
  | _+1, 1 => []
  | f+1, k+2 =>
    let n := k+2
    let p := if n % 2 = 0 then 2 else trial n (trialFuel n) 3
    p :: factorList f (n / p)

theorem factorList_spec (f n : ℕ) (hf : f ≤ 28) (hn : n < 2^f) :
    factorList f n = n.primeFactorsList := by
  induction f generalizing n with
  | zero =>
    have hz : n = 0 := by simpa using hn
    simp [hz,factorList]
  | succ f ih =>
    match n with
    | 0 => simp [factorList]
    | 1 => simp [factorList]
    | k+2 =>
      have smallN : k+2 < 2^28 := hn.trans_le (Nat.pow_le_pow_right (by decide) hf)
      have hm : (if (k+2)%2 = 0 then 2 else trial (k+2) (trialFuel (k+2)) 3) = (k+2).minFac := by
        have hb := trialFuel_bound smallN
        simp only [Nat.minFac, Nat.dvd_iff_mod_eq_zero, trial_spec _ _ _ hb]
      rw [factorList, Nat.primeFactorsList, hm]
      congr 1
      apply ih ((k+2)/(k+2).minFac) (by omega)
      apply (Nat.div_lt_iff_lt_mul (Nat.minFac_pos _)).2
      have hp : 2 ≤ (k+2).minFac := Nat.minFac_prime (by omega) |>.two_le
      have hx : k+2 < 2^f*2 := by omega
      exact hx.trans_le (Nat.mul_le_mul_left _ hp)

def fastTau (k : ℕ) : ℕ :=
  let l := factorList 28 k
  l.toFinset.prod fun p => l.count p + 1

theorem fastTau_spec {k : ℕ} (hk : 0 < k) (hb : k < 2^28) :
    fastTau k = k.divisors.card := by
  rw [fastTau, factorList_spec _ _ (by decide) hb, Nat.card_divisors hk.ne']
  simp only [Nat.primeFactorsList_count_eq]
  rfl

def admissible (d h : ℕ) : Bool :=
  let k := d + 102*h
  decide (d^4 ≤ 19680*k) && Nat.gcd 102 (d*k/h) == 1 && fastTau k == d


-- Generate the divisors of a product of prime powers by choosing each exponent.
def expand (e : ℕ → ℕ) : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let rest := expand e ps
    (List.range (e p+1)).flatMap fun i => rest.map fun v => p^i*v

theorem mem_expand (e : ℕ → ℕ) (ps : List ℕ)
    (pr : ∀ p ∈ ps, Nat.Prime p) {h : ℕ}
    (hh : h ∣ (ps.map fun p => p^(e p)).prod) : h ∈ expand e ps := by
  induction ps generalizing h with
  | nil =>
    simpa [expand] using (Nat.dvd_one.mp (by simpa using hh))
  | cons p ps ih =>
    simp only [List.map_cons,List.prod_cons] at hh
    obtain ⟨a,b,ha,hb,hab⟩ := exists_dvd_and_dvd_of_dvd_mul hh
    have hp := pr p (by simp)
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
    have hb' := ih (fun q hq => pr q (by simp [hq])) hb
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b, hb', hab.symm⟩⟩

def row (d : ℕ) : Bool :=
  let l := factorList 28 d
  (expand (fun p => l.count p * 2) l.dedup).all fun h => !admissible d h

theorem row_excludes {d h : ℕ} (hd : 0 < d) (hl : d ≤ 1423) (hh : h ∣ d*d)
    (hr : row d = true) : admissible d h = false := by
  have hf : factorList 28 d = d.primeFactorsList := factorList_spec _ _ (by decide) (by omega)
  have heq : (d.primeFactorsList.dedup.map (fun p => p^(d.primeFactorsList.count p*2))).prod =
      d*d := by
    rw [← List.prod_toFinset _ (List.nodup_dedup _)]
    have hs : d.primeFactorsList.dedup.toFinset = d.primeFactors := by aesop
    rw [hs]
    simp only [Nat.primeFactorsList_count_eq,pow_mul]
    rw [Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization hd.ne', pow_two]
  rw [row, hf] at hr
  have hm := mem_expand (fun p => d.primeFactorsList.count p*2) d.primeFactorsList.dedup
    (fun p hp => Nat.prime_of_mem_primeFactorsList (List.mem_dedup.mp hp)) (heq.symm ▸ hh)
  simpa using List.all_eq_true.mp hr h hm
/-- For any positive reduced numerator t, the divisor count must satisfy this bound. -/
theorem square_bound {t k d h : ℕ} (hd : 0 < d) (hh : h ∣ d*d)
    (hf : k = d+t*h) (hτ : d^4 ≤ 19680*k) : d^2 ≤ 19680*(t+1) := by
  have hle : h ≤ d*d := Nat.le_of_dvd (Nat.mul_pos hd hd) hh
  have dd : d ≤ d*d := by aesop
  have kt : k ≤ (t+1)*d^2 := by nlinarith
  have bound : d^2*d^2 ≤ (19680*(t+1))*d^2 := by grind
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

def block (b : ℕ) : Bool :=
  (List.range 32).all fun i => row (32*b+i)

theorem blk0 : block 0 = true := by decide +kernel

theorem blk1 : block 1 = true := by decide +kernel

theorem blk2 : block 2 = true := by decide +kernel

theorem blk3 : block 3 = true := by decide +kernel

theorem blk4 : block 4 = true := by decide +kernel

theorem blk5 : block 5 = true := by decide +kernel

theorem blk6 : block 6 = true := by decide +kernel

theorem blk7 : block 7 = true := by decide +kernel

theorem blk8 : block 8 = true := by decide +kernel

theorem blk9 : block 9 = true := by decide +kernel

theorem blk10 : block 10 = true := by decide +kernel

theorem blk11 : block 11 = true := by decide +kernel

theorem blk12 : block 12 = true := by decide +kernel

theorem blk13 : block 13 = true := by decide +kernel

theorem blk14 : block 14 = true := by decide +kernel

theorem blk15 : block 15 = true := by decide +kernel

theorem blk16 : block 16 = true := by decide +kernel

theorem blk17 : block 17 = true := by decide +kernel

theorem blk18 : block 18 = true := by decide +kernel

theorem blk19 : block 19 = true := by decide +kernel

theorem blk20 : block 20 = true := by decide +kernel

theorem blk21 : block 21 = true := by decide +kernel

theorem blk22 : block 22 = true := by decide +kernel

theorem blk23 : block 23 = true := by decide +kernel

theorem blk24 : block 24 = true := by decide +kernel

theorem blk25 : block 25 = true := by decide +kernel

theorem blk26 : block 26 = true := by decide +kernel

theorem blk27 : block 27 = true := by decide +kernel

theorem blk28 : block 28 = true := by decide +kernel

theorem blk29 : block 29 = true := by decide +kernel

theorem blk30 : block 30 = true := by decide +kernel

theorem blk31 : block 31 = true := by decide +kernel

theorem blk32 : block 32 = true := by decide +kernel

theorem blk33 : block 33 = true := by decide +kernel

theorem blk34 : block 34 = true := by decide +kernel

theorem blk35 : block 35 = true := by decide +kernel

theorem blk36 : block 36 = true := by decide +kernel

theorem blk37 : block 37 = true := by decide +kernel

theorem blk38 : block 38 = true := by decide +kernel

theorem blk39 : block 39 = true := by decide +kernel

theorem blk40 : block 40 = true := by decide +kernel

theorem blk41 : block 41 = true := by decide +kernel

theorem blk42 : block 42 = true := by decide +kernel

theorem blk43 : block 43 = true := by decide +kernel

theorem blk44 : block 44 = true := by decide +kernel

theorem blocks_verified (b : Fin 45) : block b.val = true := by
  obtain ⟨b, hb⟩ := b
  interval_cases b
  · exact blk0
  · exact blk1
  · exact blk2
  · exact blk3
  · exact blk4
  · exact blk5
  · exact blk6
  · exact blk7
  · exact blk8
  · exact blk9
  · exact blk10
  · exact blk11
  · exact blk12
  · exact blk13
  · exact blk14
  · exact blk15
  · exact blk16
  · exact blk17
  · exact blk18
  · exact blk19
  · exact blk20
  · exact blk21
  · exact blk22
  · exact blk23
  · exact blk24
  · exact blk25
  · exact blk26
  · exact blk27
  · exact blk28
  · exact blk29
  · exact blk30
  · exact blk31
  · exact blk32
  · exact blk33
  · exact blk34
  · exact blk35
  · exact blk36
  · exact blk37
  · exact blk38
  · exact blk39
  · exact blk40
  · exact blk41
  · exact blk42
  · exact blk43
  · exact blk44

theorem checked_row (d : ℕ) (hd : d ≤ 1423) : row d = true := by
  have hb := blocks_verified ⟨d/32, by omega⟩
  have h := List.all_eq_true.mp hb (d%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change row (32*(d/32)+d%32) = true at h
  rwa [Nat.div_add_mod] at h
end A351913Proof

theorem Lane2A351913.parent_thm : ∀ k : ℕ, 1 ≤ k → OMA.S_oeis_a351913_c2.num k ≠ 102 := by
  intro k hk hnum
  let d := k.divisors.card
  have hd : 0 < d := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (by omega)⟩
  obtain ⟨h,hh,hform,hcop⟩ := A351913Proof.candidates (t := 102) (by decide) hd hk (Nat.card_divisors_le_self k) hnum
  have hτ : d^4 ≤ 19680*k := A351913Proof.divisor_bound (by omega)
  have hsq := A351913Proof.square_bound hd hh hform hτ
  have hdlim : d ≤ 1423 := by nlinarith
  have hmax : d*d ≤ 1423*1423 := Nat.mul_le_mul hdlim hdlim
  have hkbound : k < 2^28 := by
    have := Nat.le_of_dvd (Nat.mul_pos hd hd) hh
    omega
  have he := A351913Proof.fastTau_spec hk hkbound
  have yes : A351913Proof.admissible d h = true := by
    simp only [A351913Proof.admissible, ← hform, he, hcop.gcd_eq_one, hτ, decide_true]
    simp [d]
  have rowOK := A351913Proof.checked_row d hdlim
  have no := A351913Proof.row_excludes hd hdlim hh rowOK
  simp [yes] at no

namespace Lane2A351913

open OMA.S_oeis_a351913_c2

lemma num_eq (k : ℕ) (hk : 1 ≤ k) :
    num k = (Rat.divInt ((k : ℤ) - (k.divisors.card : ℤ)) ((k : ℤ) * (k.divisors.card : ℤ))).num := by
  have hd : 0 < k.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  unfold num
  congr 1
  rw [← Rat.intCast_div_eq_divInt]
  push_cast
  field_simp

lemma num_dvd' (k : ℕ) (hk : 1 ≤ k) : num k ∣ (k : ℤ) - (k.divisors.card : ℤ) := by
  have hd : 0 < k.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  rw [num_eq k hk]
  exact Rat.num_dvd _ (by positivity)

lemma num_zero_of (k : ℕ) (hk : 1 ≤ k) (h : (k : ℤ) - (k.divisors.card : ℤ) = 0) : num k = 0 := by
  rw [num_eq k hk, h]; simp

lemma two_le_card (k : ℕ) (hk : 2 ≤ k) : 2 ≤ k.divisors.card := by
  have hs : ({1, k} : Finset ℕ) ⊆ k.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp <;> omega
  have := Finset.card_le_card hs
  rw [Finset.card_pair (by omega)] at this
  exact this

lemma prime_of_card (k : ℕ) (hk : 2 ≤ k) (hc : k.divisors.card ≤ 2) : k.Prime := by
  rw [Nat.prime_def_lt]
  refine ⟨hk, fun m hm hmk => ?_⟩
  by_contra h1
  have hm0 : m ≠ 0 := by rintro rfl; simp at hmk; omega
  have hs : ({1, m, k} : Finset ℕ) ⊆ k.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hmk] <;> omega
  have := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)] at this
  omega

lemma num_prime (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) : num p = (p : ℤ) - 2 := by
  have hc : p.divisors.card = 2 := by rw [Nat.Prime.divisors hp]; exact Finset.card_pair hp.one_lt.ne
  rw [num_eq p (by omega), hc,
    show ((p : ℤ) - ((2 : ℕ) : ℤ)) = ((p - 2 : ℕ) : ℤ) by push_cast [Nat.cast_sub (by omega : 2 ≤ p)]; ring,
    show ((p : ℤ) * ((2 : ℕ) : ℤ)) = ((p * 2 : ℕ) : ℤ) by push_cast; ring,
    ← Rat.intCast_div_eq_divInt, Rat.num_div_eq_of_coprime (by positivity)]
  · push_cast [Nat.cast_sub (by omega : 2 ≤ p)]; ring
  simp only [Int.natAbs_natCast]
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · rw [Nat.coprime_two_right]
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · obtain ⟨j, hj⟩ := h
      exact ⟨j - 1, by omega⟩

theorem schott (n : ℕ) (hn : 0 < n) :
    IsLeast {k : ℕ | 1 ≤ k ∧ num k = (n : ℤ)} (n + 2) ↔ (n + 2).Prime := by
  constructor
  · rintro ⟨⟨_, h2⟩, _⟩
    apply prime_of_card _ (by omega)
    have hdv := num_dvd' (n + 2) (by omega)
    rw [h2] at hdv
    have hne : ((n + 2 : ℕ) : ℤ) - ((n + 2).divisors.card : ℤ) ≠ 0 := by
      intro h0
      have := num_zero_of (n + 2) (by omega) h0
      omega
    have hle := Nat.card_divisors_le_self (n + 2)
    have hpos : 0 < ((n + 2 : ℕ) : ℤ) - ((n + 2).divisors.card : ℤ) := by
      have : ((n + 2).divisors.card : ℤ) ≤ ((n + 2 : ℕ) : ℤ) := by exact_mod_cast hle
      omega
    have := Int.le_of_dvd hpos hdv
    push_cast at this
    omega
  · intro hp
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · rw [num_prime _ hp (by omega)]; push_cast; ring
    · rintro k ⟨hk1, hk2⟩
      by_contra hlt
      push Not at hlt
      have hdv := num_dvd' k hk1
      rw [hk2] at hdv
      have hle := Nat.card_divisors_le_self k
      have hne : (k : ℤ) - (k.divisors.card : ℤ) ≠ 0 := by
        intro h0
        have := num_zero_of k hk1 h0
        omega
      have hpos : 0 < (k : ℤ) - (k.divisors.card : ℤ) := by
        have : (k.divisors.card : ℤ) ≤ (k : ℤ) := by exact_mod_cast hle
        omega
      have := Int.le_of_dvd hpos hdv
      rcases Nat.lt_or_ge k 2 with h | h
      · have : k = 1 := by omega
        subst this
        simp at this
        omega
      · have := two_le_card k h
        omega

end Lane2A351913

theorem OMA.solution : type_of% @OMA.S_oeis_a351913_c2.main :=
  ⟨Lane2A351913.schott, Lane2A351913.parent_thm⟩

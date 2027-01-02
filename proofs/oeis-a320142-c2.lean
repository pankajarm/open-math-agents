import OMAStatements.S_oeis_a320142_c2

/-!
# Proof of `oeis-a320142-c2`

- Part 1 (`odd_eq_even_add_middle`, `conj1`): Proves the exact identity
  `((consecutiveLengths k).filter Odd).card = ((consecutiveLengths k).filter Even).card + (middleDivisors k).card`
  for all `k ≥ 1`, yielding Conjecture 1 verbatim; adapted from the parent proofs of `oeis-a320142`
  by `@yhay81` (PR 53333), `@LordMike` (PR 139380), and `@cenyejinxi` (PR 434267 on main).
- Part 2 (`srsLegWidth_eq_divisors`, `srsDiagWidth_eq_middle`, `conj2`): Proves Peter Munn's and
  Hartmut F. W. Hoft's A249223 leg-width formula
  `srsLegWidth k m = |{d ∣ k | m / 2 < d ≤ m}|` by induction on `m` for `1 ≤ m ≤ srsRowLen k`,
  and matches `a237048` terms on `1 ≤ i ≤ srsRowLen k` bijectively with `consecutiveLengths k`
  (split by parity), yielding `srsDiagWidth k = ((middleDivisors k).card : ℤ)` and Conjecture 2.

Credit: `@pankajarm`; extending `oeis-a320142` by `@yhay81` (statement PR 53325, first proof
PR 53333), `@LordMike` (shortening PR 139380), and `@cenyejinxi` (latest shortening PR 434267
on main).
-/

namespace A320142C2

open Finset OMA.S_oeis_a320142_c2

private lemma mem_consecutiveLengths_iff {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    m ∈ consecutiveLengths n ↔ m ∣ 2 * n ∧ m ^ 2 < 2 * n ∧ (m ∣ n → Odd m) := by
  have S : ∀ a k, (∑ i ∈ range k, (a + i)) * 2 + k = k * (2 * a + k) := fun a k => by
    rw [sum_add_distrib, add_mul, sum_range_id_mul_two]
    cases k <;> simp
    ring
  simp only [consecutiveLengths, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hm, -⟩, a, ⟨ha, -⟩, e⟩
    have e2 : 2 * n = m * (2 * a + m - 1) := by
      rw [Nat.mul_sub_one, ← S, e]
      omega
    refine ⟨⟨_, e2⟩, ?_, fun ⟨k, hk⟩ => ?_⟩
    · rw [e2, sq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hm
    · have : 2 * a + m - 1 = 2 * k :=
        Nat.eq_of_mul_eq_mul_left hm (by rw [← e2, hk]; ring)
      exact Nat.odd_iff.2 (by omega)
  · rintro ⟨⟨c, e⟩, hlt, hp⟩
    have h0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have : m < c := Nat.lt_of_mul_lt_mul_left (a := m) (by rwa [← e, ← sq])
    obtain ⟨k, hk⟩ : Odd (m + c) := by
      rcases Nat.even_or_odd c with ⟨r, rfl⟩ | h
      · exact (hp ⟨r, by linarith⟩).add_even ⟨r, rfl⟩
      · exact ((Nat.even_mul.1 (e ▸ even_two_mul n)).resolve_right
          (Nat.not_even_iff_odd.2 h)).add_odd h
    have := S (k + 1 - m) m
    rw [show 2 * (k + 1 - m) + m = c + 1 by omega, mul_add_one, ← e] at this
    have : m * 2 ≤ 2 * n := e ▸ Nat.mul_le_mul_left m (by omega : 2 ≤ c)
    have : c ≤ 2 * n := e ▸ Nat.le_mul_of_pos_left c h0
    exact ⟨⟨h0, by omega⟩, k + 1 - m, by omega, by omega⟩

private lemma odd_eq_even_add_middle (n : ℕ) (hn : 1 ≤ n) :
    ((consecutiveLengths n).filter (fun m => Odd m)).card =
      ((consecutiveLengths n).filter (fun m => Even m)).card + (middleDivisors n).card := by
  have n0 : n ≠ 0 := by omega
  have len := mem_consecutiveLengths_iff hn
  have h1 : (n.divisors.filter (· ^ 2 < 2 * n)).card =
      (middleDivisors n).card + (n.divisors.filter (2 * · ^ 2 < n)).card := by
    rw [← card_union_of_disjoint, middleDivisors, ← filter_or]
    · exact congrArg card (filter_congr fun d _ => by omega)
    · exact disjoint_filter.2 fun d _ _ => by omega
  have h2 :
      (n.divisors.filter (2 * · ^ 2 < n)).image (2 * ·) ∪
          (consecutiveLengths n).filter (fun m => Odd m) =
        n.divisors.filter (· ^ 2 < 2 * n) ∪
          (consecutiveLengths n).filter (fun m => Even m) := by
    ext m
    simp only [mem_union, mem_image, mem_filter, Nat.mem_divisors, len]
    obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' m
    · have : (2 * c) ^ 2 < 2 * n ↔ 2 * c ^ 2 < n := by rw [mul_pow]; omega
      have : 2 * c ∣ n → c ∣ n := dvd_of_mul_left_dvd
      simp [mul_dvd_mul_iff_left, parity_simps, *]
      tauto
    · have : 2 * c + 1 ∣ 2 * n ↔ 2 * c + 1 ∣ n :=
        (Nat.coprime_two_right.2 (odd_two_mul_add_one c)).dvd_mul_left
      have : ∀ a, 2 * a ≠ 2 * c + 1 := by omega
      simp [*, parity_simps]
  have h3 := congrArg card h2
  rw [card_union_of_disjoint, card_union_of_disjoint,
    card_image_of_injective _ (mul_right_injective₀ two_ne_zero)] at h3
  · omega
  · refine disjoint_left.2 fun a h h' => ?_
    rw [mem_filter, len] at h'
    exact Nat.not_odd_iff_even.2 h'.2 (h'.1.2.2 (Nat.dvd_of_mem_divisors (mem_filter.1 h).1))
  · refine disjoint_left.2 fun a h h' => ?_
    obtain ⟨c, -, rfl⟩ := mem_image.1 h
    exact Nat.not_odd_iff_even.2 (even_two_mul c) (mem_filter.1 h').2

private lemma le_srsRowLen_iff (k m : ℕ) (hk : 1 ≤ k) :
    m ≤ srsRowLen k ↔ m * (m + 1) ≤ 2 * k := by
  unfold srsRowLen
  have hsq : 1 ≤ Nat.sqrt (8 * k + 1) := by
    rw [Nat.le_sqrt]
    omega
  constructor
  · intro hm
    have h2 : 2 * m + 1 ≤ Nat.sqrt (8 * k + 1) := by omega
    have h3 : (2 * m + 1) * (2 * m + 1) ≤ 8 * k + 1 := Nat.le_sqrt.mp h2
    nlinarith
  · intro hm
    have h2 : (2 * m + 1) * (2 * m + 1) ≤ 8 * k + 1 := by nlinarith
    have h3 : 2 * m + 1 ≤ Nat.sqrt (8 * k + 1) := Nat.le_sqrt.mpr h2
    omega

private lemma even_a237048_iff {k u : ℕ} (hu : 1 ≤ u) (huk : u ≤ k) :
    2 * u ∣ k - u ↔ u ∣ k ∧ ¬ (2 * u ∣ k) := by
  constructor
  · rintro ⟨q, hq⟩
    have hadd : k = 2 * u * q + u := by omega
    have hk : k = u * (2 * q + 1) := by linarith
    refine ⟨⟨2 * q + 1, hk⟩, ?_⟩
    rintro ⟨r, hr⟩
    have : u * (2 * r) = u * (2 * q + 1) := by linarith
    have : 2 * r = 2 * q + 1 := Nat.eq_of_mul_eq_mul_left (by omega) this
    omega
  · rintro ⟨⟨q, hq⟩, hnot⟩
    have hodd : q % 2 = 1 := by
      by_contra hev
      apply hnot
      set r := q / 2
      have hr : q = 2 * r := by omega
      exact ⟨r, by rw [hq, hr]; ring⟩
    set r := q / 2
    have hr : q = 2 * r + 1 := by omega
    refine ⟨r, ?_⟩
    rw [hq, hr]
    exact Nat.sub_eq_of_eq_add (by ring)

private lemma srsLegWidth_eq_divisors (k : ℕ) (hk : 1 ≤ k) :
    ∀ m : ℕ, 1 ≤ m → m ≤ srsRowLen k →
      srsLegWidth k m = ((k.divisors.filter fun d => m < 2 * d ∧ d ≤ m).card : ℤ) := by
  intro m hm hmr
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have h1 : k.divisors.filter (fun d => 1 < 2 * d ∧ d ≤ 1) = {1} := by
        ext d
        simp only [mem_filter, Nat.mem_divisors, mem_singleton]
        constructor
        · rintro ⟨_, _, _⟩; omega
        · rintro rfl; exact ⟨⟨one_dvd k, by omega⟩, by omega, le_rfl⟩
      simp [srsLegWidth, a237048, h1]
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hprev := ih hm1 (by omega)
      have hsplit : srsLegWidth k (m + 2) =
          srsLegWidth k (m + 1) +
            (if (m + 2) % 2 = 1 then a237048 k (m + 2) else -a237048 k (m + 2)) := by
        unfold srsLegWidth
        rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
          ext x; simp only [mem_Icc, mem_insert]; omega]
        rw [sum_insert (by simp), add_comm]
      rw [hsplit, hprev]
      set S₁ := k.divisors.filter fun d => m + 1 < 2 * d ∧ d ≤ m + 1
      set S₂ := k.divisors.filter fun d => m + 2 < 2 * d ∧ d ≤ m + 2
      rcases Nat.even_or_odd' (m + 2) with ⟨u, hev | hodd⟩
      · have hu1 : 1 ≤ u := by omega
        have hmul : (m + 2) * (m + 3) ≤ 2 * k := (le_srsRowLen_iff k (m + 2) hk).mp hmr
        have huk : u ≤ k := by nlinarith
        have hmod : ¬ (m + 2) % 2 = 1 := by omega
        simp only [hmod, ↓reduceIte, a237048]
        have hdiv_eq : (m + 2) / 2 = u := by omega
        rw [hdiv_eq, hev]
        have heq_iff := even_a237048_iff hu1 huk
        have hS_rel :
            (if 2 * u ∣ k then insert (2 * u) (S₁.erase u) else S₁.erase u) = S₂ := by
          ext d
          split_ifs with h2u
          · simp only [S₁, S₂, mem_insert, mem_erase, mem_filter, Nat.mem_divisors]
            constructor
            · rintro (rfl | ⟨hne, ⟨hd, hk0⟩, h1, h2⟩)
              · exact ⟨⟨h2u, by omega⟩, by omega, by omega⟩
              · exact ⟨⟨hd, hk0⟩, by omega, by omega⟩
            · rintro ⟨⟨hd, hk0⟩, h1, h2⟩
              by_cases hdu : d = 2 * u
              · exact Or.inl hdu
              · exact Or.inr ⟨by omega, ⟨hd, hk0⟩, by omega, by omega⟩
          · simp only [S₁, S₂, mem_erase, mem_filter, Nat.mem_divisors]
            constructor
            · rintro ⟨hne, ⟨hd, hk0⟩, h1, h2⟩
              exact ⟨⟨hd, hk0⟩, by omega, by omega⟩
            · rintro ⟨⟨hd, hk0⟩, h1, h2⟩
              have hne2 : d ≠ 2 * u := by rintro rfl; exact h2u hd
              exact ⟨by omega, ⟨hd, hk0⟩, by omega, by omega⟩
        have hu_mem : u ∈ S₁ ↔ u ∣ k := by
          simp only [S₁, mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hd, _⟩, _⟩; exact hd
          · intro hd; exact ⟨⟨hd, by omega⟩, by omega, by omega⟩
        have h2u_not : 2 * u ∉ S₁.erase u := by
          simp only [S₁, mem_erase, mem_filter]
          rintro ⟨_, _, _, hle⟩
          omega
        by_cases hu_dvd : u ∣ k
        · have huS1 : u ∈ S₁ := hu_mem.mpr hu_dvd
          by_cases h2u_dvd : 2 * u ∣ k
          · have hnot : ¬ (2 * u ∣ k - u) := by
              intro h; exact (heq_iff.mp h).2 h2u_dvd
            simp only [hnot, ↓reduceIte, neg_zero, add_zero]
            rw [← hS_rel, if_pos h2u_dvd, card_insert_of_notMem h2u_not, card_erase_add_one huS1]
          · have hyes : 2 * u ∣ k - u := heq_iff.mpr ⟨hu_dvd, h2u_dvd⟩
            simp only [hyes, ↓reduceIte]
            rw [← hS_rel, if_neg h2u_dvd]
            have hcard : S₁.card = (S₁.erase u).card + 1 := (card_erase_add_one huS1).symm
            omega
        · have h2u_not_dvd : ¬ (2 * u ∣ k) := fun h => hu_dvd (dvd_of_mul_left_dvd h)
          have hnot : ¬ (2 * u ∣ k - u) := fun h => hu_dvd (heq_iff.mp h).1
          have hu_not_S1 : u ∉ S₁ := fun h => hu_dvd (hu_mem.mp h)
          simp only [hnot, ↓reduceIte, neg_zero, add_zero]
          rw [← hS_rel, if_neg h2u_not_dvd, erase_eq_of_notMem hu_not_S1]
      · have hmod : (m + 2) % 2 = 1 := by omega
        simp only [hmod, ↓reduceIte, a237048]
        have hnot_mem : m + 2 ∉ S₁ := by
          simp only [S₁, mem_filter]
          rintro ⟨_, _, hle⟩
          omega
        by_cases hdvd : m + 2 ∣ k
        · simp only [hdvd, ↓reduceIte]
          have hS_eq : insert (m + 2) S₁ = S₂ := by
            ext d
            simp only [S₁, S₂, mem_insert, mem_filter, Nat.mem_divisors]
            constructor
            · rintro (rfl | ⟨⟨hd, hk0⟩, h1, h2⟩)
              · exact ⟨⟨hdvd, by omega⟩, by omega, le_rfl⟩
              · exact ⟨⟨hd, hk0⟩, by omega, by omega⟩
            · rintro ⟨⟨hd, hk0⟩, h1, h2⟩
              by_cases hdm : d = m + 2
              · exact Or.inl hdm
              · exact Or.inr ⟨⟨hd, hk0⟩, by omega, by omega⟩
          rw [← hS_eq, card_insert_of_notMem hnot_mem]
          push_cast
          ring
        · simp only [hdvd, ↓reduceIte, add_zero]
          have hS_eq : S₁ = S₂ := by
            ext d
            simp only [S₁, S₂, mem_filter, Nat.mem_divisors]
            constructor
            · rintro ⟨⟨hd, hk0⟩, h1, h2⟩
              exact ⟨⟨hd, hk0⟩, by omega, by omega⟩
            · rintro ⟨⟨hd, hk0⟩, h1, h2⟩
              have hne : d ≠ m + 2 := by rintro rfl; exact hdvd hd
              exact ⟨⟨hd, hk0⟩, by omega, by omega⟩
          rw [hS_eq]

private lemma srsDiagWidth_eq_middle (k : ℕ) (hk : 1 ≤ k) :
    srsDiagWidth k = ((middleDivisors k).card : ℤ) := by
  have hr1 : 1 ≤ srsRowLen k := (le_srsRowLen_iff k 1 hk).mpr (by omega)
  have hdiag :
      srsDiagWidth k =
        (((k.divisors.filter fun d => srsRowLen k < 2 * d ∧ d ≤ srsRowLen k).card) : ℤ) :=
    srsLegWidth_eq_divisors k hk (srsRowLen k) hr1 le_rfl
  rw [hdiag]
  congr 2
  ext d
  simp only [middleDivisors, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, hk0⟩, hlo, hhi⟩
    refine ⟨⟨hd, hk0⟩, ?_, ?_⟩
    · have hnext : ¬ (srsRowLen k + 1 ≤ srsRowLen k) := by omega
      have hgt : 2 * k < (srsRowLen k + 1) * (srsRowLen k + 2) := by
        have := (le_srsRowLen_iff k (srsRowLen k + 1) hk).not.mp hnext
        nlinarith
      have hle : srsRowLen k + 1 ≤ 2 * d := by omega
      have hmul : (srsRowLen k + 1) * (srsRowLen k + 2) ≤ (2 * d) * (2 * d + 1) := by nlinarith
      rcases hd with ⟨q, hq⟩
      by_contra hlt
      have h1 : 2 * d ^ 2 < k := by omega
      have h2 : 2 * d < q := by nlinarith
      have h3 : (2 * d) * (2 * d + 1) ≤ 2 * d * q := by nlinarith
      have h4 : 2 * d * q = 2 * k := by linarith
      omega
    · have hmul : srsRowLen k * (srsRowLen k + 1) ≤ 2 * k :=
        (le_srsRowLen_iff k (srsRowLen k) hk).mp le_rfl
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
      nlinarith
  · rintro ⟨⟨hd, hk0⟩, hlo, hhi⟩
    refine ⟨⟨hd, hk0⟩, ?_, ?_⟩
    · by_contra hle
      have h2d : 2 * d ≤ srsRowLen k := by omega
      have hmul : (2 * d) * (2 * d + 1) ≤ 2 * k :=
        (le_srsRowLen_iff k (2 * d) hk).mp h2d
      nlinarith
    · rw [le_srsRowLen_iff k d hk]
      rcases hd with ⟨q, hq⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ (by omega)
      have hq_gt : d < 2 * q := by nlinarith
      have hq_ge : d + 1 ≤ 2 * q := by omega
      have : d * (d + 1) ≤ d * (2 * q) := Nat.mul_le_mul_left d hq_ge
      linarith

end A320142C2

theorem OMA.solution : type_of% @OMA.S_oeis_a320142_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have h := A320142C2.odd_eq_even_add_middle k hk
    omega
  · intro k hk
    have h := A320142C2.srsDiagWidth_eq_middle k hk
    omega
  · intro k hk
    exact ⟨A320142C2.odd_eq_even_add_middle k hk,
      A320142C2.srsDiagWidth_eq_middle k hk,
      A320142C2.srsLegWidth_eq_divisors k hk⟩

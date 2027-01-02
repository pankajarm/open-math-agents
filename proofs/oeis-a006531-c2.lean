import OMAStatements.S_oeis_a006531_c2

/-! Proof of oeis-a006531-c2.

Part (i) is the former edition's proof (upstream proofs/oeis-a006531.lean, from gabriellignelli's PR #275155), copied
with its helper lemmas renamed pq0 to pq5 and the statement namespace renamed.
That proof records its sources: the finite-difference identity is from the first proof, PR #14991
and notes #62803 and #63512; see also the subsequent proofs in PRs #43222 and #141548.

Part (ii) is new. For a semiorder `r` on a finite set, the down-sets and the up-sets are chains
and are compatible (from 2+2 and 3+1 freeness), so the score |down(x)| + |not-up(x)| orders the
elements by a total preorder whose ties are exactly the twin classes. Ranking the twin classes
gives a surjection `f` onto `Fin k` (k classes) and a code `h : Fin k → ℕ` (monotone,
`h i ≤ i`, twin-free), with `r x y ↔ f x < h (f y)`; conversely every such pair gives a semiorder
with exactly these classes, and the pair is recovered from the relation. So the semiorders on a
set of size n number the sum over k of (surjections onto Fin k) times (twin-free codes on k).
Applied on `Fin m` to the semiorders whose trace respects the order of `Fin m`, the same
bijection shows that all codes on m (which are `catalan m` many, by a last-value recursion and
the ballot numbers) number the sum over j of (monotone surjections `Fin m → Fin j`, that is
`choose (m-1) (j-1)`) times (twin-free codes on j). Surjections are counted by `k! * S(n,k)`, and
the identity `∑_k (-1)^(n+k) k! S(n,k) C(k-1, j-1) = j! S(n,j)` (by induction on n) turns
Bala's sum into the count of semiorders. -/

open Finset OMA.S_oeis_a006531_c2

namespace OMA.P_oeis_a006531_c2

section Former

variable {R : Type*} [CommRing R]

def pq0 (f : ℕ → R) : ℕ → ℕ → R
  | 0,t => f t
  | k+1,t => pq0 f k (t+1) - pq0 f k t

theorem pq1 (f : ℕ → R) (k t : ℕ) :
    pq0 (fun i => (i : R) * f i) (k+1) t =
    ((t : R) + k + 1) * pq0 f (k+1) t + ((k : R) + 1) * pq0 f k t := by
  induction k generalizing t with
  | zero => simp [pq0]; ring
  | succ k ih =>
    change pq0 _ (k+1) (t+1) - pq0 _ (k+1) t = _
    rw [ih,ih]
    simp only [pq0,Nat.cast_succ]
    ring

theorem pq2 (k t : ℕ) :
    pq0 (fun _ => (1:R)) (k+1) t=0 := by
  induction k generalizing t with
  | zero => simp [pq0]
  | succ k ih => rw [pq0,ih,ih,sub_self]

theorem pq3 (n k : ℕ) :
    pq0 (fun i : ℕ => (i:R)^n) k 0 = (k.factorial:R)*(stirling2 n k:R) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [pq0, stirling2]
    | succ k => simpa only [pow_zero,stirling2,Nat.cast_zero,mul_zero] using pq2 (R:=R) k 0
  | succ n ih =>
    cases k with
    | zero => simp [pq0,stirling2]
    | succ k =>
      simp only [pow_succ']
      rw [pq1,ih,ih,stirling2,Nat.factorial_succ]
      push_cast
      ring

theorem pq4 (m n : ℕ)
    (hn : ∀ p e : ℕ, p.Prime → p ^ e ∣ m → e ≤ n) (x : ℕ) :
    (x : ZMod m) ^ (n + m.totient) = (x : ZMod m) ^ n := by
  rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd,
    Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  rw [← Int.natCast_dvd, ← Nat.modEq_iff_dvd]
  by_cases h : p ∣ x
  · have z : p ^ e ∣ x ^ n := (pow_dvd_pow_of_dvd h e).trans (pow_dvd_pow x (hn p e hp hd))
    exact (z.trans (pow_dvd_pow x (by omega))).modEq_zero_nat.trans z.modEq_zero_nat.symm
  · obtain ⟨k, hk⟩ := Nat.totient_dvd_of_dvd hd
    have u := (Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right e)).pow k
    simpa [hk, pow_add, pow_mul] using u.mul_left (x ^ n)

theorem pq5 (n k : ℕ) (h : n < k) : stirling2 n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [stirling2]
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [stirling2, ih k (by omega), ih (k+1) (by omega)]

theorem period_of_prime_powers (m n : ℕ)
    (hn : ∀ p e : ℕ, p.Prime → p ^ e ∣ m → e ≤ n) : a (n + m.totient) ≡ a n [ZMOD m] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  have same := funext (pq4 m n hn)
  have sign : (-1 : ZMod m) ^ m.totient = 1 :=
    congrArg (fun u : (ZMod m)ˣ => (u : ZMod m)) (ZMod.pow_totient (-(1 : (ZMod m)ˣ)))
  unfold a
  push_cast
  simp only [mul_assoc, ← pq3, same, show ∀ k, n + m.totient + k = (n+k)+m.totient by omega,
    pow_add (a := (-1 : ZMod m)) (n := m.totient), sign, mul_one]
  symm
  apply sum_subset (range_mono (by omega))
  intro k _ hk
  rw [pq3, pq5 n k (by simpa using hk)]
  simp

theorem former_part : ∀ k : ℕ, 1 ≤ k → ∃ T N : ℕ, 0 < T ∧ T ∣ k.totient ∧
    ∀ n ≥ N, a (n + T) ≡ a n [ZMOD k] := by
  intro m hm
  refine ⟨m.totient, Nat.log 2 m, Nat.totient_pos.mpr hm, dvd_rfl, fun n hn =>
    period_of_prime_powers m n ?_⟩
  intro p e hp hd
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_le_pow_left hp.two_le e).trans (Nat.le_of_dvd hm hd))).trans hn

end Former

open scoped Classical

section Structure

variable {α : Type*} [Fintype α] [DecidableEq α]

def TLe (r : α → α → Prop) (x y : α) : Prop := (∀ z, r z x → r z y) ∧ (∀ z, r y z → r x z)

noncomputable def dn (r : α → α → Prop) (x : α) : Finset α := univ.filter (fun z => r z x)
noncomputable def upc (r : α → α → Prop) (x : α) : Finset α := univ.filter (fun z => ¬ r x z)
noncomputable def sc (r : α → α → Prop) (x : α) : ℕ := (dn r x).card + (upc r x).card

theorem mem_dn {r : α → α → Prop} {x z : α} : z ∈ dn r x ↔ r z x := by simp [dn]

theorem mem_upc {r : α → α → Prop} {x z : α} : z ∈ upc r x ↔ ¬ r x z := by simp [upc]

theorem dn_sub {r : α → α → Prop} {x y : α} (h : TLe r x y) : dn r x ⊆ dn r y := by
  intro z hz
  simp only [dn, mem_filter, mem_univ, true_and] at hz ⊢
  exact h.1 z hz

theorem upc_sub {r : α → α → Prop} {x y : α} (h : TLe r x y) : upc r x ⊆ upc r y := by
  intro z hz
  simp only [upc, mem_filter, mem_univ, true_and] at hz ⊢
  exact fun h' => hz (h.2 z h')

theorem sc_le_of_tle {r : α → α → Prop} {x y : α} (h : TLe r x y) : sc r x ≤ sc r y :=
  add_le_add (card_le_card (dn_sub h)) (card_le_card (upc_sub h))

theorem twin_of_tle {r : α → α → Prop} {x y : α} (h : TLe r x y) (he : sc r y ≤ sc r x) :
    (∀ z, r z x ↔ r z y) ∧ (∀ z, r x z ↔ r y z) := by
  have c1 := card_le_card (dn_sub h)
  have c2 := card_le_card (upc_sub h)
  unfold sc at he
  have e1 : dn r x = dn r y := eq_of_subset_of_card_le (dn_sub h) (by omega)
  have e2 : upc r x = upc r y := eq_of_subset_of_card_le (upc_sub h) (by omega)
  constructor
  · intro z
    have := congrArg (z ∈ ·) e1
    simpa [dn] using this
  · intro z
    have := congrArg (z ∈ ·) e2
    simpa [upc, not_iff_not] using this

theorem sc_eq_of_twin {r : α → α → Prop} {x y : α}
    (h : (∀ z, r z x ↔ r z y) ∧ (∀ z, r x z ↔ r y z)) : sc r x = sc r y := by
  have e1 : dn r x = dn r y := by
    ext z; simp [dn, h.1 z]
  have e2 : upc r x = upc r y := by
    ext z; simp [upc, h.2 z]
  simp [sc, e1, e2]

variable {r : α → α → Prop}

theorem so_dn (hr : IsSemiorder r) (x y : α) :
    (∀ z, r z x → r z y) ∨ (∀ z, r z y → r z x) := by
  obtain ⟨-, htr, h22, -⟩ := hr
  by_contra hc
  push_neg at hc
  obtain ⟨⟨a, hax, hay⟩, ⟨b, hby, hbx⟩⟩ := hc
  exact h22 ⟨a, x, b, y, hax, hby,
    ⟨fun h => hay (htr _ _ _ h hby), fun h => hbx (htr _ _ _ h hax)⟩,
    ⟨hay, fun h => hbx (htr _ _ _ hby (htr _ _ _ h hax))⟩,
    ⟨fun h => hay (htr _ _ _ hax (htr _ _ _ h hby)), hbx⟩,
    ⟨fun h => hay (htr _ _ _ hax h), fun h => hbx (htr _ _ _ hby h)⟩⟩

theorem so_up (hr : IsSemiorder r) (x y : α) :
    (∀ z, r x z → r y z) ∨ (∀ z, r y z → r x z) := by
  obtain ⟨-, htr, h22, -⟩ := hr
  by_contra hc
  push_neg at hc
  obtain ⟨⟨a, hxa, hya⟩, ⟨b, hyb, hxb⟩⟩ := hc
  exact h22 ⟨x, a, y, b, hxa, hyb,
    ⟨fun h => hxb (htr _ _ _ h hyb), fun h => hya (htr _ _ _ h hxa)⟩,
    ⟨hxb, fun h => hya (htr _ _ _ hyb (htr _ _ _ h hxa))⟩,
    ⟨fun h => hxb (htr _ _ _ hxa (htr _ _ _ h hyb)), hya⟩,
    ⟨fun h => hxb (htr _ _ _ hxa h), fun h => hya (htr _ _ _ hyb h)⟩⟩

theorem so_compat (hr : IsSemiorder r) (x y : α) (ha : ∃ a, r a y ∧ ¬ r a x) :
    ∀ c, r y c → r x c := by
  obtain ⟨-, htr, -, h31⟩ := hr
  obtain ⟨a, hay, hax⟩ := ha
  intro c hyc
  by_contra hxc
  exact h31 ⟨a, y, c, x, hay, hyc,
    ⟨fun h => hxc (htr _ _ _ (htr _ _ _ h hay) hyc), hax⟩,
    ⟨fun h => hxc (htr _ _ _ h hyc), fun h => hax (htr _ _ _ hay h)⟩,
    ⟨hxc, fun h => hax (htr _ _ _ hay (htr _ _ _ hyc h))⟩⟩

theorem tle_total (hr : IsSemiorder r) (x y : α) : TLe r x y ∨ TLe r y x := by
  by_cases hd1 : ∀ z, r z x → r z y
  · by_cases hd2 : ∀ z, r z y → r z x
    · rcases so_up hr x y with h2 | h2
      · exact Or.inr ⟨hd2, h2⟩
      · exact Or.inl ⟨hd1, h2⟩
    · push_neg at hd2
      exact Or.inl ⟨hd1, so_compat hr x y hd2⟩
  · have hd2 : ∀ z, r z y → r z x := (so_dn hr x y).resolve_left hd1
    push_neg at hd1
    exact Or.inr ⟨hd2, so_compat hr y x hd1⟩

theorem sc_le_iff (hr : IsSemiorder r) (x y : α) : sc r x ≤ sc r y ↔ TLe r x y := by
  refine ⟨fun hxy => ?_, sc_le_of_tle⟩
  rcases tle_total hr x y with h | h
  · exact h
  · obtain ⟨t1, t2⟩ := twin_of_tle h hxy
    exact ⟨fun z hz => (t1 z).2 hz, fun z hz => (t2 z).1 hz⟩

theorem twin_of_sc_eq (hr : IsSemiorder r) {x y : α} (h : sc r x = sc r y) :
    (∀ z, r z x ↔ r z y) ∧ (∀ z, r x z ↔ r y z) :=
  twin_of_tle ((sc_le_iff hr x y).1 h.le) h.ge

theorem sc_lt_of_rel (hr : IsSemiorder r) {z y : α} (h : r z y) : sc r z < sc r y := by
  obtain ⟨hirr, htr, -, -⟩ := hr
  have ht : TLe r z y := ⟨fun w hw => htr _ _ _ hw h, fun w hw => htr _ _ _ h hw⟩
  refine lt_of_le_of_ne (sc_le_of_tle ht) (fun he => ?_)
  have := (twin_of_tle ht he.ge).1 z
  exact hirr z (this.2 h)

/-! Ranks. -/

theorem rank_fac {k : ℕ} (g : α → Fin k) (hg : Function.Surjective g) (s : α → ℕ)
    (hgs : ∀ x y, g x < g y ↔ s x < s y) :
    ∃ t : Fin k → ℕ, StrictMono t ∧ ∀ x, s x = t (g x) := by
  choose y hy using hg
  refine ⟨fun i => s (y i), ?_, ?_⟩
  · intro i j hij
    have : g (y i) < g (y j) := by rw [hy, hy]; exact hij
    exact (hgs _ _).1 this
  · intro x
    have h1 : ¬ g x < g (y (g x)) := by rw [hy]; exact lt_irrefl _
    have h2 : ¬ g (y (g x)) < g x := by rw [hy]; exact lt_irrefl _
    rw [hgs] at h1 h2
    show s x = s (y (g x))
    omega

theorem rank_card {k : ℕ} (g : α → Fin k) (hg : Function.Surjective g) (s : α → ℕ)
    (hgs : ∀ x y, g x < g y ↔ s x < s y) : (univ.image s).card = k := by
  obtain ⟨t, ht, hst⟩ := rank_fac g hg s hgs
  have : univ.image s = univ.image t := by
    ext v
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨g x, (hst x).symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨x, rfl⟩ := hg i
      exact ⟨x, hst x⟩
  rw [this, card_image_of_injective _ ht.injective, card_univ, Fintype.card_fin]

theorem rank_val {k : ℕ} (g : α → Fin k) (hg : Function.Surjective g) (s : α → ℕ)
    (hgs : ∀ x y, g x < g y ↔ s x < s y) (x : α) :
    (g x : ℕ) = ((univ.image s).filter (· < s x)).card := by
  obtain ⟨t, ht, hst⟩ := rank_fac g hg s hgs
  have : (univ.image s).filter (· < s x) = (univ.filter (· < g x)).image t := by
    ext v
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨y, rfl⟩, hv⟩
      refine ⟨g y, ?_, (hst y).symm⟩
      rw [hst, hst] at hv
      exact ht.lt_iff_lt.1 hv
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨y, rfl⟩ := hg i
      refine ⟨⟨y, hst y⟩, ?_⟩
      rw [hst]
      exact ht hi
  have hI : univ.filter (· < g x) = Iio (g x) := by ext i; simp
  rw [this, card_image_of_injective _ ht.injective, hI, Fin.card_Iio]

theorem mem_iff_lt_card_of_down (T : Finset ℕ) (hT : ∀ m ∈ T, ∀ m' < m, m' ∈ T) (m : ℕ) :
    m ∈ T ↔ m < T.card := by
  constructor
  · intro hm
    have : range (m + 1) ⊆ T := fun m' hm' => by
      rw [mem_range] at hm'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm' with h | h
      · exact hT m hm m' h
      · exact h ▸ hm
    have := card_le_card this
    simp only [card_range] at this
    omega
  · intro hm
    by_contra hn
    have : T ⊆ range m := fun m' hm' => by
      rw [mem_range]
      by_contra hc
      push_neg at hc
      rcases eq_or_lt_of_le hc with h | h
      · exact hn (h ▸ hm')
      · exact hn (hT m' hm' m h)
    have := card_le_card this
    simp only [card_range] at this
    omega

noncomputable def ncl (r : α → α → Prop) : ℕ := (univ.image (sc r)).card

noncomputable def rk (r : α → α → Prop) (x : α) : ℕ :=
  ((univ.image (sc r)).filter (· < sc r x)).card

theorem rk_lt (x : α) : rk r x < ncl r :=
  card_lt_card (filter_ssubset.2 ⟨sc r x, mem_image_of_mem _ (mem_univ _), lt_irrefl _⟩)

theorem rk_le_of_sc {x y : α} (h : sc r x ≤ sc r y) : rk r x ≤ rk r y := by
  apply card_le_card
  intro v hv
  simp only [mem_filter] at hv ⊢
  exact ⟨hv.1, lt_of_lt_of_le hv.2 h⟩

theorem rk_lt_of_sc {x y : α} (h : sc r x < sc r y) : rk r x < rk r y := by
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨sc r x, ?_, ?_⟩
    · simp only [mem_filter]; exact ⟨mem_image_of_mem _ (mem_univ _), h⟩
    · simp
  · intro v hv
    simp only [mem_filter] at hv ⊢
    exact ⟨hv.1, lt_trans hv.2 h⟩

theorem rk_lt_iff (x y : α) : rk r x < rk r y ↔ sc r x < sc r y := by
  refine ⟨fun h => ?_, rk_lt_of_sc⟩
  by_contra hc
  push_neg at hc
  exact absurd (rk_le_of_sc hc) (not_le.2 h)

noncomputable def rkF (r : α → α → Prop) (x : α) : Fin (ncl r) := ⟨rk r x, rk_lt x⟩

theorem rkF_surj : Function.Surjective (rkF r) := by
  have hsub : univ.image (rk r) ⊆ range (ncl r) := by
    intro v hv
    simp only [mem_image, mem_univ, true_and] at hv
    obtain ⟨x, rfl⟩ := hv
    exact mem_range.2 (rk_lt x)
  have hcard : (range (ncl r)).card ≤ (univ.image (rk r)).card := by
    rw [card_range]
    apply card_le_card_of_injOn (fun v => ((univ.image (sc r)).filter (· < v)).card)
    · intro v hv
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hv
      obtain ⟨x, rfl⟩ := hv
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨x, rfl⟩
    · intro v hv w hw hvw
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hv hw
      obtain ⟨x, rfl⟩ := hv
      obtain ⟨y, rfl⟩ := hw
      have hvw' : rk r x = rk r y := hvw
      rcases lt_trichotomy (sc r x) (sc r y) with h | h | h
      · exact absurd hvw' (ne_of_lt (rk_lt_of_sc h))
      · exact h
      · exact absurd hvw' (ne_of_gt (rk_lt_of_sc h))
  have heq := eq_of_subset_of_card_le hsub hcard
  intro i
  have : (i : ℕ) ∈ univ.image (rk r) := by rw [heq]; exact mem_range.2 i.isLt
  simp only [mem_image, mem_univ, true_and] at this
  obtain ⟨x, hx⟩ := this
  exact ⟨x, Fin.ext hx⟩

theorem twin_of_rk_eq (hr : IsSemiorder r) {x y : α} (h : rk r x = rk r y) :
    (∀ z, r z x ↔ r z y) ∧ (∀ z, r x z ↔ r y z) := by
  apply twin_of_sc_eq hr
  rcases lt_trichotomy (sc r x) (sc r y) with h' | h' | h'
  · exact absurd h (ne_of_lt (rk_lt_of_sc h'))
  · exact h'
  · exact absurd h (ne_of_gt (rk_lt_of_sc h'))

noncomputable def hRv (r : α → α → Prop) (y : α) : ℕ := ((dn r y).image (rk r)).card

theorem rel_iff_rk (hr : IsSemiorder r) (z y : α) : r z y ↔ rk r z < hRv r y := by
  have hdown : ∀ m ∈ (dn r y).image (rk r), ∀ m' < m, m' ∈ (dn r y).image (rk r) := by
    intro m hm m' hm'
    simp only [mem_image, dn, mem_filter, mem_univ, true_and] at hm ⊢
    obtain ⟨w, hwy, rfl⟩ := hm
    have hlt : m' < ncl r := lt_trans hm' (rk_lt w)
    obtain ⟨w', hw'⟩ := rkF_surj (r := r) ⟨m', hlt⟩
    have hw'' : rk r w' = m' := congrArg Fin.val hw'
    refine ⟨w', ?_, hw''⟩
    rw [← hw'', rk_lt_iff] at hm'
    exact ((sc_le_iff hr w' w).1 hm'.le).2 y hwy
  rw [hRv, ← mem_iff_lt_card_of_down _ hdown]
  constructor
  · intro h
    exact mem_image_of_mem _ (by simp [dn, h])
  · intro h
    simp only [mem_image, dn, mem_filter, mem_univ, true_and] at h
    obtain ⟨w, hwy, hw⟩ := h
    exact ((twin_of_rk_eq hr hw).2 y).1 hwy

noncomputable def yR (r : α → α → Prop) (i : Fin (ncl r)) : α :=
  Classical.choose (rkF_surj (r := r) i)

theorem rk_yR (i : Fin (ncl r)) : rk r (yR r i) = i :=
  congrArg Fin.val (Classical.choose_spec (rkF_surj (r := r) i))

noncomputable def hRF (r : α → α → Prop) (i : Fin (ncl r)) : ℕ := hRv r (yR r i)

theorem rel_iff_hRF (hr : IsSemiorder r) (z y : α) : r z y ↔ rk r z < hRF r (rkF r y) := by
  have t := twin_of_rk_eq hr (rk_yR (r := r) (rkF r y) : rk r (yR r (rkF r y)) = rk r y)
  rw [hRF, ← rel_iff_rk hr]
  exact (t.1 z).symm

theorem hRF_mono (hr : IsSemiorder r) : Monotone (hRF r) := by
  intro i j hij
  apply card_le_card
  apply image_subset_image
  apply dn_sub
  rw [← sc_le_iff hr]
  by_contra hc
  push_neg at hc
  have := rk_lt_of_sc hc
  rw [rk_yR, rk_yR] at this
  rw [Fin.le_iff_val_le_val] at hij
  omega

theorem hRF_le (hr : IsSemiorder r) (i : Fin (ncl r)) : hRF r i ≤ i := by
  show hRv r (yR r i) ≤ i
  rw [← rk_yR (r := r) i]
  calc ((dn r (yR r i)).image (rk r)).card ≤ (range (rk r (yR r i))).card := by
        apply card_le_card
        intro v hv
        simp only [mem_image, dn, mem_filter, mem_univ, true_and] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        exact mem_range.2 (rk_lt_of_sc (sc_lt_of_rel hr hw))
    _ = _ := card_range _

end Structure

def IsCode {k : ℕ} (h : Fin k → ℕ) : Prop := Monotone h ∧ ∀ i, h i ≤ i

def TwinFree {k : ℕ} (h : Fin k → ℕ) : Prop :=
  ∀ i j : Fin k, (i : ℕ) + 1 = j → h i < h j ∨ ∃ c, h c = j

def Phi {α : Type*} {k : ℕ} (f : α → Fin k) (h : Fin k → ℕ) : α → α → Prop :=
  fun x y => (f x : ℕ) < h (f y)

section Structure2

variable {α : Type*} [Fintype α] [DecidableEq α] {r : α → α → Prop}

theorem hRF_tf (hr : IsSemiorder r) : TwinFree (hRF r) := by
  intro i j hij
  by_contra hc
  push_neg at hc
  obtain ⟨hle, hne⟩ := hc
  have hmono := hRF_mono hr (show i ≤ j by rw [Fin.le_iff_val_le_val]; omega)
  have heq : hRF r i = hRF r j := le_antisymm hmono hle
  have h1 : rk r (yR r i) = i := rk_yR i
  have h2 : rk r (yR r j) = j := rk_yR j
  have hy : rkF r (yR r i) = i := Fin.ext h1
  have hy' : rkF r (yR r j) = j := Fin.ext h2
  have tw : (∀ z, r z (yR r i) ↔ r z (yR r j)) ∧ (∀ z, r (yR r i) z ↔ r (yR r j) z) := by
    constructor
    · intro z
      rw [rel_iff_hRF hr z (yR r i), rel_iff_hRF hr z (yR r j), hy, hy', heq]
    · intro z
      rw [rel_iff_hRF hr (yR r i) z, rel_iff_hRF hr (yR r j) z, h1, h2]
      have h3 := hne (rkF r z)
      omega
  have hs := sc_eq_of_twin tw
  have : rk r (yR r i) = rk r (yR r j) := by
    unfold rk; rw [hs]
  omega

theorem phi_canon (hr : IsSemiorder r) : Phi (rkF r) (hRF r) = r := by
  funext z y
  apply propext
  exact (rel_iff_hRF hr z y).symm

variable {k : ℕ} {f : α → Fin k} {h : Fin k → ℕ}

theorem phi_semi (hc : IsCode h) : IsSemiorder (Phi f h) := by
  obtain ⟨hm, hb⟩ := hc
  refine ⟨fun x => ?_, fun x y z hxy hyz => ?_, ?_, ?_⟩
  · have := hb (f x); simp only [Phi]; omega
  · have := hb (f y); simp only [Phi] at *; omega
  · rintro ⟨a, b, c, d, hab, hcd, -, ⟨had, -⟩, ⟨-, hcb⟩, -⟩
    simp only [Phi] at *
    omega
  · rintro ⟨a, b, c, d, hab, hbc, ⟨-, had⟩, -, ⟨hdc, -⟩⟩
    simp only [Phi] at *
    have hbd : f b ≤ f d := by rw [Fin.le_iff_val_le_val]; omega
    have := hm hbd
    omega

theorem phi_tle (hc : IsCode h) {x y : α} (hle : f x ≤ f y) : TLe (Phi f h) x y :=
  ⟨fun _ hz => lt_of_lt_of_le hz (hc.1 hle),
    fun _ hz => lt_of_le_of_lt (Fin.le_iff_val_le_val.1 hle) hz⟩

theorem tf_strict (hc : IsCode h) (ht : TwinFree h) {i j : Fin k} (hij : i < j) :
    h i < h j ∨ ∃ c, (i : ℕ) < h c ∧ h c ≤ j := by
  rw [Fin.lt_iff_val_lt_val] at hij
  have hlt : (i : ℕ) + 1 < k := by have := j.isLt; omega
  rcases ht i ⟨i + 1, hlt⟩ rfl with h1 | ⟨c, hc'⟩
  · left
    refine lt_of_lt_of_le h1 (hc.1 ?_)
    rw [Fin.le_iff_val_le_val]
    show (i : ℕ) + 1 ≤ j
    omega
  · right
    refine ⟨c, ?_, ?_⟩
    · rw [hc']; show (i : ℕ) < i + 1; omega
    · rw [hc']; show (i : ℕ) + 1 ≤ j; omega

theorem phi_sc_lt (hs : Function.Surjective f) (hc : IsCode h) (ht : TwinFree h) {x y : α}
    (hxy : f x < f y) : sc (Phi f h) x < sc (Phi f h) y := by
  have hT := phi_tle (f := f) hc hxy.le
  have d1 := card_le_card (dn_sub hT)
  have u1 := card_le_card (upc_sub hT)
  unfold sc
  rcases tf_strict hc ht hxy with h1 | ⟨c, hc1, hc2⟩
  · have hlt : h (f x) < k := lt_of_le_of_lt (hc.2 _) (f x).isLt
    obtain ⟨z, hz⟩ := hs ⟨h (f x), hlt⟩
    have : (dn (Phi f h) x).card < (dn (Phi f h) y).card := by
      apply card_lt_card
      rw [ssubset_iff_of_subset (dn_sub hT)]
      refine ⟨z, ?_, ?_⟩
      · rw [mem_dn]; show ((f z : ℕ)) < h (f y); rw [hz]; exact h1
      · rw [mem_dn]; show ¬ ((f z : ℕ)) < h (f x); rw [hz]; exact lt_irrefl _
    omega
  · obtain ⟨z, rfl⟩ := hs c
    have : (upc (Phi f h) x).card < (upc (Phi f h) y).card := by
      apply card_lt_card
      rw [ssubset_iff_of_subset (upc_sub hT)]
      refine ⟨z, ?_, ?_⟩
      · rw [mem_upc]; exact not_lt.2 hc2
      · rw [mem_upc, not_not]; exact hc1
    omega

theorem phi_sc_iff (hs : Function.Surjective f) (hc : IsCode h) (ht : TwinFree h) (x y : α) :
    f x < f y ↔ sc (Phi f h) x < sc (Phi f h) y := by
  refine ⟨phi_sc_lt hs hc ht, fun hxy => ?_⟩
  by_contra hn
  push_neg at hn
  have := sc_le_of_tle (phi_tle (f := f) hc hn)
  omega

theorem phi_ncl (hs : Function.Surjective f) (hc : IsCode h) (ht : TwinFree h) :
    ncl (Phi f h) = k :=
  rank_card f hs _ (phi_sc_iff hs hc ht)

theorem phi_rk (hs : Function.Surjective f) (hc : IsCode h) (ht : TwinFree h) (x : α) :
    rk (Phi f h) x = f x :=
  (rank_val f hs _ (phi_sc_iff hs hc ht) x).symm

theorem phi_h (hs : Function.Surjective f) (hc : IsCode h) (y : α) :
    h (f y) = ((dn (Phi f h) y).image f).card := by
  have hlt : h (f y) < k := lt_of_le_of_lt (hc.2 _) (f y).isLt
  have : (dn (Phi f h) y).image f = Iio ⟨h (f y), hlt⟩ := by
    ext j
    simp only [mem_image, mem_dn, mem_Iio, Fin.lt_iff_val_lt_val]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hj; obtain ⟨z, rfl⟩ := hs j; exact ⟨z, hj, rfl⟩
  rw [this, Fin.card_Iio]

end Structure2

noncomputable def codeF (k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun i : Fin k => range ((i : ℕ) + 1)).filter Monotone

theorem mem_codeF {k : ℕ} {h : Fin k → ℕ} : h ∈ codeF k ↔ IsCode h := by
  simp only [codeF, mem_filter, Fintype.mem_piFinset, mem_range, IsCode]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, fun i => Nat.lt_succ_iff.1 (h1 i)⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun i => Nat.lt_succ_iff.2 (h2 i), h1⟩

section Count

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem bij_count (P : (α → α → Prop) → Prop) (k : ℕ) :
    ((univ ×ˢ codeF k).filter (fun p : (α → Fin k) × (Fin k → ℕ) =>
        Function.Surjective p.1 ∧ TwinFree p.2 ∧ P (Phi p.1 p.2))).card =
    (univ.filter (fun r : α → α → Prop => IsSemiorder r ∧ ncl r = k ∧ P r)).card := by
  apply card_bij (fun p _ => Phi p.1 p.2)
  · rintro ⟨f, h⟩ hp
    simp only [mem_filter, mem_product, mem_univ, true_and, mem_codeF] at hp ⊢
    obtain ⟨hc, hs, ht, hP⟩ := hp
    exact ⟨phi_semi hc, phi_ncl hs hc ht, hP⟩
  · rintro ⟨f, h⟩ hp ⟨f', h'⟩ hp' he
    simp only [mem_filter, mem_product, mem_univ, true_and, mem_codeF] at hp hp'
    obtain ⟨hc, hs, ht, -⟩ := hp
    obtain ⟨hc', hs', ht', -⟩ := hp'
    simp only at he
    have hf : f = f' := by
      funext x
      apply Fin.ext
      rw [← phi_rk hs hc ht x, ← phi_rk hs' hc' ht' x, he]
    subst hf
    have hh : h = h' := by
      funext i
      obtain ⟨y, rfl⟩ := hs i
      rw [phi_h hs hc y, phi_h hs hc' y, he]
    rw [hh]
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    obtain ⟨hso, hk, hP⟩ := hr
    subst hk
    refine ⟨(rkF r, hRF r), ?_, ?_⟩
    · simp only [mem_filter, mem_product, mem_univ, true_and, mem_codeF]
      refine ⟨⟨hRF_mono hso, hRF_le hso⟩, rkF_surj, hRF_tf hso, ?_⟩
      rw [phi_canon hso]
      exact hP
    · exact phi_canon hso

theorem count_split (P : (α → α → Prop) → Prop) (Q : ∀ k : ℕ, (α → Fin k) → Prop)
    (hPQ : ∀ (k : ℕ) (f : α → Fin k) (h : Fin k → ℕ), Function.Surjective f → IsCode h →
      TwinFree h → (P (Phi f h) ↔ Q k f)) :
    (univ.filter (fun r : α → α → Prop => IsSemiorder r ∧ P r)).card =
    ∑ k ∈ range (Fintype.card α + 1),
      (univ.filter (fun f : α → Fin k => Function.Surjective f ∧ Q k f)).card *
        ((codeF k).filter TwinFree).card := by
  rw [card_eq_sum_card_fiberwise (f := ncl) (t := range (Fintype.card α + 1))]
  · apply sum_congr rfl
    intro k _
    rw [filter_filter]
    have e1 : (univ.filter (fun r : α → α → Prop => (IsSemiorder r ∧ P r) ∧ ncl r = k)) =
        univ.filter (fun r : α → α → Prop => IsSemiorder r ∧ ncl r = k ∧ P r) := by
      apply filter_congr; intro r _; tauto
    rw [e1, ← bij_count P k, ← card_product, ← filter_product]
    congr 1
    apply filter_congr
    rintro ⟨f, h⟩ hp
    simp only [mem_product, mem_univ, true_and, mem_codeF] at hp
    constructor
    · rintro ⟨hs, ht, hP⟩; exact ⟨⟨hs, (hPQ k f h hs hp ht).1 hP⟩, ht⟩
    · rintro ⟨⟨hs, hQ⟩, ht⟩; exact ⟨hs, ht, (hPQ k f h hs hp ht).2 hQ⟩
  · intro r _
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le ((card_image_le).trans (by rw [card_univ]))

end Count

def Comp {m : ℕ} (r : Fin m → Fin m → Prop) : Prop := ∀ x y : Fin m, x ≤ y → TLe r x y

theorem comp_phi_iff {m k : ℕ} {f : Fin m → Fin k} {h : Fin k → ℕ} (hs : Function.Surjective f)
    (hc : IsCode h) (ht : TwinFree h) : Comp (Phi f h) ↔ Monotone f := by
  constructor
  · intro hC x y hxy
    by_contra hn
    push_neg at hn
    have h1 := phi_sc_lt hs hc ht hn
    have h2 := sc_le_of_tle (hC x y hxy)
    omega
  · intro hm x y hxy
    exact phi_tle hc (hm hxy)

theorem codes_count (m : ℕ) : (codeF m).card =
    (univ.filter (fun r : Fin m → Fin m → Prop => IsSemiorder r ∧ Comp r)).card := by
  apply card_bij (fun g _ => Phi (id : Fin m → Fin m) g)
  · intro g hg
    rw [mem_codeF] at hg
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨phi_semi hg, fun x y hxy => phi_tle hg hxy⟩
  · intro g hg g' hg' he
    rw [mem_codeF] at hg hg'
    funext i
    have e1 := phi_h (f := (id : Fin m → Fin m)) Function.surjective_id hg i
    have e2 := phi_h (f := (id : Fin m → Fin m)) Function.surjective_id hg' i
    simp only [id] at e1 e2
    rw [e1, e2, he]
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    obtain ⟨hso, hC⟩ := hr
    have key : ∀ z i : Fin m, r z i ↔ (z : ℕ) < (dn r i).card := by
      intro z i
      have hdown : ∀ v ∈ (dn r i).image Fin.val, ∀ v' < v, v' ∈ (dn r i).image Fin.val := by
        intro v hv v' hv'
        simp only [mem_image, dn, mem_filter, mem_univ, true_and] at hv ⊢
        obtain ⟨w, hw, rfl⟩ := hv
        refine ⟨⟨v', lt_trans hv' w.isLt⟩, ?_, rfl⟩
        exact (hC ⟨v', lt_trans hv' w.isLt⟩ w (by rw [Fin.le_iff_val_le_val]; exact hv'.le)).2 i hw
      have hc : ((dn r i).image Fin.val).card = (dn r i).card :=
        card_image_of_injective _ Fin.val_injective
      rw [← hc, ← mem_iff_lt_card_of_down _ hdown]
      constructor
      · intro h; exact mem_image_of_mem _ (by simp [dn, h])
      · intro h
        simp only [mem_image, dn, mem_filter, mem_univ, true_and] at h
        obtain ⟨w, hw, hwz⟩ := h
        rwa [← Fin.ext hwz]
    refine ⟨fun i => (dn r i).card, ?_, ?_⟩
    · rw [mem_codeF]
      refine ⟨fun i j hij => card_le_card (dn_sub (hC i j hij)), fun i => ?_⟩
      calc (dn r i).card ≤ (Iio i).card := by
            apply card_le_card
            intro z hz
            simp only [dn, mem_filter, mem_univ, true_and] at hz
            rw [mem_Iio]
            by_contra hn
            push_neg at hn
            exact hso.1 z ((hC i z hn).1 z hz)
        _ = i := Fin.card_Iio i
    · funext z i
      apply propext
      exact (key z i).symm

/-! Catalan count of codes. -/

def Bal (K v : ℕ) : ℤ := ((K + v).choose K : ℤ) - ((K + v).choose (K + 1) : ℤ)

theorem bal_succ (K v : ℕ) : Bal (K + 1) (v + 1) = Bal (K + 1) v + Bal K (v + 1) := by
  have e1 : (K + 1 + (v + 1)).choose (K + 1) = (K + v + 1).choose K + (K + v + 1).choose (K + 1) := by
    rw [show K + 1 + (v + 1) = (K + v + 1) + 1 by ring]; exact Nat.choose_succ_succ' _ _
  have e2 : (K + 1 + (v + 1)).choose (K + 1 + 1) =
      (K + v + 1).choose (K + 1) + (K + v + 1).choose (K + 2) := by
    rw [show K + 1 + (v + 1) = (K + v + 1) + 1 by ring]; exact Nat.choose_succ_succ' _ _
  simp only [Bal]
  rw [e1, e2, show K + 1 + v = K + v + 1 by ring, show K + (v + 1) = K + v + 1 by ring]
  push_cast
  ring

theorem bal_zero (K : ℕ) : Bal K 0 = 1 := by
  simp [Bal, Nat.choose_succ_self]

theorem bal_top (K : ℕ) : Bal K (K + 1) = 0 := by
  simp only [Bal]
  rw [show K + (K + 1) = 2 * K + 1 by ring, Nat.choose_symm_half]
  ring

theorem bal_diag (K : ℕ) : Bal K K = catalan K := by
  have h1 := succ_mul_catalan_eq_centralBinom K
  have h2 := Nat.choose_succ_right_eq (2 * K) K
  rw [Nat.centralBinom] at h1
  rw [show 2 * K - K = K by omega] at h2
  have h3 : ((K : ℤ) + 1) * Bal K K = ((K : ℤ) + 1) * catalan K := by
    simp only [Bal]
    rw [show K + K = 2 * K by ring]
    have h1' : ((K : ℤ) + 1) * (catalan K : ℤ) = ((2 * K).choose K : ℤ) := by exact_mod_cast h1
    have h2' : ((2 * K).choose (K + 1) : ℤ) * ((K : ℤ) + 1) = ((2 * K).choose K : ℤ) * K := by
      exact_mod_cast h2
    rw [h1']
    linear_combination (-1 : ℤ) * h2'
  have hK : (K : ℤ) + 1 ≠ 0 := by positivity
  exact mul_left_cancel₀ hK h3

noncomputable def Hc (k v : ℕ) : ℕ := ((codeF (k + 1)).filter (fun g => g (Fin.last k) ≤ v)).card

theorem snoc_code {k : ℕ} {g : Fin (k + 1) → ℕ} (hg : IsCode g) {v : ℕ} (hv : g (Fin.last k) ≤ v)
    (hv' : v ≤ k + 1) : IsCode (Fin.snoc g v : Fin (k + 2) → ℕ) := by
  constructor
  · intro a b hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact le_refl _
      | cast i =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact le_trans (hg.1 (Fin.le_last i)) hv
    | cast j =>
      induction a using Fin.lastCases with
      | last =>
        exact absurd hab (not_le.2 (Fin.castSucc_lt_last j))
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact hg.1 (Fin.castSucc_le_castSucc_iff.1 hab)
  · intro i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last, Fin.val_last]; exact hv'
    | cast i => simp only [Fin.snoc_castSucc, Fin.coe_castSucc]; exact hg.2 i

theorem last_eq_count (k v : ℕ) (hv : v ≤ k + 1) :
    ((codeF (k + 2)).filter (fun g => g (Fin.last (k + 1)) = v)).card = Hc k v := by
  unfold Hc
  apply card_nbij' (fun g => Fin.init g) (fun g => (Fin.snoc g v : Fin (k + 2) → ℕ))
  · intro g hg
    simp only [coe_filter, Set.mem_setOf_eq, mem_codeF] at hg ⊢
    obtain ⟨hc, hl⟩ := hg
    refine ⟨⟨fun a b hab => hc.1 (Fin.castSucc_le_castSucc_iff.2 hab), fun i => ?_⟩, ?_⟩
    · simp only [Fin.init]; exact hc.2 _
    · simp only [Fin.init]; rw [← hl]; exact hc.1 (Fin.le_last _)
  · intro g hg
    simp only [coe_filter, Set.mem_setOf_eq, mem_codeF] at hg ⊢
    exact ⟨snoc_code hg.1 hg.2 hv, by simp⟩
  · intro g hg
    simp only [coe_filter, Set.mem_setOf_eq] at hg
    rw [← hg.2]
    exact Fin.snoc_init_self g
  · intro g _
    exact Fin.init_snoc _ _

theorem hc_split (k v : ℕ) : Hc k (v + 1) =
    Hc k v + ((codeF (k + 1)).filter (fun g => g (Fin.last k) = v + 1)).card := by
  unfold Hc
  rw [← card_union_of_disjoint]
  · congr 1
    ext g
    simp only [mem_filter, mem_union]
    by_cases hm : g ∈ codeF (k + 1) <;> simp only [hm, true_and, false_and, or_false] <;> omega
  · rw [disjoint_filter]
    intro g _ h1 h2
    omega

theorem hc_top (k v : ℕ) (hv : k ≤ v) : Hc k v = (codeF (k + 1)).card := by
  unfold Hc
  congr 1
  apply filter_true_of_mem
  intro g hg
  rw [mem_codeF] at hg
  exact le_trans (hg.2 _) (by simp [hv])

theorem hc_base : Hc 0 0 = 1 := by
  unfold Hc
  rw [card_eq_one]
  refine ⟨fun _ => 0, ?_⟩
  ext g
  simp only [mem_filter, mem_singleton, mem_codeF]
  constructor
  · rintro ⟨-, h⟩
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact Nat.le_zero.1 h
  · rintro rfl
    exact ⟨⟨fun _ _ _ => le_refl _, fun _ => Nat.zero_le _⟩, le_refl _⟩

theorem hc_bal (k : ℕ) : ∀ v ≤ k, (Hc k v : ℤ) = Bal (k + 1) v := by
  induction k with
  | zero =>
    intro v hv
    rw [Nat.le_zero.1 hv, hc_base, bal_zero]
    simp
  | succ k ih =>
    intro v hv
    induction v with
    | zero =>
      have : Hc (k + 1) 0 = Hc k 0 := by
        rw [← last_eq_count k 0 (by omega)]
        unfold Hc
        congr 1
        apply filter_congr
        intro g _
        omega
      rw [this, ih 0 (Nat.zero_le _), bal_zero, bal_zero]
    | succ v ihv =>
      rw [hc_split, last_eq_count k (v + 1) (by omega)]
      push_cast
      rw [ihv (by omega)]
      have : (Hc k (v + 1) : ℤ) = Bal (k + 1) (v + 1) := by
        rcases Nat.lt_or_ge (v + 1) (k + 1) with h | h
        · exact ih (v + 1) (by omega)
        · have hv1 : v + 1 = k + 1 := by omega
          rw [hc_top k (v + 1) (by omega), ← hc_top k k le_rfl, ih k le_rfl, hv1,
            bal_succ k k, bal_top, add_zero]
      rw [this, bal_succ (k + 1) v]

theorem codes_catalan (m : ℕ) : (codeF m).card = catalan m := by
  rcases m with _ | k
  · have hm : Monotone (default : Fin 0 → ℕ) := fun a => a.elim0
    simp only [codeF, Fintype.piFinset_of_isEmpty]
    rw [catalan_zero, card_eq_one]
    refine ⟨default, ?_⟩
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Subsingleton.elim g default, hm]
  · have h1 := hc_bal k k le_rfl
    rw [hc_top k k le_rfl] at h1
    have h2 : Bal (k + 1) k = catalan (k + 1) := by
      rw [← bal_diag, bal_succ k k, bal_top, add_zero]
    exact_mod_cast h1.trans h2

noncomputable def sur (n k : ℕ) : ℕ :=
  (univ.filter (fun f : Fin n → Fin k => Function.Surjective f)).card

noncomputable def msur (n k : ℕ) : ℕ :=
  (univ.filter (fun f : Fin n → Fin k => Function.Surjective f ∧ Monotone f)).card

theorem miss_count {n k : ℕ} (v : Fin (k + 1)) (P : (Fin n → Fin (k + 1)) → Prop) :
    (univ.filter (fun t : Fin n → Fin (k + 1) =>
      (∀ c, c ≠ v → ∃ i, t i = c) ∧ (∀ i, t i ≠ v) ∧ P t)).card =
    (univ.filter (fun t : Fin n → Fin k =>
      Function.Surjective t ∧ P (fun i => v.succAbove (t i)))).card := by
  symm
  apply card_bij (fun t _ => fun i => v.succAbove (t i))
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    obtain ⟨hs, hP⟩ := ht
    refine ⟨fun c hc => ?_, fun i => Fin.succAbove_ne v (t i), hP⟩
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hc
    obtain ⟨i, rfl⟩ := hs z
    exact ⟨i, rfl⟩
  · intro t _ t' _ he
    funext i
    exact Fin.succAbove_right_injective (congrFun he i)
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    obtain ⟨hc, hv, hP⟩ := ht
    choose t' ht' using fun i => Fin.exists_succAbove_eq (hv i)
    have he : (fun i => v.succAbove (t' i)) = t := funext ht'
    refine ⟨t', ?_, he⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun c => ?_, by rw [he]; exact hP⟩
    obtain ⟨i, hi⟩ := hc (v.succAbove c) (Fin.succAbove_ne v c)
    exact ⟨i, Fin.succAbove_right_injective ((ht' i).trans hi)⟩

theorem cons_count {n k : ℕ} (v : Fin k) (P : (Fin (n + 1) → Fin k) → Prop) :
    (univ.filter (fun f : Fin (n + 1) → Fin k => f 0 = v ∧ P f)).card =
    (univ.filter (fun t : Fin n → Fin k => P (Fin.cons v t : Fin (n + 1) → Fin k))).card := by
  apply card_nbij' (fun f => Fin.tail f) (fun t => (Fin.cons v t : Fin (n + 1) → Fin k))
  · intro f hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hf ⊢
    obtain ⟨h0, hP⟩ := hf
    rw [← h0, Fin.cons_self_tail]
    exact hP
  · intro t ht
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
    exact ⟨Fin.cons_zero _ _, ht⟩
  · intro f hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hf
    rw [← hf.1]
    exact Fin.cons_self_tail f
  · intro t _
    exact Fin.tail_cons _ _

theorem surj_cons_iff {n k : ℕ} (v : Fin k) (t : Fin n → Fin k) :
    Function.Surjective (Fin.cons v t : Fin (n + 1) → Fin k) ↔ ∀ c, c ≠ v → ∃ i, t i = c := by
  constructor
  · intro h c hc
    obtain ⟨i, hi⟩ := h c
    induction i using Fin.cases with
    | zero =>
      have : v = c := by simpa using hi
      exact absurd this.symm hc
    | succ i => exact ⟨i, by simpa using hi⟩
  · intro h c
    by_cases hc : c = v
    · exact ⟨0, by simp [hc]⟩
    · obtain ⟨i, hi⟩ := h c hc
      exact ⟨i.succ, by simp [hi]⟩

/-- Splitting the maps that hit every value except possibly `v`. -/
theorem split_count {n k : ℕ} (v : Fin (k + 1)) (Q : (Fin n → Fin (k + 1)) → Prop) :
    (univ.filter (fun t : Fin n → Fin (k + 1) => (∀ c, c ≠ v → ∃ i, t i = c) ∧ Q t)).card =
    (univ.filter (fun t : Fin n → Fin (k + 1) => Function.Surjective t ∧ Q t)).card +
    (univ.filter (fun t : Fin n → Fin k =>
      Function.Surjective t ∧ Q (fun i => v.succAbove (t i)))).card := by
  rw [← miss_count v Q,
    ← card_filter_add_card_filter_not (p := fun t : Fin n → Fin (k + 1) =>
      Function.Surjective t), filter_filter, filter_filter]
  congr 2
  · ext t
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, hQ⟩, hs⟩; exact ⟨hs, hQ⟩
    · rintro ⟨hs, hQ⟩; exact ⟨⟨fun c _ => hs c, hQ⟩, hs⟩
  · ext t
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, hQ⟩, hs⟩
      refine ⟨h1, fun i hi => hs ?_, hQ⟩
      intro c
      by_cases hc : c = v
      · exact ⟨i, hi.trans hc.symm⟩
      · exact h1 c hc
    · rintro ⟨h1, h2, hQ⟩
      refine ⟨⟨h1, hQ⟩, fun hs => ?_⟩
      obtain ⟨i, hi⟩ := hs v
      exact h2 i hi

theorem sur_succ (n k : ℕ) : sur (n + 1) (k + 1) = (k + 1) * (sur n (k + 1) + sur n k) := by
  unfold sur
  rw [card_eq_sum_card_fiberwise (f := fun f : Fin (n + 1) → Fin (k + 1) => f 0) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))]
  have : ∀ v : Fin (k + 1), ((univ.filter (fun f : Fin (n + 1) → Fin (k + 1) =>
      Function.Surjective f)).filter (fun f => f 0 = v)).card =
      (univ.filter (fun f : Fin n → Fin (k + 1) => Function.Surjective f)).card +
      (univ.filter (fun f : Fin n → Fin k => Function.Surjective f)).card := by
    intro v
    rw [filter_filter]
    have e := cons_count (n := n) v (fun f => Function.Surjective f)
    have e2 : (univ.filter fun f : Fin (n + 1) → Fin (k + 1) => Function.Surjective f ∧ f 0 = v) =
        univ.filter (fun f => f 0 = v ∧ Function.Surjective f) := by
      apply filter_congr; intro f _; exact and_comm
    rw [e2]
    trans (univ.filter (fun t : Fin n → Fin (k + 1) =>
      Function.Surjective (Fin.cons v t : Fin (n + 1) → Fin (k + 1)))).card
    · convert e using 2 <;> (ext; simp)
    simp_rw [surj_cons_iff]
    have := split_count (n := n) v (fun _ => True)
    simp only [and_true] at this
    exact this
  rw [sum_congr rfl (fun v _ => this v), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem mono_cons_zero {k j : ℕ} (t : Fin k → Fin (j + 1)) :
    Monotone (Fin.cons 0 t : Fin (k + 1) → Fin (j + 1)) ↔ Monotone t := by
  constructor
  · intro h a b hab
    have := h (Fin.succ_le_succ_iff.2 hab)
    simpa using this
  · intro h a b hab
    induction a using Fin.cases with
    | zero => simp
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd hab (not_le.2 (Fin.succ_pos a))
      | succ b =>
        simp only [Fin.cons_succ]
        exact h (Fin.succ_le_succ_iff.1 hab)

theorem msur_succ (k j : ℕ) : msur (k + 1) (j + 1) = msur k (j + 1) + msur k j := by
  unfold msur
  have e0 : (univ.filter (fun f : Fin (k + 1) → Fin (j + 1) =>
      Function.Surjective f ∧ Monotone f)) =
      univ.filter (fun f => f 0 = 0 ∧ (Function.Surjective f ∧ Monotone f)) := by
    apply filter_congr
    intro f _
    constructor
    · rintro ⟨hs, hm⟩
      refine ⟨?_, hs, hm⟩
      obtain ⟨i, hi⟩ := hs 0
      have := hm (Fin.zero_le i)
      rw [hi] at this
      exact Fin.le_zero_iff.1 this
    · exact fun h => h.2
  rw [e0]
  trans (univ.filter (fun t : Fin k → Fin (j + 1) =>
      Function.Surjective (Fin.cons 0 t : Fin (k + 1) → Fin (j + 1)) ∧
        Monotone (Fin.cons 0 t : Fin (k + 1) → Fin (j + 1)))).card
  · convert cons_count (0 : Fin (j + 1)) (fun f => Function.Surjective f ∧ Monotone f) using 2 <;>
      (ext; simp)
  simp_rw [surj_cons_iff, mono_cons_zero]
  have hs := split_count (0 : Fin (j + 1)) (fun t : Fin k → Fin (j + 1) => Monotone t)
  convert hs using 2
  · ext t; simp
  · apply congrArg Finset.card; ext t; simp
  apply congrArg Finset.card
  ext t
  simp only [mem_filter, mem_univ, true_and]
  simp only [Fin.succAbove_zero]
  constructor
  · rintro ⟨hs, hm⟩
    exact ⟨hs, fun a b hab => Fin.succ_le_succ_iff.2 (hm hab)⟩
  · rintro ⟨hs, hm⟩
    exact ⟨hs, fun a b hab => Fin.succ_le_succ_iff.1 (hm hab)⟩

theorem sur_zero_left (k : ℕ) : sur 0 k = if k = 0 then 1 else 0 := by
  unfold sur
  rcases k with _ | k
  · simp only [if_true]
    rw [card_eq_one]
    refine ⟨default, ?_⟩
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Subsingleton.elim f default]
    simp only [iff_true]
    intro b; exact b.elim0
  · simp only [Nat.add_one_ne_zero, if_false, card_eq_zero]
    apply filter_false_of_mem
    intro f _ hs
    obtain ⟨i, _⟩ := hs 0
    exact i.elim0

theorem msur_zero_left (k : ℕ) : msur 0 k = if k = 0 then 1 else 0 := by
  rw [← sur_zero_left]
  unfold msur sur
  congr 1
  apply filter_congr
  intro f _
  exact ⟨fun h => h.1, fun h => ⟨h, fun a => a.elim0⟩⟩

theorem sur_zero_right (n : ℕ) : sur (n + 1) 0 = 0 := by
  unfold sur
  rw [card_eq_zero]
  apply filter_false_of_mem
  intro f _ _
  exact (f 0).elim0

theorem msur_zero_right (n : ℕ) : msur (n + 1) 0 = 0 := by
  unfold msur
  rw [card_eq_zero]
  apply filter_false_of_mem
  intro f _ _
  exact (f 0).elim0

theorem sur_eq (n k : ℕ) : sur n k = k.factorial * stirling2 n k := by
  induction n generalizing k with
  | zero =>
    rw [sur_zero_left]
    rcases k with _ | k <;> simp [stirling2]
  | succ n ih =>
    rcases k with _ | k
    · rw [sur_zero_right]; simp [stirling2]
    · rw [sur_succ, ih, ih, stirling2, Nat.factorial_succ]
      ring

def msn : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | _ + 1, 0 => 0
  | k + 1, j + 1 => k.choose j

theorem msur_eq (k j : ℕ) : msur k j = msn k j := by
  induction k generalizing j with
  | zero => rw [msur_zero_left]; rfl
  | succ k ih =>
    rcases j with _ | j
    · rw [msur_zero_right]; rfl
    · rw [msur_succ, ih, ih]
      rcases k with _ | k
      · rcases j with _ | j <;> simp [msn]
      · rcases j with _ | j
        · simp [msn]
        · simp only [msn]
          rw [Nat.choose_succ_succ' k j, add_comm]

theorem msn_zero_of_lt {k j : ℕ} (h : k < j) : msn k j = 0 := by
  rcases k with _ | k
  · rcases j with _ | j
    · omega
    · simp [msn]
  · rcases j with _ | j
    · omega
    · simp only [msn]; exact Nat.choose_eq_zero_of_lt (by omega)

theorem stirling2_zero_of_lt (n k : ℕ) (h : n < k) : stirling2 n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [stirling2]
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [stirling2, ih k (by omega), ih (k + 1) (by omega)]

def Tz (n k : ℕ) : ℤ := ((k.factorial * stirling2 n k : ℕ) : ℤ)

theorem msn_rel (k j : ℕ) :
    ((k : ℤ) + 1) * msn (k + 1) (j + 1) - (k : ℤ) * msn k (j + 1) =
    ((j : ℤ) + 1) * ((msn k (j + 1) : ℤ) + msn k j) := by
  rcases k with _ | k
  · rcases j with _ | j <;> simp [msn]
  · rcases j with _ | j
    · simp [msn]
    · simp only [msn]
      rcases Nat.lt_or_ge k j with hlt | hge
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega : k < j + 1),
          Nat.choose_eq_zero_of_lt (by omega : k + 1 < j + 1)]
        simp
      · have h1 : ((k + 1).choose (j + 1) : ℤ) = (k.choose j : ℤ) + (k.choose (j + 1) : ℤ) := by
          exact_mod_cast Nat.choose_succ_succ' k j
        have h3 : ((k.choose (j + 1) : ℕ) : ℤ) * ((j : ℤ) + 1) = (k.choose j : ℤ) * ((k : ℤ) - j) := by
          have := Nat.choose_succ_right_eq k j
          have e : ((k - j : ℕ) : ℤ) = (k : ℤ) - j := by push_cast [Nat.cast_sub hge]; ring
          rw [← e]
          exact_mod_cast this
        push_cast
        linear_combination ((k : ℤ) + 2) * h1 - h3

theorem ident (n : ℕ) : ∀ j, ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n + k) * Tz n k * msn k j = Tz n j := by
  induction n with
  | zero =>
    intro j
    rcases j with _ | j <;> simp [Tz, stirling2, msn]
  | succ n ih =>
    intro j
    rw [sum_range_succ']
    have t0 : Tz (n + 1) 0 = 0 := by simp [Tz, stirling2]
    rw [t0, mul_zero, zero_mul, add_zero]
    have tr : ∀ k, Tz (n + 1) (k + 1) = ((k : ℤ) + 1) * (Tz n (k + 1) + Tz n k) := by
      intro k
      simp only [Tz, stirling2, Nat.factorial_succ]
      push_cast
      ring
    simp_rw [tr]
    rcases j with _ | j
    · simp [msn, Tz, stirling2]
    · rw [tr j, ← ih (j + 1), ← ih j]
      set φ : ℕ → ℤ := fun m => (-1 : ℤ) ^ (n + m) * (m : ℤ) * Tz n m * msn m (j + 1) with hφ
      have key : ∀ k, (-1 : ℤ) ^ (n + 1 + (k + 1)) * (((k : ℤ) + 1) * (Tz n (k + 1) + Tz n k)) *
          (msn (k + 1) (j + 1) : ℤ) =
          ((j : ℤ) + 1) * ((-1 : ℤ) ^ (n + k) * Tz n k * msn k (j + 1) +
            (-1 : ℤ) ^ (n + k) * Tz n k * msn k j) + (φ k - φ (k + 1)) := by
        intro k
        have := msn_rel k j
        simp only [hφ]
        push_cast
        linear_combination ((-1 : ℤ) ^ (n + k) * Tz n k) * this
      rw [sum_congr rfl (fun k _ => key k), sum_add_distrib, sum_range_sub', ← mul_sum,
        ← sum_add_distrib]
      have p0 : φ 0 = 0 := by simp [hφ]
      have p1 : φ (n + 1) = 0 := by
        simp [hφ, Tz, stirling2_zero_of_lt n (n + 1) (by omega)]
      rw [p0, p1, sub_zero, add_zero]


noncomputable def tfc (k : ℕ) : ℕ := ((codeF k).filter TwinFree).card

theorem cat_sum (m : ℕ) : (catalan m : ℤ) = ∑ j ∈ range (m + 1), (msn m j : ℤ) * (tfc j : ℤ) := by
  have h := count_split (α := Fin m) Comp (fun _ f => Monotone f)
    (fun _ _ _ hs hc ht => comp_phi_iff hs hc ht)
  rw [← codes_count, codes_catalan, Fintype.card_fin] at h
  rw [h]
  push_cast
  apply sum_congr rfl
  intro j _
  rw [← msur_eq]
  unfold msur tfc
  congr 2
  apply congrArg Finset.card
  ext f
  simp

theorem card_filter_congr' {β : Type*} {s : Finset β} {p q : β → Prop} {ip : DecidablePred p}
    {iq : DecidablePred q} (h : ∀ x, p x ↔ q x) :
    (@Finset.filter β p ip s).card = (@Finset.filter β q iq s).card := by
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, h]

theorem semi_count (n : ℕ) :
    (Nat.card {r : Fin n → Fin n → Prop // IsSemiorder r} : ℤ) = a n := by
  have hL := count_split (α := Fin n) (fun _ => True) (fun _ _ => True)
    (fun _ _ _ _ _ _ => Iff.rfl)
  have h1 : Nat.card {r : Fin n → Fin n → Prop // IsSemiorder r} =
      ∑ k ∈ range (n + 1), sur n k * tfc k := by
    refine Eq.trans ?_ (hL.trans ?_)
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact card_filter_congr' (fun r => by simp)
    · rw [Fintype.card_fin]
      apply sum_congr rfl
      intro k _
      exact congrArg₂ (· * ·) (by unfold sur; exact card_filter_congr' (fun f => by simp)) rfl
  rw [h1]
  push_cast
  have s1 : ∀ k ∈ range (n + 1), (sur n k : ℤ) * (tfc k : ℤ) =
      (∑ i ∈ range (n + 1), (-1 : ℤ) ^ (n + i) * Tz n i * msn i k) * (tfc k : ℤ) := by
    intro k _
    rw [ident, sur_eq, Tz]
  rw [sum_congr rfl s1]
  simp_rw [sum_mul]
  rw [sum_comm]
  unfold a
  apply sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have hc := cat_sum i
  have hext : ∑ j ∈ range (i + 1), (msn i j : ℤ) * (tfc j : ℤ) =
      ∑ j ∈ range (n + 1), (msn i j : ℤ) * (tfc j : ℤ) := by
    apply sum_subset (range_subset_range.2 (by omega))
    intro j hj hj'
    rw [mem_range] at hj'
    rw [msn_zero_of_lt (by omega)]
    simp
  rw [hext] at hc
  rw [show ((catalan i * i.factorial * stirling2 n i : ℕ) : ℤ) = Tz n i * (catalan i : ℤ) by
    unfold Tz; push_cast; ring, hc]
  simp only [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

end OMA.P_oeis_a006531_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a006531_c2.main :=
  ⟨OMA.P_oeis_a006531_c2.former_part, OMA.P_oeis_a006531_c2.semi_count⟩

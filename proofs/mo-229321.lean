import OMAStatements.S_mo_229321
import Mathlib
-- Credit: @pankajarm

theorem x110d_four {α : Type*} [DecidableEq α] (f : α → α) :
    ∀ s : Finset α, (∀ a ∈ s, f a ∈ s) → (∀ a ∈ s, f (f (f (f a))) = a) →
      (∀ a ∈ s, f (f a) ≠ a) → 4 ∣ s.card := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro hin h4 h2
  rcases s.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · simp [he]
  have hinj : ∀ b ∈ s, ∀ c ∈ s, f b = f c → b = c := by
    intro b hb c hc h
    rw [← h4 b hb, ← h4 c hc, h]
  have m1 := hin a ha
  have m2 := hin _ m1
  have m3 := hin _ m2
  have d02 : f (f a) ≠ a := h2 a ha
  have d13 : f (f (f a)) ≠ f a := h2 _ m1
  have d01 : f a ≠ a := fun h => d02 (by rw [h, h])
  have d12 : f (f a) ≠ f a := fun h => d01 (hinj _ m1 _ ha h)
  have d23 : f (f (f a)) ≠ f (f a) := fun h => d12 (hinj _ m2 _ m1 h)
  have d03 : f (f (f a)) ≠ a := fun h => d01 (by
    have := h4 a ha
    rw [h] at this
    exact this)
  set o : Finset α := {a, f a, f (f a), f (f (f a))} with ho
  have hosub : o ⊆ s := by
    intro b hb
    simp only [ho, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> assumption
  have hoc : o.card = 4 := by
    rw [ho, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair d23.symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨d12.symm, d13.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨d01.symm, d02.symm, d03.symm⟩
  have hlt : s \ o ⊂ s := by
    apply Finset.sdiff_ssubset hosub
    exact ⟨a, by simp [ho]⟩
  have hrec := ih (s \ o) hlt ?_ ?_ ?_
  · have hc := Finset.card_sdiff_of_subset hosub
    rw [hoc] at hc
    have hle := Finset.card_le_card hosub
    rw [hoc] at hle
    omega
  · intro b hb
    rw [Finset.mem_sdiff] at hb ⊢
    refine ⟨hin b hb.1, fun hfb => hb.2 ?_⟩
    simp only [ho, Finset.mem_insert, Finset.mem_singleton] at hfb ⊢
    rcases hfb with h | h | h | h
    · right; right; right
      have := h4 b hb.1
      rw [h] at this
      exact this.symm
    · left; exact hinj _ hb.1 _ ha h
    · right; left; exact hinj _ hb.1 _ m1 h
    · right; right; left; exact hinj _ hb.1 _ m2 h
  · intro b hb; exact h4 b (Finset.mem_sdiff.mp hb).1
  · intro b hb; exact h2 b (Finset.mem_sdiff.mp hb).1

theorem x110d_count (p : ℕ) [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1} % 4 = 3 ∧
    Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1} ≤ 2 * p := by
  classical
  have hp2 : p ≠ 2 := by intro h; subst h; norm_num at hp4
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this
    exact hp2 this
  obtain ⟨i, hi⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
  -- hi : -1 = i * i
  set S := (Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun xy => xy.2 ^ 2 = xy.1 ^ 3 - xy.1) with hS
  have hN : Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hN]
  constructor
  · have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun xy => xy.2 = 0)
    have h0 : (S.filter (fun xy => xy.2 = 0)).card = 3 := by
      have : S.filter (fun xy => xy.2 = 0) = {((0 : ZMod p), (0 : ZMod p)), (1, 0), (-1, 0)} := by
        ext ⟨x, y⟩
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, rfl⟩
          have : x * (x - 1) * (x + 1) = 0 := by rw [← sub_eq_zero] at h1; linear_combination -h1
          rcases mul_eq_zero.mp this with h | h
          · rcases mul_eq_zero.mp h with h | h
            · left; exact ⟨h, rfl⟩
            · right; left; exact ⟨sub_eq_zero.mp h, rfl⟩
          · right; right; exact ⟨eq_neg_of_add_eq_zero_left h, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨?_, rfl⟩ <;> ring
      rw [this]
      have n01 : (0 : ZMod p) ≠ 1 := zero_ne_one
      have n0m : (0 : ZMod p) ≠ -1 := by
        intro h; apply n01; linear_combination -h
      have n1m : (1 : ZMod p) ≠ -1 := by
        intro h; apply h2ne; linear_combination h
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; exact n1m (Prod.mk.injEq _ _ _ _ ▸ h).1
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true, not_or]
        exact ⟨n01, n0m⟩
    have h1 : 4 ∣ (S.filter (fun xy => ¬ xy.2 = 0)).card := by
      apply x110d_four (fun xy => (-xy.1, i * xy.2))
      · intro a ha
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        refine ⟨?_, ?_⟩
        · linear_combination (i * i) * ha.1 - (a.1 ^ 3 - a.1) * hi
        · exact mul_ne_zero (by rintro rfl; simp at hi) ha.2
      · intro a _
        ext
        · simp
        · simp only
          linear_combination (-(i * i) * a.2 + a.2) * hi
      · intro a ha
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        intro h
        have := congrArg Prod.snd h
        simp only at this
        apply ha.2
        have h3 : (2 : ZMod p) * a.2 = 0 := by linear_combination -this - a.2 * hi
        exact (mul_eq_zero.mp h3).resolve_left h2ne
    omega
  · have := Finset.card_le_mul_card_image_of_maps_to (s := S) (t := Finset.univ) (f := Prod.fst)
      (fun _ _ => Finset.mem_univ _) 2 ?_
    · rw [Finset.card_univ, ZMod.card] at this
      exact this
    intro x _
    rcases (S.filter (fun a => a.1 = x)).eq_empty_or_nonempty with he | ⟨⟨x0, y0⟩, h0⟩
    · simp [he]
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at h0
    obtain ⟨h0, rfl⟩ := h0
    calc (S.filter (fun a => a.1 = x0)).card ≤ ({(x0, y0), (x0, -y0)} : Finset _).card := by
          apply Finset.card_le_card
          intro ⟨x, y⟩ hxy
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
          obtain ⟨h1, rfl⟩ := hxy
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
          have : (y - y0) * (y + y0) = 0 := by linear_combination h1 - h0
          rcases mul_eq_zero.mp this with h | h
          · left; exact sub_eq_zero.mp h
          · right; exact eq_neg_of_add_eq_zero_left h
      _ ≤ 2 := Finset.card_le_two

theorem x110d_notdvd (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) :
    ¬ (p : ℤ) ∣ OMA.S_mo_229321.a p := by
  have := Fact.mk hp
  obtain ⟨h1, h2⟩ := x110d_count p hp4
  unfold OMA.S_mo_229321.a
  set N := Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 - xy.1}
  intro hd
  have hd2 : (p : ℤ) ∣ (N : ℤ) := by
    have := dvd_sub (dvd_refl (p : ℤ)) hd
    simpa using this
  rw [Int.natCast_dvd_natCast] at hd2
  obtain ⟨k, hk⟩ := hd2
  have hp0 := hp.pos
  have hk2 : k ≤ 2 := by
    by_contra hc
    push_neg at hc
    have : p * 3 ≤ p * k := Nat.mul_le_mul_left p hc
    omega
  interval_cases k <;> omega

theorem x110d_rel (p : ℕ) (hp : p.Prime) (z : ℂ)
    (hz : z ^ 2 - (OMA.S_mo_229321.a p : ℂ) * z + (p : ℂ) = 0) :
    z / (Real.sqrt p : ℂ) ≠ 0 ∧
    (Real.sqrt p : ℂ) * (z / (Real.sqrt p : ℂ) + (z / (Real.sqrt p : ℂ))⁻¹) =
      (OMA.S_mo_229321.a p : ℂ) := by
  set s : ℂ := (Real.sqrt p : ℂ) with hs
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs2 : s ^ 2 = (p : ℂ) := by
    rw [hs, ← Complex.ofReal_pow, Real.sq_sqrt hp0.le]; simp
  have hs0 : s ≠ 0 := by
    rw [hs]; exact_mod_cast (Real.sqrt_pos.mpr hp0).ne'
  have hz0 : z ≠ 0 := by
    rintro rfl
    have : (p : ℂ) = 0 := by simpa using hz
    exact hp.ne_zero (by exact_mod_cast this)
  refine ⟨div_ne_zero hz0 hs0, ?_⟩
  field_simp
  linear_combination hz + hs2

theorem x110d_int (p : ℕ) (hp : p.Prime) (c : ℂ) (hc : IsIntegral ℤ c)
    (h : (p : ℂ) * c ^ 2 = ((OMA.S_mo_229321.a p) : ℂ) ^ 2) :
    (p : ℤ) ∣ OMA.S_mo_229321.a p := by
  set A := OMA.S_mo_229321.a p
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq : c ^ 2 = algebraMap ℚ ℂ ((A : ℚ) ^ 2 / p) := by
    rw [map_div₀, map_pow, map_intCast, map_natCast, eq_div_iff hp0]
    linear_combination h
  have hi : IsIntegral ℤ ((A : ℚ) ^ 2 / p) := by
    rw [← isIntegral_algebraMap_iff (A := ℚ) (B := ℂ) (algebraMap ℚ ℂ).injective, ← hq]
    exact hc.pow 2
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm' : (m : ℚ) * p = (A : ℚ) ^ 2 := by
    rw [show (algebraMap ℤ ℚ m) = (m : ℚ) from rfl] at hm
    rw [hm]; field_simp
  have hm'' : m * p = A ^ 2 := by exact_mod_cast hm'
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact hpr.dvd_of_dvd_pow (n := 2) ⟨m, by rw [← hm'']; ring⟩

theorem x110d_sq (p : ℕ) (hp : p.Prime) (z : ℂ)
    (hz : z ^ 2 - (OMA.S_mo_229321.a p : ℂ) * z + (p : ℂ) = 0) :
    (p : ℂ) * (z / (Real.sqrt p : ℂ) + (z / (Real.sqrt p : ℂ))⁻¹) ^ 2 =
      (OMA.S_mo_229321.a p : ℂ) ^ 2 := by
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hs2 : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hp0]; simp
  rw [← (x110d_rel p hp z hz).2, mul_pow, hs2]

theorem OMA.solution : type_of% @OMA.S_mo_229321.main := by
  constructor
  · intro p hp hp4 n hn z hz hw
    set w := z / (Real.sqrt p : ℂ)
    have hw0 : w ≠ 0 := (x110d_rel p hp z hz).1
    have hinv : w⁻¹ = w ^ (n - 1) := by
      rw [inv_eq_of_mul_eq_one_right]
      rw [← pow_succ', Nat.sub_add_cancel hn, hw]
    have hwi : IsIntegral ℤ w := IsIntegral.of_pow hn (by rw [hw]; exact isIntegral_one)
    have hc : IsIntegral ℤ (w + w⁻¹) := by
      rw [hinv]; exact hwi.add (hwi.pow _)
    exact x110d_notdvd p hp hp4 (x110d_int p hp _ hc (x110d_sq p hp z hz))
  · set P : Set ℕ := {p | p.Prime ∧ p % 4 = 1} with hP
    have hPinf : P.Infinite := by
      have := Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by norm_num)
      convert this using 1
      ext p
      simp only [hP, Set.mem_ofPred_eq, Nat.ModEq]
    have hroot : ∀ p : ℕ, ∃ z : ℂ, z ^ 2 - (OMA.S_mo_229321.a p : ℂ) * z + (p : ℂ) = 0 := by
      intro p
      obtain ⟨z, hz⟩ := exists_quadratic_eq_zero (K := ℂ) (a := 1) (b := -(OMA.S_mo_229321.a p : ℂ))
        (c := (p : ℂ)) one_ne_zero (IsAlgClosed.exists_eq_mul_self _)
      exact ⟨z, by linear_combination hz⟩
    choose g hg using hroot
    let f : ℕ → ℂ := fun p => g p / (Real.sqrt p : ℂ)
    have hinj : Set.InjOn f P := by
      intro p hp q hq hpq
      by_contra hne
      have e1 := x110d_sq p hp.1 (g p) (hg p)
      have e2 := x110d_sq q hq.1 (g q) (hg q)
      have hfq : f p = f q := hpq
      simp only [f] at hfq
      rw [hfq] at e1
      set c := (g q / (Real.sqrt q : ℂ) + (g q / (Real.sqrt q : ℂ))⁻¹)
      have e3 : ((OMA.S_mo_229321.a p : ℂ) ^ 2) * q = ((OMA.S_mo_229321.a q : ℂ) ^ 2) * p := by
        rw [← e1, ← e2]; ring
      have e4 : (OMA.S_mo_229321.a p) ^ 2 * (q : ℤ) = (OMA.S_mo_229321.a q) ^ 2 * p := by
        exact_mod_cast e3
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.1
      have hd : (p : ℤ) ∣ (OMA.S_mo_229321.a p) ^ 2 * (q : ℤ) := ⟨(OMA.S_mo_229321.a q) ^ 2, by rw [e4]; ring⟩
      rcases hpr.dvd_or_dvd hd with h | h
      · exact x110d_notdvd p hp.1 hp.2 (hpr.dvd_of_dvd_pow h)
      · rw [Int.natCast_dvd_natCast] at h
        exact hne ((Nat.prime_dvd_prime_iff_eq hp.1 hq.1).mp h)
    apply Set.Infinite.mono _ ((Set.infinite_image_iff hinj).mpr hPinf)
    rintro w ⟨p, hp, rfl⟩
    exact ⟨p, hp.1, hp.2, g p, hg p, rfl⟩

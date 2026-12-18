import OMAStatements.S_mo_396440
import Mathlib
-- Credit: @pankajarm

namespace OMA.X241w3D
open OMA.S_mo_396440

theorem p1a (f : SeriesQ) : (∀ n : Nat, derivQ f n = 0) ↔ (∀ n : Nat, n ≥ 1 → f n = 0) := by
  constructor
  · intro h n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := h m
    unfold derivQ at this
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (by positivity)
    · exact h'
  · intro h n
    unfold derivQ
    rw [h (n + 1) (by omega), mul_zero]

theorem p1b (ω : SeriesQ) : derivQ (antiderivQ ω) = ω := by
  funext n
  show ((n + 1 : Nat) : Rat) * (ω n * (((n + 1 : Nat) : Rat)⁻¹)) = ω n
  have : ((n + 1 : Nat) : Rat) ≠ 0 := by positivity
  field_simp

theorem p1c (f : LaurentQ) : derivLaurentQ f (-1) = 0 := by
  simp [derivLaurentQ]

theorem p1d (ω : LaurentQ) (k : Int) :
    ω k = residueFormQ (ω (-1)) k + derivLaurentQ (antiderivLaurentQ ω) k := by
  unfold residueFormQ derivLaurentQ antiderivLaurentQ
  by_cases hk : k = -1
  · subst hk
    simp
  · rw [if_neg hk, if_neg (by omega : k + 1 ≠ 0), add_sub_cancel_right, zero_add]
    have : ((k + 1 : Int) : Rat) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    push_cast at this ⊢
    field_simp

theorem p1e (ω : LaurentQ) : (∃ f : LaurentQ, derivLaurentQ f = ω) ↔ ω (-1) = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    exact p1c f
  · intro h
    refine ⟨antiderivLaurentQ ω, funext fun k => ?_⟩
    have hd := p1d ω k
    rw [h] at hd
    have hr : residueFormQ 0 k = 0 := by simp [residueFormQ]
    rw [hr, zero_add] at hd
    exact hd.symm

theorem p2a (p : Nat) (hp : p ≥ 2) (m : Nat) :
    derivP p hp (monoSeriesP p hp (p * m)) = zeroSeriesP p hp := by
  funext n
  apply Fin.ext
  show ((n + 1) * (monoSeriesP p hp (p * m) (n + 1)).val) % p = 0
  unfold monoSeriesP
  split_ifs with h
  · show ((n + 1) * 1) % p = 0
    rw [mul_one, h, Nat.mul_mod_right]
  · show ((n + 1) * 0) % p = 0
    simp

theorem p2b (p : Nat) (hp : p ≥ 2) (f : SeriesP p) (m : Nat) :
    (derivP p hp f (p * m + (p - 1))).val = 0 := by
  show ((p * m + (p - 1) + 1) * (f (p * m + (p - 1) + 1)).val) % p = 0
  have : p * m + (p - 1) + 1 = p * (m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.mul_assoc, Nat.mul_mod_right]

theorem p2c (p : Nat) (hp : p ≥ 2) (ω : SeriesP p) :
    (∃ m : Nat, (ω (p * m + (p - 1))).val ≠ 0) → ¬ ∃ f : SeriesP p, derivP p hp f = ω := by
  rintro ⟨m, hm⟩ ⟨f, rfl⟩
  exact hm (p2b p hp f m)

theorem p2d (p : Nat) (hp : p ≥ 2) (m : Nat) :
    ¬ ∃ f : SeriesP p, derivP p hp f = monoSeriesP p hp (p * m + (p - 1)) := by
  apply p2c p hp
  refine ⟨m, ?_⟩
  simp [monoSeriesP]

theorem p3a (p : Nat) (hp : p ≥ 2) (f : SeriesP p) :
    cartierOp p (derivP p hp f) = zeroSeriesP p hp := by
  funext m
  apply Fin.ext
  exact p2b p hp f m

theorem modlem (p m : Nat) (hp : p ≥ 2) : (p * m + (p - 1)) % p = p - 1 := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem divlem (p m : Nat) (hp : p ≥ 2) : (p * m + (p - 1)) / p = m := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

theorem p3b (p : Nat) (hp : p ≥ 2) (g : SeriesP p) : cartierOp p (invCartier p hp g) = g := by
  funext m
  simp only [cartierOp, invCartier]
  rw [if_pos (modlem p m hp), divlem p m hp]

theorem p3c (p : Nat) (hprime : IsPrimeNat p) (f : SeriesP p) :
    derivP p hprime.1 f = zeroSeriesP p hprime.1 ↔ ∀ k : Nat, ¬ (p ∣ k) → (f k).val = 0 := by
  have pp : Nat.Prime p := Nat.prime_def.mpr hprime
  constructor
  · intro h k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; exact absurd (dvd_zero p) hk
      · omega⟩
    have := congrArg (fun g => (g n).val) h
    change ((n + 1) * (f (n + 1)).val) % p = 0 at this
    have hd := Nat.dvd_of_mod_eq_zero this
    rcases (Nat.Prime.dvd_mul pp).mp hd with h1 | h1
    · exact absurd h1 hk
    · exact Nat.eq_zero_of_dvd_of_lt h1 (f (n + 1)).isLt
  · intro h
    funext n
    apply Fin.ext
    show ((n + 1) * (f (n + 1)).val) % p = 0
    by_cases hc : p ∣ n + 1
    · exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hc _)
    · rw [h (n + 1) hc, Nat.mul_zero, Nat.zero_mod]

theorem notdvd (p n : Nat) (hp : p ≥ 2) (h : ¬ n % p = p - 1) : ¬ p ∣ n + 1 := by
  intro hd
  have e := Nat.div_add_mod n p
  have hlt := Nat.mod_lt n (by omega : p > 0)
  have : (n + 1) % p = n % p + 1 := by
    conv_lhs => rw [← e]
    rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h0 := Nat.mod_eq_zero_of_dvd hd
  omega

theorem p3d (p : Nat) (hprime : IsPrimeNat p) (ω : SeriesP p) :
    ∃ F : SeriesP p,
      ω = addSeriesP hprime.1 (invCartier p hprime.1 (cartierOp p ω)) (derivP p hprime.1 F) := by
  have pp : Nat.Prime p := Nat.prime_def.mpr hprime
  have hp := hprime.1
  have : Fact (Nat.Prime p) := ⟨pp⟩
  have : NeZero p := ⟨by omega⟩
  refine ⟨fun k => ⟨((((ω (k - 1)).val : ZMod p)) * ((k : Nat) : ZMod p)⁻¹).val,
    ZMod.val_lt _⟩, ?_⟩
  funext n
  apply Fin.ext
  show (ω n).val = ((invCartier p hp (cartierOp p ω) n).val + ((n + 1) *
    (((((ω (n + 1 - 1)).val : ZMod p)) * ((n + 1 : Nat) : ZMod p)⁻¹).val)) % p) % p
  by_cases hc : n % p = p - 1
  · have e := Nat.div_add_mod n p
    have hinv : invCartier p hp (cartierOp p ω) n = ω n := by
      simp only [invCartier, cartierOp]
      rw [if_pos hc, ← hc, e]
    have hdv : p ∣ n + 1 := ⟨n / p + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
    rw [hinv, Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hdv _), Nat.add_zero,
      Nat.mod_eq_of_lt (ω n).isLt]
  · have hinv : (invCartier p hp (cartierOp p ω) n).val = 0 := by
      simp only [invCartier]
      rw [if_neg hc]
    have hnd := notdvd p n hp hc
    have hy : ((n + 1 : Nat) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hnd
    rw [hinv, Nat.zero_add, Nat.mod_mod, Nat.add_sub_cancel, ← ZMod.val_natCast, Nat.cast_mul,
      ZMod.natCast_zmod_val, mul_comm (((ω n).val : ZMod p)), ← mul_assoc, mul_inv_cancel₀ hy,
      one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (ω n).isLt]

theorem p3e (p : Nat) (hprime : IsPrimeNat p) (ω : SeriesP p) :
    (∃ F : SeriesP p, derivP p hprime.1 F = ω) ↔ cartierOp p ω = zeroSeriesP p hprime.1 := by
  constructor
  · rintro ⟨F, rfl⟩
    exact p3a p hprime.1 F
  · intro h
    obtain ⟨F, hF⟩ := p3d p hprime ω
    refine ⟨F, ?_⟩
    rw [h] at hF
    funext n
    apply Fin.ext
    have := congrArg (fun g => (g n).val) hF
    change (ω n).val = ((invCartier p hprime.1 (zeroSeriesP p hprime.1) n).val
      + (derivP p hprime.1 F n).val) % p at this
    have h0 : (invCartier p hprime.1 (zeroSeriesP p hprime.1) n).val = 0 := by
      simp only [invCartier]
      split_ifs <;> rfl
    rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (derivP p hprime.1 F n).isLt] at this
    exact this.symm

theorem p4a (p : Nat) (hp : p ≥ 2) (f : LaurentP p) (m : Int) :
    (derivLaurentP p hp f (Int.ofNat p * m - 1)).val = 0 := by
  show (((Int.ofNat p * m - 1 + 1) * ((f (Int.ofNat p * m - 1 + 1)).val : Int)) % (p : Int)).toNat = 0
  rw [sub_add_cancel, Int.ofNat_eq_natCast, mul_assoc, Int.mul_emod_right]
  rfl

theorem p4b (p : Nat) (hp : p ≥ 2) (m : Int) :
    ¬ ∃ f : LaurentP p, derivLaurentP p hp f = laurentMonoP p hp (Int.ofNat p * m - 1) := by
  rintro ⟨f, hf⟩
  have := congrArg (fun g => (g (Int.ofNat p * m - 1)).val) hf
  rw [p4a] at this
  simp [laurentMonoP] at this

theorem p4c (p : Nat) (hp : p ≥ 2) : ∃ f : LaurentP p,
      LaurentFinite p f ∧ (∀ k, (derivLaurentP p hp f k).val = 0) ∧
      ¬ ∃ g : SeriesP p, toPunctured p hp g = f := by
  refine ⟨laurentMonoP p hp (-(p : Int)), ⟨p, fun k hk => ?_⟩, fun k => ?_, ?_⟩
  · unfold laurentMonoP
    rw [if_neg]
    intro h
    subst h
    simp at hk
  · show (((k + 1) * ((laurentMonoP p hp (-(p : Int)) (k + 1)).val : Int)) % (p : Int)).toNat = 0
    unfold laurentMonoP
    split_ifs with h
    · rw [h]
      simp
    · simp
  · rintro ⟨g, hg⟩
    have := congrArg (fun f => (f (-(p : Int))).val) hg
    simp only [toPunctured, laurentMonoP] at this
    rw [if_pos (by omega)] at this
    simp at this

end OMA.X241w3D

theorem OMA.solution : type_of% @OMA.S_mo_396440.main :=
  ⟨⟨OMA.X241w3D.p1a, OMA.X241w3D.p1b, OMA.X241w3D.p1c, OMA.X241w3D.p1d, OMA.X241w3D.p1e⟩,
   ⟨OMA.X241w3D.p2a, OMA.X241w3D.p2b, OMA.X241w3D.p2c, OMA.X241w3D.p2d⟩,
   ⟨OMA.X241w3D.p3a, OMA.X241w3D.p3b, OMA.X241w3D.p3c, OMA.X241w3D.p3d, OMA.X241w3D.p3e⟩,
   ⟨OMA.X241w3D.p4a, OMA.X241w3D.p4b⟩, OMA.X241w3D.p4c⟩

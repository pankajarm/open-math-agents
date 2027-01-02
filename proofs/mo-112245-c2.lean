import OMAStatements.S_mo_112245_c2
import Mathlib.Tactic.Group

open OMA.S_mo_112245_c2

variable {K : Type} [Field K] {q z r : Kˣ} {N : ℕ}

private lemma exchange (x : Kˣ) (a : ℤ) (n : ℕ) : (x^a)^n = (x^n)^a := by
  rw [← zpow_natCast, ← zpow_mul, zpow_mul' x a, zpow_natCast]

private lemma vanish (u : Kˣ) : cl q u = 1 ↔ ∃ k : ℤ, q^k = u :=
  (QuotientGroup.eq_one_iff u).trans Subgroup.mem_zpowers_iff

private lemma tors [NeZero N] (hz : IsPrimitiveRoot z N) (hr : r^N = q) (x : Tate q) :
    x^N = 1 ↔ ∃ a b, x = coord q z r a b := by
  constructor
  · obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers q) x
    change (cl q u)^N = 1 → _
    rw [← map_pow, vanish]
    rintro ⟨b,hb⟩
    have hu : u / r^b ∈ rootsOfUnity N K := by
      rw [mem_rootsOfUnity, div_pow, exchange, hr,hb,div_self']
    obtain ⟨a,_,ha⟩ := hz.eq_pow_of_mem_rootsOfUnity hu
    refine ⟨a,b,?_⟩
    rw [coord,zpow_natCast,ha,div_mul_cancel]
    rfl
  rintro ⟨a,b,rfl⟩
  rw [coord, ← map_pow, vanish]
  exact ⟨b,by rw [mul_pow,exchange,exchange r,hz.pow_eq_one,hr,one_zpow,one_mul]⟩

private lemma period (h : Function.Injective (fun a : ℤ => q^a))
    (hz : IsPrimitiveRoot z N) (hr : r^N = q) (a b : ℤ) :
    coord q z r a b = 1 ↔ (N : ℤ) ∣ a ∧ (N : ℤ) ∣ b := by
  rw [coord,vanish,← hz.zpow_eq_one_iff_dvd]
  constructor
  · rintro ⟨k,hk⟩
    have e := congrArg (fun u => u^N) hk
    rw [mul_pow,exchange z,exchange r,hz.pow_eq_one,hr,one_zpow,one_mul,
      ← zpow_natCast,← zpow_mul] at e
    have hb : k * (N:ℤ) = b := h e
    rw [← hb,zpow_mul',zpow_natCast,hr] at hk
    exact ⟨mul_right_cancel ((hk.symm).trans (one_mul _).symm),⟨k,hb.symm.trans (mul_comm _ _)⟩⟩
  rintro ⟨e,k,rfl⟩
  exact ⟨k,by rw [e,one_mul,zpow_mul,zpow_natCast,hr]⟩

private lemma action (σ : Kˣ ≃* Kˣ) (hq : σ q = q) (hz : σ z = z)
    (c : ℤ) (hc : σ r = z^c * r) (a b : ℤ) :
    move q σ hq (coord q z r a b) = coord q z r (a+c*b) b := by
  change cl q (σ (z^a*r^b)) = _
  rw [map_mul, map_zpow, map_zpow, hz,hc,mul_zpow,coord,zpow_add,zpow_mul,mul_assoc]

private lemma torusPart (q z r : Kˣ) (a b c : ℤ) :
    coord q z r (a+c) b / coord q z r a b = cl q (z^c) := by
  rw [div_eq_iff_eq_mul,coord,coord,← map_mul,zpow_add]
  congr 1
  ac_rfl

private lemma higher {H : Type} [Group H] {x : ℕ → H} {ℓ : ℕ}
    (hx : ∀ n, x (n+1)^ℓ = x n) (n k : ℕ) : (x (n+k))^(ℓ^k) = x n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_mul,← Nat.add_assoc,hx,ih]

theorem OMA.solution : type_of% @OMA.S_mo_112245_c2.main := by
  intro K _ ℓ hp q z r I order hz hr cz cr hq fixed tame
  have : NeZero ℓ := ⟨hp.ne_zero⟩
  have per (n : ℕ) (a b : ℤ) : coord q (z n) (r n) a b = 1 ↔
      ((ℓ:ℤ)^n ∣ a) ∧ ((ℓ:ℤ)^n ∣ b) := by
    simpa using period order (hz n) (hr n) a b
  have act (σ) (h : σ ∈ I) (n : ℕ) : ∃ c : ℤ, ∀ a b,
      move q σ (hq σ h) (coord q (z n) (r n) a b) =
        coord q (z n) (r n) (a+c*b) b := by
    have e : σ (r n) / r n ∈ rootsOfUnity (ℓ^n) K := by
      rw [mem_rootsOfUnity,div_pow,← map_pow,hr,hq σ h,div_self']
    obtain ⟨i,_,hi⟩ := (hz n).eq_pow_of_mem_rootsOfUnity e
    exact ⟨i,action σ (hq σ h) (fixed σ h n) i (by rw [zpow_natCast,hi,div_mul_cancel])⟩
  have ct (a b : ℤ) : tower ℓ q (fun n => coord q (z n) (r n) a b) := by
    constructor
    · exact (per 0 a b).mpr (by simp)
    intro n
    change (coord q (z (n+1)) (r (n+1)) a b)^ℓ = coord q (z n) (r n) a b
    rw [coord,← map_pow,mul_pow,exchange,exchange (r _),cz,cr]
    rfl
  refine ⟨fun n => tors (hz n) (hr n),per,ct,act,?_⟩
  intro x hx
  have rep (n) : ∃ a b, x n = coord q (z n) (r n) a b := by
    apply (tors (hz n) (hr n) (x n)).mp
    simpa [hx.1] using higher (x := x) (ℓ := ℓ) hx.2 0 n
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro ht σ h n
    obtain ⟨a,ha⟩ := ht n
    rw [ha]
    change cl q (σ (z n ^ a)) = _
    rw [map_zpow,fixed σ h n]
  · intro hf n
    obtain ⟨τ,hτ,s,ht⟩ := tame
    obtain ⟨a,b,e⟩ := rep (n+s)
    have ac := action τ (hq τ hτ) (fixed τ hτ (n+s)) ((ℓ:ℤ)^s)
      (r := r (n+s)) (by rw [← Nat.cast_pow, zpow_natCast,ht]) a b
    have equ := hf τ hτ (n+s)
    rw [e,ac] at equ
    have hdiv : coord q (z (n+s)) (r (n+s)) ((ℓ:ℤ)^s*b) 0 = 1 := by
      have he := torusPart q (z (n+s)) (r (n+s)) a b ((ℓ:ℤ)^s*b)
      rw [equ,div_self'] at he
      simpa [coord] using he.symm
    have hd := ((per _ _ _).mp hdiv).1
    rw [add_comm n s,pow_add] at hd
    have hd' : (ℓ:ℤ)^n ∣ b := Int.dvd_of_mul_dvd_mul_left (show (ℓ:ℤ)^s ≠ 0 from pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) hd
    refine ⟨a,?_⟩
    have low : x n = coord q (z n) (r n) a b := by
      rw [← higher (x := x) (ℓ := ℓ) hx.2 n s,e]
      exact higher (x := fun i => coord q (z i) (r i) a b) (ℓ := ℓ) (ct a b).2 n s
    have vanishB := (per n 0 b).mpr ⟨dvd_zero _,hd'⟩
    simp only [coord,one_mul,zpow_zero] at vanishB
    rw [low,coord,map_mul,vanishB]
    exact mul_one (cl q (z n ^ a))
  · intro σ h n
    obtain ⟨a,b,e⟩ := rep n
    obtain ⟨c,hc⟩ := act σ h n
    refine ⟨c*b,?_⟩
    dsimp only
    rw [e,hc,torusPart]

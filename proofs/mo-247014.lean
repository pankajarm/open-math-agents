import OMAStatements.S_mo_247014
import Mathlib.Tactic.Ring

namespace OMA.S_mo_247014_Proof

open OMA.S_mo_247014

private lemma padicVal_unique (p n k₁ k₂ : Nat) (hp : IsPrimeNat p)
    (h1 : PadicVal p n k₁) (h2 : PadicVal p n k₂) : k₁ = k₂ := by
  rcases h1 with ⟨m₁, hm₁, hnd₁⟩
  rcases h2 with ⟨m₂, hm₂, hnd₂⟩
  have hp2 := hp.1
  have hpow_pos : ∀ k, 0 < p ^ k := fun k => Nat.pow_pos (by omega : 0 < p)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff : k₂ = k₁ + (k₂ - k₁) := by omega
    have hmul : p ^ k₁ * m₁ = p ^ k₁ * (p ^ (k₂ - k₁) * m₂) := by
      calc
        p ^ k₁ * m₁ = p ^ k₂ * m₂ := hm₁.symm.trans hm₂
        _ = p ^ (k₁ + (k₂ - k₁)) * m₂ := by rw [← hdiff]
        _ = p ^ k₁ * (p ^ (k₂ - k₁) * m₂) := by rw [pow_add, Nat.mul_assoc]
    have hm1eq : m₁ = p ^ (k₂ - k₁) * m₂ := Nat.eq_of_mul_eq_mul_left (hpow_pos k₁) hmul
    apply hnd₁
    rw [hm1eq, show k₂ - k₁ = (k₂ - k₁ - 1) + 1 by omega, pow_succ]
    exact ⟨p ^ (k₂ - k₁ - 1) * m₂, by ring⟩
  · have hdiff : k₁ = k₂ + (k₁ - k₂) := by omega
    have hmul : p ^ k₂ * m₂ = p ^ k₂ * (p ^ (k₁ - k₂) * m₁) := by
      calc
        p ^ k₂ * m₂ = p ^ k₁ * m₁ := hm₂.symm.trans hm₁
        _ = p ^ (k₂ + (k₁ - k₂)) * m₁ := by rw [← hdiff]
        _ = p ^ k₂ * (p ^ (k₁ - k₂) * m₁) := by rw [pow_add, Nat.mul_assoc]
    have hm2eq : m₂ = p ^ (k₁ - k₂) * m₁ := Nat.eq_of_mul_eq_mul_left (hpow_pos k₂) hmul
    apply hnd₂
    rw [hm2eq, show k₁ - k₂ = (k₁ - k₂ - 1) + 1 by omega, pow_succ]
    exact ⟨p ^ (k₁ - k₂ - 1) * m₁, by ring⟩

private lemma padicVal_mul (p a b k₁ k₂ : Nat) (hp : IsPrimeNat p)
    (h1 : PadicVal p a k₁) (h2 : PadicVal p b k₂) : PadicVal p (a * b) (k₁ + k₂) := by
  rcases h1 with ⟨m₁, hm₁, hnd₁⟩
  rcases h2 with ⟨m₂, hm₂, hnd₂⟩
  refine ⟨m₁ * m₂, ?_, ?_⟩
  · rw [hm₁, hm₂, pow_add]; ring
  · intro hdvd
    rcases hp.2 m₁ m₂ hdvd with h | h
    · exact hnd₁ h
    · exact hnd₂ h

private lemma padicVal_pow (p k : Nat) (hp : IsPrimeNat p) : PadicVal p (p ^ k) k := by
  refine ⟨1, by ring, ?_⟩
  intro hdvd
  have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hdvd
  have := hp.1
  omega

private lemma padicVal_one (p : Nat) (hp : IsPrimeNat p) : PadicVal p 1 0 := by
  simpa using padicVal_pow p 0 hp

private lemma part3 (p : Nat) (X : EllipticSSK3 p) :
    X.mwRank + listSum X.fiberRanks = 20 ∧
    X.torsOrder * X.torsOrder * p ^ (2 * X.sigma) * X.regDen =
      listProd X.fiberDiscs * X.regNum := by
  constructor
  · have := X.shioda_tate_rank; omega
  · calc
      X.torsOrder * X.torsOrder * p ^ (2 * X.sigma) * X.regDen
          = X.torsOrder * X.torsOrder * (p ^ (2 * X.sigma) * X.regDen) := by ring
      _ = X.torsOrder * X.torsOrder * (X.detTsat * X.regNum) := by rw [X.orth_height_formula]
      _ = (X.torsOrder * X.torsOrder * X.detTsat) * X.regNum := by ring
      _ = listProd X.fiberDiscs * X.regNum := by rw [← X.index_disc_formula]

end OMA.S_mo_247014_Proof

theorem OMA.solution : type_of% @OMA.S_mo_247014.main := by
  open OMA.S_mo_247014 OMA.S_mo_247014_Proof in
  refine ⟨padicVal_unique, padicVal_mul, part3, ?_, ?_, ?_⟩
  · intro p hp X vT vTors vNum vDen hT hTors hNum hDen
    have hL : PadicVal p (X.torsOrder * X.torsOrder * p ^ (2 * X.sigma) * X.regDen)
        (vTors + vTors + 2 * X.sigma + vDen) :=
      padicVal_mul p _ _ _ _ hp
        (padicVal_mul p _ _ _ _ hp
          (padicVal_mul p _ _ _ _ hp hTors hTors)
          (padicVal_pow p (2 * X.sigma) hp))
        hDen
    have hR : PadicVal p (listProd X.fiberDiscs * X.regNum) (vT + vNum) :=
      padicVal_mul p _ _ _ _ hp hT hNum
    rw [(part3 p X).2] at hL
    have heq := padicVal_unique p _ _ _ hp hL hR
    omega
  · intro p hp X vT vTors hNum1 hDen1 hT hTors
    have hL : PadicVal p (X.torsOrder * X.torsOrder * p ^ (2 * X.sigma) * X.regDen)
        (vTors + vTors + 2 * X.sigma + 0) :=
      padicVal_mul p _ _ _ _ hp
        (padicVal_mul p _ _ _ _ hp
          (padicVal_mul p _ _ _ _ hp hTors hTors)
          (padicVal_pow p (2 * X.sigma) hp))
        (by rw [hDen1]; exact padicVal_one p hp)
    have hR : PadicVal p (listProd X.fiberDiscs * X.regNum) (vT + 0) :=
      padicVal_mul p _ _ _ _ hp hT (by rw [hNum1]; exact padicVal_one p hp)
    rw [(part3 p X).2] at hL
    have heq := padicVal_unique p _ _ _ hp hL hR
    omega
  · refine ⟨
      { sigma := 1
        sigma_bounds := by omega
        fiberRanks := [16, 4]
        fiberDiscs := [4, 4]
        mwRank := 0
        torsOrder := 2
        detTsat := 4
        regNum := 1
        regDen := 1
        shioda_tate_rank := rfl
        index_disc_formula := rfl
        orth_height_formula := rfl },
      { sigma := 1
        sigma_bounds := by omega
        fiberRanks := [6, 6, 6]
        fiberDiscs := [3, 3, 3]
        mwRank := 2
        torsOrder := 3
        detTsat := 3
        regNum := 3
        regDen := 1
        shioda_tate_rank := rfl
        index_disc_formula := rfl
        orth_height_formula := rfl },
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

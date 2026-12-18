import OMAStatements.S_mo_30588
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace OMA_mo_30588

open OMA.S_mo_30588

private lemma sumFin_zero {g : Nat} : sumFin (fun _ : Fin g => (0 : Int)) = 0 := by
  induction g with
  | zero => rfl
  | succ g ih => simp [sumFin, ih]

private lemma sumFin_add {g : Nat} (f h : Fin g → Int) :
    sumFin (fun i => f i + h i) = sumFin f + sumFin h := by
  induction g with
  | zero => simp [sumFin]
  | succ g ih =>
    simp only [sumFin, ih]
    ring

private lemma sumFin_mul_left {g : Nat} (k : Int) (f : Fin g → Int) :
    sumFin (fun i => k * f i) = k * sumFin f := by
  induction g with
  | zero => simp [sumFin]
  | succ g ih =>
    simp only [sumFin, ih]
    ring

private lemma sumFin_neg {g : Nat} (f : Fin g → Int) :
    sumFin (fun i => -f i) = -sumFin f := by
  induction g with
  | zero => simp [sumFin]
  | succ g ih =>
    simp only [sumFin, ih]
    ring

private lemma sympForm_self (g : Nat) (v : Vec2 g) : sympForm g v v = 0 := by
  unfold sympForm
  have h : (fun i : Fin g => (v i).1 * (v i).2 - (v i).2 * (v i).1) = fun _ => 0 := by
    funext i; ring
  rw [h, sumFin_zero]

private lemma sympForm_skew (g : Nat) (u v : Vec2 g) : sympForm g u v = -sympForm g v u := by
  unfold sympForm
  have h : (fun i : Fin g => (u i).1 * (v i).2 - (u i).2 * (v i).1) =
      fun i => -((v i).1 * (u i).2 - (v i).2 * (u i).1) := by
    funext i; ring
  rw [h, sumFin_neg]

private lemma sympForm_add_smul_left (g : Nat) (u c v : Vec2 g) (k : Int) :
    sympForm g (fun i => ((u i).1 + k * (c i).1, (u i).2 + k * (c i).2)) v =
      sympForm g u v + k * sympForm g c v := by
  unfold sympForm
  have h : (fun i : Fin g =>
      ((u i).1 + k * (c i).1) * (v i).2 - ((u i).2 + k * (c i).2) * (v i).1) =
      fun i => ((u i).1 * (v i).2 - (u i).2 * (v i).1) +
        k * ((c i).1 * (v i).2 - (c i).2 * (v i).1) := by
    funext i; ring
  rw [h, sumFin_add, sumFin_mul_left]

private lemma sympForm_add_smul_right (g : Nat) (u v c : Vec2 g) (k : Int) :
    sympForm g u (fun i => ((v i).1 + k * (c i).1, (v i).2 + k * (c i).2)) =
      sympForm g u v + k * sympForm g u c := by
  rw [sympForm_skew, sympForm_add_smul_left, sympForm_skew g v u, sympForm_skew g c u]
  ring

private lemma part1a (g : Nat) (c u v : Vec2 g) :
    sympForm g (dehnTwist g c u) (dehnTwist g c v) = sympForm g u v ∧
    dehnTwistInv g c (dehnTwist g c v) = v ∧
    dehnTwist g c (dehnTwistInv g c v) = v := by
  refine ⟨?_, ?_, ?_⟩
  · unfold dehnTwist
    rw [sympForm_add_smul_left, sympForm_add_smul_right, sympForm_add_smul_right,
        sympForm_self, sympForm_skew g c v]
    ring
  · unfold dehnTwistInv dehnTwist
    have h : sympForm g (fun i => ((v i).1 + sympForm g v c * (c i).1,
        (v i).2 + sympForm g v c * (c i).2)) c = sympForm g v c := by
      rw [sympForm_add_smul_left, sympForm_self]; ring
    rw [h]
    funext i; ext <;> dsimp only <;> ring
  · unfold dehnTwist dehnTwistInv
    have hsub : (fun i => ((v i).1 - sympForm g v c * (c i).1,
        (v i).2 - sympForm g v c * (c i).2)) =
        (fun i => ((v i).1 + (-sympForm g v c) * (c i).1,
          (v i).2 + (-sympForm g v c) * (c i).2)) := by
      funext i; ext <;> ring
    have h : sympForm g (fun i => ((v i).1 - sympForm g v c * (c i).1,
        (v i).2 - sympForm g v c * (c i).2)) c = sympForm g v c := by
      rw [hsub, sympForm_add_smul_left, sympForm_self]; ring
    rw [h]
    funext i; ext <;> dsimp only <;> ring

private lemma part1b (g : Nat) (c₁ c₂ v : Vec2 g) :
    (sympForm g c₁ c₂ = 0 →
      dehnTwist g c₁ (dehnTwist g c₂ v) = dehnTwist g c₂ (dehnTwist g c₁ v)) ∧
    (sympForm g c₁ c₂ * sympForm g c₁ c₂ = 1 →
      dehnTwist g c₁ (dehnTwist g c₂ (dehnTwist g c₁ v)) =
      dehnTwist g c₂ (dehnTwist g c₁ (dehnTwist g c₂ v))) := by
  constructor
  · intro h0
    have h0' : sympForm g c₂ c₁ = 0 := by rw [sympForm_skew, h0]; ring
    unfold dehnTwist
    rw [sympForm_add_smul_left, sympForm_add_smul_left, h0, h0']
    funext i; ext <;> dsimp only <;> ring
  · intro h1
    have hskew : sympForm g c₂ c₁ = -sympForm g c₁ c₂ := sympForm_skew g c₂ c₁
    unfold dehnTwist
    have hL1 : sympForm g (fun i => ((v i).1 + sympForm g v c₁ * (c₁ i).1,
        (v i).2 + sympForm g v c₁ * (c₁ i).2)) c₂ =
        sympForm g v c₂ + sympForm g v c₁ * sympForm g c₁ c₂ :=
      sympForm_add_smul_left g v c₁ c₂ (sympForm g v c₁)
    have hL2 : sympForm g (fun i => ((v i).1 + sympForm g v c₁ * (c₁ i).1 +
        (sympForm g v c₂ + sympForm g v c₁ * sympForm g c₁ c₂) * (c₂ i).1,
        (v i).2 + sympForm g v c₁ * (c₁ i).2 +
        (sympForm g v c₂ + sympForm g v c₁ * sympForm g c₁ c₂) * (c₂ i).2)) c₁ =
        sympForm g v c₁ + (sympForm g v c₂ + sympForm g v c₁ * sympForm g c₁ c₂) * -sympForm g c₁ c₂ := by
      have ha := sympForm_add_smul_left g
        (fun i => ((v i).1 + sympForm g v c₁ * (c₁ i).1, (v i).2 + sympForm g v c₁ * (c₁ i).2))
        c₂ c₁ (sympForm g v c₂ + sympForm g v c₁ * sympForm g c₁ c₂)
      dsimp only at ha
      rw [ha, sympForm_add_smul_left, sympForm_self, hskew]; ring
    have hR1 : sympForm g (fun i => ((v i).1 + sympForm g v c₂ * (c₂ i).1,
        (v i).2 + sympForm g v c₂ * (c₂ i).2)) c₁ =
        sympForm g v c₁ + sympForm g v c₂ * -sympForm g c₁ c₂ := by
      rw [sympForm_add_smul_left, hskew]
    have hR2 : sympForm g (fun i => ((v i).1 + sympForm g v c₂ * (c₂ i).1 +
        (sympForm g v c₁ + sympForm g v c₂ * -sympForm g c₁ c₂) * (c₁ i).1,
        (v i).2 + sympForm g v c₂ * (c₂ i).2 +
        (sympForm g v c₁ + sympForm g v c₂ * -sympForm g c₁ c₂) * (c₁ i).2)) c₂ =
        sympForm g v c₂ + (sympForm g v c₁ + sympForm g v c₂ * -sympForm g c₁ c₂) * sympForm g c₁ c₂ := by
      have ha := sympForm_add_smul_left g
        (fun i => ((v i).1 + sympForm g v c₂ * (c₂ i).1, (v i).2 + sympForm g v c₂ * (c₂ i).2))
        c₁ c₂ (sympForm g v c₁ + sympForm g v c₂ * -sympForm g c₁ c₂)
      dsimp only at ha
      rw [ha, sympForm_add_smul_left, sympForm_self]; ring
    rw [hL1, hL2, hR1, hR2]
    funext i; ext <;> dsimp only
    · calc (v i).1 + sympForm g v c₁ * (c₁ i).1 +
            (sympForm g v c₂ + sympForm g v c₁ * sympForm g c₁ c₂) * (c₂ i).1 +
            (sympForm g v c₁ +
              (sympForm g v c₂ + sympForm g v c₁ * sympForm g c₁ c₂) * -sympForm g c₁ c₂) * (c₁ i).1
          = (v i).1 + (2 - sympForm g c₁ c₂ * sympForm g c₁ c₂) * sympForm g v c₁ * (c₁ i).1 -
              sympForm g v c₂ * sympForm g c₁ c₂ * (c₁ i).1 +
              (sympForm g v c₂ + sympForm g v c₁ * sympForm g c₁ c₂) * (c₂ i).1 := by ring
        _ = (v i).1 + (2 - 1) * sympForm g v c₁ * (c₁ i).1 -
              sympForm g v c₂ * sympForm g c₁ c₂ * (c₁ i).1 +
              (sympForm g v c₂ + sympForm g v c₁ * sympForm g c₁ c₂) * (c₂ i).1 := by rw [h1]
        _ = (v i).1 + (2 - 1) * sympForm g v c₂ * (c₂ i).1 +
              sympForm g v c₁ * sympForm g c₁ c₂ * (c₂ i).1 +
              (sympForm g v c₁ - sympForm g v c₂ * sympForm g c₁ c₂) * (c₁ i).1 := by ring
        _ = (v i).1 + (2 - sympForm g c₁ c₂ * sympForm g c₁ c₂) * sympForm g v c₂ * (c₂ i).1 +
              sympForm g v c₁ * sympForm g c₁ c₂ * (c₂ i).1 +
              (sympForm g v c₁ - sympForm g v c₂ * sympForm g c₁ c₂) * (c₁ i).1 := by rw [h1]
        _ = (v i).1 + sympForm g v c₂ * (c₂ i).1 +
            (sympForm g v c₁ + sympForm g v c₂ * -sympForm g c₁ c₂) * (c₁ i).1 +
            (sympForm g v c₂ +
              (sympForm g v c₁ + sympForm g v c₂ * -sympForm g c₁ c₂) * sympForm g c₁ c₂) * (c₂ i).1 := by ring
    · calc (v i).2 + sympForm g v c₁ * (c₁ i).2 +
            (sympForm g v c₂ + sympForm g v c₁ * sympForm g c₁ c₂) * (c₂ i).2 +
            (sympForm g v c₁ +
              (sympForm g v c₂ + sympForm g v c₁ * sympForm g c₁ c₂) * -sympForm g c₁ c₂) * (c₁ i).2
          = (v i).2 + (2 - sympForm g c₁ c₂ * sympForm g c₁ c₂) * sympForm g v c₁ * (c₁ i).2 -
              sympForm g v c₂ * sympForm g c₁ c₂ * (c₁ i).2 +
              (sympForm g v c₂ + sympForm g v c₁ * sympForm g c₁ c₂) * (c₂ i).2 := by ring
        _ = (v i).2 + (2 - 1) * sympForm g v c₁ * (c₁ i).2 -
              sympForm g v c₂ * sympForm g c₁ c₂ * (c₁ i).2 +
              (sympForm g v c₂ + sympForm g v c₁ * sympForm g c₁ c₂) * (c₂ i).2 := by rw [h1]
        _ = (v i).2 + (2 - 1) * sympForm g v c₂ * (c₂ i).2 +
              sympForm g v c₁ * sympForm g c₁ c₂ * (c₂ i).2 +
              (sympForm g v c₁ - sympForm g v c₂ * sympForm g c₁ c₂) * (c₁ i).2 := by ring
        _ = (v i).2 + (2 - sympForm g c₁ c₂ * sympForm g c₁ c₂) * sympForm g v c₂ * (c₂ i).2 +
              sympForm g v c₁ * sympForm g c₁ c₂ * (c₂ i).2 +
              (sympForm g v c₁ - sympForm g v c₂ * sympForm g c₁ c₂) * (c₁ i).2 := by rw [h1]
        _ = (v i).2 + sympForm g v c₂ * (c₂ i).2 +
            (sympForm g v c₁ + sympForm g v c₂ * -sympForm g c₁ c₂) * (c₁ i).2 +
            (sympForm g v c₂ +
              (sympForm g v c₁ + sympForm g v c₂ * -sympForm g c₁ c₂) * sympForm g c₁ c₂) * (c₂ i).2 := by ring

private lemma part1c (g : Nat) (w : List (Vec2 g)) (u v : Vec2 g) :
    sympForm g (applyWord g w u) (applyWord g w v) = sympForm g u v := by
  induction w with
  | nil => rfl
  | cons c rest ih =>
    simp only [applyWord]
    rw [(part1a g c _ _).1, ih]

-- Genus 1 explicit computations
private lemma fin1_eq (i : Fin 1) : i = 0 := by
  rcases i with ⟨i, hi⟩; apply Fin.ext; omega

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨i, hi⟩
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · left; rfl
  · right; rfl

private lemma g1_ab (v : Vec2 1) :
    applyWord 1 [g1A, g1B] v = fun _ => (-(v 0).2, (v 0).1 + (v 0).2) := by
  funext i; rw [fin1_eq i]
  simp [applyWord, dehnTwist, sympForm, sumFin, g1A, g1B]; ring

private lemma g1_aba (v : Vec2 1) :
    applyWord 1 [g1A, g1B, g1A] v = fun _ => (-(v 0).2, (v 0).1) := by
  funext i; rw [fin1_eq i]
  simp [applyWord, dehnTwist, sympForm, sumFin, g1A, g1B]

private lemma g1_abab (v : Vec2 1) :
    applyWord 1 [g1A, g1B, g1A, g1B] v = fun _ => (-(v 0).1 - (v 0).2, (v 0).1) := by
  funext i; rw [fin1_eq i]
  simp [applyWord, dehnTwist, sympForm, sumFin, g1A, g1B]; ring

private lemma g1_ababab (v : Vec2 1) :
    applyWord 1 [g1A, g1B, g1A, g1B, g1A, g1B] v = vecNeg v := by
  funext i; rw [fin1_eq i]
  simp [applyWord, dehnTwist, sympForm, sumFin, g1A, g1B, vecNeg]

private lemma part2 :
    sympForm 1 g1A g1B = 1 ∧
    HasExactWordOrder 1 [g1A, g1B] 6 ∧
    HasExactWordOrder 1 [g1A, g1B, g1A] 4 ∧
    HasExactWordOrder 1 [g1A, g1B, g1A, g1B] 3 ∧
    HasExactWordOrder 1 [g1A, g1B, g1A, g1B, g1A, g1B] 2 ∧
    (∀ v : Vec2 1, iterWord 1 [g1A, g1B] 3 v = vecNeg v) ∧
    (∀ v : Vec2 1, iterWord 1 [g1A, g1B, g1A] 2 v = vecNeg v) := by
  have h1 : ∀ v : Vec2 1, iterWord 1 [g1A, g1B] 3 v = vecNeg v := by
    intro v; funext i; rw [fin1_eq i]
    simp only [iterWord, g1_ab, vecNeg]
    ext <;> dsimp only <;> ring
  have h2 : ∀ v : Vec2 1, iterWord 1 [g1A, g1B, g1A] 2 v = vecNeg v := by
    intro v; funext i; rw [fin1_eq i]
    simp [iterWord, g1_aba, vecNeg]
  refine ⟨rfl, ?_, ?_, ?_, ?_, h1, h2⟩
  · refine ⟨by omega, fun v => ?_, fun k hk1 hk2 hall => ?_⟩
    · funext i; rw [fin1_eq i]
      simp only [iterWord, g1_ab]; ext <;> dsimp only <;> ring
    · have := congrFun (hall g1A) 0
      interval_cases k <;> simp [iterWord, g1_ab, g1A] at this
  · refine ⟨by omega, fun v => ?_, fun k hk1 hk2 hall => ?_⟩
    · funext i; rw [fin1_eq i]
      simp only [iterWord, g1_aba]; ext <;> dsimp only <;> ring
    · have := congrFun (hall g1A) 0
      interval_cases k <;> simp [iterWord, g1_aba, g1A] at this
  · refine ⟨by omega, fun v => ?_, fun k hk1 hk2 hall => ?_⟩
    · funext i; rw [fin1_eq i]
      simp only [iterWord, g1_abab]; ext <;> dsimp only <;> ring
    · have := congrFun (hall g1A) 0
      interval_cases k <;> simp [iterWord, g1_abab, g1A] at this
  · refine ⟨by omega, fun v => ?_, fun k hk1 hk2 hall => ?_⟩
    · funext i; rw [fin1_eq i]
      simp only [iterWord, g1_ababab, vecNeg]; ext <;> dsimp only <;> ring
    · have := congrFun (hall g1A) 0
      interval_cases k <;> simp [iterWord, g1_ababab, vecNeg, g1A] at this

-- Genus 2 explicit computations: individual twists
private lemma g2_t1 (v : Vec2 2) :
    dehnTwist 2 g2C1 v = fun i =>
      if i.val = 0 then ((v 0).1 - (v 0).2, (v 0).2) else (v 1) := by
  funext i; rcases fin2_cases i with rfl | rfl <;>
    simp [dehnTwist, sympForm, sumFin, g2C1] <;> try ring

private lemma g2_t2 (v : Vec2 2) :
    dehnTwist 2 g2C2 v = fun i =>
      if i.val = 0 then ((v 0).1, (v 0).1 + (v 0).2) else (v 1) := by
  funext i; rcases fin2_cases i with rfl | rfl <;>
    simp [dehnTwist, sympForm, sumFin, g2C2] <;> try ring

private lemma g2_t3 (v : Vec2 2) :
    dehnTwist 2 g2C3 v = fun i =>
      if i.val = 0 then ((v 0).1 - (v 0).2 + (v 1).2, (v 0).2)
      else ((v 1).1 + (v 0).2 - (v 1).2, (v 1).2) := by
  funext i; rcases fin2_cases i with rfl | rfl <;>
    simp [dehnTwist, sympForm, sumFin, g2C3] <;> try ring

private lemma g2_t4 (v : Vec2 2) :
    dehnTwist 2 g2C4 v = fun i =>
      if i.val = 0 then (v 0) else ((v 1).1, (v 1).1 + (v 1).2) := by
  funext i; rcases fin2_cases i with rfl | rfl <;>
    simp [dehnTwist, sympForm, sumFin, g2C4] <;> try ring

private lemma g2_t5 (v : Vec2 2) :
    dehnTwist 2 g2C5 v = fun i =>
      if i.val = 0 then (v 0) else ((v 1).1 - (v 1).2, (v 1).2) := by
  funext i; rcases fin2_cases i with rfl | rfl <;>
    simp [dehnTwist, sympForm, sumFin, g2C5] <;> try ring

private lemma g2_w10 (v : Vec2 2) :
    applyWord 2 [g2C1, g2C2, g2C3, g2C4] v = fun i =>
      if i.val = 0 then (-(v 0).2, (v 0).1 + (v 1).1 + (v 1).2)
      else ((v 0).2 - (v 1).2, (v 1).1 + (v 1).2) := by
  funext i; rcases fin2_cases i with rfl | rfl <;>
    (simp [applyWord, g2_t4, g2_t3, g2_t2, g2_t1]; try ring)

private lemma g2_w6 (v : Vec2 2) :
    applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5] v = fun i =>
      if i.val = 0 then (-(v 0).2, (v 0).1 + (v 1).1)
      else ((v 0).2 - (v 1).2, (v 1).1) := by
  funext i; rcases fin2_cases i with rfl | rfl <;>
    (simp [applyWord, g2_t5, g2_t4, g2_t3, g2_t2, g2_t1]; try ring)

private lemma g2_half_pal (v : Vec2 2) :
    applyWord 2 [g2C5, g2C4, g2C3, g2C2, g2C1] v = fun i =>
      if i.val = 0 then (-(v 0).2 + (v 1).2, (v 0).1)
      else (-(v 1).2, (v 1).1 + (v 0).1) := by
  funext i; rcases fin2_cases i with rfl | rfl <;>
    (simp [applyWord, g2_t5, g2_t4, g2_t3, g2_t2, g2_t1]; try (constructor <;> ring); try ring)

private lemma g2_pal (v : Vec2 2) :
    applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C5, g2C4, g2C3, g2C2, g2C1] v = vecNeg v := by
  have h : applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C5, g2C4, g2C3, g2C2, g2C1] v =
      applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5]
        (applyWord 2 [g2C5, g2C4, g2C3, g2C2, g2C1] v) := rfl
  rw [h, g2_w6, g2_half_pal]
  funext i; rcases fin2_cases i with rfl | rfl <;>
    (simp [vecNeg]; try (constructor <;> ring); try ring)

private lemma g2_w10_sq (v : Vec2 2) :
    applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C1, g2C2, g2C3, g2C4] v =
      applyWord 2 [g2C1, g2C2, g2C3, g2C4] (applyWord 2 [g2C1, g2C2, g2C3, g2C4] v) := rfl

private lemma g2_w6_sq (v : Vec2 2) :
    applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C1, g2C2, g2C3, g2C4, g2C5] v =
      applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5]
        (applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5] v) := rfl

private lemma part3 :
    sympForm 2 g2C1 g2C2 = 1 ∧ sympForm 2 g2C2 g2C3 = 1 ∧
    sympForm 2 g2C3 g2C4 = 1 ∧ sympForm 2 g2C4 g2C5 = 1 ∧
    sympForm 2 g2C1 g2C3 = 0 ∧ sympForm 2 g2C1 g2C4 = 0 ∧
    sympForm 2 g2C1 g2C5 = 0 ∧ sympForm 2 g2C2 g2C4 = 0 ∧
    sympForm 2 g2C2 g2C5 = 0 ∧ sympForm 2 g2C3 g2C5 = 0 ∧
    HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4] 10 ∧
    HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C5] 6 ∧
    HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C1, g2C2, g2C3, g2C4] 5 ∧
    HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C1, g2C2, g2C3, g2C4, g2C5] 3 ∧
    HasExactWordOrder 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C5, g2C4, g2C3, g2C2, g2C1] 2 ∧
    (∀ v : Vec2 2, iterWord 2 [g2C1, g2C2, g2C3, g2C4] 5 v = vecNeg v) ∧
    (iterWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5] 3 g2C1 ≠ vecNeg g2C1) ∧
    (∀ v : Vec2 2, applyWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C5, g2C4, g2C3, g2C2, g2C1] v =
      vecNeg v) := by
  have hw10_5 : ∀ v : Vec2 2, iterWord 2 [g2C1, g2C2, g2C3, g2C4] 5 v = vecNeg v := by
    intro v; funext i; rcases fin2_cases i with rfl | rfl <;>
      (simp [iterWord, g2_w10, vecNeg]; try (constructor <;> ring); try ring)
  have hw10_10 : ∀ v : Vec2 2, iterWord 2 [g2C1, g2C2, g2C3, g2C4] 10 v = v := by
    intro v
    have hstep : iterWord 2 [g2C1, g2C2, g2C3, g2C4] 10 v =
        iterWord 2 [g2C1, g2C2, g2C3, g2C4] 5 (iterWord 2 [g2C1, g2C2, g2C3, g2C4] 5 v) := rfl
    rw [hstep, hw10_5, hw10_5]
    funext i; simp [vecNeg]
  have hw6_6 : ∀ v : Vec2 2, iterWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5] 6 v = v := by
    intro v; funext i; rcases fin2_cases i with rfl | rfl <;>
      (simp [iterWord, g2_w6]; try (constructor <;> ring); try ring)
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hw10_5, ?_, g2_pal⟩
  · refine ⟨by omega, hw10_10, fun k hk1 hk2 hall => ?_⟩
    have h0 := congrFun (hall g2C1) 0
    have h1 := congrFun (hall g2C1) 1
    interval_cases k <;> simp [iterWord, g2_w10, g2C1] at h0 h1
  · refine ⟨by omega, hw6_6, fun k hk1 hk2 hall => ?_⟩
    have := congrFun (hall g2C1) 0
    interval_cases k <;> simp [iterWord, g2_w6, g2C1] at this
  · refine ⟨by omega, fun v => ?_, fun k hk1 hk2 hall => ?_⟩
    · have h : iterWord 2 [g2C1, g2C2, g2C3, g2C4, g2C1, g2C2, g2C3, g2C4] 5 v =
          iterWord 2 [g2C1, g2C2, g2C3, g2C4] 10 v := rfl
      rw [h, hw10_10]
    · have := congrFun (hall g2C1) 0
      interval_cases k <;> simp [iterWord, g2_w10_sq, g2_w10, g2C1] at this
  · refine ⟨by omega, fun v => ?_, fun k hk1 hk2 hall => ?_⟩
    · have h : iterWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5, g2C1, g2C2, g2C3, g2C4, g2C5] 3 v =
          iterWord 2 [g2C1, g2C2, g2C3, g2C4, g2C5] 6 v := rfl
      rw [h, hw6_6]
    · have := congrFun (hall g2C1) 0
      interval_cases k <;> simp [iterWord, g2_w6_sq, g2_w6, g2C1] at this
  · refine ⟨by omega, fun v => ?_, fun k hk1 hk2 hall => ?_⟩
    · simp only [iterWord, g2_pal]
      funext i; simp [vecNeg]
    · have := congrFun (hall g2C1) 0
      interval_cases k; simp [iterWord, g2_pal, vecNeg, g2C1] at this
  · intro h
    have := congrFun h 0
    simp [iterWord, g2_w6, vecNeg, g2C1] at this

end OMA_mo_30588

theorem OMA.solution : type_of% @OMA.S_mo_30588.main := by
  exact ⟨OMA_mo_30588.part1a, OMA_mo_30588.part1b, OMA_mo_30588.part1c,
    OMA_mo_30588.part2, OMA_mo_30588.part3⟩

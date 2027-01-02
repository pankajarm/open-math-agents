import OMAStatements.S_arxiv_1909_07513_c2
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_1909_07513_c2

private def alignmentAbs {d : Nat} (w : Row d) (x : Signs d) : Rat :=
  let y := dotSigns d w x / (d : Rat)
  max y (-y)

private def peak {d : Nat} (x : Signs d) : List (Row d) → Rat
  | [] => 0
  | w :: ws => max (alignmentAbs w x) (peak x ws)

private def matchesCount : (d : Nat) → Row d → Signs d → Nat
  | 0, _, _ => 0
  | d+1, w, x => (if x 0 = decide (0 ≤ w 0) then 1 else 0) +
      matchesCount d (fun i => w i.succ) (fun i => x i.succ)

private theorem square (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have : 0 ≤ -x := by grind
    have := Rat.mul_nonneg this this
    grind

private theorem coordinate (w : Rat) (x : Bool) :
    2 * (if x then w else -w) ≤
    w * w + (((if x = decide (0 ≤ w) then 1 else 0 : Nat)) : Rat) := by
  have := square w
  have := square (w-1)
  have := square (w+1)
  cases x <;> by_cases h : 0 ≤ w <;> simp [h] <;> grind

private theorem alignment (d : Nat) (w : Row d) (x : Signs d) :
    2 * dotSigns d w x ≤ lengthSq d w + (matchesCount d w x : Rat) := by
  induction d with
  | zero => simp [dotSigns, lengthSq, matchesCount]
  | succ d ih =>
    rw [dotSigns, lengthSq, matchesCount, Rat.natCast_add]
    have := coordinate (w 0) (x 0)
    have := ih (fun i => w i.succ) (fun i => x i.succ)
    grind

private theorem opposite (d : Nat) (w : Row d) (x : Signs d) :
    lengthSq d (fun i => -w i) = lengthSq d w ∧
    dotSigns d (fun i => -w i) x = -dotSigns d w x := by
  induction d with
  | zero => simp [dotSigns, lengthSq]
  | succ d ih =>
    have := ih (fun i => w i.succ) (fun i => x i.succ)
    simp only [lengthSq, dotSigns]
    grind

private theorem threshold (n : Nat) (hn : 0 < n) (w : Row (4*n)) (x : Signs (4*n))
    (hw : lengthSq (4*n) w = ((4*n : Nat) : Rat))
    (hd : 7/8 ≤ dotSigns (4*n) w x / ((4*n : Nat) : Rat)) :
    4^(3*n) ≤ 4^(matchesCount (4*n) w x) := by
  apply Nat.pow_le_pow_right (by decide)
  apply Rat.natCast_le_natCast.mp
  have hp : 0 < ((4*n : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have hb := Rat.mul_le_mul_of_nonneg_right hd (show 0 ≤ ((4*n : Nat) : Rat) by grind)
  rw [Rat.div_mul_cancel (by grind)] at hb
  have hu := alignment (4*n) w x
  rw [hw] at hu
  rw [Rat.natCast_mul] at hu hb ⊢
  grind

private def score {d : Nat} (w : Row d) (x : Signs d) : Nat :=
  4^(matchesCount d w x) + 4^(matchesCount d (fun i => -w i) x)

private theorem highScore (n : Nat) (hn : 0 < n) (w : Row (4*n)) (x : Signs (4*n))
    (hw : lengthSq (4*n) w = ((4*n : Nat) : Rat))
    (h : 7/8 ≤ alignmentAbs w x) : 4^(3*n) ≤ score w x := by
  unfold alignmentAbs at h
  dsimp only at h
  unfold score
  by_cases hp : 7/8 ≤ dotSigns (4*n) w x / ((4*n : Nat) : Rat)
  · exact Nat.le_trans (threshold n hn w x hw hp) (Nat.le_add_right _ _)
  obtain ⟨h₁, h₂⟩ := opposite (4*n) w x
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  apply threshold n hn _ x (h₁.trans hw)
  rw [h₂]
  grind

private def weight {d : Nat} (x : Signs d) : List (Row d) → Nat
  | [] => 0
  | w::ws => score w x + weight x ws

private theorem bound (n : Nat) (hn : 0 < n) (rows : List (Row (4*n))) (x : Signs (4*n))
    (hw : ∀ w ∈ rows, lengthSq (4*n) w = ((4*n : Nat) : Rat))
    (h : 7/8 ≤ peak x rows) : 4^(3*n) ≤ weight x rows := by
  induction rows with
  | nil => simp only [peak] at h; grind
  | cons w ws ih =>
    rw [weight]
    rw [peak] at h
    by_cases hp : 7/8 ≤ alignmentAbs w x
    · exact Nat.le_trans (highScore n hn w x (hw w (by simp)) hp) (Nat.le_add_right _ _)
    · apply Nat.le_trans _ (Nat.le_add_left _ _)
      exact ih (fun a ha => hw a (by simp [ha])) (by grind)

private def consSign {d : Nat} (b : Bool) (x : Signs d) : Signs (d+1) :=
  Fin.cases (motive := fun _ => Bool) b x

private def cube : (d : Nat) → (Signs d → Nat) → Nat
  | 0, f => f (fun _ => false)
  | d+1, f => cube d (fun x => f (consSign false x)) + cube d (fun x => f (consSign true x))

private theorem monoCube (d : Nat) (f g : Signs d → Nat) (h : ∀ x, f x ≤ g x) :
    cube d f ≤ cube d g := by
  induction d with
  | zero => exact h _
  | succ d ih =>
    rw [cube, cube]
    exact Nat.add_le_add (ih _ _ (fun x => h _)) (ih _ _ (fun x => h _))

private theorem linearCube (d : Nat) (a : Nat) (f g : Signs d → Nat) :
    cube d (fun x => a * f x + g x) = a * cube d f + cube d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [cube]
    rw [ih (fun x => f (consSign false x)) (fun x => g (consSign false x)),
        ih (fun x => f (consSign true x)) (fun x => g (consSign true x))]
    grind

private theorem addCube (d : Nat) (f g : Signs d → Nat) :
    cube d (fun x => f x + g x) = cube d f + cube d g := by
  simpa using linearCube d 1 f g

private theorem constCube (d a : Nat) : cube d (fun _ => a) = 2^d * a := by
  induction d with
  | zero => simp [cube]
  | succ d ih => rw [cube, ih, Nat.pow_succ]; grind

private theorem mass (d : Nat) (w : Row d) :
    cube d (fun x => 4^(matchesCount d w x)) = 5^d := by
  induction d with
  | zero => simp [cube, matchesCount]
  | succ d ih =>
    let f : Signs d → Nat := fun x => 4^(matchesCount d (fun i => w i.succ) x)
    have h : cube d f = 5^d := ih _
    have h4 : cube d (fun x => 4 * f x) = 4 * 5^d := by
      have h0 := linearCube d 4 f (fun _ => 0)
      rw [h, constCube] at h0
      simpa using h0
    rw [cube, Nat.pow_succ]
    by_cases hc : 0 ≤ w 0
    · simp only [matchesCount, consSign, Fin.cases_zero, Fin.cases_succ, hc, decide_true,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.pow_add, Nat.pow_one]
      change cube d f + cube d (fun x => 4 * f x) = _
      rw [h, h4]
      grind
    · simp only [matchesCount, consSign, Fin.cases_zero, Fin.cases_succ, hc, decide_false,
        Bool.true_eq_false, ↓reduceIte, Nat.zero_add, Nat.pow_add, Nat.pow_one]
      change cube d (fun x => 4 * f x) + cube d f = _
      rw [h, h4]
      grind

private theorem total (d : Nat) (rows : List (Row d)) :
    cube d (fun x => weight x rows) = 2 * rows.length * 5^d := by
  induction rows with
  | nil => simp [weight, constCube]
  | cons w ws ih =>
    simp only [weight, score, List.length_cons]
    rw [addCube d (fun x => 4^(matchesCount d w x) +
          4^(matchesCount d (fun i => -w i) x)) (fun x => weight x ws),
        addCube d (fun x => 4^(matchesCount d w x))
          (fun x => 4^(matchesCount d (fun i => -w i) x)), ih, mass, mass]
    grind

private theorem covering : ∀ n : Nat, 0 < n → ∀ rows : List (Row (4*n)),
    (∀ w ∈ rows, lengthSq (4*n) w = ((4*n : Nat) : Rat)) →
    (∀ x : Signs (4*n), 7/8 ≤ peak x rows) →
    1024^n ≤ 2 * rows.length * 625^n := by
  intro n hn rows hw h
  have hb := monoCube (4*n) (fun _ => 4^(3*n)) (fun x => weight x rows)
    (fun x => bound n hn rows x hw (h x))
  rw [constCube, total, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow] at hb
  exact hb

private theorem optimal (μ ν : Binary) (hm : probability μ) (hn : probability ν) :
    coupling μ ν (plan μ ν) ∧ ∀ t, coupling μ ν t → W₁ μ ν ≤ cost μ ν t := by
  unfold probability at hm hn
  have ok : coupling μ ν (plan μ ν) := by
    unfold coupling plan
    split <;> grind
  refine ⟨ok, ?_⟩
  intro t ht
  unfold coupling at ht
  have eq : cost μ ν t - W₁ μ ν = 2 * ((t - plan μ ν) *
      (magnitude (μ.a-ν.a) - magnitude (μ.a+ν.a))) := by
    unfold W₁ cost
    ring
  apply sub_nonneg.mp
  rw [eq]
  apply Rat.mul_nonneg (by decide)
  unfold plan
  split
  · exact mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)
  · exact Rat.mul_nonneg (by grind) (by grind)

private theorem good (a : Rat) (s : List Bool) (h : s ≠ []) : probability (empirical a s) := by
  have hp := Rat.natCast_pos.mpr (List.length_pos_iff.mpr h)
  exact ⟨Rat.div_nonneg Rat.natCast_nonneg hp.le,
    div_le_one_of_le₀ (Rat.natCast_le_natCast.mpr (List.length_filter_le id s)) hp.le⟩

private theorem scale (c r : Rat) (hc : 0 ≤ c) :
    magnitude (c*r) = c * magnitude r := by
  unfold magnitude
  by_cases h : 0 ≤ r
  · have hr := Rat.mul_nonneg hc h
    rw [max_eq_left (by linarith : -(c*r) ≤ c*r), max_eq_left (by linarith : -r ≤ r)]
  · have hr := Rat.mul_nonneg hc (show 0 ≤ -r by linarith)
    rw [max_eq_right (by linarith : c*r ≤ -(c*r)), max_eq_right (by linarith : r ≤ -r)]
    ring

private theorem projectedBounds {d : Nat} (x : Signs d) (w : Row d)
    (μ ν : Binary) (hm : probability μ) (hn : probability ν)
    (ha : μ.a = 32) (hb : ν.a = 1) :
    31 * alignmentAbs w x ≤ W₁ (project x w μ) (project x w ν) ∧
    W₁ (project x w μ) (project x w ν) ≤ 33 * alignmentAbs w x := by
  let t := plan (project x w μ) (project x w ν)
  have hc : coupling μ ν t := (optimal (project x w μ) (project x w ν) hm hn).1
  let r := dotSigns d w x / (d : Rat)
  have eq : W₁ (project x w μ) (project x w ν) =
      (t + (1-μ.p-ν.p+t)) * (31 * magnitude r) +
      ((μ.p-t)+(ν.p-t)) * (33 * magnitude r) := by
    change (t + (1-μ.p-ν.p+t)) * magnitude (μ.a*r-ν.a*r) +
      ((μ.p-t)+(ν.p-t)) * magnitude (μ.a*r+ν.a*r) = _
    rw [ha, hb, show (32:Rat)*r - 1*r = 31*r by ring,
      show (32:Rat)*r + 1*r = 33*r by ring, scale 31 r (by decide), scale 33 r (by decide)]
  have hr : 0 ≤ magnitude r := by unfold magnitude; grind
  have h1 := Rat.mul_nonneg (show 0 ≤ t + (1-μ.p-ν.p+t) by unfold coupling at hc; grind) hr
  have h2 := Rat.mul_nonneg (show 0 ≤ (μ.p-t)+(ν.p-t) by unfold coupling at hc; grind) hr
  rw [eq, show alignmentAbs w x = magnitude r by rfl]
  constructor <;> linarith

private theorem missed {d : Nat} (x : Signs d) (rows : List (Row d)) (μ ν : Binary)
    (hm : probability μ) (hn : probability ν) (ha : μ.a = 32) (hb : ν.a = 1)
    (h : peak x rows < 7/8) : estimate x μ ν rows < 29 := by
  induction rows with
  | nil => exact (by decide : (0:Rat) < 29)
  | cons w ws ih =>
    rw [peak, max_lt_iff] at h
    rw [estimate, max_lt_iff]
    exact ⟨by linarith [(projectedBounds x w μ ν hm hn ha hb).2, h.1], ih h.2⟩

private def signRow {d : Nat} (x : Signs d) : Row d := fun i => if x i then 1 else -1

private theorem signFacts (d : Nat) (x : Signs d) :
    lengthSq d (signRow x) = (d : Rat) ∧ dotSigns d (signRow x) x = (d : Rat) := by
  induction d with
  | zero => simp [lengthSq, dotSigns]
  | succ d ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun i => x i.succ)
    change (signRow x 0 * signRow x 0 + lengthSq d (signRow (fun i => x i.succ)) = _) ∧
      ((if x 0 then signRow x 0 else -signRow x 0) +
        dotSigns d (signRow (fun i => x i.succ)) (fun i => x i.succ) = _)
    rw [h₁, h₂, Rat.natCast_add]
    cases h : x 0 <;> simp [signRow,h] <;> grind

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_07513_c2.main := by
  have truth : W₁ (population 32) (population 1) = 31 := by
    norm_num [W₁, cost, plan, population, magnitude, max_def, min_def]
  refine ⟨optimal, truth, ?_⟩
  intro n hn rows hw hsize
  have bad : ∃ x, peak x rows < 7/8 := by
    by_contra h
    exact Nat.not_le.mpr hsize (covering n hn rows hw
      (fun x => le_of_not_gt (fun hx => h ⟨x,hx⟩)))
  obtain ⟨x,hx⟩ := bad
  refine ⟨x, ?_⟩
  intro s t hs ht
  have hμ := good 32 s hs
  have hν := good 1 t ht
  refine ⟨hμ, hν, ?_, signRow x, (signFacts _ x).1, ?_⟩
  · have low := missed x rows _ _ hμ hν rfl rfl hx
    rw [truth]
    linarith
  · have high := (projectedBounds x (signRow x) _ _ hμ hν rfl rfl).1
    have hp : 0 < ((4*n : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
    have corr : alignmentAbs (signRow x) x = 1 := by
      unfold alignmentAbs
      rw [(signFacts _ x).2, div_self hp.ne']
      decide
    rw [corr, mul_one] at high
    exact high

import OMAStatements.S_mo_134444_c2
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_134444_c2

private theorem hp (n : ℕ) : 0 < height n := by unfold height; positivity
private theorem wp (n : ℕ) : 0 < width n := by unfold width stepSize; positivity
private theorem ww (n : ℕ) : width n ≤ 1 := by
  unfold width stepSize
  exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)
private theorem hw (n : ℕ) : height n ^ 2 * width n = 1 / (4:ℝ)^n := by
  unfold height width stepSize
  have he (k : ℕ) : ((2:ℝ)^k)^2 = (4:ℝ)^k := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [div_pow,he,he]
  field_simp

private theorem off (n : ℕ) (x : ℝ) (h : width n ≤ |x-center n|) :
    tent n x = 0 := by
  apply max_eq_left
  have a := mul_le_mul_of_nonneg_left h (div_pos (hp n) (wp n)).le
  rw [div_mul_cancel₀ _ (wp n).ne'] at a
  linarith

private theorem tb (n : ℕ) (x : ℝ) :
    0 ≤ tent n x ∧ tent n x ≤ height n := by
  refine ⟨le_max_left _ _,max_le (hp n).le ?_⟩
  exact sub_le_self _ (mul_nonneg (div_pos (hp n) (wp n)).le (abs_nonneg _))

private theorem cl (n : ℕ) (x y : ℝ) :
    tent n x - tent n y ≤ (height n / width n) * |x-y| := by
  have h : |y - center n| - |x - center n| ≤ |x-y| := by
    have e := abs_sub_le y x (center n)
    rw [abs_sub_comm y x] at e
    linarith
  have h0 := (div_pos (hp n) (wp n)).le
  have e := mul_le_mul_of_nonneg_left h h0
  have u := (tb n y).1
  have v : height n - height n / width n * |y-center n| ≤ tent n y := le_max_right _ _
  apply sub_le_iff_le_add.mpr
  exact max_le (add_nonneg (mul_nonneg h0 (abs_nonneg _)) u) (by linarith)

private theorem make :
    ∃ f : ℝ → ℝ, (∀ (n : ℕ) (x : ℝ), 4*n ≤ x → x ≤ 4*(n+1:ℝ) → f x = tent n x) ∧
      (∀ x, x ≤ 0 → f x = 0) ∧ Continuous f := by
  classical
  let f := fun x => if h : ∃ n, tent n x ≠ 0 then tent h.choose x else 0
  have loc (n : ℕ) (x : ℝ) (h : |x-center n| < 3) : f x = tent n x := by
    dsimp [f]
    split
    next he =>
      let m := he.choose
      have hm : |x-center m| < 1 := lt_of_not_ge fun t =>
        he.choose_spec (off m x ((ww m).trans t))
      have h1 := abs_lt.mp hm
      have h2 := abs_lt.mp h
      unfold center at h1 h2
      have heq : m = n := by
        rcases lt_trichotomy m n with lt|eq|gt
        · have hmn : (m:ℝ) + 1 ≤ n := by exact_mod_cast lt
          linarith
        · exact eq
        · have hnm : (n:ℝ) + 1 ≤ m := by exact_mod_cast gt
          linarith
      exact congrArg (fun j => tent j x) heq
    next he => exact Eq.symm (Classical.byContradiction fun h => he ⟨n,h⟩)
  refine ⟨f,?_,?_,?_⟩
  · intro n x h h'
    apply loc
    unfold center
    rw [abs_lt]
    constructor <;> linarith
  · intro x hx
    have h : ¬∃ n, tent n x ≠ 0 := by
      rintro ⟨n,hn⟩
      apply hn
      apply off
      apply (ww n).trans
      apply le_trans _ (neg_le_abs _)
      unfold center
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact dif_neg h
  · rw [Metric.continuous_iff]
    intro x ε hε
    by_cases hx : ∃ n, |x-center n| < 2
    · obtain ⟨n,hn⟩ := hx
      let L := height n / width n
      have hL : 0 < L := div_pos (hp n) (wp n)
      refine ⟨min 1 (ε/L),lt_min zero_lt_one (div_pos hε hL),?_⟩
      intro y hy
      rw [Real.dist_eq,lt_min_iff] at hy
      have h1 : |y-center n| < 3 := by linarith [abs_sub_le y x (center n)]
      rw [Real.dist_eq,loc n y h1,loc n x (by linarith)]
      have he := (lt_div_iff₀ hL).mp hy.2
      rw [mul_comm] at he
      have h := cl n x y
      rw [abs_sub_comm x y] at h
      rw [abs_lt]
      exact ⟨by dsimp [L] at he; linarith, (cl n y x).trans_lt he⟩
    have hz (z : ℝ) (hz : |z-x| < 1) : f z = 0 := by
      apply dif_neg
      rintro ⟨n,hn⟩
      have hq : |z-center n| < 1 := lt_of_not_ge fun e => hn (off n z ((ww n).trans e))
      apply hx
      refine ⟨n,?_⟩
      rw [abs_sub_comm z x] at hz
      linarith [abs_sub_le x z (center n)]
    refine ⟨1,zero_lt_one,?_⟩
    intro y hy
    rw [Real.dist_eq] at hy
    rw [hz y hy,hz x (by simp), dist_self]
    exact hε

private theorem bound (I : SquareIntegral) (f : ℝ → ℝ)
    (ff : ∀ (n : ℕ) (x : ℝ), 4*n ≤ x → x ≤ 4*(n+1:ℝ) → f x = tent n x)
    (fz : ∀ x, x ≤ 0 → f x = 0) (hc : Continuous f) : V I f := by
  have zeroSeg (a b : ℝ) (hab : a ≤ b) (hz : ∀ x, a ≤ x → x ≤ b → f x = 0) :
      I.val f a b ≤ 0 := by
    have h := (I.bound f a b 0 0 hab (fun x l r => by simp [hz x l r])).2
    simpa using h
  have block (n : ℕ) : I.val f (4*n) (4*(n+1:ℝ)) ≤ 2 * (1/(4:ℝ)^n) := by
    let a := center n - width n
    let b := center n + width n
    have hw' := wp n
    have bla : 4*(n:ℝ) ≤ a := by dsimp [a,center]; linarith [ww n]
    have blb : b ≤ 4*(n+1:ℝ) := by dsimp [b,center]; linarith [ww n]
    have ab : a ≤ b := by dsimp [a,b]; linarith
    have h1 : I.val f (4*n) a ≤ 0 := by
      apply zeroSeg _ _ bla
      intro x hx ha
      rw [ff n x hx (by linarith)]
      exact off n x (le_trans (by dsimp [a] at ha; linarith) (neg_le_abs _))
    have h2 : I.val f b (4*(n+1:ℝ)) ≤ 0 := by
      apply zeroSeg _ _ blb
      intro x hx ha
      rw [ff n x (by linarith) ha]
      exact off n x (le_trans (by dsimp [b] at hx; linarith) (le_abs_self _))
    have h3 := (I.bound f a b 0 (height n ^ 2) ab (by
      intro x hx hy
      rw [ff n x (by linarith) (by linarith)]
      exact ⟨sq_nonneg _,pow_le_pow_left₀ (tb n x).1 (tb n x).2 2⟩)).2
    rw [I.splitAt f hc (4*n) a _ bla (ab.trans blb), I.splitAt f hc a b _ ab blb]
    have h4 : b-a = 2 * width n := by dsimp [b,a]; ring
    rw [h4] at h3
    linarith [hw n]
  have cover (n : ℕ) : I.val f 0 (4*n) ≤ 4 - 4 * (1/(4:ℝ)^n) := by
    induction n with
    | zero => simpa using zeroSeg 0 0 le_rfl (fun x _ h => fz x h)
    | succ n ih =>
      rw [Nat.cast_succ, I.splitAt f hc 0 (4*n) _ (by positivity) (by linarith), pow_succ]
      have h : 0 < (1:ℝ)/4^n := by positivity
      rw [show 1/((4:ℝ)^n * 4) = (1/4^n) / 4 by field_simp]
      linarith [block n]
  refine ⟨hc,4,?_⟩
  intro n
  have hn : -(n:ℝ) ≤ 0 := by simp
  rw [I.splitAt f hc _ 0 _ hn (by positivity)]
  have h0 := zeroSeg _ _ hn (fun x _ h => fz x h)
  have h : 0 < (1:ℝ)/4^n := by positivity
  linarith [cover n]

private theorem slow (I : SquareIntegral) (f : ℝ → ℝ)
    (ff : ∀ (n : ℕ) (x : ℝ), 4*n ≤ x → x ≤ 4*(n+1:ℝ) → f x = tent n x) :
    ¬ Rate I f := by
  rintro ⟨b,C,hb,hC⟩
  have hpos : 0 < b := by linarith
  have lower (n : ℕ) : (b^n/4)^n ≤ 8*C := by
    let y := center n
    let h := width n
    have h0 : 0 < h := wp n
    have h1 : h ≤ 1 := ww n
    let u := fun x => f (x+h)-f x
    have bnd : ∀ x, y ≤ x → x ≤ y+h/2 → (height n/2)^2 ≤ u x^2 ∧ u x^2 ≤ height n ^ 2 := by
      intro x hx hy
      have ex : f (x+h) = 0 := by
        rw [ff n (x+h) (by dsimp [y,center] at hx; linarith)
          (by dsimp [y,center] at hy; linarith)]
        apply off
        exact le_trans (show h ≤ x+h-center n by dsimp [y] at hx; linarith) (le_abs_self _)
      have hx' : f x = tent n x := ff n x (by dsimp [y,center] at hx; linarith)
        (by dsimp [y,center] at hy; linarith)
      have big : height n / 2 ≤ tent n x := by
        apply le_trans _ (le_max_right _ _)
        rw [abs_of_nonneg (sub_nonneg.mpr hx)]
        have h2 := mul_le_mul_of_nonneg_left (show x-center n ≤ h/2 by dsimp [y] at hy; linarith)
          (div_pos (hp n) h0).le
        have h3 : height n / h * (h/2) = height n / 2 := by field_simp
        dsimp [h] at h2 h3
        linarith
      dsimp [u]
      rw [ex,hx',zero_sub,neg_sq]
      exact ⟨pow_le_pow_left₀ (by linarith [hp n]) big _,
        pow_le_pow_left₀ (tb n x).1 (tb n x).2 _⟩
    have hlow := (I.bound u y (y+h/2) _ _ (by linarith) bnd).1
    have lo : (1/(4:ℝ)^n)/8 ≤ I.val u y (y+h/2) := by
      dsimp [h] at *
      linarith [hw n]
    have mine := (mul_le_mul_of_nonneg_left lo (pow_nonneg hpos.le (n*n))).trans
      (hC (n*n) y (y+h/2) (by linarith))
    rw [div_pow,←pow_mul]
    calc
      _ = 8 * (b^(n*n) * ((1/(4:ℝ)^n)/8)) := by ring
      _ ≤ 8*C := mul_le_mul_of_nonneg_left mine (by norm_num)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt 8 hb
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (8*C) (show (1:ℝ) < 2 by norm_num)
  let n := m+k
  have h1 : 8 < b^n := hm.trans_le (pow_le_pow_right₀ hb.le (by dsimp [n]; omega))
  have h2 : 8*C < (2:ℝ)^n := hk.trans_le
    (pow_le_pow_right₀ (by norm_num) (by dsimp [n]; omega))
  have h3 : (2:ℝ)^n ≤ (b^n/4)^n := pow_le_pow_left₀ (by norm_num) (by linarith) _
  exact (h2.trans_le (h3.trans (lower n))).false

theorem OMA.solution : type_of% @OMA.S_mo_134444_c2.main := by
  intro I F hF
  obtain ⟨f,ff,hz,hc⟩ := make
  exact ⟨f,ff,hz,bound I f ff hz hc,slow I f ff,fun s hs h => slow I f ff (hF s f hs h)⟩

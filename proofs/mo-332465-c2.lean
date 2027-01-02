import OMAStatements.S_mo_332465_c2
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_332465_c2 WeierstrassCurve Topology Filter

private lemma newton (d : ℤ) (hd : 0 < d) :
    HasSum (fun n => ((approxRoot d n - approxRoot d (n+1) : ℚ) : ℝ))
      ((approxRoot d 0 : ℝ) - Real.sqrt d) := by
  let a := fun n => (approxRoot d n : ℝ)
  let s := Real.sqrt (d : ℝ)
  have h0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < s := Real.sqrt_pos.mpr h0
  have sq : s^2 = d := Real.sq_sqrt h0.le
  have eq (n) : a (n+1) = (a n + d / a n) / 2 := by simp [a, approxRoot]
  have hb (n : ℕ) : s ≤ a n ∧ a n - s ≤ (1/2:ℝ)^n * (a 0 - s) := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul]
      refine ⟨?_,le_rfl⟩
      have ha : a 0 = d + 1 := by simp [a,approxRoot]
      nlinarith [sq_nonneg (s-1)]
    | succ n ih =>
      have hn := hs.trans_le ih.1
      have up : (d : ℝ) / a n ≤ s := (div_le_iff₀ hn).mpr (by nlinarith [ih.1])
      have lo : 2*s - a n ≤ d / a n := (le_div_iff₀ hn).mpr (by nlinarith [sq_nonneg (a n-s)])
      rw [eq, pow_succ]
      constructor <;> linarith [ih.2]
  have hlim : Tendsto a atTop (𝓝 s) := by
    have ht : Tendsto (fun n : ℕ => (1/2:ℝ)^n * (a 0 - s) + s) atTop (𝓝 s) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
        (by norm_num) (by norm_num)).mul_const (a 0 - s)).add_const s
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (hb n).1) (fun n => sub_le_iff_le_add.mp (hb n).2)
  simp only [Rat.cast_sub]
  change HasSum (fun n => a n - a (n+1)) (a 0 - s)
  have decr (n) : 0 ≤ a n - a (n+1) := by
    have h : (d : ℝ) / a n ≤ a n :=
      (div_le_iff₀ (hs.trans_le (hb n).1)).mpr (by nlinarith [(hb n).1])
    rw [eq]
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg decr]
  simp_rw [Finset.sum_range_sub']
  exact tendsto_const_nhds.sub hlim

private lemma mapped {R K : Type} [CommRing R] [Field K] [DecidableEq K]
    (f : R →+* K) (v : R) (h : ∀ n : ℤ, f v ≠ n) :
    (ofJNe0Or1728 v).map f = ofJ (f v) := by
  rw [ofJ_ne_0_ne_1728 _ (by simpa using h 0) (by simpa using h 1728)]
  ext <;> simp [WeierstrassCurve.map, ofJNe0Or1728, map_ofNat]

private lemma build {K : Type} [Field K] [DecidableEq K] {j : K}
    (hj : ∀ a : ℤ, j ≠ a) (t d : ℤ) (hd : 0 < d) (he : (j-t)*(j-t) = d) :
    lifts j t d := by
  have ns (m : ℤ) : d ≠ m*m := by
    intro h
    rw [h, Int.cast_mul] at he
    rcases mul_self_eq_mul_self_iff.mp he with e|e
    · exact hj (m+t) (by rw [Int.cast_add]; exact sub_eq_iff_eq_add.mp e)
    · exact hj (-m+t) (by rw [Int.cast_add, Int.cast_neg]; exact sub_eq_iff_eq_add.mp e)
  let σ := Zsqrtd.toReal hd.le
  let red := Zsqrtd.lift (d := d) (R := K) ⟨j-t, he⟩
  let v : Zsqrtd d := ⟨t,1⟩
  have inj : Function.Injective σ := Zsqrtd.toReal_injective hd.le ns
  have hr : red v = j := by simp [red,v,Zsqrtd.lift_apply_apply]
  have hs : σ v = (t : ℝ) + Real.sqrt d := by simp [σ,v,Zsqrtd.toReal_apply]
  have hn (a : ℤ) : σ v ≠ a := by
    intro h
    have h' := inj (h.trans (map_intCast σ a).symm)
    exact hj a (by rw [← hr, h',map_intCast])
  refine ⟨σ,red,ofJNe0Or1728 v,inj,?_,?_,ofJ_j _,ofJ_j _,?_⟩
  · rw [mapped red v (by rw [hr]; exact hj),hr]
  · rw [mapped σ v hn,hs]
  · rw [ofJ_j]
    convert newton d hd using 1
    ring

theorem OMA.solution : type_of% @OMA.S_mo_332465_c2.main := by
  intro p hp ho K _ _ _ j hj b c hjq
  have hpc := CharP.cast_eq_zero K p
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  obtain ⟨k,hk⟩ := Nat.Prime.odd_of_ne_two hp ho
  let t := -(b * ((k:ℤ)+1))
  let d := t^2 - c + (p:ℤ) * (|c| + 1)
  have h2 : (2 : K) * t = -b := by
    have h : 2*t = -b*(p+1 : ℤ) := by
      dsimp [t]
      rw [hk]
      push_cast
      ring
    have e := congrArg (Int.cast : ℤ → K) h
    push_cast at e
    simpa only [hpc, zero_add, mul_one] using e
  have hq : (t : K)^2 - d = c := by
    dsimp [d]
    push_cast
    rw [hpc]
    ring
  have pos : 0 < d := by
    unfold d
    nlinarith [le_abs_self c, abs_nonneg c, sq_nonneg t, show (1 : ℤ) ≤ p from hpz]
  have ok (D : ℤ) (hD : 0 < D) (e : (D : K) = d) : lifts j t D := by
    apply build hj t D hD
    rw [e]
    linear_combination hjq - j * h2 + hq
  refine ⟨t,d,pos,h2,hq,ok,?_,?_,?_⟩
  · intro n
    refine ok _ (by positivity) ?_
    push_cast
    rw [hpc, zero_mul,add_zero]
  · intro m n hmn
    apply add_lt_add_right
    apply Real.sqrt_lt_sqrt (by positivity)
    exact_mod_cast add_lt_add_right (mul_lt_mul_of_pos_left
      (show (m:ℤ) < n by exact_mod_cast hmn) hpz) d
  refine ⟨d - p * (d+1),?_,?_⟩
  · push_cast
    rw [hpc, zero_mul, sub_zero]
  intro x
  have hn : d - (p:ℤ) * (d+1) < 0 := by nlinarith
  exact ne_of_gt ((show ((d - (p:ℤ)*(d+1) : ℤ) : ℝ) < 0 by exact_mod_cast hn).trans_le
    (sq_nonneg (x-t)))

import OMAStatements.S_oeis_a262955_c2

open OMA.S_oeis_a262955_c2

private def bigger (w n : Int) := (6*w+1)^2*n + 6*w^2 + 2*w
private def scale (w x : Int) := (6*w+1)*x + 3*w

private theorem coords {n y z : Int} :
    2*n = y*(y+1)+z*(3*z-1) ↔
      24*n+4 = (6*z-1)^2 + 3*(2*y+1)^2 := by
  constructor <;> intro h <;> linarith

private theorem norm {n y z : Int} (e : 2*n = y*(y+1)+z*(3*z-1)) (w : Int) :
    24*bigger w n + 4 = (6*w+1)^2 * ((6*z-1)^2 + 3*(2*y+1)^2) := by
  rw [← coords.mp e]
  unfold bigger
  ring

private theorem enlarge {w n y : Int} (hw : 0 < w) (h : rep n y) :
    rep (bigger w n) (scale w y) := by
  obtain ⟨hy,z,hz,e⟩ := h
  have hw' : 0 < 6*w+1 := by omega
  refine ⟨add_pos (mul_pos hw' hy) (by omega), (6*w+1)*z-w, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) hw'.le
    linarith
  · apply coords.mpr
    rw [norm e]
    unfold scale
    ring

private theorem extra {n y : Int} (h : rep n y) :
    ∃ w : Int, 0 < w ∧ ∃ Y, scale w y < Y ∧ rep (bigger w n) Y := by
  obtain ⟨hy,z,hz,e⟩ := h
  let b := 2*y+1
  let r := 24*b+2
  let w := 96*b^2+16*b+5
  let u := 6*w-53
  let Y := u*y+3*(w-9)+3*r*(6*z-1)
  let Z := u*z-(w-9)-3*r*b
  have hb : 0 < b := by unfold b; omega
  have hb1 : 1 ≤ b := by omega
  have hr : 0 < r := by unfold r; omega
  have hw : 0 < w := by unfold w; nlinarith [sq_nonneg b]
  have hu : 18*r*b < u := by
    unfold u w r
    nlinarith [sq_nonneg (b-1)]
  have a : 6*Z-1 = u*(6*z-1) - 18*r*b := by
    unfold Z u
    ring
  have d : 2*Y+1 = u*b + 6*r*(6*z-1) := by
    unfold Y u b
    ring
  have Ygt : scale w y < Y := by
    have big := mul_le_mul_of_nonneg_left (show 1 ≤ 6*z-1 by omega) hr.le
    have step : 9*b < r*(6*z-1) := by unfold r at *; linarith
    unfold scale
    dsimp only [u,b] at d step
    linarith
  have Zpos : 0 < Z := by
    have up := lt_trans (mul_pos (show 0 < 18*r by omega) hb) hu
    have big := mul_le_mul_of_nonneg_left (show 1 ≤ 6*z-1 by omega) up.le
    linarith
  have circle : u^2 + 3*(6*r)^2 = (6*w+1)^2 := by unfold u w r; ring
  refine ⟨w,hw,Y,Ygt,lt_trans (show 0 < scale w y from
    add_pos (mul_pos (by omega) hy) (by omega)) Ygt, Z,Zpos,coords.mpr ?_⟩
  rw [norm e, a, d, ← circle]
  change _ * ((6*z-1)^2 + 3*b^2) = _
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a262955_c2.main := by
  intro m
  induction m with
  | zero =>
    refine ⟨2,by decide,fun _ => 1,?_,?_⟩
    · intro i _
      change rep 2 1
      exact ⟨by decide,1,by decide⟩
    · intro i j ij hj
      omega
  | succ m ih =>
    obtain ⟨n,hn,f,reps,increasing⟩ := ih
    obtain ⟨w,hw,Y,hY,new⟩ := extra (reps m (Nat.le_refl _))
    have larger : n < bigger w n := by
      have pos : 0 < n := by omega
      have g := mul_le_mul_of_nonneg_right (show 1 ≤ (6*w+1)^2 by
        nlinarith [sq_nonneg w]) pos.le
      unfold bigger
      nlinarith [sq_nonneg w]
    have mono (x y : Int) (h : x < y) : scale w x < scale w y :=
      add_lt_add_left (mul_lt_mul_of_pos_left h (show 0 < 6*w+1 by omega)) _
    refine ⟨bigger w n,by omega,fun i => if i ≤ m then scale w (f i) else Y, ?_, ?_⟩
    · intro i _
      by_cases h : i ≤ m
      · simpa only [if_pos h] using enlarge hw (reps i h)
      · simpa only [if_neg h] using new
    · intro i j ij hj
      have hi : i ≤ m := by omega
      simp only [if_pos hi]
      by_cases h : j ≤ m
      · rw [if_pos h]
        exact mono _ _ (increasing i j ij h)
      rw [if_neg h]
      rcases hi.eq_or_lt with rfl|lt
      · exact hY
      · exact lt_trans (mono _ _ (increasing i m lt (Nat.le_refl _))) hY

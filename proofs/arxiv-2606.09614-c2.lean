import OMAStatements.S_arxiv_2606_09614_c2
open OMA.S_arxiv_2606_09614_c2

namespace HalfDisk

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem equation (m r C S s t : R) (hm : 2 ≤ m) :
    heatEquation r (radialCoeff m r t) (profile m s C S t) := by
  have hm0 : 0 < m := by linarith
  have hmp : 0 < 2*m+1 := by linarith
  have hp : 0 < 1+t*t := by nlinarith [sq_nonneg t]
  dsimp only [heatEquation, radialCoeff, profile, times, pulse, invTime, addJ, constJ, clockJ]
  field_simp
  ring

private theorem estimate (m r t : R) (hm : 2 ≤ m) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    let a := radialCoeff m r t
    m^2/2 ≤ a.val ∧ a.val ≤ 2*m^2 ∧ m^2/4 ≤ a.val-1 ∧
    -(m^2) ≤ a.radial ∧ a.radial ≤ m^2 ∧
    -(m^2) ≤ a.time ∧ a.time ≤ m^2 := by
  let a := radialCoeff m r t
  let b := -2*t / ((2*m+1)*(1+t^2))
  let c := -2*(1-t^2) / ((2*m+1)*(1+t^2)^2)
  have hp : 0 < 1+t^2 := by positivity
  have hmp : 0 < 2*m+1 := by linarith
  have h1 : 0 < (2*m+1)*(1+t^2) := by positivity
  have h2 : 0 < (2*m+1)*(1+t^2)^2 := by positivity
  have hb : -(1/2) ≤ b ∧ b ≤ 1/2 := by
    unfold b
    rw [le_div_iff₀ h1, div_le_iff₀ h1]
    have ht := mul_le_mul_of_nonneg_right (show (4:R) ≤ 2*m+1 by linarith) hp.le
    constructor <;> nlinarith [sq_nonneg (t+1), sq_nonneg (t-1)]
  have hc : -1 ≤ c ∧ c ≤ 1 := by
    unfold c
    rw [le_div_iff₀ h2, div_le_iff₀ h2]
    have ht := mul_le_mul_of_nonneg_right (show (2:R) ≤ 2*m+1 by linarith) (sq_nonneg (1+t^2))
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t^2)]
  have hv : a.val = m^2 * (1 + r^2*b) := by
    dsimp only [a, radialCoeff, b, times, pulse, invTime, addJ, constJ, clockJ]
    simp only [← sq t]
    field_simp
  have hd : a.radial = m^2 * (2*(r^2*b)) := by
    dsimp only [a, radialCoeff, b, times, pulse, invTime, addJ, constJ, clockJ]
    simp only [← sq t]
    field_simp
    ring
  have ht : a.time = m^2 * (r^2*c) := by
    dsimp only [a, radialCoeff, c, times, pulse, invTime, addJ, constJ, clockJ]
    simp only [← sq t]
    field_simp
    ring
  have hr2 : r^2 ≤ 1 := pow_le_one₀ hr hr1
  have hb' : -(1/2) ≤ r^2*b ∧ r^2*b ≤ 1/2 := by
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hb.1 (sq_nonneg r)]
    · nlinarith [mul_le_mul_of_nonneg_left hb.2 (sq_nonneg r)]
  have hc' : -1 ≤ r^2*c ∧ r^2*c ≤ 1 := by
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hc.1 (sq_nonneg r)]
    · nlinarith [mul_le_mul_of_nonneg_left hc.2 (sq_nonneg r)]
  have m4 : 4 ≤ m^2 := by nlinarith
  have l := mul_le_mul_of_nonneg_left hb'.1 (sq_nonneg m)
  have u := mul_le_mul_of_nonneg_left hb'.2 (sq_nonneg m)
  have l' := mul_le_mul_of_nonneg_left hc'.1 (sq_nonneg m)
  have u' := mul_le_mul_of_nonneg_left hc'.2 (sq_nonneg m)
  dsimp only
  rw [hv, hd, ht]
  constructor
  · linarith only [l]
  constructor
  · linarith only [u,m4]
  constructor
  · linarith only [l,m4]
  constructor
  · linarith only [l]
  constructor
  · linarith only [u]
  constructor
  · linarith only [l']
  · linarith only [u']

private theorem first (m s C S t : R) :
    (profile m s C S t).radial = envelope t*s*C/m ∧
    (profile m s C S t).angular = -(envelope t*s*S) := by
  dsimp only [profile,envelope,times,pulse,invTime,addJ,constJ,clockJ]
  simp only [← sq t]
  constructor <;> ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem radialPower (s : R) {m : ℕ} (hm : 2 ≤ m) :
    s^m = s^(m-1)*s := by
  calc
    _ = s^((m-1)+1) := congrArg (s^·) (by omega)
    _ = _ := pow_succ _ _

private theorem energy {m : ℕ} (hm : 2 ≤ m) (s C S t : R) (hs : 0 < s)
    (hcs : C^2+S^2 = 1) :
    let h := profile (m:R) s C S t
    (h.radial^2 + h.angular^2)/(s^m)^2 * (s^m * ((m:R)*s^(m-1))) ≤
      (m:R)*s*(envelope t)^2 := by
  have hm2 : 2 ≤ (m:R) := Nat.ofNat_le_cast.mpr hm
  have hm0 : 0 < (m:R) := by linarith
  have hc : (C/(m:R))^2 ≤ C^2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (show (1:R) ≤ (m:R)^2 by nlinarith) (sq_nonneg C)
    simpa using hh
  have ec : (C/(m:R))^2 + S^2 ≤ 1 := by linarith
  have hp := first (m:R) s C S t
  dsimp only
  rw [hp.1, hp.2]
  calc
    _ = (m:R)*s*(envelope t)^2 * ((C/(m:R))^2 + S^2) := by
      rw [radialPower s hm]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ec

private theorem flux (m a s C S t : R) (hm : 2 ≤ m) (hs : 0 < s)
    (hcs : C^2+S^2 = 1) (ha : m^2/2 ≤ a) (hb : a ≤ 2*m^2) :
    -(2*m*envelope t*s) ≤ a*(profile m s C S t).radial ∧
      a*(profile m s C S t).radial ≤ 2*m*envelope t*s := by
  have hf : 0 < envelope t := by unfold envelope; positivity
  have hm0 : 0 < m := by linarith
  have ha0 : 0 ≤ a := by nlinarith
  have lo : -1 ≤ C := by nlinarith [sq_nonneg S]
  have hi : C ≤ 1 := by nlinarith [sq_nonneg S]
  have u := mul_le_mul_of_nonneg_left hi ha0
  have v := mul_le_mul_of_nonneg_left lo ha0
  have hs0 : 0 ≤ envelope t*s := by positivity
  have l := mul_le_mul_of_nonneg_right (show -(2*m^2) ≤ a*C by linarith) hs0
  have r := mul_le_mul_of_nonneg_right (show a*C ≤ 2*m^2 by linarith) hs0
  rw [(first m s C S t).1, ← mul_div_assoc, le_div_iff₀ hm0, div_le_iff₀ hm0]
  constructor <;> linarith only [l,r]

private theorem lower {m : ℕ} (hm : 2 ≤ m) (s t y : R) (hs : 0 < s) (ht : t^2 ≤ 1)
    (hy : 0 ≤ y) (hmaj : ((profile (m:R) s 1 0 t).radial/s^m)^m ≤ y^(m-1)) :
    1 ≤ (2*(m:R))^2 * (s^m*y) := by
  have hm2 : 2 ≤ (m:R) := Nat.ofNat_le_cast.mpr hm
  have hm0 : 0 < (m:R) := by linarith
  let K := 2*(m:R)
  let g := (profile (m:R) s 1 0 t).radial/s^m
  have hk : 1 ≤ K := by unfold K; linarith
  have hk0 : 0 < K := by linarith
  have base : 1 ≤ K * s^(m-1) * g := by
    have e : K * s^(m-1) * g = 2/(1+t^2) := by
      unfold K g
      rw [(first _ _ _ _ _).1, radialPower s hm]
      unfold envelope
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have ph : K^m ≤ (K^2)^(m-1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hk (by omega)
  have swap : (s^(m-1))^m = (s^m)^(m-1) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have bound : 1 ≤ (K^2 * (s^m*y))^(m-1) := by
    calc
      _ ≤ (K * s^(m-1) * g)^m := one_le_pow₀ base
      _ = K^m * ((s^m)^(m-1) * g^m) := by rw [mul_pow, mul_pow, swap, mul_assoc]
      _ ≤ K^m * ((s^m)^(m-1) * y^(m-1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmaj (by positivity)) (by positivity)
      _ ≤ (K^2)^(m-1) * ((s^m)^(m-1) * y^(m-1)) :=
        mul_le_mul_of_nonneg_right ph (by positivity)
      _ = _ := by rw [mul_pow (K^2), mul_pow (s^m)]
  exact le_of_not_gt fun small => (not_lt_of_ge bound)
    (pow_lt_one₀ (by positivity) small (by omega))

private theorem lowerSum {m : ℕ} (hm : 2 ≤ m) (t : R) (ht : t^2 ≤ 1) (F z : R → R)
    (hF : ∀ s, 0 < s → s ≤ 1 → 0 ≤ F s ∧
      ((profile (m:R) s 1 0 t).radial / s^m)^m ≤ (F s)^(m-1))
    (hz : ∀ w, 0 < w → w ≤ 1/2 → w ≤ z w ∧ z w ≤ 2*w)
    (N : ℕ) : (N:R) ≤ 8*(m:R)*boundarySum m F z N := by
  induction N with
  | zero => simp [boundarySum]
  | succ n ih =>
    let w := step R n
    have hw : 0 < w := by unfold w step; positivity
    have hw2 : w ≤ 1/2 := by
      unfold w step
      apply one_div_le_one_div_of_le (by norm_num : (0:R) < 2)
      simpa only [pow_one] using pow_le_pow_right₀
        (by norm_num : (1:R) ≤ 2) (show 1 ≤ n+1 by omega)
    obtain ⟨h1,h2⟩ := hz w hw hw2
    have hpos : 0 < z w := hw.trans_le h1
    obtain ⟨hy,hey⟩ := hF (z w) hpos (by linarith)
    have lo := lower hm (z w) t (F (z w)) hpos ht hy hey
    rw [radialPower (z w) hm] at lo
    have l := mul_le_mul_of_nonneg_left h2
      (show 0 ≤ (2*(m:R))^2 * (z w)^(m-1) * F (z w) by positivity)
    rw [Nat.cast_succ, boundarySum]
    change _ ≤ 8*(m:R)*(boundarySum m F z n + w*((m:R)*(z w)^(m-1)*F (z w)))
    linarith only [lo, l, ih]

end HalfDisk

open HalfDisk in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09614_c2.main := by
  intro R _ _ _ m hm t
  refine ⟨?_, fun ht F z hF hz => lowerSum hm t ht F z hF hz⟩
  intro s C S hs hs1 cs
  have hm2 : 2 ≤ (m:R) := Nat.ofNat_le_cast.mpr hm
  obtain ⟨ha,hb,hgap,hr,hr',ht,ht'⟩ :=
    estimate (m:R) (s^m) t hm2 (by positivity) (pow_le_one₀ hs.le hs1)
  refine ⟨equation _ _ _ _ _ _ hm2,ha,hb,hgap,hr,hr',ht,ht',
    energy hm s C S t hs cs,?_,flux _ _ _ _ _ _ hm2 hs cs ha hb⟩
  intro hS
  rw [(first _ _ _ _ _).2, hS]
  simp

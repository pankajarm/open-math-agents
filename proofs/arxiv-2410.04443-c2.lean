import OMAStatements.S_arxiv_2410_04443_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2410_04443_c2

namespace OutputIteration

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {E : F → F} {s a x : F}

private theorem critical (w : F → F → F) (h : w 1 1 = w 3 3)
    (hx : x * total w = w 3 1 - w 1 3) :
    weighted w (fun u v => err (centered x) 1 u + err (centered x) (-1) v) = 0 ∧
    weighted w (fun u v => u * err (centered x) 1 u + v * err (centered x) (-1) v) = 0 ∧
    weighted w (fun u v => err (centered x) 1 u ^ 2 + err (centered x) (-1) v ^ 2 -
      2*(centered x).variance) = 0 := by
  unfold total at hx
  simp only [weighted,total,err,centered,h] at hx ⊢
  refine ⟨by ring, ?_, ?_⟩
  · linarith only [hx]
  · linarith only [congrArg (fun t => x*t) hx]

private theorem weights (add : ∀ u v, E (u+v) = E u * E v) (a : F) :
    let w := path E (centered a)
    let r := 4*a*(2*(1-a^2))⁻¹
    w 1 1 = w 3 3 ∧ w 1 1 = w 1 3 * E r ∧ w 3 1 = w 1 3 * E r * E r := by
  dsimp only [path,centered,err,drift]
  refine ⟨?_,?_,?_⟩
  · congr 1; ring
  · rw [← add]
    congr 1; ring
  · rw [← add, ← add]
    congr 1; ring

private theorem odds (w : F → F → F) (z : F) (hp : 0 < total w)
    (h : w 1 1 = w 3 3) (h1 : w 1 1 = w 1 3 * z)
    (h2 : w 3 1 = w 1 3 * z * z) (hx : x * total w = w 3 1 - w 1 3) :
    (1-x)*(z+1) = 2 := by
  apply mul_right_cancel₀ hp.ne'
  calc
    _ = (total w - x * total w)*(z+1) := by ring
    _ = _ := by rw [hx]; unfold total; rw [← h,h1,h2]; ring

private theorem contraction (hs : 0 < s) (ha : s ≤ a) (hl : a < 1)
    (taylor : ∀ r, 0 ≤ r → 1+r+r^2/2 ≤ E r)
    (he : (1-x)*(E (4*a*(2*(1-a^2))⁻¹)+1) = 2)
    (ep : ∀ u, 0 < E u) :
    s ≤ x ∧ x < 1 ∧ (1+s^4/2)*(1-x) ≤ 1-a := by
  let d := 1-a^2
  let r := 4*a*(2*d)⁻¹
  have hp := hs.trans_le ha
  have hd : 0 < d := by unfold d; nlinarith
  have h2 : 0 < 2*d := by linarith
  have hr : 0 < r := mul_pos (by linarith) (inv_pos.mpr h2)
  have rd : r*d = 2*a := by
    calc
      _ = 2*a*((2*d)⁻¹*(2*d)) := by unfold r; ring
      _ = _ := by rw [inv_mul_cancel₀ h2.ne',mul_one]
  have hd2 : d^2 ≤ 2*(1-a) := by
    have h1 : d ≤ 1 := by unfold d; nlinarith [sq_nonneg a]
    have hle : d ≤ 2*(1-a) := by unfold d; nlinarith [sq_nonneg (1-a)]
    nlinarith
  have h4 := pow_le_pow_left₀ hs.le ha 4
  have hlow : 2*(1+s^4/2) ≤ (1-a)*(E r+1) := by
    apply le_of_mul_le_mul_right _ (pow_pos hd 2)
    calc
      _ = 2*d^2+s^4*d^2 := by ring
      _ ≤ 2*d^2+a^4*(2*(1-a)) := by
        have h := mul_le_mul h4 hd2 (sq_nonneg d) (pow_pos hp 4).le
        linarith only [h]
      _ = (1-a)*(2*d^2+(2*a)*d+(2*a)^2/2) := by unfold d; ring
      _ = (1-a)*(1+r+r^2/2+1)*d^2 := by rw [← rd]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_left (taylor r hr.le) 1) (sub_nonneg.mpr hl.le))
        (sq_nonneg d)
  have hz : 0 < E r+1 := by linarith [ep r]
  change (1-x)*(E r+1) = 2 at he
  have hx : x < 1 := by nlinarith only [he,hz]
  have hc : (1+s^4/2)*(1-x) ≤ 1-a := by
    apply le_of_mul_le_mul_right _ hz
    rw [mul_assoc, he, mul_comm]
    exact hlow
  have ht : 0 < s^4 := pow_pos hs 4
  exact ⟨by nlinarith [mul_pos ht (sub_pos.mpr hx)], hx,hc⟩

private theorem iterate (ep : ∀ u, 0 < E u) (add : ∀ u v, E (u+v) = E u * E v)
    (taylor : ∀ r, 0 ≤ r → 1+r+r^2/2 ≤ E r) (hs : 0 < s) (hu : s < 1) (n : ℕ) :
    let z := run E s n
    z = centered z.a ∧ s ≤ z.a ∧ z.a < 1 ∧ (1+s^4/2)^n * (1-z.a) ≤ 1-s := by
  induction n with
  | zero => simp [run, centered, hu]
  | succ n ih =>
    obtain ⟨h,ha,hl,hb⟩ := ih
    let a := (run E s n).a
    let w := path E (centered a)
    let x := (w 3 1 - w 1 3) / total w
    have hw : 0 < total w := by
      unfold total
      exact add_pos (add_pos (add_pos (ep _) (ep _)) (ep _)) (ep _)
    have hx : x * total w = w 3 1 - w 1 3 := div_mul_cancel₀ _ hw.ne'
    obtain ⟨h0,h1,h2⟩ := weights add a
    obtain ⟨h3,h4,h5⟩ := contraction hs ha hl taylor (odds w _ hw h0 h1 h2 hx) ep
    have hr : run E s (n+1) = centered x := by rw [run,h]; rfl
    dsimp only
    rw [hr]
    refine ⟨rfl,h3,h4,?_⟩
    rw [pow_succ,mul_assoc]
    have hc : 0 < 1+s^4/2 := by linarith [pow_pos hs 4]
    exact (mul_le_mul_of_nonneg_left h5 (pow_pos hc n).le).trans hb

private theorem growth {c : F} (h : 1 < c) (n : ℕ) :
    1 + (n:F)*(c-1) ≤ c^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    have h1 : 0 ≤ (n:F) := Nat.cast_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ c by linarith),
      mul_nonneg h1 (sq_nonneg (c-1))]

end OutputIteration

open OutputIteration

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_04443_c2.main := by
  intro F _ _ _ arch E ep add taylor s hs hu
  let z := run E s
  let c := 1+s^4/2
  have hc : 1 < c := by unfold c; linarith [pow_pos hs 4]
  refine ⟨hc,?_,?_⟩
  · intro n
    obtain ⟨h,ha,hl,hb⟩ := iterate ep add taylor hs hu n
    let w := path E (z n)
    have hw : 0 < total w := add_pos (add_pos (add_pos (ep _) (ep _)) (ep _)) (ep _)
    have hsym : w 1 1 = w 3 3 := by
      unfold w z
      rw [h]
      exact (weights add _).1
    have hcrit : normal E (z n) (z (n+1)) :=
      critical w hsym (div_mul_cancel₀ _ hw.ne')
    refine ⟨hw,hcrit,ha,hl,?_⟩
    change z n = centered (z n).a at h
    change s ≤ (z n).a at ha
    change (z n).a < 1 at hl
    change c^n * (1-(z n).a) ≤ 1-s at hb
    have hbb : (z n).b = -2*(z n).a := congrArg Output.b h
    have hvv : (z n).variance = 1-(z n).a^2 := congrArg Output.variance h
    have hcn := pow_pos (show 0 < c by linarith) n
    change -2 < (z n).b ∧ 0 < (z n).variance ∧ c^n * (1-(z n).a) ≤ 1-s ∧
      c^n*((z n).b+2) ≤ 2*(1-s) ∧ c^n*(z n).variance ≤ 2*(1-s)
    rw [hbb,hvv]
    exact ⟨by linarith, by nlinarith, hb, by linarith, by
      nlinarith only [hb,mul_nonneg hcn.le (sq_nonneg (1-(z n).a))]⟩
  · intro ε hε
    have hd := mul_pos (sub_pos.mpr hc) hε
    obtain ⟨N,hN⟩ := arch (2 / ((c-1)*ε))
    refine ⟨N,fun n hn => ?_⟩
    have hn' : (N:F) ≤ (n:F) := Nat.cast_le.mpr hn
    have hg := mul_le_mul_of_nonneg_right (growth hc n) hε.le
    have h2 : 2 < c^n * ε := by
      have h := (div_lt_iff₀ hd).mp (hN.trans_le hn')
      linarith
    obtain ⟨h,ha,hl,hb⟩ := iterate ep add taylor hs hu n
    have hcn := pow_pos (show 0 < c by linarith) n
    change c^n * (1-(z n).a) ≤ 1-s at hb
    change z n = centered (z n).a at h
    have hbb : (z n).b = -2*(z n).a := congrArg Output.b h
    have hvv : (z n).variance = 1-(z n).a^2 := congrArg Output.variance h
    change 1-(z n).a < ε ∧ (z n).b+2 < ε ∧ (z n).variance < ε
    rw [hbb,hvv]
    refine ⟨?_,?_,?_⟩
    · exact lt_of_mul_lt_mul_left (by linarith) hcn.le
    · exact lt_of_mul_lt_mul_left (by linarith) hcn.le
    · exact lt_of_mul_lt_mul_left (by
        nlinarith only [hb,h2,hs,mul_nonneg hcn.le (sq_nonneg (1-(z n).a))]) hcn.le

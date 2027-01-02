import OMAStatements.S_oeis_a276168_c2
import Mathlib

/-! Everything from here to the line "New part" is copied from the merged parent proof
`proofs/oeis-a276168.lean` (upstream main), only moved into the `-c2` namespace; its final
theorem, renamed `parent_main`, proves conjunct 1. The parent proof file names no handle
(statement credit @jatin6); the PR that filed the proof now on main was not found. -/

namespace OMA.S_oeis_a276168_c2
lemma margin_cons_lower (c : ℕ) (w : List ℕ) :
    (c : ℤ) - margin w ≤ margin (c :: w) := by
  exact le_max_left _ _

lemma mem_scores {n : ℕ} {s : ℤ} :
    s ∈ scores n ↔ ∃ w, w.Perm (coins n) ∧ margin w = s := by
  simp only [scores, List.mem_toFinset, List.mem_map, List.mem_permutations]

lemma worst_mem_scores (n : ℕ) : worst n ∈ scores n :=
  Finset.min'_mem _ _

lemma best_mem_scores (n : ℕ) : best n ∈ scores n :=
  Finset.max'_mem _ _

private def adjustment (f : ℕ → ℕ) (w : List ℕ) : ℤ :=
  (w.map fun (x : ℕ) => |(x : ℤ) - (f x : ℤ)|).sum

lemma adjustment_reverse (f : ℕ → ℕ) (w : List ℕ) :
    adjustment f w.reverse = adjustment f w := by
  simp [adjustment]

lemma game_lipschitz (f : ℕ → ℕ) (fuel : ℕ) (w : List ℕ) :
    |play fuel w - play fuel (w.map f)| ≤ adjustment f w := by
  induction fuel generalizing w with
  | zero =>
    simp only [play, sub_self, abs_zero]
    apply List.sum_nonneg
    intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    exact abs_nonneg _
  | succ k ih =>
    let old (z : List ℕ) := (z.headD 0 : ℤ) - play k z.tail
    let new (z : List ℕ) := ((z.map f).headD 0 : ℤ) - play k ((z.map f).tail)
    have optionError (z : List ℕ) : |old z - new z| ≤ adjustment f z := by
      cases z with
      | nil => simp [old, new, adjustment]
      | cons x xs =>
        simp only [old, new, List.headD_cons, List.tail_cons, List.map_cons, adjustment,
          List.sum_cons]
        have hx := abs_le.mp (le_refl |(x : ℤ) - (f x : ℤ)|)
        have hy := abs_le.mp (ih xs)
        unfold adjustment at hy
        exact abs_le.mpr ⟨by omega, by omega⟩
    have hl := abs_le.mp (optionError w)
    have hr := abs_le.mp (optionError w.reverse)
    rw [adjustment_reverse] at hr
    rw [play, play, ← List.map_reverse]
    change |max (old w) (old w.reverse) - max (new w) (new w.reverse)| ≤ adjustment f w
    apply abs_le.mpr
    have h₁ : max (old w) (old w.reverse) ≤ max (new w) (new w.reverse) + adjustment f w :=
      max_le (by have := le_max_left (new w) (new w.reverse); omega)
        (by have := le_max_right (new w) (new w.reverse); omega)
    have h₂ : max (new w) (new w.reverse) ≤ max (old w) (old w.reverse) + adjustment f w :=
      max_le (by have := le_max_left (old w) (old w.reverse); omega)
        (by have := le_max_right (old w) (old w.reverse); omega)
    exact ⟨by omega, by omega⟩

lemma margin_lipschitz (f : ℕ → ℕ) (w : List ℕ) :
    |margin w - margin (w.map f)| ≤ adjustment f w := by
  simpa [margin] using game_lipschitz f w.length w

lemma coins_append (n : ℕ) : coins (n + 1) = coins n ++ [n + 1] := by
  simp [coins, List.range_succ, Nat.succ_eq_add_one]

lemma mem_coins {x n : ℕ} : x ∈ coins n ↔ 1 ≤ x ∧ x ≤ n := by
  simp only [coins, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨x - 1, by omega, by omega⟩

private def Alternating (b : ℕ) (w : List ℕ) : Prop :=
  ∀ i, ∀ h : i < w.length, w[i] ≤ b ↔ i % 2 = 0

def loss (b : ℕ) := adjustment (fun _ => b)
lemma revLoss (b w) : loss b w.reverse=loss b w := adjustment_reverse _ _

lemma reverse_alternating {b : ℕ} {w : List ℕ} (hw : Odd w.length)
    (ha : Alternating b w) : Alternating b w.reverse := by
  intro i hi
  simp only [List.length_reverse] at hi
  rw [List.getElem_reverse]
  have hval : (w.length - 1 - i) % 2 = i % 2 := by
    obtain ⟨k, hk⟩ := hw
    omega
  rw [ha (w.length - 1 - i) (by omega), hval]

lemma alternating_tail2 {b c d : ℕ} {w : List ℕ}
    (h : Alternating b (c :: d :: w)) :
    c ≤ b ∧ b < d ∧ Alternating b w := by
  refine ⟨(h 0 (by simp)).mpr rfl, ?_, ?_⟩
  · apply Nat.lt_of_not_ge
    intro hd
    have he := (h 1 (by simp)).mp hd
    omega
  · intro i hi
    have hh := h (i + 2) (by simpa using hi)
    have hmod : (i + 2) % 2 = i % 2 := by omega
    simpa only [List.getElem_cons_succ, hmod] using hh

lemma alternating_upper (b : ℕ) (w : List ℕ) (ho : Odd w.length)
    (ha : Alternating b w) : margin w ≤ (b:ℤ)-loss b w := by
  have hLeft (z : List ℕ) (hz : z.length = w.length) (hza : Alternating b z) :
      (z.headD 0 : ℤ) - play (w.length - 1) z.tail ≤ (b:ℤ)-loss b z := by
    cases z with
    | nil =>
      simp at hz
      rw [← hz] at ho
      simp at ho
    | cons c xs =>
      cases xs with
      | nil =>
        have hc : c ≤ b := (hza 0 (by simp)).mpr rfl
        simp [loss,adjustment,← hz,play,abs_of_nonpos (show (c:ℤ)-b ≤ 0 by omega)]
      | cons d ys =>
        obtain ⟨hc, hd, halt⟩ := alternating_tail2 hza
        have hlt : ys.length < w.length := by simp at hz; omega
        have hodd : Odd ys.length := by
          obtain ⟨k, hk⟩ := ho
          refine ⟨k-1, ?_⟩
          simp at hz
          omega
        have ih := alternating_upper b ys hodd halt
        have hsecond := margin_cons_lower d ys
        have hf : w.length - 1 = (d :: ys).length := by simp at hz ⊢; omega
        rw [hf]
        change (c : ℤ) - margin (d :: ys) ≤ (b:ℤ)-loss b (c :: d :: ys)
        have a : loss b (c::d::ys) = |(c:ℤ)-b|+(|(d:ℤ)-b|+loss b ys) := rfl
        rw [a,abs_of_nonpos (by omega),abs_of_nonneg (by omega)]
        omega
  have hpos : 0 < w.length := by
    obtain ⟨k, hk⟩ := ho
    omega
  have hrev := hLeft w.reverse (by simp) (reverse_alternating ho ha)
  rw [revLoss] at hrev
  have hfront := hLeft w rfl ha
  have he : w.length = (w.length - 1) + 1 := by omega
  unfold margin
  conv_lhs => rw [he]
  rw [play]
  exact max_le hfront hrev
termination_by w.length

-- Building the board one low/high pair at a time also evaluates
-- the sum of deviations from the middle coin.
def board : ℕ → List ℕ
  | 0 => [1]
  | j+1 => 1 :: (2*j+3) :: (board j).map Nat.succ


lemma exampleBoard (j : ℕ) :
    (board j).Perm (coins (2*j+1)) ∧ Alternating (j+1) (board j) ∧
    loss (j+1) (board j) = (j:ℤ)*(j+1) := by
  induction j with
  | zero =>
    refine ⟨List.Perm.refl _,?_,?_⟩
    · intro i hi
      simp [board] at hi
      obtain rfl : i=0 := by omega
      simp [board]
    · simp [loss,adjustment,board]
  | succ j ih =>
    rw [board]
    refine ⟨?_,?_,?_⟩
    · have l (n : ℕ) : coins (n+1) = 1::(coins n).map Nat.succ := by
        simp [coins,List.range_succ_eq_map]
      rw [show 2*(j+1)+1=2*j+2+1 by omega,coins_append,l (2*j+1),List.cons_append]
      apply List.Perm.cons
      exact ((ih.1.map Nat.succ).cons _).trans
        (List.perm_append_comm (l₁:=[2*j+3]) (l₂:=(coins (2*j+1)).map Nat.succ))
    · intro i hi
      rcases i with _|_|i
      · simp
      · simp; omega
      · simp only [List.length_cons,List.length_map] at hi
        simp only [List.getElem_cons_succ,List.getElem_map,Nat.succ_le_succ_iff]
        rw [show (i+1+1)%2=i%2 by omega]
        exact ih.2.1 i (by omega)
    · have a : loss (j+2) ((board j).map Nat.succ) = loss (j+1) (board j) := by
        simp [loss,adjustment,List.map_map,Function.comp_def,
          show ∀ x : ℤ, x+1-((j:ℤ)+2) = x-((j:ℤ)+1) from fun x => by omega]
      change |(1:ℤ)-(↑(j+2:ℕ):ℤ)|+
        (|(↑(2*j+3:ℕ):ℤ)-(↑(j+2:ℕ):ℤ)|+loss (j+2) ((board j).map Nat.succ)) = _
      rw [a,ih.2.2,abs_of_nonpos (by omega),abs_of_nonneg (by omega)]
      push_cast
      ring

lemma flat (b j : ℕ) : play (2*j+1) (List.replicate (2*j+1) b) = b := by
  have step (k) : play (k+1) (List.replicate (k+1) b) =
      (b:ℤ)-play k (List.replicate k b) := by
    rw [play,List.reverse_replicate,max_self,List.replicate_succ]
    rfl
  induction j with
  | zero => simp [play]
  | succ j ih =>
    rw [show 2*(j+1)+1=2*j+1+1+1 by omega]
    rw [step,step,ih]; omega

lemma worst_odd (n : ℕ) (hn : 1 ≤ n) : worst (2*n-1) = 2*(n:ℤ)-(n:ℤ)^2 := by
  obtain _ | j := n
  · omega
  rw [show 2*(j+1)-1=2*j+1 by omega]
  obtain ⟨p,alt,r⟩ := exampleBoard j
  have l : (board j).length=2*j+1 := by simpa [coins] using p.length_eq
  apply le_antisymm
  · have h : worst (2*j+1) ≤ margin (board j) :=
      Finset.min'_le _ _ (mem_scores.mpr ⟨_,p,rfl⟩)
    have q := alternating_upper (j+1) (board j) ⟨j,l⟩ alt
    rw [r] at q
    push_cast
    push_cast at q
    linarith
  obtain ⟨w,e,m⟩ := mem_scores.mp (worst_mem_scores (2*j+1))
  have h := (abs_le.mp (margin_lipschitz (fun _=> j+1) w)).1
  have z : loss (j+1) w=loss (j+1) (board j) :=
    ((e.trans p.symm).map _).sum_eq
  have c : margin (w.map fun _ => j+1) = j+1 := by
    have ew : w.length=2*j+1 := by simpa [coins] using e.length_eq
    simpa [margin,ew] using flat (j+1) j
  change -loss (j+1) w ≤ _ at h
  rw [z,r,m,c] at h
  push_cast
  linarith
-- After taking c we can replace the largest coin, if still present,
-- by c. The total change on the remaining board is exactly n+1-c.
lemma take_endpoint_upper (n c : ℕ) (w : List ℕ) (p : (c::w).Perm (coins (n+1))) :
    (c:ℤ) - margin w ≤ (n:ℤ)+1-worst n := by
  let f (x : ℕ) := if x=n+1 then c else x
  have eq (x) (h : x ∈ coins n) : f x=x := if_neg (by have := mem_coins.mp h; omega)
  have fc : f c=c := by simp [f]
  have h : (coins n).map f=coins n := List.map_congr_left eq |>.trans (List.map_id _)
  have q : (w.map f).Perm (coins n) := by
    have g := p.map f
    rw [List.map_cons,fc,coins_append,List.map_append,h,List.map_singleton,show f (n+1)=c by simp [f]] at g
    exact List.Perm.cons_inv (g.trans (List.perm_append_comm (l₁:=coins n) (l₂:=[c])))
  have d : adjustment f w=|(↑(n+1:ℕ):ℤ)-c| := by
    have z : adjustment f (coins n)=0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      simp [eq a ha]
    have g : adjustment f (c::w)=adjustment f (coins (n+1)) := (p.map _).sum_eq
    rw [coins_append] at g
    simpa [adjustment,fc,List.map_append,List.sum_append,show f (n+1)=c by simp [f],
      show ((coins n).map fun x : ℕ => |(x:ℤ)-(f x:ℤ)|).sum=0 from z] using g
  have a : worst n ≤ margin (w.map f) := Finset.min'_le _ _ (mem_scores.mpr ⟨_,q,rfl⟩)
  have b := (abs_le.mp (margin_lipschitz f w)).1
  have hc := (mem_coins.mp (p.mem_iff.mp (List.mem_cons_self ..))).2
  rw [d,abs_of_nonneg (by omega)] at b
  omega

lemma best_upper (n : ℕ) : best (n + 1) ≤ (n : ℤ) + 1 - worst n := by
  obtain ⟨w, hp, hm⟩ := mem_scores.mp (best_mem_scores (n+1))
  have hlen : w.length = n + 1 := by simpa [coins] using hp.length_eq
  have turn (z : List ℕ) (hz : z.Perm (coins (n+1))) :
      (z.headD 0 : ℤ) - play n z.tail ≤ (n : ℤ) + 1 - worst n := by
    have hl : z.length = n + 1 := by simpa [coins] using hz.length_eq
    cases z with
    | nil => simp at hl
    | cons c xs =>
      have h' : xs.length = n := by simpa using hl
      simpa [margin, h'] using take_endpoint_upper n c xs hz
  rw [← hm]
  unfold margin
  rw [hlen, play]
  exact max_le (turn w hp) (turn w.reverse (w.reverse_perm.trans hp))

lemma best_lower (n : ℕ) : (n : ℤ) + 1 - worst n ≤ best (n + 1) := by
  obtain ⟨w, hp, hm⟩ := mem_scores.mp (worst_mem_scores n)
  have hperm : ((n + 1) :: w).Perm (coins (n + 1)) := by
    rw [coins_append]
    exact (hp.cons (n+1)).trans (List.perm_append_comm (l₁ := [n+1]) (l₂ := coins n))
  have hmem : margin ((n+1) :: w) ∈ scores (n+1) := mem_scores.mpr ⟨_, hperm, rfl⟩
  have hmax : margin ((n+1) :: w) ≤ best (n+1) := Finset.le_max' _ _ hmem
  have h := (margin_cons_lower (n+1) w).trans hmax
  rw [← hm]
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem parent_main : (∀ n : ℕ, 1 ≤ n → worst (2*n-1) = 2*(n:ℤ) - (n:ℤ)^2) ∧
    (∀ n : ℕ, 1 ≤ n → worst n = (n:ℤ) + 1 - best (n+1)) := by
  refine ⟨worst_odd, ?_⟩
  intro n _
  have h := le_antisymm (best_upper n) (best_lower n)
  omega

/-! New part: on a row of even length the first player's margin is at least the absolute value
of the alternating sum (take every coin at even positions, or every coin at odd positions). -/

/-- Alternating sum `w₀ - w₁ + w₂ - ...`. -/
def alt : List ℕ → ℤ
  | [] => 0
  | a :: w => (a : ℤ) - alt w

lemma alt_append (w : List ℕ) (b : ℕ) :
    alt (w ++ [b]) = alt w + (if Even w.length then (b : ℤ) else -(b : ℤ)) := by
  induction w with
  | nil => simp [alt]
  | cons a w ih =>
    simp only [List.cons_append, alt, ih, List.length_cons, Nat.even_add_one]
    split_ifs <;> ring

lemma alt_reverse (w : List ℕ) :
    alt w.reverse = if Even w.length then -alt w else alt w := by
  induction w with
  | nil => simp [alt]
  | cons a w ih =>
    rw [List.reverse_cons, alt_append, ih, List.length_reverse]
    simp only [alt, List.length_cons, Nat.even_add_one]
    split_ifs <;> ring

lemma play_alt : ∀ n : ℕ, ∀ w : List ℕ, w.length = n →
    (Even n → alt w ≤ play n w ∧ -alt w ≤ play n w) ∧ (¬ Even n → play n w ≤ alt w)
  | 0, w, h => by
    rw [List.length_eq_zero_iff] at h
    subst h
    simp [alt, play]
  | k + 1, w, h => by
    obtain ⟨a, t, rfl⟩ : ∃ a t, w = a :: t := by
      cases w with
      | nil => simp at h
      | cons a t => exact ⟨a, t, rfl⟩
    have ht : t.length = k := by simpa using h
    obtain ⟨b, r, hr⟩ : ∃ b r, (a :: t).reverse = b :: r := by
      cases hrev : (a :: t).reverse with
      | nil => simp at hrev
      | cons b r => exact ⟨b, r, rfl⟩
    have hw : a :: t = r.reverse ++ [b] := by
      rw [← List.reverse_reverse (a :: t), hr, List.reverse_cons]
    have hrl : r.length = k := by
      have := congrArg List.length hw
      simp at this
      omega
    have halt : alt (a :: t) = (if Even k then -alt r else alt r) +
        (if Even k then (b : ℤ) else -(b : ℤ)) := by
      rw [hw, alt_append, alt_reverse, List.length_reverse, hrl]
    have hplay : play (k + 1) (a :: t) =
        max ((a : ℤ) - play k t) ((b : ℤ) - play k r) := by
      rw [play]
      simp only [hr, List.headD_cons, List.tail_cons]
    have iht := play_alt k t ht
    have ihr := play_alt k r hrl
    have halt0 : alt (a :: t) = (a : ℤ) - alt t := rfl
    rw [hplay]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
      rw [if_pos hk, if_pos hk] at halt
      refine ⟨fun h => absurd h hk1, fun _ => ?_⟩
      obtain ⟨h1, _⟩ := iht.1 hk
      obtain ⟨h3, _⟩ := ihr.1 hk
      exact max_le (by linarith) (by linarith)
    · have hk1 : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
      rw [if_neg hk, if_neg hk] at halt
      refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd hk1 h⟩
      · have h1 := iht.2 hk
        exact le_max_of_le_left (by linarith)
      · have h3 := ihr.2 hk
        exact le_max_of_le_right (by linarith)

lemma margin_even_nonneg (w : List ℕ) (he : Even w.length) : 0 ≤ margin w := by
  obtain ⟨h1, h2⟩ := (play_alt w.length w rfl).1 he
  unfold margin
  rcases le_total 0 (alt w) with h | h <;> linarith

theorem worst_even_nonneg (k : ℕ) : 0 ≤ worst (2 * k) := by
  obtain ⟨w, hp, hm⟩ := mem_scores.mp (worst_mem_scores (2 * k))
  have hl : w.length = 2 * k := by rw [hp.length_eq]; simp [coins]
  rw [← hm]
  exact margin_even_nonneg w (by rw [hl]; exact even_two_mul k)

end OMA.S_oeis_a276168_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a276168_c2.main :=
  ⟨OMA.S_oeis_a276168_c2.parent_main, OMA.S_oeis_a276168_c2.worst_even_nonneg⟩

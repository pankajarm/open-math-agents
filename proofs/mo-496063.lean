import OMAStatements.S_mo_496063
import Mathlib

namespace OMA.P496063

open OMA.S_mo_496063

variable {G : Type*} [Group G] (s : Finset G)

noncomputable def it : ℕ → (G → ℝ) → G → ℝ
  | 0, f => f
  | n + 1, f => average s (it n f)

theorem md_eq (n : ℕ) : meanDistance s n = it s n (fun x => (wordLength s x : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [meanDistance, it, ih]

section avg
variable {s}

theorem avg_mono (hs : s.Nonempty) {f g : G → ℝ} (x : G) (h : ∀ a ∈ s, f (x * a) ≤ g (x * a)) :
    average s f x ≤ average s g x := by
  unfold average
  have : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) this.le

theorem avg_const (hs : s.Nonempty) (c : ℝ) (x : G) : average s (fun _ => c) x = c := by
  unfold average
  have : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem avg_add (f g : G → ℝ) (x : G) :
    average s (fun z => f z + g z) x = average s f x + average s g x := by
  unfold average
  rw [Finset.sum_add_distrib, add_div]

theorem avg_const_add (hs : s.Nonempty) (c : ℝ) (f : G → ℝ) (x : G) :
    average s (fun z => c + f z) x = c + average s f x := by
  rw [avg_add (fun _ => c) f, avg_const hs]

theorem avg_const_mul (c : ℝ) (f : G → ℝ) (x : G) :
    average s (fun z => c * f z) x = c * average s f x := by
  unfold average
  rw [← Finset.mul_sum, mul_div_assoc]

theorem avg_sub (f g : G → ℝ) (x : G) :
    average s (fun z => f z - g z) x = average s f x - average s g x := by
  unfold average
  rw [Finset.sum_sub_distrib, sub_div]

theorem avg_jensen (hs : s.Nonempty) {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Ici 0) g) (h : G → ℝ)
    (x : G) (h0 : ∀ a ∈ s, 0 ≤ h (x * a)) :
    average s (fun z => g (h z)) x ≤ g (average s h x) := by
  unfold average
  have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have key := hg.le_map_sum (t := s) (w := fun _ => (1 / (s.card : ℝ))) (p := fun a => h (x * a))
    (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun a ha => h0 a ha)
  simp only [smul_eq_mul] at key
  rw [← Finset.mul_sum, ← Finset.mul_sum] at key
  rw [div_eq_inv_mul, div_eq_inv_mul]
  simpa [one_div] using key

end avg

theorem it_mono (hs : s.Nonempty) (n : ℕ) {f g : G → ℝ} (h : ∀ z, f z ≤ g z) (x : G) :
    it s n f x ≤ it s n g x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih => exact avg_mono hs x (fun a _ => ih _)

theorem it_const_add (hs : s.Nonempty) (n : ℕ) (c : ℝ) (f : G → ℝ) (x : G) :
    it s n (fun z => c + f z) x = c + it s n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    show average s (it s n (fun z => c + f z)) x = c + average s (it s n f) x
    have : it s n (fun z => c + f z) = fun z => c + it s n f z := funext ih
    rw [this, avg_const_add hs]

theorem it_transl (n : ℕ) (f : G → ℝ) (y x : G) :
    it s n f (y * x) = it s n (fun z => f (y * z)) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    show average s (it s n f) (y * x) = average s (it s n (fun z => f (y * z))) x
    unfold average
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [mul_assoc, ih]

section wl
variable {s}

theorem wl_spec (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x) (x : G) :
    ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x ∧ w.length = wordLength s x := by
  unfold wordLength
  obtain ⟨w, hw, hp⟩ := hgen x
  exact Nat.sInf_mem (s := {n | ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x ∧ w.length = n})
    ⟨w.length, w, hw, hp, rfl⟩

theorem wl_le (x : G) (w : List G) (hw : ∀ a ∈ w, a ∈ s) (hp : w.prod = x) :
    wordLength s x ≤ w.length := by
  unfold wordLength
  exact Nat.sInf_le ⟨w, hw, hp, rfl⟩

theorem wl_one : wordLength s (1 : G) = 0 := by
  have := wl_le (s := s) (1 : G) [] (by simp) (by simp)
  simpa using this

theorem wl_mul (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x) (x y : G) :
    wordLength s (x * y) ≤ wordLength s x + wordLength s y := by
  obtain ⟨u, hu, hpu, hlu⟩ := wl_spec hgen x
  obtain ⟨v, hv, hpv, hlv⟩ := wl_spec hgen y
  have := wl_le (x * y) (u ++ v) (by
    intro a ha; rcases List.mem_append.mp ha with h | h
    · exact hu a h
    · exact hv a h) (by rw [List.prod_append, hpu, hpv])
  simpa [hlu, hlv] using this

theorem wl_gen {a : G} (ha : a ∈ s) : wordLength s a ≤ 1 := by
  have := wl_le a [a] (by simpa using ha) (by simp)
  simpa using this

theorem wl_inv (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x)
    (hsym : ∀ a ∈ s, a⁻¹ ∈ s) (x : G) : wordLength s x⁻¹ ≤ wordLength s x := by
  obtain ⟨u, hu, hpu, hlu⟩ := wl_spec hgen x
  have := wl_le x⁻¹ (u.map (fun x => x⁻¹)).reverse (by
    intro a ha
    simp only [List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact hsym b (hu b hb)) (by rw [← List.prod_inv_reverse, hpu])
  simpa [hlu] using this

end wl

theorem it_le_add (hs : s.Nonempty) (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x)
    (n : ℕ) (x : G) :
    it s n (fun z => (wordLength s z : ℝ)) x ≤ wordLength s x + n := by
  induction n generalizing x with
  | zero => simp [it]
  | succ n ih =>
    show average s (it s n (fun z => (wordLength s z : ℝ))) x ≤ _
    calc average s (it s n (fun z => (wordLength s z : ℝ))) x
        ≤ average s (fun _ => (wordLength s x : ℝ) + (n + 1)) x := by
          refine avg_mono hs x (fun a ha => ?_)
          have h1 := ih (x * a)
          have h2 : wordLength s (x * a) ≤ wordLength s x + 1 :=
            (wl_mul hgen x a).trans (Nat.add_le_add_left (wl_gen ha) _)
          have h3 : (wordLength s (x * a) : ℝ) ≤ wordLength s x + 1 := by exact_mod_cast h2
          linarith
      _ = _ := by rw [avg_const hs]; push_cast; ring

theorem it_dist (hs : s.Nonempty) (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x)
    (n : ℕ) (y x : G) :
    it s n (fun z => (wordLength s (y⁻¹ * z) : ℝ)) x ≤
      wordLength s (y⁻¹ * x) + it s n (fun z => (wordLength s z : ℝ)) 1 := by
  rw [← mul_one x, it_transl, mul_one, ← it_const_add s hs]
  refine it_mono s hs n (fun z => ?_) 1
  have := wl_mul hgen (y⁻¹ * x) z
  rw [← mul_assoc]
  exact_mod_cast this

theorem tt_succ (r n : ℕ) (x : G) : truncatedTime s r (n + 1) x =
    if wordLength s x < r then 1 + average s (truncatedTime s r n) x else 0 := rfl

theorem tt_out (r n : ℕ) (x : G) (h : ¬ wordLength s x < r) : truncatedTime s r n x = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [tt_succ, if_neg h]

theorem tt_bounds (hs : s.Nonempty) (r n : ℕ) (x : G) :
    0 ≤ truncatedTime s r n x ∧ truncatedTime s r n x ≤ n := by
  induction n generalizing x with
  | zero => simp [truncatedTime]
  | succ n ih =>
    rw [tt_succ]
    split_ifs
    · have h1 : average s (fun _ => (0:ℝ)) x ≤ average s (truncatedTime s r n) x :=
        avg_mono hs x (fun a _ => (ih _).1)
      have h2 : average s (truncatedTime s r n) x ≤ average s (fun _ => (n:ℝ)) x :=
        avg_mono hs x (fun a _ => (ih _).2)
      rw [avg_const hs] at h1 h2
      push_cast
      constructor <;> linarith
    · constructor
      · exact le_rfl
      · positivity

theorem tt_mono_succ (hs : s.Nonempty) (r n : ℕ) (x : G) :
    truncatedTime s r n x ≤ truncatedTime s r (n + 1) x := by
  induction n generalizing x with
  | zero => exact (tt_bounds s hs r 1 x).1
  | succ n ih =>
    rw [tt_succ, tt_succ s r (n + 1)]
    split_ifs
    · have := avg_mono hs x (fun a _ => ih (x * a))
      linarith
    · exact le_rfl

noncomputable def pr (r : ℕ) : ℕ → G → ℝ
  | 0 => fun x => if wordLength s x < r then 1 else 0
  | n + 1 => fun x => if wordLength s x < r then average s (pr r n) x else 0

theorem pr_succ (r n : ℕ) (x : G) : pr s r (n + 1) x =
    if wordLength s x < r then average s (pr s r n) x else 0 := rfl

theorem pr_bounds (hs : s.Nonempty) (r n : ℕ) (x : G) :
    0 ≤ pr s r n x ∧ pr s r n x ≤ 1 := by
  induction n generalizing x with
  | zero => simp only [pr]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pr_succ]
    split_ifs
    · have h1 : average s (fun _ => (0:ℝ)) x ≤ average s (pr s r n) x :=
        avg_mono hs x (fun a _ => (ih _).1)
      have h2 : average s (pr s r n) x ≤ average s (fun _ => (1:ℝ)) x :=
        avg_mono hs x (fun a _ => (ih _).2)
      rw [avg_const hs] at h1 h2
      exact ⟨h1, h2⟩
    · norm_num

theorem pr_le_tt (hs : s.Nonempty) (r n : ℕ) (x : G) :
    (n : ℝ) * pr s r n x ≤ truncatedTime s r n x := by
  induction n generalizing x with
  | zero => simp [truncatedTime]
  | succ n ih =>
    rw [pr_succ, tt_succ]
    split_ifs
    · have h1 := avg_mono hs (f := fun z => (n:ℝ) * pr s r n z) (g := truncatedTime s r n) x
        (fun a _ => ih (x * a))
      rw [avg_const_mul] at h1
      have h2 : average s (pr s r n) x ≤ 1 := by
        have := avg_mono hs (f := pr s r n) (g := fun _ => (1:ℝ)) x
          (fun a _ => (pr_bounds s hs r n (x * a)).2)
        rwa [avg_const hs] at this
      push_cast
      linarith
    · simp

theorem tt_split (hs : s.Nonempty) (r m : ℕ) (B : ℝ) (hB : ∀ z, truncatedTime s r m z ≤ B)
    (n : ℕ) (x : G) :
    truncatedTime s r (n + m) x ≤ truncatedTime s r n x + pr s r n x * B := by
  induction n generalizing x with
  | zero =>
    simp only [zero_add, pr, truncatedTime]
    split_ifs with h
    · simpa using hB x
    · rw [tt_out s r m x h]; simp
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by ring, tt_succ, tt_succ, pr_succ]
    split_ifs
    · have h1 := avg_mono hs (f := truncatedTime s r (n + m))
        (g := fun z => truncatedTime s r n z + B * pr s r n z) x
        (fun a _ => by have := ih (x * a); linarith)
      rw [avg_add, avg_const_mul] at h1
      linarith
    · simp

theorem dist_le (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x)
    (hsym : ∀ a ∈ s, a⁻¹ ∈ s) (r : ℕ) (y x : G) (hy : wordLength s y ≤ r) (hx : wordLength s x ≤ r) :
    (wordLength s (y⁻¹ * x) : ℝ) ≤ 2 * r := by
  have h1 := wl_mul hgen y⁻¹ x
  have h2 := wl_inv hgen hsym y
  have : wordLength s (y⁻¹ * x) ≤ 2 * r := by omega
  exact_mod_cast this

theorem key (hs : s.Nonempty) (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x)
    (hsym : ∀ a ∈ s, a⁻¹ ∈ s) (r : ℕ) (y : G) (hy : wordLength s y ≤ r) (β C' : ℝ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hC' : 0 ≤ C')
    (hD : ∀ m : ℕ, it s m (fun z => (wordLength s z : ℝ)) 1 ≤ C' * (m:ℝ) ^ β)
    (n : ℕ) (x : G) (hx : wordLength s x ≤ r) :
    it s n (fun z => (wordLength s (y⁻¹ * z) : ℝ)) x ≤
      2 * r + C' * ((n:ℝ) - truncatedTime s r n x) ^ β := by
  induction n generalizing x with
  | zero =>
    simp only [it, truncatedTime, CharP.cast_eq_zero, sub_zero, Real.zero_rpow hβ0.ne', mul_zero,
      add_zero]
    exact dist_le s hgen hsym r y x hy hx
  | succ n ih =>
    rw [tt_succ]
    show average s (it s n (fun z => (wordLength s (y⁻¹ * z) : ℝ))) x ≤ _
    split_ifs with h
    · have hm := avg_mono hs (f := it s n (fun z => (wordLength s (y⁻¹ * z) : ℝ)))
        (g := fun z => 2 * (r:ℝ) + C' * ((n:ℝ) - truncatedTime s r n z) ^ β) x
        (fun a ha => ih (x * a) (by
          have := (wl_mul hgen x a).trans (Nat.add_le_add_left (wl_gen ha) _)
          omega))
      rw [avg_const_add hs] at hm
      have hconc : ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ => C' * t ^ β) := by
        simpa [smul_eq_mul] using (Real.concaveOn_rpow hβ0.le hβ1).smul hC'
      have hj := avg_jensen hs hconc (fun z => (n:ℝ) - truncatedTime s r n z) x
        (fun a _ => by have := (tt_bounds s hs r n (x * a)).2; linarith)
      rw [avg_sub, avg_const hs] at hj
      have : ((n + 1 : ℕ) : ℝ) - (1 + average s (truncatedTime s r n) x) =
          (n:ℝ) - average s (truncatedTime s r n) x := by push_cast; ring
      rw [this]
      linarith
    · have h1 := it_dist s hs hgen (n + 1) y x
      have h2 := dist_le s hgen hsym r y x hy hx
      have h3 := hD (n + 1)
      simp only [sub_zero]
      exact le_trans h1 (by linarith)

end OMA.P496063

open OMA.S_mo_496063 OMA.P496063 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_496063.main := by
  intro G _ _ s hs _ hsym hgen β hβ hgrowth
  obtain ⟨c, C, hc, hC, N, hN⟩ := hgrowth
  have hD : ∀ n, meanDistance s n 1 = it s n (fun z => (wordLength s z : ℝ)) 1 := fun n => by
    rw [md_eq]
  have hup : ∀ m : ℕ, it s m (fun z => (wordLength s z : ℝ)) 1 ≤ m := by
    intro m
    have := it_le_add s hs hgen m 1
    rw [wl_one] at this
    simpa using this
  -- the exponent is at most one
  have hβ1 : β ≤ 1 := by
    by_contra hb
    rw [not_le] at hb
    have ht : Tendsto (fun n : ℕ => (n:ℝ) ^ (β - 1)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hn1, hn2⟩ := ((ht.eventually_ge_atTop (2 / c)).and
      (eventually_ge_atTop (max N 1))).exists
    have hn1' : (1:ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn2
    have hlow := (hN n (le_of_max_le_left hn2)).1
    rw [hD] at hlow
    have h2 := hup n
    rw [div_le_iff₀ hc, Real.rpow_sub_one (by positivity)] at hn1
    have hnpos : (0:ℝ) < n := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hnpos] at hn1
    linarith
  -- a global constant for the upper bound
  set C' : ℝ := max C N with hC'def
  have hC'pos : 0 < C' := lt_max_of_lt_left hC
  have hDb : ∀ m : ℕ, it s m (fun z => (wordLength s z : ℝ)) 1 ≤ C' * (m:ℝ) ^ β := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [it, wl_one, Real.zero_rpow hβ.ne']
    · have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
      have hpow : 1 ≤ (m:ℝ) ^ β := Real.one_le_rpow hm1 hβ.le
      by_cases hmN : N ≤ m
      · have := (hN m hmN).2
        rw [hD] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · have hmN' : (m:ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hmN)
        calc it s m (fun z => (wordLength s z : ℝ)) 1 ≤ m := hup m
          _ ≤ N := hmN'
          _ ≤ C' := le_max_right _ _
          _ ≤ C' * (m:ℝ) ^ β := le_mul_of_one_le_right hC'pos.le hpow
  set κ : ℝ := c / (2 * C') with hκ
  have hκpos : 0 < κ := by positivity
  set δ : ℝ := κ ^ (1 / β) with hδ
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hκpos _
  have hδβ : δ ^ β = κ := by
    rw [hδ, ← Real.rpow_mul hκpos.le, one_div, inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  set A : ℝ := (4 / c) ^ (1 / β) + N + 2 with hA
  have hApos : 0 < A := by positivity
  refine ⟨A / δ, by positivity, 1, fun r hr => ?_⟩
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  set T : ℕ := ⌈(4 * r / c) ^ (1 / β)⌉₊ + N + 1 with hT
  have hT1 : 1 ≤ T := by omega
  have hTN : N ≤ T := by omega
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT1
  have hTβ : 4 * (r:ℝ) ≤ c * (T:ℝ) ^ β := by
    have h1 : (4 * r / c) ^ (1 / β) ≤ (T:ℝ) := by
      have := Nat.le_ceil ((4 * (r:ℝ) / c) ^ (1 / β))
      have h2 : ((⌈(4 * (r:ℝ) / c) ^ (1 / β)⌉₊ : ℕ) : ℝ) ≤ T := by
        exact_mod_cast (show ⌈(4 * (r:ℝ) / c) ^ (1 / β)⌉₊ ≤ T by omega)
      linarith
    have h3 := Real.rpow_le_rpow (by positivity) h1 hβ.le
    rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hβ.ne', Real.rpow_one] at h3
    rw [div_le_iff₀ hc] at h3
    linarith
  -- one block of length T leaves the ball with probability at least δ
  have hp : ∀ z : G, wordLength s z < r → pr s r T z ≤ 1 - δ := by
    intro z hz
    have hk := key s hs hgen hsym r z hz.le β C' hβ hβ1 hC'pos.le hDb T z hz.le
    have he : it s T (fun w => (wordLength s (z⁻¹ * w) : ℝ)) z =
        it s T (fun w => (wordLength s w : ℝ)) 1 := by
      rw [← mul_one z, it_transl]
      simp [inv_mul_cancel_left]
    rw [he] at hk
    have hlow := (hN T hTN).1
    rw [hD] at hlow
    have hub := (tt_bounds s hs r T z).2
    have hnn : 0 ≤ (T:ℝ) - truncatedTime s r T z := by linarith
    have h4 : κ * (T:ℝ) ^ β ≤ ((T:ℝ) - truncatedTime s r T z) ^ β := by
      have : c * (T:ℝ) ^ β / 2 ≤ C' * ((T:ℝ) - truncatedTime s r T z) ^ β := by linarith
      rw [hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    rw [← hδβ, ← Real.mul_rpow hδpos.le hTpos.le] at h4
    have h5 := (Real.rpow_le_rpow_iff (by positivity) hnn hβ).mp h4
    have h6 := pr_le_tt s hs r T z
    have h7 : (T:ℝ) * pr s r T z ≤ (T:ℝ) * (1 - δ) := by linarith
    exact le_of_mul_le_mul_left h7 hTpos
  have hiter : ∀ k : ℕ, ∀ z : G, truncatedTime s r (k * T) z ≤ T / δ := by
    intro k
    induction k with
    | zero => intro z; simp [truncatedTime]; positivity
    | succ k ih =>
      intro z
      have hs' := tt_split s hs r (k * T) (T / δ) ih T z
      rw [show (k + 1) * T = T + k * T by ring]
      refine hs'.trans ?_
      by_cases hz : wordLength s z < r
      · have h1 := hp z hz
        have h2 := (tt_bounds s hs r T z).2
        have h3 : pr s r T z * (T / δ) ≤ (1 - δ) * (T / δ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h4 : (T:ℝ) + (1 - δ) * (T / δ) = T / δ := by field_simp; ring
        linarith
      · rw [tt_out s r T z hz]
        obtain ⟨T', hT'⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
        rw [hT', pr_succ, if_neg hz]
        simp only [zero_mul, add_zero]
        positivity
  have hbound : meanHittingTime s r ≤ ENNReal.ofReal (T / δ) := by
    unfold meanHittingTime
    refine iSup_le (fun n => ENNReal.ofReal_le_ofReal ?_)
    have hmono : Monotone (fun n => truncatedTime s r n 1) :=
      monotone_nat_of_le_succ (fun n => tt_mono_succ s hs r n 1)
    exact (hmono (Nat.le_mul_of_pos_right n hT1)).trans (hiter n 1)
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  have hr' : (1:ℝ) ≤ (r:ℝ) ^ (1 / β) := Real.one_le_rpow hr1 (by positivity)
  have hTle : (T:ℝ) ≤ A * (r:ℝ) ^ (1 / β) := by
    have h1 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (4 * r / c) ^ (1 / β) by positivity)
    have h2 : (4 * (r:ℝ) / c) ^ (1 / β) = (4 / c) ^ (1 / β) * (r:ℝ) ^ (1 / β) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      ring_nf
    have h3 : (T:ℝ) = (⌈(4 * (r:ℝ) / c) ^ (1 / β)⌉₊ : ℝ) + N + 1 := by
      rw [hT]; push_cast; ring
    rw [h3, hA, h2]
    rw [h2] at h1
    have h4 : (N:ℝ) ≤ N * (r:ℝ) ^ (1 / β) := le_mul_of_one_le_right (by positivity) hr'
    nlinarith
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hTle hδpos.le

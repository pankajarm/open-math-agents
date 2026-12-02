import OMAStatements.S_mo_490937
import Mathlib

namespace OMA.S_mo_490937.Pf

open Finset PowerSeries

theorem mem_family : ∀ n p, p ∈ family n ↔ p.size = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p
  cases n with
  | zero =>
    rw [family]
    cases p <;> simp [Path.size]
  | succ m =>
    rw [family]
    cases p with
    | empty => simp [Path.size, joinPath]
    | level t => simp [Path.size, joinPath, ih m (by omega)]
    | arch u t =>
      simp only [mem_union, mem_image, mem_biUnion, mem_univ, true_and, mem_product, joinPath,
        Path.size]
      constructor
      · rintro (⟨x, _, hx⟩ | ⟨i, ⟨a, b⟩, ⟨ha, hb⟩, hab⟩)
        · cases hx
        · simp only [Path.arch.injEq] at hab
          obtain ⟨rfl, rfl⟩ := hab
          have h1 := (ih i.val i.isLt a).1 ha
          have h2 := (ih (m - i.val) (by omega) b).1 hb
          have := i.isLt
          omega
      · intro h
        right
        refine ⟨⟨u.size, by omega⟩, (u, t), ⟨(ih _ (by omega) u).2 rfl,
          (ih _ (by omega) t).2 (by simp only; omega)⟩, rfl⟩

theorem disp_len (p : Path) :
    displacement p.word = 2 * p.size ∧ p.word.length = p.size + p.rises := by
  induction p with
  | empty => simp [Path.word, displacement, Path.size, Path.rises]
  | level t ih =>
    simp [Path.word, displacement, Path.size, Path.rises] at ih ⊢; omega
  | arch u t ihu iht =>
    simp [Path.word, displacement, Path.size, Path.rises, List.map_append,
      List.sum_append] at ihu iht ⊢
    omega

theorem returns_word_append (p : Path) : ∀ h w, returns h (p.word ++ w) ↔ returns h w := by
  induction p with
  | empty => intro h w; simp [Path.word]
  | level t ih =>
    intro h w
    simp only [Path.word, List.cons_append, returns]
    exact ih h w
  | arch u t ihu iht =>
    intro h w
    simp only [Path.word, List.cons_append, List.append_assoc, returns]
    rw [ihu]
    simp only [returns]
    constructor
    · rintro ⟨j, hj, hr⟩
      obtain rfl : j = h := by omega
      exact (iht j w).1 hr
    · intro hr
      exact ⟨h, rfl, (iht h w).2 hr⟩

theorem word_inj_aux (p : Path) : ∀ q x y,
    p.word ++ Step.down :: x = q.word ++ Step.down :: y → p = q ∧ x = y := by
  induction p with
  | empty =>
    intro q x y h
    cases q with
    | empty => simpa [Path.word] using h
    | level t => simp [Path.word] at h
    | arch u t => simp [Path.word] at h
  | level t ih =>
    intro q x y h
    cases q with
    | empty => simp [Path.word] at h
    | level t' =>
      simp only [Path.word, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih t' x y h
      simp
    | arch u t => simp [Path.word] at h
  | arch u t ihu iht =>
    intro q x y h
    cases q with
    | empty => simp [Path.word] at h
    | level t' => simp [Path.word] at h
    | arch u' t' =>
      simp only [Path.word, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, h2⟩ := ihu u' _ _ h
      obtain ⟨rfl, rfl⟩ := iht t' x y h2
      simp

theorem word_inj (p q : Path) (h : p.word = q.word) : p = q :=
  (word_inj_aux p q [] [] (by rw [h])).1

theorem parse : ∀ (n : ℕ) (w : List Step), w.length = n → ∀ h, returns h w →
    ∃ p : Path, (h = 0 ∧ w = p.word) ∨
      (∃ j rest, h = j + 1 ∧ w = p.word ++ Step.down :: rest ∧ returns j rest) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw h hr
  rcases w with _ | ⟨s, w⟩
  · simp only [returns] at hr
    exact ⟨.empty, Or.inl ⟨hr, rfl⟩⟩
  · cases s with
    | flat =>
      simp only [returns] at hr
      simp only [List.length_cons] at hw
      obtain ⟨p, hp⟩ := ih w.length (by omega) w rfl h hr
      refine ⟨.level p, ?_⟩
      rcases hp with ⟨h0, rfl⟩ | ⟨j, rest, hj, rfl, hrest⟩
      · exact Or.inl ⟨h0, rfl⟩
      · exact Or.inr ⟨j, rest, hj, rfl, hrest⟩
    | up =>
      simp only [returns] at hr
      simp only [List.length_cons] at hw
      obtain ⟨p, hp⟩ := ih w.length (by omega) w rfl (h + 1) hr
      rcases hp with ⟨h0, _⟩ | ⟨j, rest, hj, rfl, hrest⟩
      · omega
      obtain rfl : j = h := by omega
      simp only [List.length_append, List.length_cons] at hw
      obtain ⟨q, hq⟩ := ih rest.length (by omega) rest rfl j hrest
      refine ⟨.arch p q, ?_⟩
      rcases hq with ⟨h0, rfl⟩ | ⟨j', rest', hj', rfl, hr'⟩
      · exact Or.inl ⟨h0, by simp [Path.word]⟩
      · exact Or.inr ⟨j', rest', hj', by simp [Path.word], hr'⟩
    | down =>
      simp only [returns] at hr
      obtain ⟨j, hj, hrw⟩ := hr
      exact ⟨.empty, Or.inr ⟨j, w, hj, rfl, hrw⟩⟩

theorem slots_zero : slots 0 = 0 := by simp [slots]
theorem slots_add (a b : Multiset ℕ) : slots (a + b) = slots a + slots b := by
  simp [slots, Multiset.add_bind]
theorem slots_single (x : ℕ) : slots {x} = Multiset.range x := by
  simp [slots]

theorem not_vert (p : Path) (hp : p.vertical = false) :
    ∀ h, p.upSteps h = 0 ∧ p.valleys h = 0 ∧ p.peaks h = 0 := by
  induction p with
  | empty => intro h; simp [Path.upSteps, Path.valleys, Path.peaks]
  | level t ih =>
    intro h
    simp only [Path.vertical] at hp
    simpa [Path.upSteps, Path.valleys, Path.peaks] using ih hp h
  | arch u t _ _ => simp [Path.vertical] at hp

theorem slots_peaks (p : Path) : ∀ h, slots (p.peaks h) =
    p.upSteps h + slots (p.valleys h) + (if p.vertical then Multiset.range h else 0) := by
  induction p with
  | empty => intro h; simp [Path.upSteps, Path.valleys, Path.peaks, Path.vertical, slots_zero]
  | level t ih =>
    intro h
    simp only [Path.upSteps, Path.valleys, Path.peaks, Path.vertical]
    exact ih h
  | arch u t ihu iht =>
    intro h
    have hu : slots (if u.vertical then u.peaks (h + 1) else {h + 1}) =
        u.upSteps (h + 1) + slots (u.valleys (h + 1)) + Multiset.range (h + 1) := by
      cases hv : u.vertical
      · obtain ⟨h1, h2, _⟩ := not_vert u hv (h + 1)
        simp [h1, h2, slots_single, slots_zero]
      · simpa [hv] using ihu (h + 1)
    simp only [Path.peaks, Path.upSteps, Path.valleys, Path.vertical, slots_add, hu, iht h,
      if_true, Multiset.range_succ]
    cases hv : t.vertical
    · simp only [Bool.false_eq_true, if_false, slots_zero, add_zero]
      rw [← Multiset.singleton_add, ← Multiset.singleton_add]
      abel
    · simp only [if_true, slots_single]
      rw [← Multiset.singleton_add, ← Multiset.singleton_add]
      abel

theorem peak_diff (p : Path) : slots (p.peaks 0) - slots (p.valleys 0) = p.upSteps 0 := by
  rw [slots_peaks p 0]
  simp

noncomputable def W (f g : ℕ → ℤ) (h : ℕ) (p : Path) : R :=
  Polynomial.C (((p.levels h).map f).prod * ((p.upSteps h).map g).prod) *
    Polynomial.X ^ p.rises

noncomputable def S (f g : ℕ → ℤ) (h n : ℕ) : R := ∑ p ∈ family n, W f g h p

theorem W_level (f g : ℕ → ℤ) (h : ℕ) (t : Path) :
    W f g h (.level t) = Polynomial.C (f h) * W f g h t := by
  simp only [W, Path.levels, Path.upSteps, Path.rises, Multiset.map_cons, Multiset.prod_cons,
    map_mul]
  ring

theorem W_arch (f g : ℕ → ℤ) (h : ℕ) (u t : Path) :
    W f g h (.arch u t) = Polynomial.C (g h) * Polynomial.X * (W f g (h + 1) u * W f g h t) := by
  simp only [W, Path.levels, Path.upSteps, Path.rises, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_add, Multiset.prod_add, map_mul, pow_add, pow_one]
  ring

theorem S_zero (f g : ℕ → ℤ) (h : ℕ) : S f g h 0 = 1 := by
  rw [S, family]
  simp [W, Path.levels, Path.upSteps, Path.rises]

theorem S_succ (f g : ℕ → ℤ) (h m : ℕ) :
    S f g h (m + 1) = Polynomial.C (f h) * S f g h m +
      ∑ i ∈ range (m + 1), Polynomial.C (g h) * Polynomial.X *
        (S f g (h + 1) i * S f g h (m - i)) := by
  rw [S, family]
  have hdisj : Disjoint ((family m).image Path.level)
      (univ.biUnion (fun i : Fin (m + 1) =>
        ((family i.val) ×ˢ (family (m - i.val))).image joinPath)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_image, mem_biUnion, mem_univ, true_and] at hp1 hp2
    obtain ⟨t, _, rfl⟩ := hp1
    obtain ⟨_, ⟨a, b⟩, _, hab⟩ := hp2
    cases hab
  rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ hxy => by cases hxy; rfl)]
  rw [Finset.sum_biUnion]
  · congr 1
    · rw [S, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => W_level f g h t
    · rw [← Fin.sum_univ_eq_sum_range
        (fun i => Polynomial.C (g h) * Polynomial.X * (S f g (h + 1) i * S f g h (m - i)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_image (fun x _ y _ hxy => by
        obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
        simp only [joinPath, Path.arch.injEq] at hxy
        rw [hxy.1, hxy.2])]
      rw [Finset.sum_product, S, S, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => W_arch f g h x y
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpi hpj
    simp only [mem_image, mem_product] at hpi hpj
    obtain ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩ := hpi
    obtain ⟨⟨a', b'⟩, ⟨ha', _⟩, he⟩ := hpj
    simp only [joinPath, Path.arch.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have h1 := (mem_family _ _).1 ha
    have h2 := (mem_family _ _).1 ha'
    exact hij (Fin.ext (h1.symm.trans h2))

theorem frac_coeff (f g : ℕ → ℤ) : ∀ d h n, n ≤ d →
    PowerSeries.coeff n (fraction f g d h) = S f g h n := by
  intro d
  induction d with
  | zero =>
    intro h n hn
    obtain rfl : n = 0 := by omega
    simp [fraction, S_zero]
  | succ d ihd =>
    intro h n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
    intro hn
    set T := fraction f g d (h + 1) with hT
    set G := fraction f g (d + 1) h with hGdef
    have hG' : G = invOfUnit (denom f g h T) 1 := rfl
    have hDG : denom f g h T * G = 1 := by
      rw [hG']
      exact PowerSeries.mul_invOfUnit _ 1 (by simp [denom])
    have hG : G = 1 + X * ((C (levelCoeff f h) + C (archCoeff g h) * T) * G) := by
      simp only [denom] at hDG
      linear_combination hDG
    cases n with
    | zero =>
      rw [hG, map_add, PowerSeries.coeff_zero_X_mul, S_zero]
      simp
    | succ m =>
      rw [hG, map_add, PowerSeries.coeff_succ_X_mul, S_succ, add_mul,
        map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mul, ihn m (by omega) (by omega),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      rw [PowerSeries.coeff_one, if_neg (by omega), zero_add]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hi => ?_)
      have hi' := Finset.mem_range.1 hi
      rw [hT, ihd (h + 1) i (by omega), ihn (m - i) (by omega) (by omega)]
      simp only [archCoeff]

theorem C4 (f g : ℕ → ℤ) (n k d : ℕ) (hnd : n ≤ d) :
    (PowerSeries.coeff n (fraction f g d 0)).coeff k = pathCount f g n k := by
  rw [frac_coeff f g d 0 n hnd, S, Polynomial.finsetSum_coeff, pathCount, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [W, Polynomial.coeff_C_mul_X_pow, peakWeight, peak_diff]
  by_cases hk : p.rises = k
  · simp [hk]
  · simp [hk, Ne.symm hk]

theorem nat_card_choices : ∀ l : List ℕ, Nat.card (Choices l) = l.prod
  | [] => by
    show Nat.card PUnit = 1
    simp
  | n :: t => by
    show Nat.card (Fin n × Choices t) = _
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, nat_card_choices t,
      List.prod_cons]

end OMA.S_mo_490937.Pf

open Finset PowerSeries OMA.S_mo_490937 OMA.S_mo_490937.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_490937.main := by
  refine ⟨fun p n => mem_family n p, ?_, fun p => disp_len p,
    fun f g n k d hnd => C4 f g n k d hnd, ?_⟩
  · intro w
    constructor
    · intro hr
      obtain ⟨p, hp⟩ := parse _ w rfl 0 hr
      rcases hp with ⟨_, rfl⟩ | ⟨j, rest, hj, _, _⟩
      · exact ⟨p, rfl, fun q hq => word_inj q p hq⟩
      · omega
    · rintro ⟨p, rfl, _⟩
      have := (returns_word_append p 0 []).2 (by simp [returns])
      simpa using this
  · intro f g n k d hnd
    rw [C4 _ _ n k d hnd, pathCount, Fintype.card_sigma]
    push_cast
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.card_eq_nat_card, nat_card_choices, Multiset.prod_toList, palettes,
      Multiset.prod_add, peakWeight]
    push_cast [Nat.cast_multiset_prod, Multiset.map_map]
    rfl

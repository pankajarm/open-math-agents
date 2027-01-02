import OMAStatements.S_mo_117095_c2
open OMA.S_mo_117095_c2

private noncomputable def DQ (a : ℂ) (x v : V) : ℂ :=
  (5 * x 0 ^ 4 + 3 * a * x 0 ^ 2 * x 1 ^ 2) * v 0 +
  (5 * x 1 ^ 4 + 2 * a * x 0 ^ 3 * x 1) * v 1 +
  5 * x 2 ^ 4 * v 2 + 5 * x 3 ^ 4 * v 3

private lemma dQuintic (a : ℂ) (x v : V) :
    HasDerivAt (fun t : ℂ => quintic a (x + t • v)) (DQ a x v) 0 := by
  have l (i : I) := ((hasDerivAt_id' (0 : ℂ)).mul_const (v i)).const_add (x i)
  have h := (((((l 0).fun_pow 5).add ((l 1).fun_pow 5)).add ((l 2).fun_pow 5)).add
    ((l 3).fun_pow 5)).add ((((l 0).fun_pow 3).mul ((l 1).fun_pow 2)).const_mul a)
  apply h.congr_deriv
  unfold DQ
  norm_num
  ring

private lemma nonsing (a : ℂ) (ha : 108 * a ^ 5 + 3125 ≠ 0) : Smooth a := by
  intro x h
  have hd (v : V) : DQ a x v = 0 := (dQuintic a x v).deriv.symm.trans (h v)
  have h0 := hd (Pi.single 0 1)
  have h1 := hd (Pi.single 1 1)
  have h2 := hd (Pi.single 2 1)
  have h3 := hd (Pi.single 3 1)
  simp +decide [DQ, Pi.single_apply] at h0 h1 h2 h3
  norm_num at h2 h3
  have hy : x 1 = 0 := by
    by_contra ny
    have B : 5 * x 1 ^ 3 + 2 * a * x 0 ^ 3 = 0 := by
      apply (mul_eq_zero.mp (show x 1 * (5 * x 1 ^ 3 + 2 * a * x 0 ^ 3) = 0 by
        linear_combination h1)).resolve_left ny
    have nx : x 0 ≠ 0 := by
      intro e
      simp [e, ny] at B
    have A : 5 * x 0 ^ 2 + 3 * a * x 1 ^ 2 = 0 := by
      apply (mul_eq_zero.mp (show x 0 ^ 2 * (5 * x 0 ^ 2 + 3 * a * x 1 ^ 2) = 0 by
        linear_combination h0)).resolve_left (pow_ne_zero _ nx)
    apply mul_ne_zero ha (pow_ne_zero 6 ny)
    linear_combination
      4*a^2*(25*x 0^4 - 15*a*x 0^2*x 1^2 + 9*a^2*x 1^4)*A +
      125*(5*x 1^3 - 2*a*x 0^3)*B
  norm_num [hy] at h0
  funext i
  fin_cases i
  · exact h0
  · exact hy
  · exact h2
  · exact h3

private lemma fourth (a c r s A B : ℂ) (ha : a ≠ 0) (hc : c ≠ 0)
    (h : ∀ x y : ℂ, (5*x^4 + 3*a*x^2*y^2)*r +
      (5*y^4 + 2*a*x^3*y)*s = c * (5 * (x*A + y*B)^4)) : A = 0 := by
  by_contra hA
  have hB : B = 0 := by
    by_contra hB
    apply mul_ne_zero (mul_ne_zero hc hA) (pow_ne_zero 3 hB)
    linear_combination (h 2 1 - h (-2) 1 - 8 * h 1 1 + 8 * h (-1) 1) / 240
  have e := h 0 1
  have f := h 1 1
  have g := h 1 0
  rw [hB] at e f g
  have hr : r = 0 := by
    apply (mul_eq_zero.mp (show a * r = 0 by
      linear_combination (5*f - 5*g - (5+2*a)*e)/15)).resolve_left ha
  rw [hr] at g
  apply mul_ne_zero hc (pow_ne_zero 4 hA)
  linear_combination -g / 5

private lemma inequivalent (a : ℂ) (ha : a ≠ 0) : ¬ Equivalent a 0 := by
  rintro ⟨e,c,hc,h⟩
  let X : V := Pi.single 0 1
  let Y : V := Pi.single 1 1
  have he : e X = 0 := by
    funext i
    let v := e.symm (Pi.single i (1 : ℂ))
    apply fourth a c (v 0) (v 1) (e X i) (e Y i) ha hc
    intro x y
    let w := x • X + y • Y
    have heq : DQ a w v = c * DQ 0 (e w) (Pi.single i 1) := by
      have step := dQuintic a w v
      have hew : (fun t : ℂ => quintic a (w + t • v)) =
          fun t : ℂ => c * quintic 0 (e w + t • (Pi.single i 1 : V)) := by
        funext t
        rw [h, map_add, map_smul]
        simp [v]
      rw [hew] at step
      exact step.unique ((dQuintic 0 (e w) (Pi.single i 1)).const_mul c)
    have rhs : DQ 0 (e w) (Pi.single i 1) = 5 * (e w i)^4 := by
      fin_cases i <;> simp +decide [DQ, Pi.single_apply] <;> rfl
    rw [rhs, show e w = x • e X + y • e Y from by simp [w]] at heq
    simpa [DQ, w, X, Y, Pi.single_apply] using heq
  have hz := (e.map_eq_zero_iff).mp he
  have := congrFun hz 0
  simp [X] at this

private lemma combine {f g : Laurent} {S : Finset I} {d : ℤ} (hf : Reg d S f)
    (hg : Reg d S g) (φ : ℂ → ℂ → ℂ) (hφ : φ 0 0 = 0) :
    Reg d S (fun m => φ (f m) (g m)) := by
  have h (m : Expo) (hm : φ (f m) (g m) ≠ 0) : f m ≠ 0 ∨ g m ≠ 0 := by
    by_contra! hn
    exact hm (by rw [hn.1, hn.2, hφ])
  refine ⟨(hf.1.union hg.1).subset (fun m => h m), ?_⟩
  exact fun m hm => (h m hm).elim (hf.2 m) (hg.2 m)

private lemma plus {f g : Laurent} {S : Finset I} {d : ℤ}
    (hf : Reg d S f) (hg : Reg d S g) : Reg d S (f + g) :=
  combine hf hg (· + ·) (zero_add 0)

private lemma minus {f g : Laurent} {S : Finset I} {d : ℤ}
    (hf : Reg d S f) (hg : Reg d S g) : Reg d S (f - g) :=
  combine hf hg (· - ·) (sub_self 0)

private lemma allVars {f : Laurent} {S : Finset I} {d : ℤ} (hf : Reg d S f) :
    Reg d Finset.univ f := ⟨hf.1, fun m h => ⟨(hf.2 m h).1,fun j _ => Finset.mem_univ j⟩⟩

private lemma regQ (a : ℂ) {S : Finset I} {f : Laurent} (hf : Reg (-5) S f) :
    Reg 0 S (multQ a f) := by
  have t (r : Expo) (hr : (∑ i, r i) = 5) (h : ∀ i, 0 ≤ r i) : Reg 0 S (mon r f) := by
    constructor
    · apply (hf.1.image (fun m => m + r)).subset
      intro m hm
      exact ⟨m-r,hm,sub_add_cancel m r⟩
    · intro m hm
      obtain ⟨e,he⟩ := hf.2 (m-r) hm
      constructor
      · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hr] at e
        omega
      · intro j hj
        exact he j (sub_neg.mpr (hj.trans_le (h j)))
  have last : Reg 0 S (mon ![3,2,0,0] f) := t _ (by rw [Fin.sum_univ_four]; rfl)
    (by intro i; fin_cases i <;> norm_num)
  unfold multQ
  refine plus (plus (plus (plus ?_ ?_) ?_) ?_) (combine last last
    (fun x _ => a * x) (mul_zero a))
  all_goals apply t
  all_goals first | rw [Fin.sum_univ_four]; rfl; done | intro i; fin_cases i <;> norm_num

private lemma cancelQ (a : ℂ) {f : Laurent} (hf : Set.Finite {m | f m ≠ 0})
    (h : multQ a f = 0) : f = 0 := by
  by_contra hn
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  obtain ⟨m,hm,hmax⟩ := Set.Finite.exists_maximalFor (fun m : Expo => m 3) _ hf ⟨x,hx⟩
  let d : Expo := ![0,0,0,5]
  have v (r : Expo) (hr : r 3 = 0) : mon r f (m+d) = 0 := by
    by_contra hv
    have hgt : m 3 < (m+d-r) 3 := by
      simp only [Pi.sub_apply, Pi.add_apply, hr]
      change m 3 < m 3 + 5 - 0
      omega
    exact (not_le_of_gt hgt) (hmax (j := m+d-r) hv hgt.le)
  have e := congrFun h (m+d)
  change mon ![5,0,0,0] f (m+d) + mon ![0,5,0,0] f (m+d) +
    mon ![0,0,5,0] f (m+d) + mon d f (m+d) + a * mon ![3,2,0,0] f (m+d) = 0 at e
  rw [v _ rfl, v ![0,5,0,0] rfl, v ![0,0,5,0] rfl, v ![3,2,0,0] rfl] at e
  exact hm (by simpa [mon] using e)

private lemma qAdd (a : ℂ) (f g : Laurent) :
    multQ a (f + g) = multQ a f + multQ a g := by
  funext m
  simp only [multQ, mon, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma qSub (a : ℂ) (f g : Laurent) :
    multQ a (f - g) = multQ a f - multQ a g := by
  funext m
  simp only [multQ, mon, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Contract each monomial Čech complex at a vertex with nonnegative exponent.
In degrees one and two a monomial with no such vertex cannot occur. -/
private noncomputable def vertex (m : Expo) : I := by
  classical
  exact if h : ∃ j, 0 ≤ m j then h.choose else 0

private lemma contract (S : Finset I) (hS : ∀ i, (insert i S).card ≤ 3)
    (d : ℤ) (u : I → Laurent) (hu : ∀ i, Reg d (insert i S) (u i)) :
    Reg d S (fun m => u (vertex m) m) := by
  constructor
  · exact (Set.finite_iUnion (fun i => (hu i).1)).subset
      (fun m hm => Set.mem_iUnion.mpr ⟨vertex m,hm⟩)
  · intro m hm
    obtain ⟨e,he⟩ := (hu (vertex m)).2 m hm
    have hc : (insert (vertex m) S).card < (Finset.univ : Finset I).card :=
      (hS _).trans_lt (by simp [I])
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    have hex : ∃ k, 0 ≤ m k := ⟨k, not_lt.mp (fun hn => hk (he k hn))⟩
    have hp : 0 ≤ m (vertex m) := by
      unfold vertex
      rw [dif_pos hex]
      exact hex.choose_spec
    refine ⟨e, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp (he j hj) with rfl|h
    · exact (not_lt_of_ge hp hj).elim
    · exact h

private lemma cech (a : ℂ) : IrregularityZero a := by
  intro w hw h
  choose u hu e using h
  have du (i j k l : I) : u j k l - u i k l + u i j l - u i j k = 0 := by
    apply cancelQ a (minus (plus (minus (allVars (hu j k l)) (allVars (hu i k l)))
      (allVars (hu i j l))) (allVars (hu i j k))).1
    rw [qSub, qAdd, qSub, ← e, ← e, ← e, ← e]
    abel
  let v : I → I → Laurent := fun i j m => u (vertex m) i j m
  have hv (i j : I) : Reg (-5) {i,j} (v i j) :=
    contract {i,j} (fun _ => Finset.card_le_three) _ (fun k => u k i j) (fun k => hu k i j)
  have dv (i j k : I) : v j k - v i k + v i j = u i j k := by
    funext m
    have eq := congrFun (du (vertex m) i j k) m
    simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply] at eq
    simp only [v, Pi.sub_apply, Pi.add_apply]
    linear_combination -eq
  let y : I → I → Laurent := fun i j => w i j - multQ a (v i j)
  have hy (i j : I) : Reg 0 {i,j} (y i j) := minus (hw i j) (regQ a (hv i j))
  have dy (i j k : I) : y j k - y i k + y i j = 0 := by
    have eq := e i j k
    rw [← dv, qAdd, qSub] at eq
    unfold y
    calc
      _ = (w j k - w i k + w i j) -
          (multQ a (v j k) - multQ a (v i k) + multQ a (v i j)) := by abel
      _ = 0 := sub_eq_zero.mpr eq
  let b : I → Laurent := fun i m => y (vertex m) i m
  refine ⟨b, fun i => contract {i} (fun _ => Finset.card_le_two.trans (by decide))
    _ (fun k => y k i) (fun k => hy k i), ?_⟩
  intro i j
  refine ⟨v i j, hv i j, ?_⟩
  have db : y i j = b j - b i := by
    funext m
    have eq := congrFun (dy (vertex m) i j) m
    simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply] at eq
    simp only [b, Pi.sub_apply]
    linear_combination eq
  exact (sub_eq_iff_eq_add.mp db)

theorem OMA.solution : type_of% @OMA.S_mo_117095_c2.main := by
  exact ⟨cech, nonsing, inequivalent, nonsing 0 (by norm_num),
    nonsing 1 (by norm_num), inequivalent 1 one_ne_zero⟩

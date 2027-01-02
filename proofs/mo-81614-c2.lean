import OMAStatements.S_mo_81614_c2

open OMA.S_mo_81614_c2
open Filter
open scoped Topology
noncomputable section

private lemma noTwo {z x : ℂ} (h : F z x = 0) : x ≠ 2 := by
  intro hx
  subst x
  have h2 : (2:ℂ) = 0 := by unfold F at h; linear_combination h
  norm_num at h2

private lemma nonsingular (z x : ℂ) (h : F z x = 0) :
    2*x - (1+z^3) ≠ 0 ∨ 3*z^2*(2-x) ≠ 0 := by
  by_cases hz : z = 0
  · left
    subst z
    intro he
    norm_num at he
    have hx : x = 1/2 := by linear_combination he / 2
    rw [hx] at h
    norm_num [F] at h
  · right
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))
      (sub_ne_zero.mpr (Ne.symm (noTwo h)))

private lemma noDouble (z : ℂ) (h : z^6 - 6*z^3 + 1 = 0) :
    6*z^5 - 18*z^2 ≠ 0 := by
  intro h'
  have hz : z ≠ 0 := by intro e; rw [e] at h; norm_num at h
  have hm : 6*z^2*(z^3-3) = 0 := by linear_combination h'
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))
  rw [show z^6 = (z^3)^2 by ring, he] at h
  norm_num at h

private lemma fv : front.valid := by
  exact ⟨Regular.fiber, Regular.fiber.sub (.const 2), 0, 1,
    by norm_num [F], by norm_num [front], by norm_num [front]⟩

private lemma bv : back.valid := by
  exact ⟨Regular.fiber, Regular.fiber.sub ((Regular.const 2).mul (Regular.base.pow 3)),
    0, 1, by norm_num [F], by norm_num [back], by norm_num [back]⟩

private lemma unitOrder (r : Ratio) (hr : r.valid) (a b : ℂ)
    (hn : r.num a b ≠ 0) (hd : r.den a b ≠ 0) : orderAt r a b 0 := by
  refine ⟨Or.inl rfl, r.num, r.den, hr.1, hr.2.1, hn, hd, ?_⟩
  intro z x _
  ring

private lemma divisor : principal front back P Q 3 := by
  refine ⟨by simp [P,Q], fv, bv, ?_, ?_, ?_, ?_⟩
  · intro z x w he hw
    have hi : w^3*z^3 = 1 := by rw [← mul_pow, hw, one_pow]
    unfold F at *
    constructor
    · linear_combination w^6 * he + w^3*(x-2) * hi
    · simp only [front, back]
      ring
  · change orderAt front 0 0 3
    refine ⟨Or.inr (by norm_num), fun _ _ => 2,
      fun z x => (x-2)*(1+z^3-x), Regular.const 2,
      (Regular.fiber.sub (.const 2)).mul
        (((Regular.const 1).add (Regular.base.pow 3)).sub Regular.fiber),
      by norm_num, by norm_num, ?_⟩
    intro z x h
    simp only [front]
    unfold F at h
    linear_combination -(x-2) * h
  · change orderAt back.flip 0 0 3
    refine ⟨Or.inr (by norm_num), fun w x => 1-w^3+x, fun w x => 1+w^3-x,
      ((Regular.const 1).sub (Regular.base.pow 3)).add Regular.fiber,
      ((Regular.const 1).add (Regular.base.pow 3)).sub Regular.fiber,
      by norm_num, by norm_num, ?_⟩
    intro w x h
    simp only [Ratio.flip, back]
    unfold F at h
    linear_combination -(1+w^3) * h
  · intro u hp hq
    cases u with
    | aff z x h =>
      have hx : x ≠ 0 := by
        intro hx
        subst x
        have hz : z = 0 := by
          have hc : z^3 = 0 := by unfold F at h; linear_combination h / 2
          exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hc
        subst z
        exact hp rfl
      exact unitOrder front fv z x hx (sub_ne_zero.mpr (noTwo h))
    | inf b =>
      cases b
      · exact (hq rfl).elim
      · exact unitOrder back bv 0 1 (by norm_num [back]) (by norm_num [back])


private lemma eigenline {χ : Fin 3 → ℂ} (hχ : Function.Injective χ)
    {v : V} (hv : v ≠ 0) (i : Fin 3) (he : deck χ v = χ i • v) :
    ∃ b : ℂ, b ≠ 0 ∧ delta i = b • v := by
  have hs : v = v i • delta i := by
    funext k
    by_cases hk : k = i
    · simp [hk, delta]
    · have h : (χ k - χ i) * v k = 0 := by
        rw [sub_mul, sub_eq_zero]
        exact congrFun he k
      have hz := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hχ.ne hk))
      simp [hz, delta, hk]
  have h0 : v i ≠ 0 := by
    intro hn
    rw [hn, zero_smul] at hs
    exact hv hs
  refine ⟨(v i)⁻¹, inv_ne_zero h0, ?_⟩
  exact (congrArg (fun w : V => (v i)⁻¹ • w) hs).trans
    (inv_smul_smul₀ h0 (delta i)) |>.symm

variable {J A : Type} [AddCommGroup J] [AddCommGroup A] {j : C → J} {t : J}
    {π : A →+ J} {θ : J → Plane → ℂ} {χ : Fin 3 → ℂ} {e : LocalSections A}

private lemma abelInj (h : JacobianLaws j) : Function.Injective j := by
  intro a b he
  have h1 : j a + j P = j b + j P := by rw [he]
  rcases (h.rr a P b P).mp h1 with h' | h' | h'
  · exact h'.1
  · exact h'.1.trans h'.2
  · exact h'.1.trans h'.2.symm

private lemma jets (h : Pullback j t π θ χ e) (i : Fin 3) (a : A) :
    (vanishes e i a ↔ ∃ p, π a - i.val • t = j p) ∧
    ∀ p, π a - i.val • t = j p → ∃ r : ℂ, r ≠ 0 ∧ diff e i a = r • normal p := by
  obtain ⟨v,hv,he,hvloc⟩ := h.projection i
  obtain ⟨b,hb,hd⟩ := eigenline h.faithful hv i he
  obtain ⟨u,hu,hdu,hloc⟩ := hvloc a
  have h0 : e a v 0 = u 0 * θ (π a - i.val • t) 0 := hloc.eq_of_nhds
  constructor
  · unfold vanishes
    rw [hd, map_smul, Pi.smul_apply, smul_eq_mul, h0,
      mul_eq_zero, or_iff_right hb, mul_eq_zero, or_iff_right hu, h.theta]
    exact exists_congr fun _ => eq_comm
  · intro p hp
    rw [hp] at hloc
    obtain ⟨c,hc,hc'⟩ := h.abel p
    have hdv := (hdu.hasFDerivAt.mul hc').congr_of_eventuallyEq hloc
    have hz : θ (j p) 0 = 0 := (h.theta _).mpr ⟨p,rfl⟩
    rw [hz] at hdv
    refine ⟨b * (u 0 * c), mul_ne_zero hb (mul_ne_zero hu hc), ?_⟩
    unfold diff
    rw [hd, map_smul, (hdv.const_smul b).fderiv]
    apply ContinuousLinearMap.ext
    intro w
    simp [mul_assoc]

private lemma smoothAtZero (h : Pullback j t π θ χ e)
    (i : Fin 3) (a : A) (ha : vanishes e i a) : diff e i a ≠ 0 := by
  obtain ⟨p,hp⟩ := (jets h i a).1.mp ha
  obtain ⟨r,hr,hd⟩ := (jets h i a).2 p hp
  intro hn
  rw [hd] at hn
  cases p with
  | aff z x h =>
    have hh := DFunLike.congr_fun hn (0,1)
    simp [normal, hr] at hh
  | inf b =>
    have hh := DFunLike.congr_fun hn (1,0)
    simp [normal, hr] at hh

private lemma step (t : J) (ht : (3:ℕ) • t = 0) (i : Fin 3) :
    (i+1).val • t = i.val • t + t := by
  fin_cases i
  · change (1:ℕ) • t = (0:ℕ) • t + t
    simp
  · change (2:ℕ) • t = (1:ℕ) • t + t
    rw [two_nsmul, one_nsmul]
  · change (0:ℕ) • t = (2:ℕ) • t + t
    rw [zero_smul, ← succ_nsmul]
    exact ht.symm


private lemma offset (ht : (3:ℕ) • t = 0) (he : t = j P - j Q)
    {i : Fin 3} {x : J} {p : C} (hp : x - i.val • t = j p) (q : C) :
    x - (i+1).val • t = j q ↔ j p + j Q = j q + j P := by
  rw [step t ht i, ← sub_sub, hp, he,
    show j p - (j P - j Q) = j p + j Q - j P by abel, sub_eq_iff_eq_add]

private lemma partners (h : Pullback j t π θ χ e) (hj : JacobianLaws j)
    (ht : (3:ℕ) • t = 0) (he : t = j P - j Q)
    (i : Fin 3) (a : A) (ha : vanishes e i a) (hb : vanishes e (i+1) a) :
    (π a - i.val • t = j P ∧ π a - (i+1).val • t = j Q) ∨
    (π a - i.val • t = j (partner Q) ∧ π a - (i+1).val • t = j (partner P)) := by
  obtain ⟨p,hp⟩ := (jets h i a).1.mp ha
  obtain ⟨q,hq⟩ := (jets h (i+1) a).1.mp hb
  have hsum := (offset ht he hp q).mp hq
  rcases (hj.rr p Q q P).mp hsum with r | r | r
  · exact absurd r.2 (by simp [P,Q])
  · exact Or.inl ⟨hp.trans (congrArg j r.1), hq.trans (congrArg j r.2.symm)⟩
  · exact Or.inr ⟨hp.trans (congrArg j r.1), hq.trans (congrArg j r.2)⟩

private lemma meet (h : Pullback j t π θ χ e) (hj : JacobianLaws j)
    (ht : (3:ℕ) • t = 0) (he : t = j P - j Q) (i : Fin 3) (a : A) :
    (vanishes e i a ∧ vanishes e (i+1) a) ↔
    π a - i.val • t = j P ∨ π a - i.val • t = j (partner Q) := by
  constructor
  · rintro ⟨ha,hb⟩
    exact (partners h hj ht he i a ha hb).imp And.left And.left
  · rw [(jets h i a).1, (jets h (i+1) a).1]
    rintro (h1 | h1)
    · exact ⟨⟨P,h1⟩, Q, (offset ht he h1 Q).mpr (add_comm _ _)⟩
    · refine ⟨⟨partner Q,h1⟩, partner P, (offset ht he h1 _).mpr ?_⟩
      exact (hj.rr _ _ _ _).mpr (Or.inr (Or.inr ⟨rfl,rfl⟩))

private lemma both (h : Pullback j t π θ χ e) (hj : JacobianLaws j)
    (ht : (3:ℕ) • t = 0) (he : t = j P - j Q)
    (i : Fin 3) (a : A) (ha : vanishes e i a) (hb : vanishes e (i+1) a) :
    det (diff e i a) (diff e (i+1) a) ≠ 0 ∧ ¬ vanishes e (i+1+1) a := by
  have hij := abelInj hj
  rcases partners h hj ht he i a ha hb with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · obtain ⟨r,hr,hr'⟩ := (jets h i a).2 _ hp
    obtain ⟨s,hs,hs'⟩ := (jets h (i+1) a).2 _ hq
    constructor
    · rw [hr', hs']
      simp [det, P, Q, normal, hr, hs]
    · intro hc
      have hu := (meet h hj ht he (i+1) a).mp ⟨hb,hc⟩
      rw [hq] at hu
      rcases hu with hu|hu
      · exact absurd (hij hu) (by simp [P,Q])
      · exact absurd (hij hu) (by simp [Q,partner])
  · obtain ⟨r,hr,hr'⟩ := (jets h i a).2 _ hp
    obtain ⟨s,hs,hs'⟩ := (jets h (i+1) a).2 _ hq
    constructor
    · rw [hr', hs']
      simp [det, P, Q, normal, partner, hr, hs]
    · intro hc
      have hu := (meet h hj ht he (i+1) a).mp ⟨hb,hc⟩
      rw [hq] at hu
      rcases hu with hu|hu
      · exact absurd (hij hu) (by norm_num [P,partner])
      · exact absurd (hij hu) (by simp [P,Q,partner])

private lemma six (h : Pullback j t π θ χ e) (hj : JacobianLaws j)
    (ht : (3:ℕ) • t = 0) (he : t = j P - j Q)
    (i : Fin 3) : exactly (Bool × Fin 3)
      (fun a => vanishes e i a ∧ vanishes e (i+1) a) := by
  let points : Bool → J := fun b => (if b then j (partner Q) else j P) + i.val • t
  have hn : j P ≠ j (partner Q) := (abelInj hj).ne (by simp [P,Q,partner])
  have hi : Function.Injective points := by
    intro b c hbc
    cases b <;> cases c <;> simp [points,hn,hn.symm] at *
  have ht' : ∀ b, ∃ f : Fin 3 → A, Function.Injective f ∧
      ∀ a, π a = points b ↔ ∃ k, f k = a := fun b => h.degree (points b)
  choose f hf hπ using ht'
  have hp (b : Bool) (k : Fin 3) : π (f b k) = points b := (hπ b _).mpr ⟨k,rfl⟩
  refine ⟨fun p => f p.1 p.2, ?_, ?_⟩
  · rintro ⟨b,k⟩ ⟨c,l⟩ hh
    change f b k = f c l at hh
    have hbc : b = c := hi ((hp b k).symm.trans ((congrArg π hh).trans (hp c l)))
    subst c
    exact congrArg (Prod.mk b) (hf b hh)
  · intro a
    dsimp only
    rw [meet h hj ht he, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
    constructor
    · rintro (ha | ha)
      · obtain ⟨k,hk⟩ := (hπ false a).mp ha
        exact ⟨(false,k),hk⟩
      · obtain ⟨k,hk⟩ := (hπ true a).mp ha
        exact ⟨(true,k),hk⟩
    · rintro ⟨⟨b,k⟩,hk⟩
      cases b
      · exact Or.inl ((hπ false a).mpr ⟨k,hk⟩)
      · exact Or.inr ((hπ true a).mpr ⟨k,hk⟩)

theorem OMA.solution : type_of% @OMA.S_mo_81614_c2.main := by
  refine ⟨nonsingular, noDouble, divisor, ?_⟩
  intro J _ j hj
  dsimp only
  have h0 := (abelInj hj).ne (show P ≠ Q by simp [P,Q])
  have ht := hj.principal_zero _ _ _ _ _ divisor
  refine ⟨sub_ne_zero.mpr h0, ht, ?_⟩
  intro A _ π θ χ e h i
  exact ⟨smoothAtZero h i, meet h hj ht rfl i, six h hj ht rfl i, both h hj ht rfl i⟩

end

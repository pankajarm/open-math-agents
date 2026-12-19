import OMAStatements.S_mo_432040

open OMA.S_mo_432040 MvPolynomial

noncomputable def W46_P (n k : ℕ) : Coord n → MvPolynomial (Option (Option (Fin n))) ℂ
  | none => X none
  | some ab => if ab.1.val < k ∧ ab.2.val < k then
      X (some none) * X (some (some ab.1)) * X (some (some ab.2)) else 0

noncomputable def W46_vec (n k : ℕ) (θ : Option (Option (Fin n)) → ℂ) : Vec n :=
  fun j => eval θ (W46_P n k j)

lemma W46_vec_none (n k : ℕ) (θ : Option (Option (Fin n)) → ℂ) :
    W46_vec n k θ none = θ none := by
  simp [W46_vec, W46_P]

lemma W46_vec_some (n k : ℕ) (θ : Option (Option (Fin n)) → ℂ) (a b : Fin n) :
    W46_vec n k θ (some (a, b)) = if a.val < k ∧ b.val < k then
      θ (some none) * θ (some (some a)) * θ (some (some b)) else 0 := by
  simp only [W46_vec, W46_P]
  split_ifs <;> simp

def W46_V (n k : ℕ) : Set (Vec n) := Set.range (W46_vec n k)

def W46_θ {n : ℕ} (s c : ℂ) (w : Fin n → ℂ) : Option (Option (Fin n)) → ℂ :=
  fun o => Option.elim o s (fun o' => Option.elim o' c w)

@[simp] lemma W46_θ_none {n : ℕ} (s c : ℂ) (w : Fin n → ℂ) : W46_θ s c w none = s := rfl
@[simp] lemma W46_θ_some_none {n : ℕ} (s c : ℂ) (w : Fin n → ℂ) :
    W46_θ s c w (some none) = c := rfl
@[simp] lemma W46_θ_some_some {n : ℕ} (s c : ℂ) (w : Fin n → ℂ) (i : Fin n) :
    W46_θ s c w (some (some i)) = w i := rfl

lemma W46_eval_bind {n : ℕ} (θ : Option (Option (Fin n)) → ℂ)
    (P : Coord n → MvPolynomial (Option (Option (Fin n))) ℂ) (f : MvPolynomial (Coord n) ℂ) :
    eval θ (bind₁ P f) = eval (fun i => eval θ (P i)) f :=
  eval₂Hom_bind₁ (RingHom.id ℂ) θ P f

lemma W46_V_irred (n k : ℕ) : ∀ A B : Set (Vec n), ProjectiveClosed A → ProjectiveClosed B →
    W46_V n k ⊆ A ∪ B → W46_V n k ⊆ A ∨ W46_V n k ⊆ B := by
  rintro A B ⟨FA, -, rfl⟩ ⟨FB, -, rfl⟩ hsub
  by_contra hcon
  rw [not_or, Set.not_subset, Set.not_subset] at hcon
  obtain ⟨⟨_, ⟨θ0, rfl⟩, hθ0⟩, ⟨_, ⟨θ1, rfl⟩, hθ1⟩⟩ := hcon
  simp only [Set.mem_setOf_eq, not_forall] at hθ0 hθ1
  obtain ⟨f, hf, hf0⟩ := hθ0
  obtain ⟨g, hg, hg1⟩ := hθ1
  have hF : ∀ θ, eval θ (bind₁ (W46_P n k) f) = eval (W46_vec n k θ) f :=
    fun θ => W46_eval_bind θ _ f
  have hG : ∀ θ, eval θ (bind₁ (W46_P n k) g) = eval (W46_vec n k θ) g :=
    fun θ => W46_eval_bind θ _ g
  have hF0 : bind₁ (W46_P n k) f ≠ 0 := by
    intro h; apply hf0; rw [← hF, h, map_zero]
  have hG0 : bind₁ (W46_P n k) g ≠ 0 := by
    intro h; apply hg1; rw [← hG, h, map_zero]
  have hFG := mul_ne_zero hF0 hG0
  obtain ⟨θ, hθ⟩ : ∃ θ, eval θ (bind₁ (W46_P n k) f * bind₁ (W46_P n k) g) ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hFG (MvPolynomial.funext (fun θ => by rw [hall θ, map_zero]))
  rw [map_mul] at hθ
  rcases hsub ⟨θ, rfl⟩ with hA | hB
  · exact hθ (by rw [hF, hA f hf, zero_mul])
  · exact hθ (by rw [hG, hB g hg, mul_zero])

lemma W46_V_closed (n k : ℕ) : ProjectiveClosed (W46_V n k) := by
  refine ⟨{f | (∃ a b : Fin n, f = X (some (a, b)) - X (some (b, a))) ∨
      (∃ a b c d : Fin n, f = X (some (a, b)) * X (some (c, d)) - X (some (a, d)) * X (some (c, b))) ∨
      (∃ a b : Fin n, ¬ (a.val < k ∧ b.val < k) ∧ f = X (some (a, b)))}, ?_, ?_⟩
  · rintro f (⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩ | ⟨a, b, -, rfl⟩)
    · exact ⟨1, (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)⟩
    · exact ⟨2, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub
        ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))⟩
    · exact ⟨1, isHomogeneous_X _ _⟩
  · ext x
    constructor
    · rintro ⟨θ, rfl⟩
      rintro f (⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩ | ⟨a, b, hab, rfl⟩)
      · simp only [map_sub, eval_X, W46_vec_some]
        split_ifs <;> first | ring1 | (exfalso; omega)
      · simp only [map_sub, map_mul, eval_X, W46_vec_some]
        split_ifs <;> first | ring1 | (exfalso; omega)
      · simp only [eval_X, W46_vec_some, if_neg hab]
    · intro hx
      simp only [Set.mem_setOf_eq] at hx
      have hsym : ∀ a b, x (some (a, b)) = x (some (b, a)) := by
        intro a b
        have := hx _ (Or.inl ⟨a, b, rfl⟩)
        simp only [map_sub, eval_X] at this
        linear_combination this
      have hmin : ∀ a b c d, x (some (a, b)) * x (some (c, d)) =
          x (some (a, d)) * x (some (c, b)) := by
        intro a b c d
        have := hx _ (Or.inr (Or.inl ⟨a, b, c, d, rfl⟩))
        simp only [map_sub, map_mul, eval_X] at this
        linear_combination this
      have hzero : ∀ a b : Fin n, ¬ (a.val < k ∧ b.val < k) → x (some (a, b)) = 0 := by
        intro a b hab
        have := hx _ (Or.inr (Or.inr ⟨a, b, hab, rfl⟩))
        simpa only [eval_X] using this
      by_cases hM : ∃ a b, x (some (a, b)) ≠ 0
      · obtain ⟨a0, b0, h0⟩ := hM
        have hd : x (some (a0, a0)) ≠ 0 := by
          intro hz
          have := hmin a0 a0 b0 b0
          rw [hz, zero_mul, hsym b0 a0] at this
          exact h0 (mul_self_eq_zero.mp this.symm)
        refine ⟨W46_θ (x none) (x (some (a0, a0)))⁻¹ (fun i => x (some (a0, i))), ?_⟩
        funext j
        rcases j with _ | ⟨a, b⟩
        · simp [W46_vec_none]
        · rw [W46_vec_some]
          simp only [W46_θ_some_none, W46_θ_some_some]
          split_ifs with hab
          · have h1 := hmin a0 a0 a b
            rw [hsym a a0] at h1
            have h2 : x (some (a0, a)) * x (some (a0, b)) = x (some (a0, a0)) * x (some (a, b)) := by
              rw [h1, mul_comm]
            calc (x (some (a0, a0)))⁻¹ * x (some (a0, a)) * x (some (a0, b))
                = (x (some (a0, a0)))⁻¹ * (x (some (a0, a)) * x (some (a0, b))) := by ring
              _ = x (some (a, b)) := by rw [h2, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
          · exact (hzero a b hab).symm
      · push_neg at hM
        refine ⟨W46_θ (x none) 0 0, ?_⟩
        funext j
        rcases j with _ | ⟨a, b⟩
        · simp [W46_vec_none]
        · rw [W46_vec_some, hM a b]; simp

lemma W46_V_variety (n k : ℕ) : ProjectiveVariety (W46_V n k) := by
  refine ⟨W46_V_closed n k, ⟨W46_vec n k (W46_θ 1 0 0), ⟨_, rfl⟩, ?_⟩, W46_V_irred n k⟩
  intro h
  have := congrFun h none
  rw [W46_vec_none] at this
  simp at this

lemma W46_V_mono (n a b : ℕ) (hab : a ≤ b) : W46_V n a ⊆ W46_V n b := by
  rintro x ⟨θ, rfl⟩
  refine ⟨W46_θ (θ none) (θ (some none)) (fun i => if i.val < a then θ (some (some i)) else 0), ?_⟩
  funext j
  rcases j with _ | ⟨i1, i2⟩
  · simp [W46_vec_none]
  · rw [W46_vec_some, W46_vec_some]
    simp only [W46_θ_some_none, W46_θ_some_some]
    split_ifs <;> first | ring1 | (exfalso; omega)

lemma W46_V_strict (n a b : ℕ) (hab : a < b) (hb : b ≤ n) : ¬ W46_V n b ⊆ W46_V n a := by
  intro hsub
  obtain ⟨θ, hθ⟩ := hsub ⟨W46_θ 0 1 (fun i => if i.val = a then 1 else 0), rfl⟩
  have := congrFun hθ (some (⟨a, by omega⟩, ⟨a, by omega⟩))
  rw [W46_vec_some, W46_vec_some] at this
  simp [hab] at this

lemma W46_line_meets (n : ℕ) (u v : Vec n) (hj : ∃ j, minors u v j ≠ 0)
    (hsub : spanPair u v ⊆ W46_V n n) :
    ∃ x ∈ spanPair u v, x ≠ 0 ∧ ∀ a b, x (some (a, b)) = 0 := by
  have indep : ∀ α β : ℂ, (∀ j, α * u j + β * v j = 0) → α = 0 ∧ β = 0 := by
    intro α β h
    obtain ⟨j, hj⟩ := hj
    simp only [minors] at hj
    have h1 := h j.1
    have h2 := h j.2
    constructor
    · by_contra hα
      apply hj
      have : α * (u j.1 * v j.2 - u j.2 * v j.1) = 0 := by
        linear_combination v j.2 * h1 - v j.1 * h2
      exact (mul_eq_zero.mp this).resolve_left hα
    · by_contra hβ
      apply hj
      have : β * (u j.1 * v j.2 - u j.2 * v j.1) = 0 := by
        linear_combination u j.1 * h2 - u j.2 * h1
      exact (mul_eq_zero.mp this).resolve_left hβ
  suffices H : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ a b, α * u (some (a, b)) + β * v (some (a, b)) = 0 by
    obtain ⟨α, β, hne, hz⟩ := H
    refine ⟨fun j => α * u j + β * v j, ⟨α, β, rfl⟩, ?_, hz⟩
    intro h0
    have := indep α β (fun j => congrFun h0 j)
    rcases hne with h | h
    · exact h this.1
    · exact h this.2
  have hu : u ∈ spanPair u v := ⟨1, 0, by funext j; simp⟩
  have hv : v ∈ spanPair u v := ⟨0, 1, by funext j; simp⟩
  have huv : (fun j => 1 * u j + 1 * v j) ∈ spanPair u v := ⟨1, 1, rfl⟩
  obtain ⟨θu, hθu⟩ := hsub hu
  obtain ⟨θv, hθv⟩ := hsub hv
  obtain ⟨θw, hθw⟩ := hsub huv
  have Eu : ∀ a b : Fin n, u (some (a, b)) = θu (some none) * θu (some (some a)) * θu (some (some b)) := by
    intro a b; rw [← hθu, W46_vec_some, if_pos ⟨a.isLt, b.isLt⟩]
  have Ev : ∀ a b : Fin n, v (some (a, b)) = θv (some none) * θv (some (some a)) * θv (some (some b)) := by
    intro a b; rw [← hθv, W46_vec_some, if_pos ⟨a.isLt, b.isLt⟩]
  have Ew : ∀ a b : Fin n, 1 * u (some (a, b)) + 1 * v (some (a, b)) =
      θw (some none) * θw (some (some a)) * θw (some (some b)) := by
    intro a b
    have := congrFun hθw (some (a, b))
    rw [W46_vec_some, if_pos ⟨a.isLt, b.isLt⟩] at this
    exact this.symm
  set cu := θu (some none)
  set cv := θv (some none)
  set cw := θw (some none)
  set wu := fun i => θu (some (some i)) with hwu
  set wv := fun i => θv (some (some i)) with hwv
  set ww := fun i => θw (some (some i)) with hww
  have key : ∀ a b, cu * cv * (wu a * wv b - wu b * wv a) ^ 2 = 0 := by
    intro a b
    have e1 := Ew a b
    have e2 := Ew a a
    have e3 := Ew b b
    rw [Eu, Ev] at e1 e2 e3
    linear_combination (-(cu * wu a * wu b + cv * wv a * wv b + cw * ww a * ww b)) * e1 +
      (cu * wu b * wu b + cv * wv b * wv b) * e2 + (cw * ww a * ww a) * e3
  by_cases hcu : cu = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, fun a b => by rw [Eu, hcu]; ring⟩
  by_cases hcv : cv = 0
  · exact ⟨0, 1, Or.inr one_ne_zero, fun a b => by rw [Ev, hcv]; ring⟩
  by_cases hw : ∀ i, wu i = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, fun a b => by
      rw [Eu]; have := hw a; simp only [hwu] at this; rw [this]; ring⟩
  push_neg at hw
  obtain ⟨m, hm⟩ := hw
  have hpar : ∀ b, wu m * wv b = wu b * wv m := by
    intro b
    have := key m b
    have hc : cu * cv ≠ 0 := mul_ne_zero hcu hcv
    have := (mul_eq_zero.mp this).resolve_left hc
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)
  refine ⟨cv * (wv m / wu m) ^ 2 / cu, -1, Or.inr (by norm_num), fun a b => ?_⟩
  rw [Eu, Ev]
  have ha : wv a = wv m / wu m * wu a := by
    field_simp; linear_combination hpar a
  have hb : wv b = wv m / wu m * wu b := by
    field_simp; linear_combination hpar b
  change cv * (wv m / wu m) ^ 2 / cu * (cu * wu a * wu b) + -1 * (cv * wv a * wv b) = 0
  rw [ha, hb]
  field_simp
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432040.main) := by
  rintro ⟨B, hB⟩
  let p : Vec (B + 1) := fun j => Option.elim j (1 : ℂ) (fun _ => 0)
  have hp0 : p ≠ 0 := by
    intro h
    have := congrFun h none
    simp [p] at this
  have hV0 : W46_V (B + 1) 0 = point p := by
    ext x
    constructor
    · rintro ⟨θ, rfl⟩
      refine ⟨θ none, ?_⟩
      funext j
      rcases j with _ | ⟨a, b⟩
      · simp [W46_vec_none, p]
      · rw [W46_vec_some]; simp [p]
    · rintro ⟨a, rfl⟩
      refine ⟨W46_θ a 0 0, ?_⟩
      funext j
      rcases j with _ | ⟨a', b'⟩
      · simp [W46_vec_none, p]
      · rw [W46_vec_some]; simp [p]
  have hchain : codimAtLeast (B + 1) (point p) (W46_V (B + 1) (B + 1)) := by
    refine ⟨fun i => W46_V (B + 1) i.val, ?_, fun i => W46_V_variety _ _, ?_, rfl⟩
    · intro i j hij
      have hij' : i.val < j.val := hij
      have hj := j.isLt
      exact (W46_V_mono _ _ _ hij'.le).ssubset_of_not_subset (W46_V_strict _ _ _ hij' (by omega))
    · exact hV0
  have hdense := hB (B + 1) (W46_V (B + 1) (B + 1)) p hp0 hchain
  have hcl : ChowClosed (∅ : Set (ChowLine (B + 1))) := by
    refine ⟨{1}, ?_, ?_⟩
    · rintro f rfl
      exact ⟨0, isHomogeneous_one _ _⟩
    · intro u v h
      simp
  have hempty : cyclesMissing (W46_V (B + 1) (B + 1)) (point p) ⊆ ∅ := by
    rintro L ⟨⟨hLX, -⟩, hLp⟩
    obtain ⟨u, v, hj, hL⟩ := L.property
    rw [hL] at hLX hLp
    obtain ⟨x, hxs, hx0, hxz⟩ := W46_line_meets (B + 1) u v hj hLX
    have hxp : x ∈ point p := by
      refine ⟨x none, ?_⟩
      funext j
      rcases j with _ | ⟨a, b⟩
      · simp [p]
      · simp [p, hxz]
    exact hx0 (hLp ⟨hxs, hxp⟩)
  let q : Vec (B + 1) := fun j => Option.elim j 0 (fun ab => if ab.1.val = 0 ∧ ab.2.val = 0 then 1 else 0)
  have hpq : ∃ j, minors p q j ≠ 0 :=
    ⟨(none, some (⟨0, by omega⟩, ⟨0, by omega⟩)), by simp [minors, p, q]⟩
  have hL0 : lineOf p q hpq ∈ cyclesOutside (W46_V (B + 1) (B + 1)) (point p) := by
    refine ⟨?_, ?_⟩
    · rintro x ⟨α, β, rfl⟩
      refine ⟨W46_θ α β (fun i => if i.val = 0 then 1 else 0), ?_⟩
      funext j
      rcases j with _ | ⟨a, b⟩
      · simp [W46_vec_none, p, q]
      · rw [W46_vec_some, if_pos ⟨a.isLt, b.isLt⟩]
        simp only [W46_θ_some_none, W46_θ_some_some, p, q, Option.elim_some]
        split_ifs <;> simp_all
    · intro hsub
      obtain ⟨c, hc⟩ := hsub (⟨0, 1, by funext j; simp⟩ : q ∈ spanPair p q)
      have := congrFun hc (some (⟨0, by omega⟩, ⟨0, by omega⟩))
      simp [p, q] at this
  exact hdense ∅ hcl hempty hL0

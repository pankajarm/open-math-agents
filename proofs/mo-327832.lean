import OMAStatements.S_mo_327832

namespace OMA.S_mo_327832

open Module

/-! ## Elementary Finite-Dimensional Dual Annihilator Lemma on `Fin n → ℝ` -/

private def dotFin : ∀ {n : ℕ}, (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _ => 0
  | _ + 1, α, w => dotFin (fun i => α i.castSucc) (fun i => w i.castSucc) + α (Fin.last _) * w (Fin.last _)

private def linCombFin {A : Type*} [AddCommGroup A] [Module ℝ A] :
    ∀ {n : ℕ}, (Fin n → ℝ) → (Fin n → A) → A
  | 0, _, _ => 0
  | _ + 1, α, h => linCombFin (fun i => α i.castSucc) (fun i => h i.castSucc) + α (Fin.last _) • h (Fin.last _)

private lemma dotFin_add {n : ℕ} (α u v : Fin n → ℝ) :
    dotFin α (u + v) = dotFin α u + dotFin α v := by
  induction n with
  | zero => simp [dotFin]
  | succ n ih =>
    simp only [dotFin, Pi.add_apply, mul_add]
    rw [show (fun i : Fin n => u i.castSucc + v i.castSucc) =
          (fun i => u i.castSucc) + (fun i => v i.castSucc) from rfl, ih, add_add_add_comm]

private lemma dotFin_sub {n : ℕ} (α u v : Fin n → ℝ) :
    dotFin α (u - v) = dotFin α u - dotFin α v := by
  induction n with
  | zero => simp [dotFin]
  | succ n ih =>
    simp only [dotFin, Pi.sub_apply, mul_sub]
    rw [show (fun i : Fin n => u i.castSucc - v i.castSucc) =
          (fun i => u i.castSucc) - (fun i => v i.castSucc) from rfl, ih,
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_add_add_comm]

private lemma dotFin_smul {n : ℕ} (α : Fin n → ℝ) (t : ℝ) (u : Fin n → ℝ) :
    dotFin α (t • u) = t * dotFin α u := by
  induction n with
  | zero => simp [dotFin]
  | succ n ih =>
    simp only [dotFin, Pi.smul_apply, smul_eq_mul, mul_add]
    rw [show (fun i : Fin n => t * u i.castSucc) = t • (fun i => u i.castSucc) from rfl, ih,
        mul_left_comm]

private lemma map_linCombFin {A : Type*} [AddCommGroup A] [Module ℝ A]
    (φ : A →ₗ[ℝ] ℝ) : ∀ {n : ℕ} (α : Fin n → ℝ) (h : Fin n → A),
    φ (linCombFin α h) = dotFin α (fun i => φ (h i))
  | 0, _, _ => map_zero φ
  | _ + 1, α, h => by
    simp only [linCombFin, dotFin, map_add, map_smul, smul_eq_mul]
    rw [map_linCombFin φ]

private lemma mem_of_annihilator_fin :
    ∀ (n : ℕ) (W : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ),
      (∀ α : Fin n → ℝ, (∀ w ∈ W, dotFin α w = 0) → dotFin α v = 0) →
      v ∈ W := by
  intro n
  induction n with
  | zero =>
    intro W v _
    have hv : v = 0 := funext fun i => Fin.elim0 i
    rw [hv]
    exact W.zero_mem
  | succ n ih =>
    intro W v hv
    by_cases hlast : ∀ w ∈ W, w (Fin.last n) = 0
    · have hv_last : v (Fin.last n) = 0 := by
        let α : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => 0) 1
        have hdot0 : ∀ u : Fin (n + 1) → ℝ, dotFin α u = u (Fin.last n) := by
          intro u
          have h0 : ∀ (m : ℕ) (f : Fin m → ℝ), dotFin (fun _ => 0) f = 0 := by
            intro m
            induction m with
            | zero => intro _; rfl
            | succ m ihm => intro f; simp [dotFin, ihm]
          simp only [dotFin, α, Fin.snoc_castSucc, Fin.snoc_last, one_mul, h0, zero_add]
        have hα : ∀ w ∈ W, dotFin α w = 0 := fun w hw => by rw [hdot0, hlast w hw]
        have hαv := hv α hα
        rwa [hdot0] at hαv
      let rest : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := fun u i => u i.castSucc
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hv_rest : rest v ∈ W.map rest := by
        apply ih (W.map rest) (rest v)
        intro α' hα'
        let α : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) α' 0
        have hα : ∀ w ∈ W, dotFin α w = 0 := by
          intro w hw
          simp only [dotFin, α, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
          exact hα' (rest w) ⟨w, hw, rfl⟩
        have hαv := hv α hα
        simpa [dotFin, α, Fin.snoc_castSucc, Fin.snoc_last, rest] using hαv
      rcases hv_rest with ⟨w, hwW, hw_eq⟩
      have hvw : v = w := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · rw [hv_last, hlast w hwW]
        · intro j
          exact (congrFun hw_eq j).symm
      rwa [hvw]
    · push Not at hlast
      rcases hlast with ⟨w1, hw1W, hw1_ne⟩
      let w0 : Fin (n + 1) → ℝ := (w1 (Fin.last n))⁻¹ • w1
      have hw0W : w0 ∈ W := W.smul_mem _ hw1W
      have hw0_last : w0 (Fin.last n) = 1 := by
        simp [w0, inv_mul_cancel₀ hw1_ne]
      let W0 : Submodule ℝ (Fin (n + 1) → ℝ) :=
        W ⊓ { carrier := {w | w (Fin.last n) = 0}
              add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢; rw [ha, hb, add_zero]
              zero_mem' := rfl
              smul_mem' := fun c {a} ha => by simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at ha ⊢; rw [ha, mul_zero] }
      let rest : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := fun u i => u i.castSucc
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let v0 : Fin (n + 1) → ℝ := v - v (Fin.last n) • w0
      have hv0_last : v0 (Fin.last n) = 0 := by
        simp [v0, hw0_last]
      have hv0_rest : rest v0 ∈ W0.map rest := by
        apply ih (W0.map rest) (rest v0)
        intro α' hα'
        let c : ℝ := -dotFin α' (rest w0)
        let α : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) α' c
        have hα_w0 : dotFin α w0 = 0 := by
          simp [dotFin, α, Fin.snoc_castSucc, Fin.snoc_last, hw0_last, c, rest]
        have hα : ∀ w ∈ W, dotFin α w = 0 := by
          intro w hw
          let u : Fin (n + 1) → ℝ := w - w (Fin.last n) • w0
          have huW0 : u ∈ W0 := ⟨W.sub_mem hw (W.smul_mem _ hw0W), by simp [u, hw0_last]⟩
          have hα_u : dotFin α u = 0 := by
            have hu0 : u (Fin.last n) = 0 := huW0.2
            simp only [dotFin, α, Fin.snoc_castSucc, Fin.snoc_last, hu0, mul_zero, add_zero]
            exact hα' (rest u) ⟨u, huW0, rfl⟩
          have hw_eq : w = u + w (Fin.last n) • w0 := by simp [u]
          rw [hw_eq, dotFin_add, dotFin_smul, hα_u, hα_w0, mul_zero, add_zero]
        have hαv := hv α hα
        have hαv0 : dotFin α v0 = 0 := by
          rw [show v0 = v - v (Fin.last n) • w0 from rfl, dotFin_sub, dotFin_smul,
              hαv, hα_w0, mul_zero, sub_zero]
        simpa [dotFin, α, Fin.snoc_castSucc, Fin.snoc_last, hv0_last, rest] using hαv0
      rcases hv0_rest with ⟨w, hwW0, hw_eq⟩
      have hv0w : v0 = w := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · rw [hv0_last, hwW0.2]
        · intro j
          exact (congrFun hw_eq j).symm
      have hv_eq : v = w + v (Fin.last n) • w0 := by
        rw [← hv0w]
        simp [v0]
      rw [hv_eq]
      exact W.add_mem hwW0.1 (W.smul_mem _ hw0W)

/-! ## Main Proof -/

private lemma X_skew {A : Type*} [CommRing A] [Algebra ℝ A]
    (B : A →ₗ[ℝ] A →ₗ[ℝ] A) (p : A →ₐ[ℝ] ℝ)
    (hskew : ∀ a b, B a b = -B b a) (a b : A) :
    X B p a b = -X B p b a := by
  simp [X, hskew a b]

private lemma jac_eq_commutator_sub {A : Type*} [CommRing A] [Algebra ℝ A]
    (B : A →ₗ[ℝ] A →ₗ[ℝ] A) (p : A →ₐ[ℝ] ℝ)
    (hskew : ∀ a b, B a b = -B b a) (a b c : A) :
    jac B p a b c = commutator B p a b c - X B p (B a b) c := by
  simp only [jac, commutator, X, LinearMap.comp_apply, LinearMap.sub_apply,
    AlgHom.toLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sub]
  rw [hskew c a, map_neg, map_neg, hskew c (B a b), map_neg, sub_eq_add_neg, sub_eq_add_neg]

private lemma jac_isThreeForm {A : Type*} [CommRing A] [Algebra ℝ A]
    (B : A →ₗ[ℝ] A →ₗ[ℝ] A) (p : A →ₐ[ℝ] ℝ)
    (hskew : ∀ a b, B a b = -B b a) :
    IsThreeForm (jac B p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c
    simp only [jac]
    congr 1
    rw [add_assoc, add_comm (B a (B b c))]
  · intro a b c
    simp only [jac, map_add]
    rw [hskew b c, hskew c a, hskew a b]
    simp only [map_neg, neg_add]
    rw [add_comm (-p (B a (B c b)))]
  · intro a b c d
    simp only [jac, map_add, LinearMap.add_apply]
    rw [add_add_add_comm (p (B a (B b c))) (p (B a (B b d))),
        add_add_add_comm (p (B a (B b c)) + p (B b (B c a)))]
  · intro a b t c
    simp only [jac, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_add]

private lemma jac_leibniz {A : Type*} [CommRing A] [Algebra ℝ A]
    (B : A →ₗ[ℝ] A →ₗ[ℝ] A) (p : A →ₐ[ℝ] ℝ)
    (hskew : ∀ a b, B a b = -B b a)
    (hleib : ∀ a b c, B a (b * c) = b * B a c + c * B a b)
    (a b c d : A) :
    jac B p a b (c * d) = p c * jac B p a b d + p d * jac B p a b c := by
  have h1 : B a (B b (c * d)) =
      (c * B a (B b d) + d * B a (B b c)) + (B b d * B a c + B b c * B a d) := by
    rw [hleib b c d, map_add, hleib a c (B b d), hleib a d (B b c), add_add_add_comm]
  have h2 : B b (B (c * d) a) =
      (c * B b (B d a) + d * B b (B c a)) - (B b d * B a c + B b c * B a d) := by
    rw [hskew (c * d) a, map_neg, hleib a c d, map_add, hleib b c (B a d), hleib b d (B a c),
        add_add_add_comm, mul_comm (B a d) (B b c), mul_comm (B a c) (B b d),
        neg_add, sub_eq_add_neg]
    congr 1
    · rw [neg_add, hskew a d, hskew a c, map_neg, map_neg, mul_neg, mul_neg, neg_neg, neg_neg]
    · rw [add_comm]
  have h3 : B (c * d) (B a b) = c * B d (B a b) + d * B c (B a b) := by
    rw [hskew (c * d) (B a b), hleib (B a b) c d, hskew (B a b) d, hskew (B a b) c,
        mul_neg, mul_neg, neg_add, neg_neg, neg_neg]
  simp only [jac]
  have hsum : B a (B b (c * d)) + B b (B (c * d) a) + B (c * d) (B a b) =
      c * (B a (B b d) + B b (B d a) + B d (B a b)) +
      d * (B a (B b c) + B b (B c a) + B c (B a b)) := by
    rw [h1, h2, h3, ← add_sub_assoc, add_right_comm (c * B a (B b d) + d * B a (B b c)),
        add_sub_cancel_right, add_add_add_comm (c * B a (B b d)) (d * B a (B b c)),
        add_add_add_comm (c * B a (B b d) + c * B b (B d a)),
        mul_add, mul_add, mul_add, mul_add]
  rw [hsum, map_add, map_mul, map_mul]

private lemma part5 {A : Type*} [CommRing A] [Algebra ℝ A]
    (B : A →ₗ[ℝ] A →ₗ[ℝ] A) (p : A →ₐ[ℝ] ℝ)
    (hskew : ∀ a b, B a b = -B b a) :
    (∃! w : (LinearMap.range (X B p)) → (LinearMap.range (X B p)) →
        (LinearMap.range (X B p)) → ℝ, IsThreeForm w ∧
      ∀ a b c, w ((X B p).rangeRestrict a) ((X B p).rangeRestrict b)
        ((X B p).rangeRestrict c) = jac B p a b c) ↔
    ∀ (a b : A) (n : ℕ) (h : Fin n → A), ∃ f : A,
      ∀ i, X B p f (h i) = commutator B p a b (h i) := by
  have htf := jac_isThreeForm B p hskew
  constructor
  · rintro ⟨w, ⟨hw_tf, hw_eq⟩, _⟩ a b n h
    let ev : A →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun f i => X B p f (h i)
        map_add' := fun f₁ f₂ => by ext i; simp
        map_smul' := fun t f => by ext i; simp }
    let v : Fin n → ℝ := fun i => commutator B p a b (h i)
    have hv_mem : v ∈ LinearMap.range ev := by
      apply mem_of_annihilator_fin n (LinearMap.range ev) v
      intro α hα
      let c : A := linCombFin α h
      have hXc : X B p c = 0 := by
        ext f
        have h1 : X B p f c = dotFin α (ev f) := map_linCombFin (X B p f) α h
        have h2 : dotFin α (ev f) = 0 := hα (ev f) ⟨f, rfl⟩
        rw [X_skew B p hskew c f, h1, h2, neg_zero]
        rfl
      have hjac0 : jac B p a b c = 0 := by
        have hrc : (X B p).rangeRestrict c = 0 := by
          ext f; exact LinearMap.congr_fun hXc f
        rw [← hw_eq a b c, hrc]
        have := hw_tf.2.2.2 ((X B p).rangeRestrict a) ((X B p).rangeRestrict b) 0 0
        simpa using this
      have hXab_c : X B p (B a b) c = 0 := by
        rw [X_skew B p hskew (B a b) c, hXc]
        simp
      have hcomm0 : commutator B p a b c = 0 := by
        have := jac_eq_commutator_sub B p hskew a b c
        rw [hjac0, hXab_c, sub_zero] at this
        exact this.symm
      rw [← map_linCombFin (commutator B p a b) α h]
      exact hcomm0
    rcases hv_mem with ⟨f, hf⟩
    exact ⟨f, fun i => congrFun hf i⟩
  · intro hrhs
    have hker : ∀ a b c, X B p c = 0 → jac B p a b c = 0 := by
      intro a b c hXc
      rcases hrhs a b 1 (fun _ => c) with ⟨f, hf⟩
      have hcomm0 : commutator B p a b c = 0 := by
        have h1 := hf 0
        rw [X_skew B p hskew f c, hXc] at h1
        simpa using h1.symm
      have hXab_c : X B p (B a b) c = 0 := by
        rw [X_skew B p hskew (B a b) c, hXc]
        simp
      rw [jac_eq_commutator_sub B p hskew a b c, hcomm0, hXab_c, sub_zero]
    have hwell : ∀ a₁ a₂ b₁ b₂ c₁ c₂,
        X B p a₁ = X B p a₂ → X B p b₁ = X B p b₂ → X B p c₁ = X B p c₂ →
        jac B p a₁ b₁ c₁ = jac B p a₂ b₂ c₂ := by
      intro a₁ a₂ b₁ b₂ c₁ c₂ ha hb hc
      have hstep : ∀ u v x y, X B p x = X B p y → jac B p u v x = jac B p u v y := by
        intro u v x y hxy
        have h0 : X B p (x - y) = 0 := by rw [map_sub, hxy, sub_self]
        have h1 := hker u v (x - y) h0
        have h2 : jac B p u v (x - y) = jac B p u v x - jac B p u v y := by
          have := htf.2.2.1 u v x (-y)
          have hneg := htf.2.2.2 u v (-1) y
          simp only [neg_one_smul, neg_one_mul] at hneg
          rw [sub_eq_add_neg, this, hneg, sub_eq_add_neg]
        rw [h1] at h2
        exact sub_eq_zero.mp h2.symm
      calc jac B p a₁ b₁ c₁
          = jac B p a₁ b₁ c₂ := hstep a₁ b₁ c₁ c₂ hc
        _ = jac B p c₂ a₁ b₁ := by rw [htf.1, htf.1]
        _ = jac B p c₂ a₁ b₂ := hstep c₂ a₁ b₁ b₂ hb
        _ = jac B p b₂ c₂ a₁ := by rw [htf.1, htf.1]
        _ = jac B p b₂ c₂ a₂ := hstep b₂ c₂ a₁ a₂ ha
        _ = jac B p a₂ b₂ c₂ := by rw [htf.1, htf.1]
    let pre : LinearMap.range (X B p) → A := fun u => Classical.choose u.2
    have hpre : ∀ u : LinearMap.range (X B p), X B p (pre u) = u.1 :=
      fun u => Classical.choose_spec u.2
    let w : LinearMap.range (X B p) → LinearMap.range (X B p) → LinearMap.range (X B p) → ℝ :=
      fun u v z => jac B p (pre u) (pre v) (pre z)
    have hw_eq : ∀ a b c, w ((X B p).rangeRestrict a) ((X B p).rangeRestrict b)
        ((X B p).rangeRestrict c) = jac B p a b c := by
      intro a b c
      exact hwell _ a _ b _ c (hpre _) (hpre _) (hpre _)
    have hw_tf : IsThreeForm w := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u v z; exact htf.1 _ _ _
      · intro u v z; exact htf.2.1 _ _ _
      · intro u v z₁ z₂
        change jac B p (pre u) (pre v) (pre (z₁ + z₂)) =
          jac B p (pre u) (pre v) (pre z₁) + jac B p (pre u) (pre v) (pre z₂)
        have hadd : X B p (pre (z₁ + z₂)) = X B p (pre z₁ + pre z₂) := by
          rw [hpre, map_add, hpre, hpre]; rfl
        rw [hwell _ _ _ _ _ _ rfl rfl hadd, htf.2.2.1]
      · intro u v t z
        change jac B p (pre u) (pre v) (pre (t • z)) = t * jac B p (pre u) (pre v) (pre z)
        have hsmul : X B p (pre (t • z)) = X B p (t • pre z) := by
          rw [hpre, map_smul, hpre]; rfl
        rw [hwell _ _ _ _ _ _ rfl rfl hsmul, htf.2.2.2]
    refine ⟨w, ⟨hw_tf, hw_eq⟩, ?_⟩
    rintro w' ⟨_, hw'_eq⟩
    funext u v z
    rcases u with ⟨u1, a, rfl⟩
    rcases v with ⟨v1, b, rfl⟩
    rcases z with ⟨z1, c, rfl⟩
    exact (hw'_eq a b c).trans (hw_eq a b c).symm

end OMA.S_mo_327832

theorem OMA.solution : type_of% @OMA.S_mo_327832.main := by
  intro A _ _ B p hskew hleib
  refine ⟨?_, ?_, OMA.S_mo_327832.jac_isThreeForm B p hskew,
    OMA.S_mo_327832.jac_leibniz B p hskew hleib,
    OMA.S_mo_327832.part5 B p hskew⟩
  · intro a v
    constructor
    · intro hv
      ext b
      have h1 := hv b
      rw [OMA.S_mo_327832.X_skew B p hskew b a, ← sub_eq_add_neg] at h1
      exact sub_eq_zero.mp h1
    · rintro rfl b
      rw [OMA.S_mo_327832.X_skew B p hskew b a, add_neg_cancel]
  · intro a b c
    simp only [OMA.S_mo_327832.X, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, hleib a b c, map_add, map_mul]

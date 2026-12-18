import OMAStatements.S_mo_6799

namespace OMA.S_mo_6799

/-! ## Helper Lemmas for `AbGrp`, `AbHom`, and `FieldData` -/

private lemma ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_right_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_add_left_cancel (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private lemma ab_neg_eq_of_add_eq_zero (A : AbGrp) {a b : A.Carrier}
    (h : A.add a b = A.zero) : b = A.neg a := by
  apply ab_add_left_cancel A (a := a)
  rw [h, ab_add_right_neg]

private lemma ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero :=
  (ab_neg_eq_of_add_eq_zero A (A.zero_add A.zero)).symm

private lemma ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a :=
  (ab_neg_eq_of_add_eq_zero A (A.add_left_neg a)).symm

private lemma ab_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm; apply ab_neg_eq_of_add_eq_zero A
  rw [A.add_assoc, ← A.add_assoc b, A.add_comm b (A.neg a), A.add_assoc (A.neg a),
      ab_add_right_neg, ab_add_zero, ab_add_right_neg]

private lemma ab_eq_of_sub_eq_zero (A : AbGrp) {a b : A.Carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun x => A.add x b) h
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h1
  exact h1

private lemma abHom_map_zero {A B : AbGrp} (φ : AbHom A B) : φ.toFun A.zero = B.zero := by
  apply ab_add_left_cancel B (a := φ.toFun A.zero)
  rw [← φ.map_add, A.zero_add, ab_add_zero]

private lemma abHom_map_neg {A B : AbGrp} (φ : AbHom A B) (a : A.Carrier) :
    φ.toFun (A.neg a) = B.neg (φ.toFun a) := by
  apply ab_neg_eq_of_add_eq_zero B
  rw [← φ.map_add, ab_add_right_neg, abHom_map_zero]

private lemma abHom_map_sub {A B : AbGrp} (φ : AbHom A B) (a b : A.Carrier) :
    φ.toFun (A.add a (A.neg b)) = B.add (φ.toFun a) (B.neg (φ.toFun b)) := by
  rw [φ.map_add, abHom_map_neg]

/-! ## Part 1: Exact Cech 1-Cocycle Obstruction Criterion -/

private lemma part1 (S : TwoChartHomSystem) (f : GlobalQ S) (l : LocalLift S f) :
    (∃ δ : S.homK₀₁.Carrier,
      IsObstructionCocycle S l δ ∧
      (∀ δ', IsObstructionCocycle S l δ' → δ' = δ)) ∧
    (∀ (l' : LocalLift S f) (δ δ' : S.homK₀₁.Carrier),
      IsObstructionCocycle S l δ → IsObstructionCocycle S l' δ' →
      IsCechCoboundary S (S.homK₀₁.add δ (S.homK₀₁.neg δ'))) ∧
    (∀ δ : S.homK₀₁.Carrier, IsObstructionCocycle S l δ →
      ((∃ g : GlobalI S, IsGlobalLift S f g) ↔ IsCechCoboundary S δ)) := by
  have hex : ∃ δ : S.homK₀₁.Carrier, IsObstructionCocycle S l δ := by
    apply S.exact₀₁
    rw [abHom_map_sub, ← S.resQ₀_π₀, ← S.resQ₁_π₁, l.lift₀, l.lift₁, f.compat, ab_add_right_neg]
  have huniq : ∀ δ δ', IsObstructionCocycle S l δ → IsObstructionCocycle S l δ' → δ' = δ := by
    intro δ δ' hδ hδ'
    exact S.ι₀₁_inj δ' δ (hδ'.trans hδ.symm)
  have hindep : ∀ (l' : LocalLift S f) (δ δ' : S.homK₀₁.Carrier),
      IsObstructionCocycle S l δ → IsObstructionCocycle S l' δ' →
      IsCechCoboundary S (S.homK₀₁.add δ (S.homK₀₁.neg δ')) := by
    intro l' δ δ' hδ hδ'
    have hk0 : ∃ k₀, S.ι₀.toFun k₀ = S.homI₀.add l.l₀ (S.homI₀.neg l'.l₀) := by
      apply S.exact₀; rw [abHom_map_sub, l.lift₀, l'.lift₀, ab_add_right_neg]
    have hk1 : ∃ k₁, S.ι₁.toFun k₁ = S.homI₁.add l.l₁ (S.homI₁.neg l'.l₁) := by
      apply S.exact₁; rw [abHom_map_sub, l.lift₁, l'.lift₁, ab_add_right_neg]
    rcases hk0 with ⟨k₀, hk₀⟩
    rcases hk1 with ⟨k₁, hk₁⟩
    refine ⟨k₀, k₁, S.ι₀₁_inj _ _ ?_⟩
    rw [abHom_map_sub, hδ, hδ', abHom_map_sub, ← S.resI₀_ι₀, ← S.resI₁_ι₁, hk₀, hk₁,
        abHom_map_sub, abHom_map_sub, ab_neg_add, ab_neg_add, ab_neg_neg]
    -- Rearrange (a - b) + (-c + d) = (a - c) + (-b + d)
    rw [S.homI₀₁.add_assoc, ← S.homI₀₁.add_assoc (S.homI₀₁.neg (S.resI₁.toFun l.l₁)),
        S.homI₀₁.add_comm (S.homI₀₁.neg (S.resI₁.toFun l.l₁)) (S.homI₀₁.neg (S.resI₀.toFun l'.l₀)),
        S.homI₀₁.add_assoc (S.homI₀₁.neg (S.resI₀.toFun l'.l₀)), ← S.homI₀₁.add_assoc]
  refine ⟨?_, hindep, ?_⟩
  · rcases hex with ⟨δ, hδ⟩
    exact ⟨δ, hδ, fun δ' hδ' => huniq δ δ' hδ hδ'⟩
  · intro δ hδ
    constructor
    · rintro ⟨g, hg0, hg1⟩
      let lg : LocalLift S f := ⟨g.g₀, g.g₁, hg0, hg1⟩
      have h0 : IsObstructionCocycle S lg S.homK₀₁.zero := by
        unfold IsObstructionCocycle
        rw [abHom_map_zero, g.compat, ab_add_right_neg]
      have hcb := hindep lg δ S.homK₀₁.zero hδ h0
      rw [ab_neg_zero, ab_add_zero] at hcb
      exact hcb
    · rintro ⟨k₀, k₁, hδ_eq⟩
      let g₀ := S.homI₀.add l.l₀ (S.homI₀.neg (S.ι₀.toFun k₀))
      let g₁ := S.homI₁.add l.l₁ (S.homI₁.neg (S.ι₁.toFun k₁))
      have hcompat : S.resI₀.toFun g₀ = S.resI₁.toFun g₁ := by
        apply ab_eq_of_sub_eq_zero S.homI₀₁
        dsimp only [g₀, g₁]
        rw [abHom_map_sub, abHom_map_sub, S.resI₀_ι₀, S.resI₁_ι₁, ab_neg_add, ab_neg_neg]
        -- (resI₀ l₀ - ι₀₁ (resK₀ k₀)) + (-resI₁ l₁ + ι₀₁ (resK₁ k₁))
        -- = (resI₀ l₀ - resI₁ l₁) - (ι₀₁ (resK₀ k₀) - ι₀₁ (resK₁ k₁)) = ι₀₁ δ - ι₀₁ δ = 0
        have hrearr :
            S.homI₀₁.add (S.homI₀₁.add (S.resI₀.toFun l.l₀) (S.homI₀₁.neg (S.ι₀₁.toFun (S.resK₀.toFun k₀))))
              (S.homI₀₁.add (S.homI₀₁.neg (S.resI₁.toFun l.l₁)) (S.ι₀₁.toFun (S.resK₁.toFun k₁))) =
            S.homI₀₁.add (S.homI₀₁.add (S.resI₀.toFun l.l₀) (S.homI₀₁.neg (S.resI₁.toFun l.l₁)))
              (S.homI₀₁.neg (S.homI₀₁.add (S.ι₀₁.toFun (S.resK₀.toFun k₀))
                (S.homI₀₁.neg (S.ι₀₁.toFun (S.resK₁.toFun k₁))))) := by
          rw [ab_neg_add, ab_neg_neg, S.homI₀₁.add_assoc,
              ← S.homI₀₁.add_assoc (S.homI₀₁.neg (S.ι₀₁.toFun (S.resK₀.toFun k₀))),
              S.homI₀₁.add_comm (S.homI₀₁.neg (S.ι₀₁.toFun (S.resK₀.toFun k₀))) (S.homI₀₁.neg (S.resI₁.toFun l.l₁)),
              S.homI₀₁.add_assoc (S.homI₀₁.neg (S.resI₁.toFun l.l₁)), ← S.homI₀₁.add_assoc]
        rw [hrearr, ← hδ, ← abHom_map_sub, ← hδ_eq, ab_add_right_neg]
      refine ⟨⟨g₀, g₁, hcompat⟩, ?_, ?_⟩
      · dsimp only [g₀]
        rw [abHom_map_sub, l.lift₀, S.π₀_ι₀, ab_neg_zero, ab_add_zero]
      · dsimp only [g₁]
        rw [abHom_map_sub, l.lift₁, S.π₁_ι₁, ab_neg_zero, ab_add_zero]

/-! ## Part 2 & Part 3: Concrete `P^1_K` Counterexample and Resolutions -/

private def polyT (K : FieldData) : PolyFun K :=
  ⟨fun n => if n = 1 then K.one else K.zero, ⟨2, fun n hn => by simp [show n ≠ 1 by omega]⟩⟩

private def polyOneK (K : FieldData) : PolyFun K :=
  ⟨fun n => if n = 0 then K.one else K.zero, ⟨1, fun n hn => by simp [show n ≠ 0 by omega]⟩⟩

private lemma part2 (K : FieldData) :
    (∃ l : LocalLift (p1TrivialBundleSystem K) (p1EvalMorph K),
      ∃ δ : (p1TrivialBundleSystem K).homK₀₁.Carrier,
        IsObstructionCocycle (p1TrivialBundleSystem K) l δ ∧
        ¬ IsCechCoboundary (p1TrivialBundleSystem K) δ) ∧
    (¬ ∃ g : GlobalI (p1TrivialBundleSystem K),
        IsGlobalLift (p1TrivialBundleSystem K) (p1EvalMorph K) g) := by
  let l₀ : (idealTAbGrp K).Carrier := ⟨polyT K, rfl⟩
  let l : LocalLift (p1TrivialBundleSystem K) (p1EvalMorph K) := ⟨l₀, polyZero K, rfl, rfl⟩
  let δ : (p1TrivialBundleSystem K).homK₀₁.Carrier := (resPos K).toFun (polyT K)
  have hδ : IsObstructionCocycle (p1TrivialBundleSystem K) l δ := by
    unfold IsObstructionCocycle
    apply Subtype.ext; funext n
    change ((resPos K).toFun (polyT K)).1 n =
      K.add (((resPos K).toFun (polyT K)).1 n) (K.neg (((resNeg K).toFun (polyZero K)).1 n))
    have hz : ((resNeg K).toFun (polyZero K)).1 n = K.zero := by
      dsimp only [resNeg, polyZero]; split <;> rfl
    rw [hz]
    have hneg0 : K.neg K.zero = K.zero := ab_neg_zero (fieldAbGrp K)
    rw [hneg0, K.add_comm, K.zero_add]
  have hnotcb : ¬ IsCechCoboundary (p1TrivialBundleSystem K) δ := by
    rintro ⟨k₀, k₁, hcb⟩
    have h1 := congrFun (congrArg Subtype.val hcb) (1 : Int)
    dsimp only [δ, p1TrivialBundleSystem, resPos, resNeg, polyT, laurAbGrp, laurAdd, laurNeg] at h1
    simp only [show (0 : Int) ≤ 1 by omega, ↓reduceIte, show ¬ ((1 : Int) ≤ 0) by omega] at h1
    change K.one = K.add (k₀.1.1 1) (K.neg K.zero) at h1
    rw [k₀.2.2] at h1
    have hneg0 : K.neg K.zero = K.zero := ab_neg_zero (fieldAbGrp K)
    rw [hneg0, K.zero_add] at h1
    exact K.zero_ne_one h1.symm
  refine ⟨⟨l, δ, hδ, hnotcb⟩, ?_⟩
  rw [(part1 (p1TrivialBundleSystem K) (p1EvalMorph K) l).2.2 δ hδ]
  exact hnotcb

private lemma part3 (K : FieldData) :
    (∃ l₀ : (p1TrivialBundleSystem K).homI₀.Carrier,
      (p1TrivialBundleSystem K).π₀.toFun l₀ = K.one) ∧
    (∃ g : GlobalI (p1TwistedBundleSystem K),
      IsGlobalLift (p1TwistedBundleSystem K) (p1TwistedEvalMorph K) g) := by
  refine ⟨⟨⟨polyT K, rfl⟩, rfl⟩, ?_⟩
  have hcompat : (p1TwistedBundleSystem K).resI₀.toFun (polyOneK K) =
      (p1TwistedBundleSystem K).resI₁.toFun (polyOneK K) := by
    apply Subtype.ext; funext n
    dsimp only [p1TwistedBundleSystem, resPos, resNeg, polyOneK]
    by_cases h0 : n = 0
    · subst h0; simp
    · by_cases hpos : 0 ≤ n
      · have hnotle : ¬ (n ≤ 0) := by omega
        have hne : n.toNat ≠ 0 := by omega
        rw [if_pos hpos, if_neg hnotle, if_neg hne]
      · have hle : n ≤ 0 := by omega
        have hne : (-n).toNat ≠ 0 := by omega
        rw [if_neg hpos, if_pos hle, if_neg hne]
  exact ⟨⟨polyOneK K, polyOneK K, hcompat⟩, rfl, rfl⟩

/-! ## Part 4: Non-LCI Singular Affine Witness -/

private lemma f_add_zero (K : FieldData) (a : K.Carrier) : K.add a K.zero = a :=
  ab_add_zero (fieldAbGrp K) a

private lemma f_add_right_neg (K : FieldData) (a : K.Carrier) : K.add a (K.neg a) = K.zero :=
  ab_add_right_neg (fieldAbGrp K) a

private lemma f_mul_one (K : FieldData) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private lemma f_right_distrib (K : FieldData) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private lemma f_mul_zero (K : FieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  apply ab_add_left_cancel (fieldAbGrp K) (a := K.mul a K.zero)
  change K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero
  rw [← K.left_distrib, K.zero_add, f_add_zero]

private lemma f_zero_mul (K : FieldData) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, f_mul_zero]

private lemma f_mul_neg (K : FieldData) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply ab_neg_eq_of_add_eq_zero (fieldAbGrp K)
  change K.add (K.mul a b) (K.mul a (K.neg b)) = K.zero
  rw [← K.left_distrib, f_add_right_neg, f_mul_zero]

private lemma f_neg_mul (K : FieldData) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, f_mul_neg, K.mul_comm]

private lemma f_eq_zero_of_mul_eq_zero (K : FieldData) {a b : K.Carrier}
    (ha : a ≠ K.zero) (hab : K.mul a b = K.zero) : b = K.zero := by
  have h1 := congrArg (K.mul (K.inv a)) hab
  rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv_cancel a ha, K.one_mul, f_mul_zero] at h1
  exact h1

private lemma f_dot_zero_cancel (K : FieldData) (x y z : K.Carrier) :
    K.add (K.add (K.mul x y) (K.neg (K.mul y x))) z = z := by
  rw [K.mul_comm y x, f_add_right_neg, K.zero_add]

/-- Two vectors in `K^3` cannot span `K^3`. -/
private lemma two_vecs_not_span_K3 (K : FieldData)
    (u₁ u₂ u₃ v₁ v₂ v₃ : K.Carrier) :
    ¬ ∀ (w₁ w₂ w₃ : K.Carrier),
        ∃ (a b : K.Carrier),
          K.add (K.mul a u₁) (K.mul b v₁) = w₁ ∧
          K.add (K.mul a u₂) (K.mul b v₂) = w₂ ∧
          K.add (K.mul a u₃) (K.mul b v₃) = w₃ := by
  intro hspan
  -- Helper: if c₁ u₁ + c₂ u₂ + c₃ u₃ = 0 and c₁ v₁ + c₂ v₂ + c₃ v₃ = 0, then c₁ = c₂ = c₃ = 0
  have horth : ∀ c₁ c₂ c₃ : K.Carrier,
      K.add (K.add (K.mul c₁ u₁) (K.mul c₂ u₂)) (K.mul c₃ u₃) = K.zero →
      K.add (K.add (K.mul c₁ v₁) (K.mul c₂ v₂)) (K.mul c₃ v₃) = K.zero →
      c₁ = K.zero ∧ c₂ = K.zero ∧ c₃ = K.zero := by
    intro c₁ c₂ c₃ hu hv
    have hdot : ∀ w₁ w₂ w₃ : K.Carrier,
        K.add (K.add (K.mul c₁ w₁) (K.mul c₂ w₂)) (K.mul c₃ w₃) = K.zero := by
      intro w₁ w₂ w₃
      rcases hspan w₁ w₂ w₃ with ⟨a, b, hw1, hw2, hw3⟩
      rw [← hw1, ← hw2, ← hw3, K.left_distrib, K.left_distrib, K.left_distrib]
      have hrearr : ∀ x1 y1 x2 y2 x3 y3 : K.Carrier,
          K.add (K.add (K.add x1 y1) (K.add x2 y2)) (K.add x3 y3) =
            K.add (K.add (K.add x1 x2) x3) (K.add (K.add y1 y2) y3) := by
        intro x1 y1 x2 y2 x3 y3
        have h2 : K.add (K.add x1 y1) (K.add x2 y2) = K.add (K.add x1 x2) (K.add y1 y2) := by
          rw [K.add_assoc, ← K.add_assoc y1, K.add_comm y1 x2, K.add_assoc x2, ← K.add_assoc]
        rw [h2, K.add_assoc, ← K.add_assoc (K.add y1 y2), K.add_comm (K.add y1 y2) x3,
            K.add_assoc x3, ← K.add_assoc]
      rw [hrearr]
      have ha : K.add (K.add (K.mul c₁ (K.mul a u₁)) (K.mul c₂ (K.mul a u₂))) (K.mul c₃ (K.mul a u₃)) = K.zero := by
        have hm : ∀ c u : K.Carrier, K.mul c (K.mul a u) = K.mul a (K.mul c u) := fun c u => by
          rw [← K.mul_assoc, K.mul_comm c a, K.mul_assoc]
        rw [hm, hm, hm, ← K.left_distrib, ← K.left_distrib, hu, f_mul_zero]
      have hb : K.add (K.add (K.mul c₁ (K.mul b v₁)) (K.mul c₂ (K.mul b v₂))) (K.mul c₃ (K.mul b v₃)) = K.zero := by
        have hm : ∀ c v : K.Carrier, K.mul c (K.mul b v) = K.mul b (K.mul c v) := fun c v => by
          rw [← K.mul_assoc, K.mul_comm c b, K.mul_assoc]
        rw [hm, hm, hm, ← K.left_distrib, ← K.left_distrib, hv, f_mul_zero]
      rw [ha, hb, K.zero_add]
    refine ⟨?_, ?_, ?_⟩
    · have h := hdot K.one K.zero K.zero
      rw [f_mul_one, f_mul_zero, f_mul_zero, f_add_zero, f_add_zero] at h; exact h
    · have h := hdot K.zero K.one K.zero
      rw [f_mul_zero, f_mul_one, f_mul_zero, K.zero_add, f_add_zero] at h; exact h
    · have h := hdot K.zero K.zero K.one
      rw [f_mul_zero, f_mul_zero, f_mul_one, K.zero_add, K.zero_add] at h; exact h
  -- Cross product c = u × v is orthogonal to both u and v!
  let c₁ := K.add (K.mul u₂ v₃) (K.neg (K.mul u₃ v₂))
  let c₂ := K.add (K.mul u₃ v₁) (K.neg (K.mul u₁ v₃))
  let c₃ := K.add (K.mul u₁ v₂) (K.neg (K.mul u₂ v₁))
  have hcross_u : K.add (K.add (K.mul c₁ u₁) (K.mul c₂ u₂)) (K.mul c₃ u₃) = K.zero := by
    dsimp only [c₁, c₂, c₃]
    rw [f_right_distrib, f_right_distrib, f_right_distrib, f_neg_mul, f_neg_mul, f_neg_mul]
    have h1 : K.mul (K.mul u₂ v₃) u₁ = K.mul (K.mul u₁ v₃) u₂ := by
      rw [K.mul_assoc, K.mul_comm v₃ u₁, ← K.mul_assoc, K.mul_comm u₂ u₁, K.mul_assoc, K.mul_comm u₂ v₃, ← K.mul_assoc]
    have h2 : K.mul (K.mul u₃ v₂) u₁ = K.mul (K.mul u₁ v₂) u₃ := by
      rw [K.mul_assoc, K.mul_comm v₂ u₁, ← K.mul_assoc, K.mul_comm u₃ u₁, K.mul_assoc, K.mul_comm u₃ v₂, ← K.mul_assoc]
    have h3 : K.mul (K.mul u₃ v₁) u₂ = K.mul (K.mul u₂ v₁) u₃ := by
      rw [K.mul_assoc, K.mul_comm v₁ u₂, ← K.mul_assoc, K.mul_comm u₃ u₂, K.mul_assoc, K.mul_comm u₃ v₁, ← K.mul_assoc]
    rw [h1, h2, h3]
    -- (A - B) + (C - A) + (B - C) = 0
    have hcancel : ∀ A B C : K.Carrier,
        K.add (K.add (K.add A (K.neg B)) (K.add C (K.neg A))) (K.add B (K.neg C)) = K.zero := by
      intro A B C
      rw [K.add_comm C (K.neg A), ← K.add_assoc (K.add A (K.neg B)) (K.neg A),
          K.add_comm A (K.neg B), K.add_assoc (K.neg B) A (K.neg A), f_add_right_neg, f_add_zero,
          K.add_assoc (K.neg B) C, ← K.add_assoc C B (K.neg C), K.add_comm C B, K.add_assoc B C (K.neg C),
          f_add_right_neg, f_add_zero, K.add_left_neg]
    exact hcancel _ _ _
  have hcross_v : K.add (K.add (K.mul c₁ v₁) (K.mul c₂ v₂)) (K.mul c₃ v₃) = K.zero := by
    dsimp only [c₁, c₂, c₃]
    rw [f_right_distrib, f_right_distrib, f_right_distrib, f_neg_mul, f_neg_mul, f_neg_mul]
    have h1 : K.mul (K.mul u₂ v₃) v₁ = K.mul (K.mul u₂ v₁) v₃ := by
      rw [K.mul_assoc, K.mul_comm v₃ v₁, ← K.mul_assoc]
    have h2 : K.mul (K.mul u₃ v₂) v₁ = K.mul (K.mul u₃ v₁) v₂ := by
      rw [K.mul_assoc, K.mul_comm v₂ v₁, ← K.mul_assoc]
    have h3 : K.mul (K.mul u₁ v₃) v₂ = K.mul (K.mul u₁ v₂) v₃ := by
      rw [K.mul_assoc, K.mul_comm v₃ v₂, ← K.mul_assoc]
    rw [h1, h2, h3]
    have hcancel : ∀ A B C : K.Carrier,
        K.add (K.add (K.add A (K.neg B)) (K.add B (K.neg C))) (K.add C (K.neg A)) = K.zero := by
      intro A B C
      rw [← K.add_assoc (K.add A (K.neg B)) B, K.add_assoc A (K.neg B) B, K.add_left_neg, f_add_zero,
          K.add_assoc A (K.neg C), ← K.add_assoc (K.neg C) C, K.add_left_neg, K.zero_add, f_add_right_neg]
    exact hcancel _ _ _
  rcases horth c₁ c₂ c₃ hcross_u hcross_v with ⟨hc1, hc2, hc3⟩
  -- Now c₁ = c₂ = c₃ = 0, so u and v are linearly dependent; case split on whether u₁ = 0, u₂ = 0, u₃ = 0!
  by_cases hu1 : u₁ = K.zero
  · by_cases hu2 : u₂ = K.zero
    · -- u₁ = u₂ = 0: then (-v₂, v₁, 0) is orthogonal to both u and v!
      have hu_orth : K.add (K.add (K.mul (K.neg v₂) u₁) (K.mul v₁ u₂)) (K.mul K.zero u₃) = K.zero := by
        rw [hu1, hu2, f_mul_zero, f_mul_zero, f_zero_mul, K.zero_add, K.zero_add]
      have hv_orth : K.add (K.add (K.mul (K.neg v₂) v₁) (K.mul v₁ v₂)) (K.mul K.zero v₃) = K.zero := by
        rw [f_neg_mul, K.mul_comm v₂ v₁, K.add_left_neg, f_zero_mul, K.zero_add]
      rcases horth (K.neg v₂) v₁ K.zero hu_orth hv_orth with ⟨hnv2, hv1, _⟩
      -- So v₁ = 0 too! Now (1, 0, 0) is orthogonal to both u and v!
      have hu_orth2 : K.add (K.add (K.mul K.one u₁) (K.mul K.zero u₂)) (K.mul K.zero u₃) = K.zero := by
        rw [hu1, f_mul_zero, f_zero_mul, f_zero_mul, K.zero_add, K.zero_add]
      have hv_orth2 : K.add (K.add (K.mul K.one v₁) (K.mul K.zero v₂)) (K.mul K.zero v₃) = K.zero := by
        rw [hv1, f_mul_zero, f_zero_mul, f_zero_mul, K.zero_add, K.zero_add]
      rcases horth K.one K.zero K.zero hu_orth2 hv_orth2 with ⟨h10, _, _⟩
      exact K.zero_ne_one h10.symm
    · -- u₁ = 0, u₂ ≠ 0: then (1, 0, 0) is orthogonal to u, and from c₃ = -u₂ v₁ = 0 we get v₁ = 0!
      dsimp only [c₃] at hc3
      rw [hu1, f_zero_mul, K.zero_add] at hc3
      have hneg := congrArg K.neg hc3
      have hnn : K.neg (K.neg (K.mul u₂ v₁)) = K.mul u₂ v₁ := ab_neg_neg (fieldAbGrp K) _
      have hnz : K.neg K.zero = K.zero := ab_neg_zero (fieldAbGrp K)
      rw [hnn, hnz] at hneg
      have hv1 : v₁ = K.zero := f_eq_zero_of_mul_eq_zero K hu2 hneg
      have hu_orth2 : K.add (K.add (K.mul K.one u₁) (K.mul K.zero u₂)) (K.mul K.zero u₃) = K.zero := by
        rw [hu1, f_mul_zero, f_zero_mul, f_zero_mul, K.zero_add, K.zero_add]
      have hv_orth2 : K.add (K.add (K.mul K.one v₁) (K.mul K.zero v₂)) (K.mul K.zero v₃) = K.zero := by
        rw [hv1, f_mul_zero, f_zero_mul, f_zero_mul, K.zero_add, K.zero_add]
      rcases horth K.one K.zero K.zero hu_orth2 hv_orth2 with ⟨h10, _, _⟩
      exact K.zero_ne_one h10.symm
  · -- u₁ ≠ 0: then (-u₂, u₁, 0) is orthogonal to u AND to v (since c₃ = u₁ v₂ - u₂ v₁ = 0)!
    have hu_orth : K.add (K.add (K.mul (K.neg u₂) u₁) (K.mul u₁ u₂)) (K.mul K.zero u₃) = K.zero := by
      rw [f_neg_mul, K.mul_comm u₂ u₁, K.add_left_neg, f_zero_mul, K.zero_add]
    have hv_orth : K.add (K.add (K.mul (K.neg u₂) v₁) (K.mul u₁ v₂)) (K.mul K.zero v₃) = K.zero := by
      rw [f_neg_mul, f_zero_mul, f_add_zero, K.add_comm]
      exact hc3
    rcases horth (K.neg u₂) u₁ K.zero hu_orth hv_orth with ⟨_, hu1_zero, _⟩
    exact hu1 hu1_zero

private lemma part4 (K : FieldData) :
    (∀ u v : BivPoly K, InFatIdeal u → InFatIdeal v →
      ¬ ∀ (w₁ w₂ w₃ : K.Carrier),
          ∃ (a b : K.Carrier),
            K.add (K.mul a (u.1 2 0)) (K.mul b (v.1 2 0)) = w₁ ∧
            K.add (K.mul a (u.1 1 1)) (K.mul b (v.1 1 1)) = w₂ ∧
            K.add (K.mul a (u.1 0 2)) (K.mul b (v.1 0 2)) = w₃) ∧
    (∀ p₁ p₂ p₃ : BivPoly K,
      InFatIdeal (fatGlobalLift p₁ p₂ p₃) ∧
      fatProj (fatGlobalLift p₁ p₂ p₃) = fatConormalMap p₁ p₂ p₃) ∧
    (∀ q : FatConormal K,
      ∃ p₁ p₂ p₃ : BivPoly K, fatConormalMap p₁ p₂ p₃ = q) := by
  refine ⟨fun u v _ _ => two_vecs_not_span_K3 K (u.1 2 0) (u.1 1 1) (u.1 0 2) (v.1 2 0) (v.1 1 1) (v.1 0 2),
          ?_, ?_⟩
  · intro p₁ p₂ p₃
    refine ⟨?_, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      dsimp only [fatGlobalLift, bivAdd, bivMulX2, bivMulXY, bivMulY2] <;>
      rw [K.zero_add, K.zero_add]
  · intro q
    let p₁ : BivPoly K :=
      ⟨fun i j => if i = 0 ∧ j = 0 then q.c20 else if i = 1 ∧ j = 0 then q.c30 else if i = 0 ∧ j = 1 then q.c21 else K.zero,
       ⟨2, fun i j hij => by
         dsimp only
         have h1 : ¬ (i = 0 ∧ j = 0) := by omega
         have h2 : ¬ (i = 1 ∧ j = 0) := by omega
         have h3 : ¬ (i = 0 ∧ j = 1) := by omega
         rw [if_neg h1, if_neg h2, if_neg h3]⟩⟩
    let p₂ : BivPoly K :=
      ⟨fun i j => if i = 0 ∧ j = 0 then q.c11 else if i = 0 ∧ j = 1 then q.c12 else K.zero,
       ⟨2, fun i j hij => by
         dsimp only
         have h1 : ¬ (i = 0 ∧ j = 0) := by omega
         have h2 : ¬ (i = 0 ∧ j = 1) := by omega
         rw [if_neg h1, if_neg h2]⟩⟩
    let p₃ : BivPoly K :=
      ⟨fun i j => if i = 0 ∧ j = 0 then q.c02 else if i = 0 ∧ j = 1 then q.c03 else K.zero,
       ⟨2, fun i j hij => by
         dsimp only
         have h1 : ¬ (i = 0 ∧ j = 0) := by omega
         have h2 : ¬ (i = 0 ∧ j = 1) := by omega
         rw [if_neg h1, if_neg h2]⟩⟩
    refine ⟨p₁, p₂, p₃, ?_⟩
    cases q
    dsimp only [fatConormalMap, fatProj, fatGlobalLift, bivAdd, bivMulX2, bivMulXY, bivMulY2, p₁, p₂, p₃]
    congr 1 <;> simp [K.zero_add, f_add_zero]

end OMA.S_mo_6799

theorem OMA.solution : type_of% @OMA.S_mo_6799.main :=
  ⟨OMA.S_mo_6799.part1, OMA.S_mo_6799.part2, OMA.S_mo_6799.part3, OMA.S_mo_6799.part4⟩

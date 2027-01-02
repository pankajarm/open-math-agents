import OMAStatements.S_mo_296201_c2

open OMA.S_mo_296201_c2
open scoped ComplexConjugate
variable {H K : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup K] [Module ℂ K]
variable (S : Columns H K)

private lemma scalar {b : Op H} (hb : b ∈ S.B)
    (hc : ∀ a ∈ S.A, ∀ x, b (a x) = a (b x)) :
    ∃ c : ℂ, ∀ x, b x = c • x := by
  let c := S.v 1 (b (S.e 1))
  have base : b (S.e 1) = c • S.e 1 := by
    apply S.total
    intro k
    rw [map_smul, S.basis]
    by_cases hk : k = 1
    · subst k
      simp [c]
    rw [if_neg hk, smul_zero]
    obtain ⟨q, hq⟩ := S.sep k hk
    obtain ⟨a,ha,hea⟩ := S.phases q
    have a1 : a (S.e 1) = S.χ q 1 • S.e 1 := by
      apply S.total
      intro i
      rw [hea, map_smul, S.basis]
      by_cases hi : i = 1 <;> simp [hi]
    have e := congrArg (S.v k) (hc a ha (S.e 1))
    rw [a1, map_smul, map_smul, hea, smul_eq_mul] at e
    exact (mul_eq_zero.mp (show (S.χ q k - S.χ q 1) * S.v k (b (S.e 1)) = 0 by
      rw [sub_mul, e, sub_self])).resolve_left (sub_ne_zero.mpr hq)
  have be : b = c • (1 : Op H) := by
    refine S.dense _ hb _ (S.B.smul_mem S.B.one_mem c) ?_
    intro k
    obtain ⟨a,ha,hk⟩ := S.shifts k
    have hk1 := hk 1
    rw [mul_one] at hk1
    rw [← hk1, hc a ha, base, map_smul]
    rfl
  exact ⟨c, fun x => by rw [be]; rfl⟩

private lemma extend_u {b : Op H} {Q : Op K} (h : extend S.p b Q) (j) (x : H) :
    Q (S.u j x) = S.u j (b x) := by
  apply S.totalK
  intro i
  rw [h, S.column, S.column]
  split <;> simp

private lemma blocks {P : Op K} (h : comm S (obs S) P) : scalarBlocks S P := by
  intro i j
  apply scalar S (S.block P h.1 i j)
  intro a ha x
  obtain ⟨Q,hQ,hq⟩ := S.amplify _ (S.sub _ ha)
  change S.p i (P (S.u j (a x))) = a (S.p i (P (S.u j x)))
  rw [← extend_u S hq, h.2 Q ⟨hQ,a,ha,hq⟩, hq]

private lemma commute {P : Op K} (hP : P ∈ S.T) (h : scalarBlocks S P)
    {b : Op H} {Q : Op K} (hQ : Q ∈ S.T) (hq : extend S.p b Q) :
    ∀ x, P (Q x) = Q (P x) := by
  have e : P * Q = Q * P := by
    refine S.denseK _ (S.T.mul_mem hP hQ) _ (S.T.mul_mem hQ hP) ?_
    intro j x
    apply S.totalK
    intro i
    obtain ⟨c,hc⟩ := h i j
    change S.p i (P (Q (S.u j x))) = S.p i (Q (P (S.u j x)))
    rw [extend_u S hq, hc, hq, hc, map_smul]
  exact fun x => LinearMap.congr_fun e x

private lemma right_unit (i j : ℕ+) : comm S (obs S) ((S.u i).comp (S.p j)) := by
  refine ⟨S.unitOp i j, ?_⟩
  rintro Q ⟨_,a,_,h⟩ x
  change S.u i (S.p j (Q x)) = Q (S.u i (S.p j x))
  rw [h, extend_u S h]

private lemma double {P : Op K} (hP : P ∈ S.T) :
    comm S (comm S (obs S)) P ↔ ∃ b ∈ S.B, extend S.p b P := by
  constructor
  · intro h
    refine ⟨_, S.block _ hP 1 1, ?_⟩
    intro j x
    have e := h.2 _ (right_unit S 1 j) x
    change P (S.u 1 (S.p j x)) = S.u 1 (S.p j (P x)) at e
    change S.p j (P x) = S.p 1 (P (S.u 1 (S.p j x)))
    rw [e, S.column, if_pos rfl]
  · rintro ⟨b,_,h⟩
    exact ⟨hP, fun Q hQ x => (commute S hQ.1 (blocks S hQ) hP h x).symm⟩

private lemma center {P : Op K} (h : comm S (obs S) P)
    (hc : comm S (comm S (obs S)) P) : ∃ c : ℂ, ∀ x, P x = c • x := by
  obtain ⟨b,_,hb⟩ := (double S h.1).mp hc
  obtain ⟨c,he⟩ := blocks S h 1 1
  have he' (x : H) : b x = c • x := by
    specialize he x
    rwa [hb, S.column, if_pos rfl] at he
  refine ⟨c, fun x => S.totalK _ _ ?_⟩
  intro j
  rw [hb, he', map_smul]

private lemma cyclic (w : ℕ+ → ℂ) (Ω : K) (hw : ∀ j, w j ≠ 0)
    (hΩ : ∀ j, S.p j Ω = w j • S.e j)
    {P : Op K} (h : comm S (obs S) P) (fix : P Ω = Ω) : ∀ x, P x = x := by
  suffices P = 1 by rw [this]; exact fun _ => rfl
  refine S.denseK _ h.1 _ S.T.one_mem ?_
  intro j x
  obtain ⟨Q,hQ,hq⟩ := S.amplify _ (S.cut j ((w j)⁻¹ • x))
  have e : Q Ω = S.u j x := by
    apply S.totalK
    intro i
    rw [hq, hΩ, S.column]
    change S.v j (w i • S.e i) • ((w j)⁻¹ • x) = _
    rw [map_smul, S.basis, smul_eq_mul]
    by_cases hij : i = j
    · subst i
      rw [if_pos rfl, if_pos rfl, mul_one, smul_smul, mul_inv_cancel₀ (hw j), one_smul]
    · rw [if_neg (Ne.symm hij), if_neg hij, mul_zero, zero_smul]
  change P (S.u j x) = S.u j x
  rw [← e, commute S h.1 (blocks S h) hQ hq, fix]

theorem OMA.solution : type_of% @OMA.S_mo_296201_c2.main := by
  intro H K _ _ _ _ S w Ω hw hΩ
  refine ⟨?_, ?_, fun _ hP => double S hP, fun _ h => center S h,
    fun _ h => cyclic S w Ω hw hΩ h⟩
  · intro b _ P _ h I
    unfold stateSum
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [h, hΩ, map_smul (S.v j), map_smul b, map_smul (S.v j), S.basis, if_pos rfl]
    simp only [smul_eq_mul, mul_one, mul_assoc]
  · intro P hP
    refine ⟨blocks S, fun h => ⟨hP, ?_⟩⟩
    rintro Q ⟨hQ,_,_,hq⟩
    exact commute S hP h hQ hq



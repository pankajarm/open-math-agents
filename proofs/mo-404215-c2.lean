import OMAStatements.S_mo_404215_c2

open OMA.S_mo_404215_c2

namespace CliffordTwists

noncomputable section

variable {n : ℕ} {s : Fin n → Bool} {P : Type} [Group P] (D : PinData s P)

private lemma qNeg (x : V n) : Q s (-x) = Q s x := by
  simp [Q, form]

private lemma basisUnit (s : Fin n → Bool) (i : Fin n) :
    UnitVector s (Pi.basisFun ℝ (Fin n) i) := by
  have eq : Q s (Pi.basisFun ℝ (Fin n) i) = if s i then (-1 : ℝ) else 1 := by
    simp [Q, form, Pi.basisFun_apply, Pi.single_apply]
  unfold UnitVector
  rw [eq]
  cases s i <;> simp

private lemma detOne : det (1 : Ambient n) = 1 := by simp [det]

private lemma detMul (A B : Ambient n) : det (A * B) = det A * det B := by
  simp [det]

private lemma antiDet (n : ℕ) : det (antipode n) = (-1 : ℝ) ^ n := by
  have h : (antipode n).toLinearMap = (-1 : ℝ) • (LinearMap.id : V n →ₗ[ℝ] V n) := by
    apply LinearMap.ext
    intro x
    change -x = (-1 : ℝ) • x
    rw [neg_one_smul]
  rw [det, LinearEquiv.coe_det, h, LinearMap.det_smul, LinearMap.det_id, mul_one]
  rw [Module.finrank_pi, Fintype.card_fin]

private lemma isOrth (g : P) : Orthogonal s (D.π g) :=
  (D.image _).mp ⟨g, rfl⟩

private lemma antiLift (D : PinData s P) : ∃ g : P, D.π g = antipode n := by
  apply MonoidHom.mem_range.mp
  exact (D.image _).mpr (fun x => qNeg x)

private lemma onGenerators (a b : MulAut P)
    (h : ∀ v, UnitVector s v → a (D.vec v) = b (D.vec v)) : a = b := by
  apply MulEquiv.ext
  intro x
  have eq : Set.EqOn (⇑a.toMonoidHom) (⇑b.toMonoidHom)
      {g | ∃ u, UnitVector s u ∧ D.vec u = g} := by
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  have he := MonoidHom.eqOn_closure eq
  rw [D.generators] at he
  exact he (show x ∈ (⊤ : Subgroup P) from trivial)

private def act (g : P) : Ambient n :=
  if det (D.π g) = 1 then D.π g else antipode n * D.π g

private lemma actEq (g : P) (x : V n) : act D g x = det (D.π g) • D.π g x := by
  unfold act
  rcases D.sign g with h | h
  · rw [if_pos h, h, one_smul]
  · rw [if_neg (by rw [h]; norm_num), h, neg_one_smul]
    rfl

private def vectorAction : P →* Ambient n where
  toFun := act D
  map_one' := by rw [act, map_one, if_pos detOne]
  map_mul' a b := by
    apply LinearEquiv.ext
    intro x
    rw [LinearEquiv.mul_apply, actEq, actEq, actEq, map_mul, detMul,
      LinearEquiv.mul_apply, map_smul, mul_smul]

private lemma actOrth (g : P) : Orthogonal s (act D g) := by
  intro x
  rw [actEq]
  rcases D.sign g with h | h
  · rw [h, one_smul]; exact isOrth D g x
  · rw [h, neg_one_smul, qNeg]; exact isOrth D g x

private lemma actKer (g : P) : MulAut.conj g = 1 ↔ act D g = 1 := by
  constructor
  · intro h
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro i
    let e := Pi.basisFun ℝ (Fin n) i
    have hu := basisUnit s i
    have hv : UnitVector s (act D g e) := by
      unfold UnitVector
      rw [actOrth D g e]
      exact hu
    apply D.vector_inj _ _ hv hu
    change D.vec (act D g e) = D.vec e
    rw [actEq, ← D.clifford g e hu, h]
    rfl
  · intro h
    apply onGenerators D
    intro u hu
    rw [D.clifford g u hu, ← actEq, h]
    rfl

private lemma centerConj (g : P) : g ∈ Subgroup.center P ↔ MulAut.conj g = 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    apply MulEquiv.ext
    intro x
    change g * x * g⁻¹ = x
    exact mul_inv_eq_iff_eq_mul.mpr (h x).symm
  · intro h x
    have eq : g * x * g⁻¹ = x := congrArg (fun a : MulAut P => a x) h
    exact (mul_inv_eq_iff_eq_mul.mp eq).symm

private lemma center (g : P) : g ∈ Subgroup.center P ↔
    D.π g = 1 ∨ (Odd n ∧ D.π g = antipode n) := by
  rw [centerConj, actKer D]
  constructor
  · intro h
    rcases D.sign g with hp | hm
    · left
      rwa [act, if_pos hp] at h
    · right
      have ha : D.π g = antipode n := by
        apply LinearEquiv.ext
        intro x
        have e := actEq D g x
        rw [h, hm, neg_one_smul] at e
        change x = -D.π g x at e
        change D.π g x = -x
        exact (neg_neg (D.π g x)).symm.trans (congrArg Neg.neg e.symm)
      refine ⟨?_, ha⟩
      rw [ha, antiDet] at hm
      rcases Nat.even_or_odd n with he | ho
      · rw [he.neg_one_pow] at hm
        norm_num at hm
      · exact ho
  · rintro (h | ⟨ho, h⟩)
    · rw [act, h, if_pos detOne]
    · apply LinearEquiv.ext
      intro x
      rw [actEq, h, antiDet, ho.neg_one_pow, neg_one_smul]
      exact neg_neg x

private lemma actionImage (A : Ambient n) :
    A ∈ (vectorAction D).range ↔ Orthogonal s A ∧ (Odd n → det A = 1) := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨actOrth D g, ?_⟩
    intro ho
    change det (act D g) = 1
    rcases D.sign g with h | h
    · rw [act, if_pos h, h]
    · rw [act, if_neg (by rw [h]; norm_num), detMul, antiDet, ho.neg_one_pow, h]
      norm_num
  · rintro ⟨ha, hodd⟩
    obtain ⟨g, rfl⟩ := (D.image A).mpr ha
    rcases D.sign g with h | h
    · exact ⟨g, show act D g = _ by rw [act, if_pos h]⟩
    · have he : Even n := by
        by_contra hn
        have e := hodd (Nat.not_even_iff_odd.mp hn)
        rw [h] at e
        norm_num at e
      obtain ⟨w, hw⟩ := antiLift D
      refine ⟨w * g, ?_⟩
      apply LinearEquiv.ext
      intro x
      change act D (w * g) x = _
      rw [actEq, map_mul, hw, detMul, antiDet, he.neg_one_pow, h, one_mul, neg_one_smul,
        LinearEquiv.mul_apply]
      exact neg_neg _

private lemma innerGroup (D : PinData s P) :
    ∃ H : Subgroup (Ambient n),
      Nonempty ((MulAut.conj : P →* MulAut P).range ≃* H) ∧
      ∀ A, A ∈ H ↔ Orthogonal s A ∧ (Odd n → det A = 1) := by
  have h : (MulAut.conj : P →* MulAut P).ker = (vectorAction D).ker := by
    apply Subgroup.ext
    exact actKer D
  refine ⟨(vectorAction D).range, ⟨?_⟩, actionImage D⟩
  exact ((QuotientGroup.quotientKerEquivRange (MulAut.conj : P →* MulAut P)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq h)).trans
    (QuotientGroup.quotientKerEquivRange (vectorAction D))

private lemma projectZ : D.π D.z = 1 := (D.kernel _).mpr (.inr rfl)

private lemma zCentral (g : P) : g * D.z = D.z * g :=
  Subgroup.mem_center_iff.mp ((center D D.z).mpr (.inl (projectZ D))) g

private lemma zSquare : D.z * D.z = 1 := by
  have h : D.π (D.z * D.z) = 1 := by rw [map_mul, projectZ, one_mul]
  rcases (D.kernel _).mp h with hz | hz
  · exact hz
  · exact (D.z_ne (mul_left_cancel (hz.trans (mul_one _).symm))).elim

private lemma buildTwist (χ : P → ℝ)
    (mult : ∀ a b, χ (a * b) = χ a * χ b)
    (sign : ∀ a, χ a = 1 ∨ χ a = -1) (hz : χ D.z = 1) :
    ∃ t : MulAut P, Twist D.z χ t := by
  let F : P → P := fun g => if χ g = 1 then g else D.z * g
  have sq : Function.Involutive F := by
    intro g
    by_cases h : χ g = 1
    · simp [F, h]
    · simp [F, h, mult, hz, ← mul_assoc, zSquare D]
  have hom (a b : P) : F (a * b) = F a * F b := by
    unfold F
    rw [mult]
    rcases sign a with ha | ha <;> rcases sign b with hb | hb <;> rw [ha, hb] <;> norm_num
    · rw [← mul_assoc, ← zCentral D a, mul_assoc]
    · rw [mul_assoc]
    · rw [mul_assoc D.z a, ← mul_assoc a, zCentral, mul_assoc D.z, ← mul_assoc D.z D.z,
        zSquare D, one_mul]
  let t : MulAut P := { sq.toPerm with map_mul' := hom }
  refine ⟨t, fun _ => rfl, ?_⟩
  exact MulEquiv.ext sq

private lemma coverTwist {χ : P → ℝ} {t : MulAut P} (ht : Twist D.z χ t) (g : P) :
    D.π (t g) = D.π g := by
  rw [ht.1]
  split
  · rfl
  · rw [map_mul, projectZ, one_mul]

private lemma detInner {t : MulAut P} (ht : Twist D.z (fun g => det (D.π g)) t) :
    (∃ h, MulAut.conj h = t) ↔ Even n := by
  obtain ⟨w, hw⟩ := antiLift D
  constructor
  · rintro ⟨h, he⟩
    by_contra hn
    have ho := Nat.not_even_iff_odd.mp hn
    have hc := (center D w).mpr (.inr ⟨ho, hw⟩)
    have heq : t w = w := by
      rw [← he, MulAut.conj_apply, Subgroup.mem_center_iff.mp hc h, mul_inv_cancel_right]
    simp only [ht.1, hw, antiDet, ho.neg_one_pow] at heq
    rw [if_neg (by norm_num)] at heq
    exact D.z_ne (mul_right_cancel (heq.trans (one_mul w).symm))
  · intro he
    refine ⟨w, onGenerators D _ _ ?_⟩
    intro u hu
    simp only [D.clifford _ _ hu, hw, antiDet, he.neg_one_pow, one_smul, ht.1,
      D.orientation u hu]
    rw [if_neg (by norm_num)]
    exact D.vector_neg _ hu

private lemma formComm (s : Fin n → Bool) (x y : V n) : form s x y = form s y x := by
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma formAdd (s : Fin n → Bool) (x y z : V n) :
    form s (x + y) z = form s x z + form s y z := by
  simp [form, mul_add, add_mul, Finset.sum_add_distrib]

private lemma formSub (s : Fin n → Bool) (x y z : V n) :
    form s (x - y) z = form s x z - form s y z := by
  simp [form, mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma formScale (s : Fin n → Bool) (x y : V n) (a : ℝ) :
    form s (a • x) y = a * form s x y := by
  unfold form
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma formSubR (s : Fin n → Bool) (x y z : V n) :
    form s x (y - z) = form s x y - form s x z := by
  rw [formComm, formSub, formComm s y x, formComm s z x]

private lemma formScaleR (s : Fin n → Bool) (x y : V n) (a : ℝ) :
    form s x (a • y) = a * form s x y := by
  rw [formComm, formScale, formComm s y x]

private lemma mirror (w : V n) (hw : Q s w ≠ 0) :
    ∃ A : Ambient n, Orthogonal s A ∧
      ∀ x, A x = x - (2 * form s x w / Q s w) • w := by
  let H : V n → V n := fun x => x - (2 * form s x w / Q s w) • w
  have rev (x : V n) : form s (H x) w = -form s x w := by
    unfold H
    rw [formSub, formScale, show form s w w = Q s w from rfl]
    field_simp
    ring
  have inv : Function.Involutive H := by
    intro x
    change H x - (2 * form s (H x) w / Q s w) • w = x
    rw [rev, mul_neg, neg_div, neg_smul, sub_neg_eq_add]
    exact sub_add_cancel _ _
  let A : Ambient n :=
    { toFun := H
      invFun := H
      left_inv := inv
      right_inv := inv
      map_add' := by
        intro x y
        unfold H
        rw [formAdd, mul_add, add_div, add_smul]
        exact add_sub_add_comm _ _ _ _
      map_smul' := by
        intro a x
        change H (a • x) = a • H x
        unfold H
        rw [formScale, smul_sub, smul_smul]
        congr 2
        ring }
  refine ⟨A, ?_, fun _ => rfl⟩
  intro x
  change form s (H x) (x - (2 * form s x w / Q s w) • w) = form s x x
  rw [formSubR, formScaleR, rev]
  unfold H
  rw [formSub, formScale, formComm s w x]
  ring

private lemma normDiff (s : Fin n → Bool) (x y : V n) :
    Q s (x - y) = Q s x + Q s y - 2 * form s x y := by
  unfold Q
  rw [formSub, formSubR, formSubR, formComm s y x]
  ring

private lemma moveVector (D : PinData s P) {x y : V n} (he : Q s x = Q s y)
    (hd : Q s (x - y) ≠ 0) : ∃ g : P, D.π g x = y := by
  obtain ⟨A, hA, ha⟩ := mirror (x - y) hd
  obtain ⟨g, hg⟩ := (D.image A).mpr hA
  have h : 2 * form s x (x - y) / Q s (x - y) = 1 := by
    apply (div_eq_one_iff_eq hd).mpr
    rw [formSubR, normDiff, ← he]
    unfold Q
    ring
  exact ⟨g, by rw [hg, ha, h, one_smul, sub_sub_cancel]⟩

private lemma orbit (D : PinData s P) {x y : V n} (hx : UnitVector s x)
    (he : Q s x = Q s y) : ∃ g : P, D.π g x = y := by
  by_cases hd : Q s (x - y) = 0
  · have hd' : Q s (x - -y) ≠ 0 := by
      intro h
      have hm : form s x (-y) = -form s x y := by
        simpa using formScaleR s x y (-1)
      rw [normDiff, qNeg, hm] at h
      rw [normDiff] at hd
      rcases hx with hx | hx <;> linarith
    obtain ⟨g, hg⟩ := moveVector D (he.trans (qNeg y).symm) hd'
    obtain ⟨w, hw⟩ := antiLift D
    refine ⟨w * g, ?_⟩
    rw [map_mul, LinearEquiv.mul_apply, hg, hw]
    exact neg_neg _
  · exact moveVector D he hd

private lemma sameFibre {a b : P} (h : D.π a = D.π b) :
    a = b ∨ a = D.z * b := by
  have eq : D.π (a * b⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  rcases (D.kernel _).mp eq with h' | h'
  · exact .inl (eq_of_mul_inv_eq_one h')
  · exact .inr (mul_inv_eq_iff_eq_mul.mp h')

private lemma fixesZ {f : MulAut P} (hf : ∀ g, D.π (f g) = D.π g) : f D.z = D.z := by
  have h : D.π (f D.z) = 1 := (hf _).trans (projectZ D)
  rcases (D.kernel _).mp h with h' | h'
  · exact (D.z_ne (f.injective (h'.trans (map_one f).symm))).elim
  · exact h'

private lemma commutesConj {f : MulAut P} (hf : ∀ g, D.π (f g) = D.π g)
    (g x : P) : f (MulAut.conj g x) = MulAut.conj g (f x) := by
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv]
  change MulAut.conj (f g) (f x) = _
  rcases sameFibre D (hf g) with h | h
  · rw [h]
  · have hc : MulAut.conj D.z = 1 := (centerConj _).mp ((center D _).mpr (.inl (projectZ D)))
    rw [h, map_mul, hc, one_mul]

private lemma transports {f : MulAut P} (hf : ∀ g, D.π (f g) = D.π g)
    {x y : V n} (hx : UnitVector s x) (hy : UnitVector s y) (he : Q s x = Q s y)
    (fix : f (D.vec x) = D.vec x) : f (D.vec y) = D.vec y := by
  obtain ⟨g, hg⟩ := orbit D hx he
  have eq := commutesConj D hf g (D.vec x)
  rw [fix, D.clifford _ _ hx, hg] at eq
  rcases D.sign g with h | h
  · rwa [h, one_smul] at eq
  · rw [h, neg_one_smul, D.vector_neg y hy, map_mul, fixesZ D hf] at eq
    exact mul_left_cancel eq

private lemma behaviour {f : MulAut P} (hf : ∀ g, D.π (f g) = D.π g) (r : ℝ) :
    (∀ x, UnitVector s x → Q s x = r → f (D.vec x) = D.vec x) ∨
    (∀ x, UnitVector s x → Q s x = r → f (D.vec x) = D.z * D.vec x) := by
  by_cases h : ∃ x, UnitVector s x ∧ Q s x = r ∧ f (D.vec x) = D.vec x
  · obtain ⟨x, hx, he, hfix⟩ := h
    exact .inl fun y hy hy' => transports D hf hx hy (he.trans hy'.symm) hfix
  · exact .inr fun x hx he => (sameFibre D (hf (D.vec x))).resolve_left
      fun e => h ⟨x, hx, he, e⟩

variable {t u : MulAut P}

private lemma detVec (ht : Twist D.z (fun g => det (D.π g)) t)
    {x : V n} (hx : UnitVector s x) : t (D.vec x) = D.z * D.vec x := by
  simp only [ht.1, D.orientation x hx]
  rw [if_neg (by norm_num)]

private lemma spinVec (hu : Twist D.z D.spin u)
    {x : V n} (hx : UnitVector s x) :
    u (D.vec x) = if Q s x = 1 then D.vec x else D.z * D.vec x := by
  rw [hu.1, D.spin_vec x hx]

private lemma allLifts (ht : Twist D.z (fun g => det (D.π g)) t)
    (hu : Twist D.z D.spin u) (f : MulAut P) :
    (∀ g, D.π (f g) = D.π g) ↔ f = 1 ∨ f = t ∨ f = u ∨ f = t * u := by
  constructor
  · intro hf
    rcases behaviour D hf 1 with hpos | hpos <;>
      rcases behaviour D hf (-1) with hneg | hneg
    · left
      apply onGenerators D
      intro x hx
      exact hx.elim (hpos x hx) (hneg x hx)
    · right; right; left
      apply onGenerators D
      intro x hx
      rw [spinVec D hu hx]
      rcases hx with h | h
      · rw [if_pos h]; exact hpos x (.inl h) h
      · rw [if_neg (by rw [h]; norm_num)]; exact hneg x (.inr h) h
    · right; right; right
      apply onGenerators D
      intro x hx
      rw [MulAut.mul_apply, spinVec D hu hx]
      have ht' := detVec D ht hx
      rcases hx with h | h
      · rw [if_pos h, ht']; exact hpos x (.inl h) h
      · rw [if_neg (by rw [h]; norm_num), map_mul, fixesZ D (coverTwist D ht), ht',
          ← mul_assoc, zSquare D, one_mul]
        exact hneg x (.inr h) h
    · right; left
      apply onGenerators D
      intro x hx
      rw [detVec D ht hx]
      exact hx.elim (hpos x hx) (hneg x hx)
  · rintro (rfl | rfl | rfl | rfl) g
    · rfl
    · exact coverTwist D ht g
    · exact coverTwist D hu g
    · exact (coverTwist D ht (u g)).trans (coverTwist D hu g)

private lemma oneSign (ht : Twist D.z (fun g => det (D.π g)) t)
    (hu : Twist D.z D.spin u)
    (same : ∀ x y, UnitVector s x → UnitVector s y → Q s x = Q s y) :
    u = 1 ∨ u = t := by
  by_cases h : ∃ y, UnitVector s y ∧ Q s y = 1
  · obtain ⟨y, hy, he⟩ := h
    left
    apply onGenerators D
    intro x hx
    rw [spinVec D hu hx, if_pos ((same x y hx hy).trans he)]
    rfl
  · right
    apply onGenerators D
    intro x hx
    rw [spinVec D hu hx, if_neg (fun e => h ⟨x, hx, e⟩), detVec D ht hx]

private lemma noMixedEnd {x y : V n} (hx : Q s x = 1) (hy : Q s y = -1)
    (A : V n →ₗ[ℝ] V n) (hpos : ∀ u, Q s u = 1 → A u = u) (hneg : A y = -y) : False := by
  have law (a b : ℝ) :
      Q s (a • x - b • y) = a^2 - b^2 - 2*a*b*form s x y := by
    rw [normDiff]
    unfold Q
    rw [formScale, formScaleR, formScale, formScaleR, formScale, formScaleR]
    change form s x x = 1 at hx
    change form s y y = -1 at hy
    rw [hx, hy]
    ring
  have mix : ∃ a b : ℝ, b ≠ 0 ∧ Q s (a • x - b • y) = 1 := by
    by_cases h : form s x y = 0
    · exact ⟨5/4, 3/4, by norm_num, by rw [law, h]; norm_num⟩
    · refine ⟨1, -2 * form s x y, mul_ne_zero (by norm_num) h, ?_⟩
      rw [law]
      ring
  obtain ⟨a, b, hb, hq⟩ := mix
  have h := hpos _ hq
  rw [map_sub, map_smul, map_smul, hpos x hx, hneg, smul_neg] at h
  have hn : y ≠ 0 := by
    intro he
    rw [he] at hy
    norm_num [Q, form] at hy
  exact smul_ne_zero hb hn (neg_eq_self.mp (sub_right_inj.mp h))

private lemma vectorSign (w : P) {x y : V n} (hx : UnitVector s x) (hy : UnitVector s y)
    (he : MulAut.conj w (D.vec x) = D.vec y) : act D w x = y := by
  refine D.vector_inj _ _ ?_ hy ?_
  · unfold UnitVector
    rw [actOrth D w x]
    exact hx
  · rw [actEq, ← D.clifford _ _ hx, he]

private lemma vectorMinus (w : P) {x : V n} (hx : UnitVector s x)
    (he : MulAut.conj w (D.vec x) = D.z * D.vec x) : act D w x = -x := by
  apply vectorSign D w hx
  · unfold UnitVector
    rw [qNeg]
    exact hx
  · rw [D.vector_neg x hx, he]

private lemma mixedOuter (ht : Twist D.z (fun g => det (D.π g)) t)
    (hu : Twist D.z D.spin u)
    (mixed : ∃ x y, Q s x = 1 ∧ Q s y = -1) :
    (¬ ∃ h, MulAut.conj h = u) ∧ (¬ ∃ h, MulAut.conj h = t * u) := by
  obtain ⟨x, y, hx, hy⟩ := mixed
  have pos (v : V n) (hv : Q s v = 1) : u (D.vec v) = D.vec v := by
    rw [spinVec D hu (.inl hv), if_pos hv]
  have neg : u (D.vec y) = D.z * D.vec y := by
    rw [spinVec D hu (.inr hy), if_neg (by rw [hy]; norm_num)]
  constructor
  · rintro ⟨w, hw⟩
    apply noMixedEnd hx hy (act D w).toLinearMap
    · intro v hv
      exact vectorSign D w (.inl hv) (.inl hv) (by rw [hw, pos v hv])
    · exact vectorMinus D w (.inr hy) (by rw [hw, neg])
  · rintro ⟨w, hw⟩
    apply noMixedEnd hx hy (-(act D w).toLinearMap)
    · intro v hv
      have he : act D w v = -v := by
        apply vectorMinus D w (.inl hv)
        rw [hw, MulAut.mul_apply, pos v hv, detVec D ht (.inl hv)]
      change -(act D w v) = v
      rw [he, neg_neg]
    · have he : act D w y = y := by
        apply vectorSign D w (.inr hy) (.inr hy)
        rw [hw, MulAut.mul_apply, neg, map_mul, fixesZ D (coverTwist D ht),
          detVec D ht (.inr hy), ← mul_assoc, zSquare D, one_mul]
      change -(act D w y) = -y
      rw [he]

private lemma liftInner (ht : Twist D.z (fun g => det (D.π g)) t)
    (hu : Twist D.z D.spin u) (w : P) (f : MulAut P) :
    (∀ g, D.π (f g) = D.π (MulAut.conj w g)) ↔
      f = MulAut.conj w ∨ f = MulAut.conj w * t ∨
      f = MulAut.conj w * u ∨ f = MulAut.conj w * (t * u) := by
  have eq (a b g : P) (h : D.π a = D.π b) :
      D.π (MulAut.conj g a) = D.π (MulAut.conj g b) := by
    rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_mul, map_mul, h]
  constructor
  · intro hf
    have hk (g : P) : D.π (((MulAut.conj w)⁻¹ * f) g) = D.π g := by
      rw [MulAut.mul_apply, ← map_inv, eq _ _ _ (hf g), map_inv, MulAut.inv_apply_self]
    have he := (allLifts D ht hu _).mp hk
    simpa only [inv_mul_eq_iff_eq_mul, mul_one] using he
  · rintro (rfl | rfl | rfl | rfl) g
    · rfl
    · exact eq _ _ _ (coverTwist D ht g)
    · exact eq _ _ _ (coverTwist D hu g)
    · exact eq _ _ _ ((coverTwist D ht (u g)).trans (coverTwist D hu g))

end

end CliffordTwists

open CliffordTwists

theorem OMA.solution : type_of% @OMA.S_mo_404215_c2.main := by
  intro n s P _ D
  have hmul (a b : P) : det (D.π (a * b)) = det (D.π a) * det (D.π b) := by
    rw [map_mul, detMul]
  obtain ⟨t, ht⟩ := buildTwist D (fun g => det (D.π g)) hmul D.sign
    (by rw [projectZ D, detOne])
  obtain ⟨u, hu⟩ := buildTwist D D.spin (map_mul D.spin) D.spin_sign D.spin_z
  exact ⟨center D, innerGroup D, t, u, ht, hu, detInner D ht, liftInner D ht hu,
    oneSign D ht hu, mixedOuter D ht hu⟩

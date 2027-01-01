import OMAStatements.S_mo_140398_c2
import Mathlib

namespace P140398c
open OMA.S_mo_140398_c2

section act
variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ}

lemma val_map (σ : K ≃ₐ[k] K) (a : Coeff K d) (t : K) :
    val (fun i j => σ (a i j)) (σ t) = fun j => σ (val a t j) := by
  funext j; simp [val]

lemma act_cone (σ : K ≃ₐ[k] K) (a : Coeff K d) : act σ (cone a) = cone fun i j => σ (a i j) := by
  ext v
  constructor
  · rintro ⟨w, ⟨t, s, rfl⟩ | ⟨s, rfl⟩, rfl⟩
    · refine Or.inl ⟨σ t, σ s, ?_⟩
      rw [val_map]; funext j; simp
    · exact Or.inr ⟨σ s, by funext j; simp [top]⟩
  · rintro (⟨t, s, rfl⟩ | ⟨s, rfl⟩)
    · refine ⟨σ.symm s • val a (σ.symm t), Or.inl ⟨_, _, rfl⟩, ?_⟩
      have := val_map σ a (σ.symm t)
      rw [AlgEquiv.apply_symm_apply] at this
      rw [this]; funext j; simp
    · exact ⟨σ.symm s • top a, Or.inr ⟨_, rfl⟩, by funext j; simp [top]⟩

lemma good_map (σ : K ≃ₐ[k] K) (a : Coeff K d) (h : Good a) : Good fun i j => σ (a i j) := by
  classical
  obtain ⟨h1, h2, E, hE⟩ := h
  have hz : ∀ v : Fin 3 → K, (fun j => σ (v j)) = 0 → v = 0 := fun v hv => by
    funext j; simpa using congrFun hv j
  have hv : ∀ t, val (fun i j => σ (a i j)) t = fun j => σ (val a (σ.symm t) j) := fun t => by
    rw [← val_map, AlgEquiv.apply_symm_apply]
  refine ⟨fun h => h1 (hz _ h), fun t h => h2 (σ.symm t) (hz _ (by rw [← hv]; exact h)),
    E.image σ, fun t ht u s hts => ?_⟩
  have ht' : σ.symm t ∉ E := fun h => ht (Finset.mem_image.2 ⟨_, h, by simp⟩)
  have := hE _ ht' (σ.symm u) (σ.symm s) (by
    rw [hv, hv] at hts
    funext j
    have h3 := congrArg σ.symm (congrFun hts j)
    simpa using h3)
  exact σ.symm.injective this

lemma act_mem (σ : K ≃ₐ[k] K) {P : Fin (3 * d - 1) → Fin 3 → k} {C : Set (Fin 3 → K)}
    (h : C ∈ curves k K d P) : act σ C ∈ curves k K d P := by
  obtain ⟨⟨a, ha, rfl⟩, hp⟩ := h
  exact ⟨⟨_, good_map σ a ha, act_cone σ a⟩, fun i => ⟨_, hp i, by funext j; simp⟩⟩

lemma act_one (C : Set (Fin 3 → K)) : act (1 : K ≃ₐ[k] K) C = C := by simp [act]

lemma act_mul (σ τ : K ≃ₐ[k] K) (C : Set (Fin 3 → K)) : act (σ * τ) C = act σ (act τ C) := by
  simp [act, Set.image_image]

lemma pow_fix {p : ℕ} (σ : K ≃ₐ[k] K) {x : K} {e e' : ℕ} (h : (σ ^ p ^ e) x = x) (he : e ≤ e') :
    (σ ^ p ^ e') x = x := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add, pow_mul, AlgEquiv.coe_pow]
  exact Function.iterate_fixed h _

lemma part1 (p : ℕ) (hp : p.Prime) (H : ProP k K p) (P : Fin (3 * d - 1) → Fin 3 → k)
    (S : Finset (Set (Fin 3 → K))) (hS : (S : Set (Set (Fin 3 → K))) = curves k K d P) :
    Nat.card {C : S // ∀ σ : K ≃ₐ[k] K, act σ C.1 = C.1} ≡ S.card [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hmem : ∀ C, C ∈ S ↔ C ∈ curves k K d P := fun C => by rw [← hS]; rfl
  letI : MulAction (K ≃ₐ[k] K) S :=
    { smul := fun σ C => ⟨act σ C.1, (hmem _).2 (act_mem σ ((hmem _).1 C.2))⟩
      one_smul := fun C => Subtype.ext (act_one _)
      mul_smul := fun σ τ C => Subtype.ext (act_mul σ τ _) }
  have hsm : ∀ (σ : K ≃ₐ[k] K) (C : S), (σ • C).1 = act σ C.1 := fun _ _ => rfl
  let f := MulAction.toPermHom (K ≃ₐ[k] K) S
  have hP : IsPGroup p f.range := by
    rintro ⟨_, σ, rfl⟩
    have h1 : ∀ C : S, ∃ e : ℕ, ∀ e' ≥ e, act (σ ^ p ^ e') C.1 = C.1 := by
      intro C
      obtain ⟨⟨a, -, ha⟩, -⟩ := (hmem _).1 C.2
      choose e he using fun ij : Fin (d + 1) × Fin 3 => H σ (a ij.1 ij.2)
      obtain ⟨M, hM⟩ := (Set.finite_range e).bddAbove
      refine ⟨M, fun e' h' => ?_⟩
      rw [ha, act_cone]
      congr 1
      funext i j
      exact pow_fix σ (he (i, j)) ((hM ⟨(i, j), rfl⟩).trans h')
    choose e he using h1
    obtain ⟨M, hM⟩ := (Set.finite_range e).bddAbove
    refine ⟨M, Subtype.ext ?_⟩
    show f σ ^ p ^ M = 1
    rw [← map_pow]
    exact Equiv.ext fun C => Subtype.ext (he C M (hM ⟨C, rfl⟩))
  have h := hP.card_modEq_card_fixedPoints S
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  refine Nat.ModEq.trans (congrArg (fun z => z % p) ?_) h.symm
  refine Nat.card_congr (Equiv.subtypeEquivRight fun C => ?_)
  constructor
  · rintro h ⟨_, σ, rfl⟩
    exact Subtype.ext (h σ)
  · intro h σ
    exact congrArg Subtype.val (h ⟨f σ, σ, rfl⟩)

end act

section fields
variable (l p : ℕ) [hl : Fact l.Prime]

lemma per_iff (x : (AlgebraicClosure (ZMod l))) (m : ℕ) : Function.IsPeriodicPt (frobenius (AlgebraicClosure (ZMod l)) l) m x ↔ x ^ l ^ m = x := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_iterateFrobenius, iterateFrobenius_def]

lemma mem_iff (hp : p.Prime) (x : (AlgebraicClosure (ZMod l))) : x ∈ primeTo l p ↔ ∃ m : ℕ, ¬ p ∣ m ∧ x ^ l ^ m = x := by
  have mulr : ∀ {m n : ℕ} {y : (AlgebraicClosure (ZMod l))}, y ^ l ^ m = y → y ^ l ^ (m * n) = y := fun {m n y} h =>
    (per_iff l y _).1 (((per_iff l y m).2 h).mul_const n)
  have mull : ∀ {m n : ℕ} {y : (AlgebraicClosure (ZMod l))}, y ^ l ^ n = y → y ^ l ^ (m * n) = y := fun {m n y} h => by
    rw [mul_comm]; exact mulr h
  have nd : ∀ {m n : ℕ}, ¬ p ∣ m → ¬ p ∣ n → ¬ p ∣ m * n := fun h1 h2 h =>
    (hp.dvd_mul.1 h).elim h1 h2
  constructor
  · intro h
    unfold primeTo at h
    induction h using IntermediateField.adjoin_induction with
    | mem x hx => exact hx
    | algebraMap x => exact ⟨1, hp.one_lt.ne' ∘ Nat.dvd_one.1, by rw [← map_pow, pow_one, ZMod.pow_card]⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm, h1⟩ := hx
      obtain ⟨n, hn, h2⟩ := hy
      exact ⟨m * n, nd hm hn, by rw [add_pow_char_pow, mulr h1, mull h2]⟩
    | inv x _ hx =>
      obtain ⟨m, hm, h1⟩ := hx
      exact ⟨m, hm, by rw [inv_pow, h1]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨m, hm, h1⟩ := hx
      obtain ⟨n, hn, h2⟩ := hy
      exact ⟨m * n, nd hm hn, by rw [mul_pow, mulr h1, mull h2]⟩
  · intro h
    exact IntermediateField.subset_adjoin _ _ h

lemma card_roots (m : ℕ) (hm : m ≠ 0) :
    ∃ T : Finset (AlgebraicClosure (ZMod l)), T.card = l ^ m ∧ ∀ x ∈ T, x ^ l ^ m = x := by
  classical
  have h1 : 1 < l ^ m := Nat.one_lt_pow hm hl.out.one_lt
  have hsep : (Polynomial.X ^ l ^ m - Polynomial.X : Polynomial (AlgebraicClosure (ZMod l))).Separable :=
    galois_poly_separable l _ (dvd_pow_self l hm)
  refine ⟨(Polynomial.X ^ l ^ m - Polynomial.X : Polynomial (AlgebraicClosure (ZMod l))).roots.toFinset, ?_, fun x hx => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, FiniteField.X_pow_card_sub_X_natDegree_eq _ h1]
  · have := (Polynomial.mem_roots'.1 (Multiset.mem_toFinset.1 hx)).2
    simpa [Polynomial.IsRoot, sub_eq_zero] using this

lemma inf (hp : p.Prime) : Infinite (primeTo l p) := by
  by_contra hf
  rw [not_infinite_iff_finite] at hf
  have hfin : ((primeTo l p : Set (AlgebraicClosure (ZMod l)))).Finite := Set.toFinite _
  set c := hfin.toFinset.card
  obtain ⟨T, hT, hr⟩ := card_roots l (p * c + 1) (by omega)
  have hsub : T ⊆ hfin.toFinset := fun x hx => by
    rw [Set.Finite.mem_toFinset]
    refine (mem_iff l p hp x).2 ⟨_, fun h => ?_, hr x hx⟩
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right p c)).1 h))
  have h1 := Finset.card_le_card hsub
  rw [hT] at h1
  have h2 := Nat.lt_pow_self (n := p * c + 1) hl.out.one_lt
  have h3 : c ≤ p * c := Nat.le_mul_of_pos_left _ hp.pos
  omega

lemma notclosed (hp : p.Prime) : ¬ IsAlgClosed (primeTo l p) := by
  classical
  intro hc
  have htop : ∀ x : (AlgebraicClosure (ZMod l)), x ∈ primeTo l p := fun x => by
    haveI : Algebra.IsAlgebraic (primeTo l p) (AlgebraicClosure (ZMod l)) := Algebra.IsAlgebraic.tower_top (K := ZMod l) _
    obtain ⟨y, hy⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := primeTo l p) (K := (AlgebraicClosure (ZMod l))) |>.2 x
    rw [← hy]; exact y.2
  obtain ⟨T, hT, hr⟩ := card_roots l p hp.ne_zero
  have h1 : ∀ x ∈ T, x ^ l = x := fun x hx => by
    obtain ⟨m, hm, h⟩ := (mem_iff l p hp x).1 (htop x)
    have := ((per_iff l x _).2 (hr x hx)).gcd ((per_iff l x _).2 h)
    rw [(Nat.Prime.coprime_iff_not_dvd hp).2 hm] at this
    simpa using (per_iff l x 1).1 this
  have h2 : T ⊆ (Polynomial.X ^ l - Polynomial.X : Polynomial (AlgebraicClosure (ZMod l))).roots.toFinset := fun x hx => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hl.out.one_lt)]
    simp [Polynomial.IsRoot, h1 x hx]
  have h3 := (Finset.card_le_card h2).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ hl.out.one_lt, hT] at h3
  have := Nat.pow_lt_pow_right hl.out.one_lt hp.one_lt
  rw [pow_one] at this
  omega

lemma prop (hp : p.Prime) : ProP (primeTo l p) (AlgebraicClosure (ZMod l)) p := by
  intro σ x
  obtain ⟨n, hn, hx⟩ : ∃ n : ℕ, n ≠ 0 ∧ x ^ l ^ n = x := by
    have hi : IsIntegral (ZMod l) x := Algebra.IsIntegral.isIntegral x
    haveI := IntermediateField.adjoin.finiteDimensional hi
    haveI : Finite (IntermediateField.adjoin (ZMod l) {x}) := Module.finite_of_finite (ZMod l)
    letI := Fintype.ofFinite (IntermediateField.adjoin (ZMod l) {x})
    obtain ⟨n, -, h⟩ := FiniteField.card (IntermediateField.adjoin (ZMod l) {x}) l
    have h2 := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩ :
      IntermediateField.adjoin (ZMod l) {x})
    rw [h] at h2
    exact ⟨n, n.ne_zero, congrArg Subtype.val h2⟩
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨e, ?_⟩
  let φ : (AlgebraicClosure (ZMod l)) →+* (AlgebraicClosure (ZMod l)) := iterateFrobenius (AlgebraicClosure (ZMod l)) l m
  have hφ : ∀ y, φ y = y ^ l ^ m := fun y => iterateFrobenius_def ..
  have hit : ∀ i, φ^[i] x = x ^ l ^ (m * i) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', ih, hφ, ← pow_mul, ← pow_add, mul_add, mul_one]
  have hN : φ^[p ^ e] x = x := by rw [hit, mul_comm, hx]
  let f : ℕ → Polynomial (AlgebraicClosure (ZMod l)) := fun i => Polynomial.X - Polynomial.C (φ^[i] x)
  let g : Polynomial (AlgebraicClosure (ZMod l)) := ∏ i ∈ Finset.range (p ^ e), f i
  have hg : g.map φ = g := by
    have h1 : g.map φ = ∏ i ∈ Finset.range (p ^ e), f (i + 1) := by
      simp only [g, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [f, Function.iterate_succ_apply']
    have h2 : (∏ i ∈ Finset.range (p ^ e), f (i + 1)) * f 0 = g * f (p ^ e) := by
      rw [← Finset.prod_range_succ', Finset.prod_range_succ]
    have h3 : f (p ^ e) = f 0 := by simp [f, hN]
    rw [h3] at h2
    rw [h1]
    exact mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero _) h2
  have hσ : g.map (σ : (AlgebraicClosure (ZMod l)) →+* (AlgebraicClosure (ZMod l))) = g := by
    ext i
    rw [Polynomial.coeff_map]
    have h1 : g.coeff i ∈ primeTo l p := by
      refine (mem_iff l p hp _).2 ⟨m, hm, ?_⟩
      rw [← hφ, ← Polynomial.coeff_map, hg]
    exact σ.commutes ⟨_, h1⟩
  have hroot : g.eval (σ x) = 0 := by
    have h1 : g.eval x = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.2 (pow_pos hp.pos e)) (by simp [f])
    have h2 := Polynomial.eval_map_apply (p := g) (f := (σ : (AlgebraicClosure (ZMod l)) →+* (AlgebraicClosure (ZMod l)))) x
    rw [hσ, h1] at h2
    simpa using h2
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨i, -, hi⟩ := hroot
  have hi' : σ x = φ^[i] x := by simpa [f, sub_eq_zero] using hi
  have hcomm : Function.Commute σ φ := fun y => by rw [hφ, hφ, map_pow]
  have key : ∀ j, (σ ^ j) x = φ^[i * j] x := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, (hcomm.iterate_right _) x, hi', ← Function.iterate_add_apply]
      congr 1
  rw [key, mul_comm, Function.iterate_mul]
  exact Function.iterate_fixed hN i

end fields

end P140398c

open P140398c OMA.S_mo_140398_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_140398_c2.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro k K _ _ _ p hp H d P S hS
    have h := part1 p hp H P S hS
    have e : Nat.card {C : S // ∀ σ : K ≃ₐ[k] K, act σ C.1 = C.1} =
        (S.filter fun C => ∀ σ : K ≃ₐ[k] K, act σ C = C).card := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S)
        (fun C => ∀ σ : K ≃ₐ[k] K, act σ C = C)).trans (Equiv.subtypeEquivRight fun C => ?_))
      rw [Finset.mem_filter]
    rw [e] at h
    convert h
  · intro l p _ hp
    exact ⟨inf l p hp, inferInstance, notclosed l p hp, mem_iff l p hp, prop l p hp⟩

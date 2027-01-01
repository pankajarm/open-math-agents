import OMAStatements.S_arxiv_2412_17320_c2
import Mathlib

namespace W24a
open MvPolynomial OMA.S_arxiv_2412_17320_c2

/-! ### The reverse lexicographic order exists -/

def W (n : ℕ) : Type := V n
instance (n : ℕ) : Fintype (W n) := inferInstanceAs (Fintype (V n))
noncomputable instance (n : ℕ) : LinearOrder (W n) :=
  LinearOrder.lift' (fun p : V n => toLex p.1) (fun _ _ h => Subtype.ext (toLex.injective h))

def Syn (n : ℕ) : Type := V n →₀ ℕ
noncomputable instance (n : ℕ) : AddCommMonoid (Syn n) := inferInstanceAs (AddCommMonoid (V n →₀ ℕ))

noncomputable def key (n : ℕ) (a : V n →₀ ℕ) : ℕ ×ₗ (Lex ((W n)ᵒᵈ → ℕ))ᵒᵈ :=
  toLex (a.degree, OrderDual.toDual (toLex (fun i : (W n)ᵒᵈ => a (OrderDual.ofDual i : W n))))

lemma key_inj (n : ℕ) : Function.Injective (key n) := by
  intro a b h
  have h2 := congrArg Prod.snd (toLex.injective h)
  have h3 := toLex.injective (OrderDual.toDual.injective h2)
  ext i
  exact congrFun h3 (OrderDual.toDual (i : W n))

noncomputable instance (n : ℕ) : LinearOrder (Syn n) := LinearOrder.lift' (key n) (key_inj n)

noncomputable def eS (n : ℕ) : (V n →₀ ℕ) ≃+ Syn n where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma syn_lt (n : ℕ) (a b : V n →₀ ℕ) : eS n a < eS n b ↔
    a.degree < b.degree ∨ (a.degree = b.degree ∧
    ∃ p : V n, b p < a p ∧ ∀ q : V n, toLex p.1 < toLex q.1 → a q = b q) := by
  change key n a < key n b ↔ _
  rw [Prod.Lex.lt_iff]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨i, h1, h2⟩
    exact ⟨OrderDual.ofDual i, h2, fun q hq => (h1 (OrderDual.toDual (q : W n)) hq).symm⟩
  · rintro ⟨p, h1, h2⟩
    exact ⟨OrderDual.toDual (p : W n), fun q hq => (h2 (OrderDual.ofDual q) hq).symm, h1⟩

lemma syn_add_lt (n : ℕ) (a b c : V n →₀ ℕ) (h : eS n a < eS n b) :
    eS n (a + c) < eS n (b + c) := by
  rw [syn_lt] at h ⊢
  simpa only [map_add, add_lt_add_iff_right, add_left_inj, Finsupp.add_apply] using h

instance (n : ℕ) : IsOrderedAddMonoid (Syn n) where
  add_le_add_left a b h c := by
    obtain ⟨a, rfl⟩ := (eS n).surjective a
    obtain ⟨b, rfl⟩ := (eS n).surjective b
    obtain ⟨c, rfl⟩ := (eS n).surjective c
    rw [← map_add, ← map_add]
    rcases h.lt_or_eq with h | h
    · exact (syn_add_lt n a b c h).le
    · rw [(eS n).injective h]

lemma syn_mono (n : ℕ) (a b : V n →₀ ℕ) (h : a ≤ b) : eS n a ≤ eS n b := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  by_cases hc : c = 0
  · subst hc; rw [add_zero]
  · apply le_of_lt
    rw [syn_lt]
    left
    have : 0 < c.degree := Nat.pos_of_ne_zero (by rwa [Ne, Finsupp.degree_eq_zero_iff])
    rw [map_add]; omega

instance (n : ℕ) : WellFoundedLT (Syn n) := by
  have : WellQuasiOrderedLE (Syn n) :=
    Monotone.wellQuasiOrderedLE_of_wellQuasiOrderedLE_of_surjective (f := eS n) (fun a b h => syn_mono n a b h)
      (eS n).surjective
  infer_instance

lemma exists_revLex (n : ℕ) : ∃ m : MonomialOrder.{0, 0} (V n), IsRevLex m :=
  ⟨{ syn := Syn n
     toSyn := eS n
     toSyn_monotone := fun a b h => syn_mono n a b h }, fun a b => syn_lt n a b⟩

/-! ### Ranks -/
section ranks
variable {K : Type} [Field K]

lemma rk_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    rk M i j = 0 ↔ ∀ a ≤ i, ∀ b ≤ j, M a b = 0 := by
  unfold rk
  constructor
  · intro h a ha b hb
    rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at h
    have : (M.submatrix (fun a : Set.Iic i => (a : Fin n)) (fun b : Set.Iic j => (b : Fin n))).col ⟨b, hb⟩
        ∈ (⊥ : Submodule K _) := h ▸ Submodule.subset_span ⟨_, rfl⟩
    exact congrFun ((Submodule.mem_bot K).1 this) ⟨a, ha⟩
  · intro h
    have : M.submatrix (fun a : Set.Iic i => (a : Fin n)) (fun b : Set.Iic j => (b : Fin n)) = 0 := by
      ext a b; exact h a a.2 b b.2
    rw [this, Matrix.rank_zero]

lemma rk_le_left {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) : rk M i j ≤ i + 1 := by
  refine (Matrix.rank_le_card_height _).trans ?_
  simp

lemma rk_le_right {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) : rk M i j ≤ j + 1 := by
  refine (Matrix.rank_le_card_width _).trans ?_
  simp

lemma rank_lt_of_det (M : Matrix (Fin 2) (Fin 2) K) : M.rank ≤ 1 ↔ M.det = 0 := by
  constructor
  · intro h
    by_contra hd
    rw [Matrix.rank_of_det_ne_zero hd] at h
    simp at h
  · intro hd
    by_contra h
    have h2 : M.rank = 2 := le_antisymm (by simpa using M.rank_le_card_width) (by omega)
    have : LinearIndependent K M.col := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_cols, h2]; rfl
    rw [Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hd] at this
    simp at this

def eIic : Set.Iic (1 : Fin 2) ≃ Fin 2 where
  toFun a := a
  invFun a := ⟨a, Fin.le_last a⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma rk_one_one (M : Matrix (Fin 2) (Fin 2) K) : rk M 1 1 = M.rank :=
  Matrix.rank_submatrix M eIic eIic

end ranks

/-! ### The ideals for `n = 2` -/
section ideals
variable {K : Type} [Field K]

abbrev p0 : V 2 := ⟨(0, 0), le_refl _⟩
abbrev p1 : V 2 := ⟨(1, 0), by decide⟩
abbrev p2 : V 2 := ⟨(1, 1), le_refl _⟩

lemma V2_cases (p : V 2) : p = p0 ∨ p = p1 ∨ p = p2 := by revert p; decide

abbrev R (K : Type) [Field K] := MvPolynomial (V 2) K

lemma colex_lt {m : MonomialOrder.{0, 0} (V 2)} (hm : IsRevLex m) :
    m.toSyn (Finsupp.single p0 1 + Finsupp.single p2 1) < m.toSyn (Finsupp.single p1 2) := by
  rw [hm]
  refine Or.inr ⟨by simp, p2, ?_, ?_⟩
  · simp
  · intro q hq
    rcases V2_cases q with rfl | rfl | rfl
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
    · exact absurd hq (lt_irrefl _)

noncomputable def dt (K : Type) [Field K] : R K := X p1 ^ 2 - X p0 * X p2

lemma dt_eq : dt K = monomial (Finsupp.single p1 2) 1 - monomial (Finsupp.single p0 1 + Finsupp.single p2 1) 1 := by
  rw [dt, X_pow_eq_monomial, X, X, monomial_mul, one_mul]

lemma deg_dt {m : MonomialOrder.{0, 0} (V 2)} (hm : IsRevLex m) : m.degree (dt K) = Finsupp.single p1 2 := by
  classical
  have h1 : m.degree (monomial (Finsupp.single p1 2) (1 : K)) = Finsupp.single p1 2 := by
    rw [MonomialOrder.degree_monomial, if_neg one_ne_zero]
  rw [dt_eq, MonomialOrder.degree_sub_of_lt, h1]
  rw [h1, MonomialOrder.degree_monomial, if_neg one_ne_zero]
  exact colex_lt hm

lemma dt_ne_zero : dt K ≠ 0 := by
  intro h
  have := congrArg (eval (fun p : V 2 => if p = p1 then (1 : K) else 0)) h
  simp [dt] at this

/-- The parametrisation `(s, t) ↦ (s², st, t²)`. -/
noncomputable def ph (K : Type) [Field K] : R K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval (fun p : V 2 => if p = p0 then X 0 ^ 2 else if p = p1 then X 0 * X 1 else X 1 ^ 2)

lemma ph0 : ph K (X p0) = X 0 ^ 2 := by simp [ph]
lemma ph1 : ph K (X p1) = X 0 * X 1 := by
  rw [ph, aeval_X, if_neg (by decide), if_pos rfl]
lemma ph2 : ph K (X p2) = X 1 ^ 2 := by
  rw [ph, aeval_X, if_neg (by decide), if_neg (by decide)]

lemma ph_dt : ph K (dt K) = 0 := by
  rw [dt, map_sub, map_pow, map_mul, ph0, ph1, ph2]; ring

noncomputable def E (d : V 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (2 * d p0 + d p1) + Finsupp.single 1 (d p1 + 2 * d p2)

lemma univV2 : (Finset.univ : Finset (V 2)) = {p0, p1, p2} := by decide

lemma ph_monomial (d : V 2 →₀ ℕ) (c : K) : ph K (monomial d c) = monomial (E d) c := by
  rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), univV2, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [map_mul, map_pow, ph0, ph1, ph2]
  rw [E, show monomial (Finsupp.single (0 : Fin 2) (2 * d p0 + d p1) + Finsupp.single 1 (d p1 + 2 * d p2)) c
    = C c * (X 0 ^ (2 * d p0 + d p1) * X 1 ^ (d p1 + 2 * d p2)) by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, C_mul_monomial]; simp]
  have : ph K (C c) = C c := by rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
  rw [this]; ring

lemma E_inj {d e : V 2 →₀ ℕ} (hd : d p1 ≤ 1) (he : e p1 ≤ 1) (h : E d = E e) : d = e := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp [E] at h0 h1
  ext p
  rcases V2_cases p with rfl | rfl | rfl <;> omega

lemma red_zero (r : R K) (hr : ∀ d ∈ r.support, d p1 ≤ 1) (h : ph K r = 0) : r = 0 := by
  classical
  by_contra hne
  obtain ⟨d, hd⟩ := Finset.nonempty_of_ne_empty (fun h => hne (support_eq_empty.1 h))
  have h1 := congrArg (coeff (E d)) h
  rw [r.as_sum, map_sum, coeff_sum, Finset.sum_eq_single d] at h1
  · rw [ph_monomial, coeff_monomial, if_pos rfl, coeff_zero] at h1
    exact (mem_support_iff.1 hd) h1
  · intro e he hne'
    rw [ph_monomial, coeff_monomial, if_neg]
    exact fun h => hne' (E_inj (hr e he) (hr d hd) h)
  · exact fun h => absurd hd h

lemma ker_dvd {m : MonomialOrder.{0, 0} (V 2)} (hm : IsRevLex m) (f : R K) (h : ph K f = 0) : ∃ g, f = g * dt K := by
  obtain ⟨g, r, h1, -, h2⟩ := MonomialOrder.div_single (m := m) (b := dt K)
    (isUnit_iff_ne_zero.2 (by rw [Ne, MonomialOrder.leadingCoeff_eq_zero_iff]; exact dt_ne_zero)) f
  refine ⟨g, ?_⟩
  rw [h1, map_add, map_mul, ph_dt, mul_zero, zero_add] at h
  rw [red_zero r ?_ h, add_zero] at h1
  · exact h1
  · intro d hd
    have := h2 d hd
    rw [deg_dt hm] at this
    by_contra hc
    exact this (Finsupp.single_le_iff.2 (by omega))

noncomputable def I1 (K : Type) [Field K] : Ideal (R K) := RingHom.ker (ph K)

lemma mem_I1 {f : R K} : f ∈ I1 K ↔ ph K f = 0 := RingHom.mem_ker

noncomputable def mon (K : Type) [Field K] (S : Set (V 2 →₀ ℕ)) : Ideal (R K) :=
  Ideal.span ((fun s => monomial s (1 : K)) '' S)

lemma mem_mon {S : Set (V 2 →₀ ℕ)} {f : R K} : f ∈ mon K S ↔ ∀ d ∈ f.support, ∃ s ∈ S, s ≤ d :=
  mem_ideal_span_monomial_image

lemma monomial_mem {S : Set (V 2 →₀ ℕ)} {d : V 2 →₀ ℕ} : monomial d (1 : K) ∈ mon K S ↔ ∃ s ∈ S, s ≤ d := by
  classical
  rw [mem_mon, support_monomial, if_neg one_ne_zero]; simp

lemma init_mon (m : MonomialOrder.{0, 0} (V 2)) (S : Set (V 2 →₀ ℕ)) : initIdeal m (mon K S) = mon K S := by
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨f, hf, h0, rfl⟩
    exact monomial_mem.2 (mem_mon.1 hf _ (MonomialOrder.degree_mem_support h0))
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    refine Ideal.subset_span ⟨monomial s 1, monomial_mem.2 ⟨s, hs, le_rfl⟩, by simp, ?_⟩
    classical
    rw [init, MonomialOrder.degree_monomial, if_neg one_ne_zero]

lemma init_I1 {m : MonomialOrder.{0, 0} (V 2)} (hm : IsRevLex m) :
    initIdeal m (I1 K) = mon K {Finsupp.single p1 2} := by
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨f, hf, h0, rfl⟩
    obtain ⟨g, rfl⟩ := ker_dvd hm f (mem_I1.1 hf)
    refine monomial_mem.2 ⟨_, rfl, ?_⟩
    rw [MonomialOrder.degree_mul (left_ne_zero_of_mul h0) dt_ne_zero, deg_dt hm]
    exact le_add_self
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact Ideal.subset_span ⟨dt K, mem_I1.2 ph_dt, dt_ne_zero, by rw [init, deg_dt hm]⟩

lemma mon_ne_top {S : Set (V 2 →₀ ℕ)} (h : (0 : V 2 →₀ ℕ) ∉ S) : mon K S ≠ ⊤ := by
  intro ht
  have : monomial (0 : V 2 →₀ ℕ) (1 : K) ∈ mon K S := ht ▸ Submodule.mem_top
  obtain ⟨s, hs, h0⟩ := monomial_mem.1 this
  exact h (by rwa [nonpos_iff_eq_zero.1 h0] at hs)

lemma I1_ne_top : I1 K ≠ ⊤ := RingHom.ker_ne_top _

/-- The ideal generated by the coordinates in `S`. -/
noncomputable def co (K : Type) [Field K] (S : Set (V 2)) : Ideal (R K) := mon K ((fun p => Finsupp.single p 1) '' S)

lemma co_eq (S : Set (V 2)) : co K S = Ideal.span (X '' S) := by
  rw [co, mon, Set.image_image]; rfl

lemma X_mem_co {S : Set (V 2)} {p : V 2} (h : p ∈ S) : (X p : R K) ∈ co K S := by
  rw [co_eq]; exact Ideal.subset_span ⟨p, h, rfl⟩

lemma co_vanish [Infinite K] (S : Set (V 2)) (Z : Set (V 2 → K)) (hZ : ∀ x, x ∈ Z ↔ ∀ p ∈ S, x p = 0) :
    vanishingIdeal K Z = co K S := by
  classical
  apply le_antisymm
  · intro f hf
    rw [mem_vanishingIdeal_iff] at hf
    let g : V 2 → R K := fun p => if p ∈ S then 0 else X p
    have h1 : aeval g f = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_zero]
      have := hf (fun p => if p ∈ S then 0 else x p) ((hZ _).2 fun p hp => if_pos hp)
      rw [← this]
      change ((aeval x : R K →ₐ[K] K).comp (aeval g)) f = _
      congr 1
      ext p
      by_cases hp : p ∈ S <;> simp [g, hp]
    have h2 : (Ideal.Quotient.mkₐ K (co K S)).comp (aeval g) = Ideal.Quotient.mkₐ K (co K S) := by
      ext p
      by_cases hp : p ∈ S
      · have : Ideal.Quotient.mk (co K S) (X p) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (X_mem_co hp)
        simp [g, hp, this]
      · simp [g, hp]
    have h3 := DFunLike.congr_fun h2 f
    rw [AlgHom.comp_apply, h1, map_zero] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.1 h3.symm
  · rw [co_eq, Ideal.span_le]
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
    intro x hx
    rw [aeval_X]; exact (hZ x).1 hx p hp

lemma I1_vanish [Infinite K] {m : MonomialOrder.{0, 0} (V 2)} (hm : IsRevLex m) (Z : Set (V 2 → K))
    (hZ : ∀ x, x ∈ Z ↔ x p1 ^ 2 = x p0 * x p2) : vanishingIdeal K Z = I1 K := by
  ext f
  rw [mem_vanishingIdeal_iff, mem_I1]
  constructor
  · intro hf
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    have := hf (fun p => if p = p0 then x 0 ^ 2 else if p = p1 then x 0 * x 1 else x 1 ^ 2) ((hZ _).2 (by
      rw [if_neg (by decide), if_pos rfl, if_pos rfl, if_neg (by decide), if_neg (by decide)]; ring))
    rw [← this]
    change ((aeval x : MvPolynomial (Fin 2) K →ₐ[K] K).comp (ph K)) f = _
    congr 1
    ext p
    rcases V2_cases p with rfl | rfl | rfl
    · simp [ph0]
    · rw [AlgHom.comp_apply, ph1, aeval_X, if_neg (by decide), if_pos rfl]; simp
    · rw [AlgHom.comp_apply, ph2, aeval_X, if_neg (by decide), if_neg (by decide)]; simp
  · intro h x hx
    obtain ⟨g, rfl⟩ := ker_dvd hm f h
    rw [map_mul, dt, map_sub, map_pow, map_mul, aeval_X, aeval_X, aeval_X, (hZ x).1 hx, sub_self, mul_zero]

end ideals

/-! ### The varieties and the ideals `J_w` for `n = 2` -/
section schubert
variable {K : Type} [Field K]

lemma sym00 {A : Type} (x : V 2 → A) : symMat x 0 0 = x p0 := rfl
lemma sym01 {A : Type} (x : V 2 → A) : symMat x 0 1 = x p1 := rfl
lemma sym10 {A : Type} (x : V 2 → A) : symMat x 1 0 = x p1 := rfl
lemma sym11 {A : Type} (x : V 2 → A) : symMat x 1 1 = x p2 := rfl

lemma fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by omega

lemma mem_MSV (w : Matrix (Fin 2) (Fin 2) K) (x : V 2 → K) : x ∈ MSV w ↔
    (∀ i j, rk w i j = 0 → rk (symMat x) i j = 0) ∧ (rk w 1 1 ≤ 1 → (symMat x).det = 0) := by
  constructor
  · intro h
    exact ⟨fun i j h0 => Nat.le_zero.1 (h0 ▸ h i j),
      fun h1 => (rank_lt_of_det _).1 (rk_one_one (symMat x) ▸ (h 1 1).trans h1)⟩
  · rintro ⟨h1, h2⟩ i j
    by_cases h0 : rk w i j = 0
    · rw [h1 i j h0]; exact Nat.zero_le _
    have hl := rk_le_left (symMat x) i j
    have hr := rk_le_right (symMat x) i j
    rcases fin2 i with rfl | rfl
    · simp at hl; omega
    rcases fin2 j with rfl | rfl
    · simp at hr; omega
    by_cases h3 : rk w 1 1 ≤ 1
    · have := (rank_lt_of_det _).2 (h2 h3)
      rw [← rk_one_one] at this; omega
    · simp at hl; omega

lemma emb_bound {k : ℕ} (r : Fin k ↪o Fin 2) (i : Fin 2) (h : ∀ a, r a ≤ i) : k ≤ i + 1 := by
  have : Fintype.card (Fin k) ≤ Fintype.card (Set.Iic i) :=
    Fintype.card_le_of_injective (fun a => (⟨r a, h a⟩ : Set.Iic i))
      (fun a b hab => r.injective (congrArg Subtype.val hab))
  rw [Fintype.card_fin] at this
  exact this.trans (by simp)

lemma gen_iff (i j : Fin 2) (ρ : ℕ) (p : R K) :
    (∃ (r c : Fin (1 + ρ) ↪o Fin 2), (∀ k, r k ≤ i) ∧ (∀ k, c k ≤ j) ∧
      p = ∏ k, symMat (X : V 2 → R K) (r k) (c (Fin.rev k))) ↔
    (ρ = 0 ∧ ∃ a ≤ i, ∃ b ≤ j, p = symMat (X : V 2 → R K) a b) ∨ (ρ = 1 ∧ i = 1 ∧ j = 1 ∧ p = X p1 ^ 2) := by
  constructor
  · rintro ⟨r, c, hr, hc, rfl⟩
    have h1 := emb_bound r i hr
    have h2 := emb_bound c j hc
    obtain rfl | rfl : ρ = 0 ∨ ρ = 1 := by omega
    · exact Or.inl ⟨rfl, r 0, hr 0, c 0, hc 0, by simp⟩
    · refine Or.inr ⟨rfl, by omega, by omega, ?_⟩
      have hr1 : r 0 < r 1 := r.strictMono (by decide)
      have hc1 : c 0 < c 1 := c.strictMono (by decide)
      have e1 : r 0 = 0 := by omega
      have e2 : r 1 = 1 := by omega
      have e3 : c 0 = 0 := by omega
      have e4 : c 1 = 1 := by omega
      have := Fin.prod_univ_two (fun k : Fin 2 => symMat (X : V 2 → R K) (r k) (c (Fin.rev k)))
      refine this.trans ?_
      rw [show Fin.rev (0 : Fin 2) = 1 from rfl, show Fin.rev (1 : Fin 2) = 0 from rfl, e1, e2, e3, e4,
        sym01, sym10, sq]
  · rintro (⟨rfl, a, ha, b, hb, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · exact ⟨OrderEmbedding.ofStrictMono (fun _ : Fin (1 + 0) => a) (fun x y h => absurd h (by omega)),
        OrderEmbedding.ofStrictMono (fun _ : Fin (1 + 0) => b) (fun x y h => absurd h (by omega)), fun _ => ha, fun _ => hb, by simp; rfl⟩
    · refine ⟨(OrderIso.refl (Fin 2)).toOrderEmbedding, (OrderIso.refl (Fin 2)).toOrderEmbedding,
        fun k => Fin.le_last _, fun k => Fin.le_last _, ?_⟩
      have := Fin.prod_univ_two (fun k : Fin 2 => symMat (X : V 2 → R K) k (Fin.rev k))
      refine Eq.trans ?_ this.symm
      rw [show Fin.rev (0 : Fin 2) = 1 from rfl, show Fin.rev (1 : Fin 2) = 0 from rfl, sym01, sym10, sq]

lemma J_eq (w : Matrix (Fin 2) (Fin 2) K) : J w = Ideal.span {p : R K |
    (∃ i j, rk w i j = 0 ∧ ∃ a ≤ i, ∃ b ≤ j, p = symMat (X : V 2 → R K) a b) ∨ (rk w 1 1 = 1 ∧ p = X p1 ^ 2)} := by
  unfold J
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, gen_iff]
  constructor
  · rintro ⟨i, j, h | ⟨h, rfl, rfl, hp⟩⟩
    · exact Or.inl ⟨i, j, h⟩
    · exact Or.inr ⟨h, hp⟩
  · rintro (⟨i, j, h⟩ | ⟨h, hp⟩)
    · exact ⟨i, j, Or.inl h⟩
    · exact ⟨1, 1, Or.inr ⟨h, rfl, rfl, hp⟩⟩

lemma sq_mem {S : Set (V 2)} (h : p1 ∈ S) : (X p1 ^ 2 : R K) ∈ co K S :=
  Ideal.pow_mem_of_mem _ (X_mem_co h) 2 (by norm_num)

/-- When the rank conditions of `w` are the vanishing of the coordinates in `S`. -/
lemma pair_co [Infinite K] (w : Matrix (Fin 2) (Fin 2) K) (S : Set (V 2))
    (h1 : ∀ i j, rk w i j = 0 → ∀ a ≤ i, ∀ b ≤ j, (⟨(max a b, min a b), min_le_max⟩ : V 2) ∈ S)
    (h2 : ∀ p ∈ S, ∃ i j, rk w i j = 0 ∧ ∃ a ≤ i, ∃ b ≤ j, p = ⟨(max a b, min a b), min_le_max⟩)
    (h3 : rk w 1 1 ≤ 1 → p0 ∈ S ∧ p1 ∈ S) :
    (vanishingIdeal K (MSV w), J w) = (co K S, co K S) := by
  refine Prod.ext (co_vanish S _ fun x => ?_) ?_
  · rw [mem_MSV]
    constructor
    · rintro ⟨h, -⟩ p hp
      obtain ⟨i, j, h0, a, ha, b, hb, rfl⟩ := h2 p hp
      exact (rk_zero_iff _ _ _).1 (h i j h0) a ha b hb
    · intro h
      refine ⟨fun i j h0 => (rk_zero_iff _ _ _).2 fun a ha b hb => h _ (h1 i j h0 a ha b hb), fun hr => ?_⟩
      rw [Matrix.det_fin_two, sym00, sym01, sym10, h _ (h3 hr).1, h _ (h3 hr).2]; ring
  · change J w = co K S
    rw [J_eq]
    apply le_antisymm
    · refine Ideal.span_le.2 ?_
      rintro p (⟨i, j, h0, a, ha, b, hb, rfl⟩ | ⟨hr, rfl⟩)
      · exact X_mem_co (h1 i j h0 a ha b hb)
      · exact sq_mem (h3 hr.le).2
    · rw [co_eq, Ideal.span_le]
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨i, j, h0, a, ha, b, hb, rfl⟩ := h2 p hp
      exact Ideal.subset_span (Or.inl ⟨i, j, h0, a, ha, b, hb, rfl⟩)

noncomputable def J1 (K : Type) [Field K] : Ideal (R K) := mon K {Finsupp.single p1 2}

lemma J1_eq : J1 K = Ideal.span {X p1 ^ 2} := by
  rw [J1, mon, Set.image_singleton, X_pow_eq_monomial]

lemma pair_det [Infinite K] {m : MonomialOrder.{0, 0} (V 2)} (hm : IsRevLex m) (w : Matrix (Fin 2) (Fin 2) K)
    (h0 : w 0 0 ≠ 0) (hd : w.det = 0) : (vanishingIdeal K (MSV w), J w) = (I1 K, J1 K) := by
  have hz : ∀ i j, rk w i j ≠ 0 := fun i j h => h0 ((rk_zero_iff _ _ _).1 h 0 (Fin.zero_le _) 0 (Fin.zero_le _))
  have h1 : rk w 1 1 ≤ 1 := by rw [rk_one_one]; exact (rank_lt_of_det w).2 hd
  have h2 : rk w 1 1 = 1 := by have := hz 1 1; omega
  refine Prod.ext (I1_vanish hm _ fun x => ?_) ?_
  · rw [mem_MSV, Matrix.det_fin_two, sym00, sym01, sym10, sym11]
    constructor
    · rintro ⟨-, h⟩
      linear_combination -(h h1)
    · intro h
      exact ⟨fun i j h => absurd h (hz i j), fun _ => by linear_combination -h⟩
  · change J w = J1 K
    rw [J_eq, J1_eq]
    congr 1
    ext p
    constructor
    · rintro (⟨i, j, h, -⟩ | ⟨-, h⟩)
      · exact absurd h (hz i j)
      · exact h
    · intro h
      exact Or.inr ⟨h2, h⟩

lemma pairs_cases [Infinite K] {m : MonomialOrder.{0, 0} (V 2)} (hm : IsRevLex m) (w : Matrix (Fin 2) (Fin 2) K)
    (hw : w.IsSymm) : (vanishingIdeal K (MSV w), J w) = (I1 K, J1 K) ∨
      ∃ S ∈ ({∅, {p0}, {p0, p1}, Set.univ} : Set (Set (V 2))),
        (vanishingIdeal K (MSV w), J w) = (co K S, co K S) := by
  have hs : w 1 0 = w 0 1 := hw.apply 0 1
  have hr2 : rk w 1 1 ≤ 1 ↔ w.det = 0 := by rw [rk_one_one]; exact rank_lt_of_det w
  rw [Matrix.det_fin_two, hs] at hr2
  by_cases h0 : w 0 0 = 0
  · right
    by_cases h1 : w 0 1 = 0
    · by_cases h2 : w 1 1 = 0
      · refine ⟨Set.univ, by simp, pair_co w _ (fun _ _ _ _ _ _ _ => trivial) ?_ fun _ => ⟨trivial, trivial⟩⟩
        have : rk w 1 1 = 0 := (rk_zero_iff _ _ _).2 fun a _ b _ => by
          rcases fin2 a with rfl | rfl <;> rcases fin2 b with rfl | rfl <;> simp [*]
        rintro ⟨⟨a, b⟩, hab⟩ -
        refine ⟨1, 1, this, a, Fin.le_last _, b, Fin.le_last _, ?_⟩
        have hab' : b ≤ a := hab
        simp [hab']
      · have h01 : rk w 0 1 = 0 := (rk_zero_iff _ _ _).2 fun a ha b _ => by
          obtain rfl : a = 0 := by omega
          rcases fin2 b with rfl | rfl <;> simp [*]
        refine ⟨{p0, p1}, by simp, pair_co w _ ?_ ?_ fun _ => ⟨by simp, by simp⟩⟩
        · intro i j h a ha b hb
          have h3 : w a b = 0 := (rk_zero_iff _ _ _).1 h a ha b hb
          rcases fin2 a with rfl | rfl <;> rcases fin2 b with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact absurd h3 h2
        · rintro p (rfl | rfl)
          · exact ⟨0, 1, h01, 0, le_rfl, 0, Fin.zero_le _, rfl⟩
          · exact ⟨0, 1, h01, 0, le_rfl, 1, le_rfl, rfl⟩
    · have h00 : rk w 0 0 = 0 := (rk_zero_iff _ _ _).2 fun a ha b hb => by
        obtain rfl : a = 0 := by omega
        obtain rfl : b = 0 := by omega
        exact h0
      refine ⟨{p0}, by simp, pair_co w _ ?_ ?_ fun h => ?_⟩
      · intro i j h a ha b hb
        have h3 := (rk_zero_iff _ _ _).1 h
        rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl
        · obtain rfl : a = 0 := by omega
          obtain rfl : b = 0 := by omega
          rfl
        · exact absurd (h3 0 (by decide) 1 (by decide)) h1
        · exact absurd (hs ▸ h3 1 (by decide) 0 (by decide)) h1
        · exact absurd (h3 0 (by decide) 1 (by decide)) h1
      · rintro p rfl
        exact ⟨0, 0, h00, 0, le_rfl, 0, le_rfl, rfl⟩
      · have := hr2.1 h
        rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_self_eq_zero] at this
        exact absurd this h1
  · by_cases hd : w.det = 0
    · exact Or.inl (pair_det hm w h0 hd)
    · refine Or.inr ⟨∅, by simp, pair_co w _ ?_ (by simp) fun h => ?_⟩
      · intro i j h
        exact absurd ((rk_zero_iff _ _ _).1 h 0 (Fin.zero_le _) 0 (Fin.zero_le _)) h0
      · rw [Matrix.det_fin_two, hs] at hd
        exact absurd (hr2.1 h) hd

/-! ### The transition system -/

noncomputable def I6 (K : Type) [Field K] : Ideal (R K) := mon K {Finsupp.single p0 1, Finsupp.single p1 2}

def TT (K : Type) [Field K] : Set (Ideal (R K) × Ideal (R K)) :=
  {(I1 K, J1 K), (I6 K, I6 K), (co K ∅, co K ∅), (co K {p0}, co K {p0}), (co K {p0, p1}, co K {p0, p1}),
    (co K Set.univ, co K Set.univ)}

lemma co_ne_top (S : Set (V 2)) : co K S ≠ ⊤ := mon_ne_top (by
  rintro ⟨p, -, h⟩
  simp at h)

lemma J1_ne_top : J1 K ≠ ⊤ := mon_ne_top (by
  intro h
  rw [Set.mem_singleton_iff] at h
  exact absurd (DFunLike.congr_fun h p1) (by simp))

lemma I6_ne_top : I6 K ≠ ⊤ := mon_ne_top (by
  rintro (h | h)
  · exact absurd (DFunLike.congr_fun h p0) (by simp)
  · exact absurd (DFunLike.congr_fun h p1) (by simp))

lemma TT_cases {P : Ideal (R K) × Ideal (R K)} (h : P ∈ TT K) :
    P = (I1 K, J1 K) ∨ ∃ S, P = (mon K S, mon K S) ∧ mon K S ≠ ⊤ := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl, I6_ne_top⟩
  all_goals exact Or.inr ⟨_, rfl, co_ne_top _⟩

lemma X0_not_mem : (X p0 : R K) ∉ I1 K := by
  rw [mem_I1, ph0]; exact pow_ne_zero _ (X_ne_zero _)

lemma dt_mem_I6 : dt K ∈ I6 K := by
  have h1 : (X p0 : R K) ∈ I6 K := monomial_mem.2 ⟨_, Or.inl rfl, le_rfl⟩
  have h2 : (X p1 ^ 2 : R K) ∈ I6 K := by
    rw [X_pow_eq_monomial]; exact monomial_mem.2 ⟨_, Or.inr rfl, le_rfl⟩
  exact sub_mem h2 (Ideal.mul_mem_right _ _ h1)

lemma init_X0 (m : MonomialOrder.{0, 0} (V 2)) : init m (X p0 : R K) = X p0 := by
  rw [init, MonomialOrder.degree_X]; rfl

lemma TT_system {m : MonomialOrder.{0, 0} (V 2)} (hm : IsRevLex m) : IsTransitionSystem m (TT K) := by
  have hin : ∀ P ∈ TT K, P.2 = initIdeal m P.1 := by
    intro P hP
    rcases TT_cases hP with rfl | ⟨S, rfl, -⟩
    · exact (init_I1 hm).symm
    · exact (init_mon m S).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P hP
    rcases TT_cases hP with rfl | ⟨S, rfl, h⟩
    · exact ⟨I1_ne_top, J1_ne_top⟩
    · exact ⟨h, h⟩
  · intro P hP
    refine ⟨?_, (hin P hP).le, fun _ => hin P hP⟩
    rcases TT_cases hP with rfl | ⟨S, rfl, h⟩
    · exact ⟨_, rfl⟩
    · exact ⟨S, rfl⟩
  · intro P hP Q hQ h
    rw [hin P hP, hin Q hQ, h]
  · intro P hP _ hne
    rcases TT_cases hP with rfl | ⟨S, rfl, h⟩
    swap
    · exact absurd rfl hne
    refine ⟨X p0, {(I6 K, I6 K)}, ?_, X0_not_mem, Finset.singleton_nonempty _, ?_, ?_, ?_, ?_⟩
    · intro c h
      have h1 := congrArg (eval (0 : V 2 → K)) h
      have h2 := congrArg (eval (1 : V 2 → K)) h
      simp at h1 h2
      exact one_ne_zero (h2.trans h1.symm)
    · rw [Finset.coe_singleton, Set.singleton_subset_iff]
      exact Or.inr (Or.inl rfl)
    · rw [Finset.iInf_singleton]
      refine sup_le ?_ ?_
      · intro f hf
        obtain ⟨g, rfl⟩ := ker_dvd hm f (mem_I1.1 hf)
        exact Ideal.mul_mem_left _ _ dt_mem_I6
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        exact monomial_mem.2 ⟨_, Or.inl rfl, le_rfl⟩
    · rw [Finset.iInf_singleton, init_X0]
      change J1 K ⊔ _ = I6 K
      rw [J1_eq, I6, mon, Set.image_pair, ← Ideal.span_union, Set.union_comm, X_pow_eq_monomial]
      rfl
    · intro h
      refine absurd ?_ h
      ext g
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_I1, mem_I1, map_mul, ph0, mul_eq_zero,
        or_iff_left (pow_ne_zero _ (X_ne_zero _))]

lemma not_system [Infinite K] {m : MonomialOrder.{0, 0} (V 2)} (hm : IsRevLex m) :
    ¬ IsTransitionSystem m (schubertPairs 2 K) := by
  rintro ⟨-, -, -, h⟩
  have hmem : (I1 K, J1 K) ∈ schubertPairs 2 K :=
    ⟨!![1, 0; 0, 0], by ext i j; fin_cases i <;> fin_cases j <;> rfl,
      (pair_det hm _ (by simp) (by simp [Matrix.det_fin_two])).symm⟩
  have hle : I1 K ≤ co K {p0, p1} := by
    intro f hf
    obtain ⟨g, rfl⟩ := ker_dvd hm f (mem_I1.1 hf)
    exact Ideal.mul_mem_left _ _ (sub_mem (sq_mem (by simp)) (Ideal.mul_mem_right _ _ (X_mem_co (by simp))))
  obtain ⟨f, Φ, hc, hf, -, hΦ, h1, h2, -⟩ := h _ hmem (fun hmax => X0_not_mem (K := K) (by
      rw [show I1 K = _ from hmax.eq_of_le (co_ne_top _) hle]; exact X_mem_co (by simp))) (fun he => by
      have h3 : (X p1 ^ 2 : R K) ∈ I1 K := by
        rw [show I1 K = J1 K from he, J1_eq]; exact Ideal.mem_span_singleton_self _
      rw [mem_I1, map_pow, ph1] at h3
      exact pow_ne_zero _ (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) h3)
  have hdt : dt K ∈ I1 K := mem_I1.2 ph_dt
  have key : ∀ Q ∈ Φ, (X p0 : R K) ∈ Q.2 ∧ (X p1 : R K) ∈ Q.2 := by
    intro Q hQ
    have hQ1 : I1 K ⊔ Ideal.span {f} ≤ Q.1 := h1.trans (iInf₂_le Q hQ)
    have hd : dt K ∈ Q.1 := hQ1 (Ideal.mem_sup_left hdt)
    have hf1 : f ∈ Q.1 := hQ1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    obtain ⟨w, hw, rfl⟩ := hΦ hQ
    have hsup : Finsupp.single p1 2 ∈ (dt K).support := by
      rw [← deg_dt (K := K) hm]; exact MonomialOrder.degree_mem_support dt_ne_zero
    rcases pairs_cases hm w hw with e | ⟨S, hS, e⟩
    · rw [e] at hf1; exact absurd hf1 hf
    · rw [e] at hd ⊢
      have hd2 := hd
      rw [co_eq, mem_ideal_span_X_image] at hd2
      obtain ⟨p, hp, hp1⟩ := hd2 _ hsup
      have hp2 : p = p1 := by
        by_contra hne
        exact hp1 (Finsupp.single_eq_of_ne hne)
      subst hp2
      refine ⟨X_mem_co ?_, X_mem_co hp⟩
      rcases hS with rfl | rfl | rfl | rfl
      · exact absurd hp (by simp)
      · exact absurd hp (by rw [Set.mem_singleton_iff]; decide)
      · simp
      · trivial
  have h3 : J1 K ⊔ Ideal.span {init m f} = mon K {Finsupp.single p1 2, m.degree f} := by
    rw [J1, mon, mon, Set.image_pair, ← Ideal.span_union, Set.image_singleton]; rfl
  have h4 : J1 K ⊔ Ideal.span {init m f} = _ := h2
  rw [h3] at h4
  have h5 : (X p0 : R K) ∈ mon K {Finsupp.single p1 2, m.degree f} := by
    rw [h4]; simp only [Submodule.mem_iInf]; exact fun Q hQ => (key Q hQ).1
  have h6 : (X p1 : R K) ∈ mon K {Finsupp.single p1 2, m.degree f} := by
    rw [h4]; simp only [Submodule.mem_iInf]; exact fun Q hQ => (key Q hQ).2
  have h7 : m.degree f ≤ Finsupp.single p0 1 := by
    obtain ⟨s, rfl | rfl, hs⟩ := monomial_mem.1 h5
    · exact absurd (hs p1) (by simp)
    · exact hs
  have h8 : m.degree f ≤ Finsupp.single p1 1 := by
    obtain ⟨s, rfl | rfl, hs⟩ := monomial_mem.1 h6
    · exact absurd (hs p1) (by simp)
    · exact hs
  refine hc _ (MonomialOrder.eq_C_of_degree_eq_zero (m := m) ?_)
  ext p
  have a1 := h7 p
  have a2 := h8 p
  rcases V2_cases p with rfl | rfl | rfl
  · simpa using a2
  · simpa using a1
  · simpa using a1

end schubert
end W24a

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17320_c2.main := by
  intro K _ _
  have : Infinite K := IsAlgClosed.instInfinite
  refine ⟨W24a.exists_revLex 2, fun m hm => ⟨⟨W24a.TT K, ?_, W24a.TT_system hm, ?_⟩, W24a.not_system hm⟩⟩
  · unfold W24a.TT
    exact Set.toFinite _
  · rintro _ ⟨w, hw, rfl⟩
    rcases W24a.pairs_cases hm w hw with e | ⟨S, hS, e⟩
    · rw [e]; exact Or.inl rfl
    · rw [e]
      rcases hS with rfl | rfl | rfl | rfl <;> simp [W24a.TT]

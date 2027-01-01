import OMAStatements.S_mo_370739_c2
import Mathlib

open OMA.S_mo_370739_c2

namespace P370739

/-- The trace of an endomorphism integral over `R` is integral over `R`. -/
lemma integral_trace {R K V : Type} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V] [FiniteDimensional K V] (f : Module.End K V) (hf : IsIntegral R f) :
    IsIntegral R (LinearMap.trace K V f) := by
  obtain ⟨P, hP, hPf⟩ := hf
  let L := AlgebraicClosure K
  have hroot : ∀ x : L, (f.charpoly.map (algebraMap K L)).IsRoot x → IsIntegral R x := by
    intro x hx
    rw [← LinearMap.charpoly_baseChange, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hx
    obtain ⟨v, hv⟩ := hx.exists_hasEigenvector
    refine ⟨P, hP, ?_⟩
    have h1 : Polynomial.aeval (f.baseChange L) (P.map (algebraMap R L)) = 0 := by
      have h2 : Polynomial.aeval f (P.map (algebraMap R K)) = 0 := by
        rw [Polynomial.aeval_map_algebraMap]; exact hPf
      have h3 := congrArg (Module.End.baseChangeHom K L V) h2
      rw [← Polynomial.aeval_algHom_apply, map_zero] at h3
      rw [IsScalarTower.algebraMap_eq R K L, ← Polynomial.map_map, Polynomial.aeval_map_algebraMap]
      exact h3
    have h4 := Module.End.aeval_apply_of_hasEigenvector (p := P.map (algebraMap R L)) hv
    rw [h1, LinearMap.zero_apply] at h4
    have h5 := (smul_eq_zero.1 h4.symm).resolve_right hv.2
    rwa [Polynomial.eval_map] at h5
  have hc : ∀ i, IsIntegral R (f.charpoly.coeff i) := by
    intro i
    have := Polynomial.isIntegral_coeff_of_factors (R := R) (f.charpoly.map (algebraMap K L))
      (by rw [(f.charpoly_monic.map _).leadingCoeff]; exact isIntegral_one)
      (IsAlgClosed.splits _) hroot i
    rw [Polynomial.coeff_map] at this
    exact (isIntegral_algebraMap_iff (algebraMap K L).injective).1 this
  by_cases hn : Nontrivial V
  · have : Nonempty (Fin (Module.finrank K V)) := ⟨⟨0, Module.finrank_pos⟩⟩
    rw [LinearMap.trace_eq_matrix_trace K (Module.finBasis K V), Matrix.trace_eq_neg_charpoly_coeff,
      LinearMap.charpoly_toMatrix]
    exact (hc _).neg
  · rw [not_nontrivial_iff_subsingleton] at hn
    rw [show f = 0 from Subsingleton.elim _ _, map_zero]
    exact isIntegral_zero

variable {Γ : Type} [Group Γ] [Fintype Γ] (p : ℕ) [hp : Fact p.Prime]

abbrev A (Γ : Type) := MonoidAlgebra ℚ Γ

lemma trace_mulLeft (x : A Γ) :
    LinearMap.trace ℚ (A Γ) (LinearMap.mulLeft ℚ x) = Fintype.card Γ * x.coeff 1 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℚ (MonoidAlgebra.basis Γ ℚ), Matrix.trace]
  have : ∀ g, (LinearMap.toMatrix (MonoidAlgebra.basis Γ ℚ) (MonoidAlgebra.basis Γ ℚ)
      (LinearMap.mulLeft ℚ x)).diag g = x.coeff 1 := by
    intro g
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have h := MonoidAlgebra.coeff_mul_single_eq_coeff_mul (x := x) (m := g) (m₁ := g) (r := (1 : ℚ)) 1
      (by intro m _; simp)
    rw [mul_one] at h
    rw [← h]
    simp [MonoidAlgebra.basis]
  rw [Finset.sum_congr rfl fun g _ => this g]
  simp

lemma integral_mem (q : ℚ) (h : IsIntegral (Zloc p) q) : q ∈ Zloc p := by
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact r.2

/-- Elements of an order are integral. -/
lemma order_integral (e : A Γ) (N : Submodule (Zloc p) (A Γ)) (hN : IsOrder p e N) (x : A Γ) (hx : x ∈ N) :
    IsIntegral (Zloc p) x := by
  obtain ⟨-, hmul, hfg, -⟩ := hN
  let S : Subalgebra (Zloc p) (A Γ) :=
    { carrier := {y | y ∈ N ⊔ Submodule.span (Zloc p) {(1 : A Γ)}}
      add_mem' := fun {a b} h1 h2 => (N ⊔ Submodule.span (Zloc p) {(1 : A Γ)}).add_mem h1 h2
      mul_mem' := by
        intro a b ha hb
        obtain ⟨n, hn, z, hz, rfl⟩ := Submodule.mem_sup.1 ha
        obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.1 hb
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hw
        have : (n + r • (1 : A Γ)) * (m + s • (1 : A Γ)) = (n * m + s • n + r • m) + (r * s) • (1 : A Γ) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, mul_smul]
          module
        rw [this]
        exact Submodule.mem_sup.2 ⟨_, N.add_mem (N.add_mem (hmul _ hn _ hm) (N.smul_mem _ hn)) (N.smul_mem _ hm),
          _, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), rfl⟩
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) }
  have hS : S.toSubmodule = N ⊔ Submodule.span (Zloc p) {(1 : A Γ)} := by ext; rfl
  exact IsIntegral.of_mem_of_fg S (hS ▸ hfg.sup (Submodule.fg_span_singleton _)) x (Submodule.mem_sup_left hx)

lemma order_trace (e : A Γ) (N : Submodule (Zloc p) (A Γ)) (hN : IsOrder p e N) (x : A Γ) (hx : x ∈ N) :
    (Fintype.card Γ : ℚ) * x.coeff 1 ∈ Zloc p := by
  have h := (order_integral p e N hN x hx).map ((Algebra.lmul ℚ (A Γ)).restrictScalars (Zloc p))
  have h2 := integral_trace (R := Zloc p) (K := ℚ) (V := A Γ) (LinearMap.mulLeft ℚ x) h
  rw [trace_mulLeft] at h2
  exact integral_mem p _ h2

noncomputable abbrev latt : Submodule (Zloc p) (A Γ) := Submodule.span (Zloc p) (Set.range (MonoidAlgebra.of ℚ Γ))

lemma mem_latt (x : A Γ) : x ∈ latt p ↔ ∀ g, x.coeff g ∈ Zloc p := by
  have h := (MonoidAlgebra.basis Γ ℚ).mem_span_iff_repr_mem (Zloc p) x
  have e1 : Set.range (MonoidAlgebra.basis Γ ℚ) = Set.range (MonoidAlgebra.of ℚ Γ) := by
    congr 1
  rw [e1] at h
  rw [latt, h]
  refine forall_congr' fun g => ⟨?_, fun hg => ⟨⟨_, hg⟩, rfl⟩⟩
  rintro ⟨r, hr⟩
  have : x.coeff g = r := hr.symm
  rw [this]; exact r.2

lemma latt_mul (x y : A Γ) (hx : x ∈ latt p) (hy : y ∈ latt p) : x * y ∈ latt p := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  | mem a ha =>
    obtain ⟨g, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
    | mem a ha =>
      obtain ⟨h, rfl⟩ := ha
      rw [← map_mul]
      exact Submodule.subset_span ⟨_, rfl⟩

lemma latt_one : (1 : A Γ) ∈ latt p := Submodule.subset_span ⟨1, map_one _⟩

lemma span_latt : Submodule.span ℚ ((latt p : Submodule (Zloc p) (A Γ)) : Set (A Γ)) = ⊤ := by
  rw [eq_top_iff, ← (MonoidAlgebra.basis Γ ℚ).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨g, rfl⟩
  exact Submodule.subset_span ⟨g, by simp [MonoidAlgebra.of]⟩

lemma proj_order (e : A Γ) (he : e * e = e) (hc : ∀ x, e * x = x * e) : IsOrder p e (proj p e) := by
  refine ⟨⟨1, latt_one p, mul_one e⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨x * y, latt_mul p x y hx hy, ?_⟩
    simp only [LinearMap.mulLeft_apply]
    rw [mul_assoc e x, ← mul_assoc x e, ← hc x, mul_assoc e x, ← mul_assoc e e, he]
  · exact (Submodule.fg_span (Set.finite_range _)).map _
  · have h1 : ((proj p e : Submodule (Zloc p) (A Γ)) : Set (A Γ)) =
        (LinearMap.mulLeft ℚ e) '' (latt p : Submodule (Zloc p) (A Γ)) := rfl
    rw [h1, Submodule.span_image, span_latt, Submodule.map_top]

lemma left_unit (e : A Γ) (he : e * e = e) (N : Submodule (Zloc p) (A Γ)) (hN : IsOrder p e N) (x : A Γ)
    (hx : x ∈ N) : e * x = x := by
  have : x ∈ LinearMap.range (LinearMap.mulLeft ℚ e) := hN.2.2.2 ▸ Submodule.subset_span hx
  obtain ⟨y, rfl⟩ := this
  rw [LinearMap.mulLeft_apply, ← mul_assoc, he]

lemma inv_mem (n : ℕ) (hn : n ≠ 0) : ((n : ℚ)⁻¹ ∈ Zloc p) ↔ ¬ p ∣ n := by
  rw [Valuation.mem_valuationSubring_iff, Rat.padicValuation_le_one_iff, Rat.inv_natCast_den_of_pos (Nat.pos_of_ne_zero hn)]

lemma max_of_not_dvd (e : A Γ) (he : e * e = e) (hc : ∀ x, e * x = x * e) (hd : ¬ p ∣ Fintype.card Γ) :
    IsMaximalOrder p e (proj p e) := by
  refine ⟨proj_order p e he hc, fun N hN hle => le_antisymm (fun x hx => ?_) hle⟩
  refine ⟨x, (mem_latt p x).2 fun g => ?_, left_unit p e he N hN x hx⟩
  have h1 : e * MonoidAlgebra.of ℚ Γ g⁻¹ ∈ N := hle ⟨_, Submodule.subset_span ⟨_, rfl⟩, rfl⟩
  have h2 := order_trace p e N hN _ (hN.2.1 x hx _ h1)
  have h3 : x * (e * MonoidAlgebra.of ℚ Γ g⁻¹) = x * MonoidAlgebra.single g⁻¹ 1 := by
    rw [← mul_assoc, ← hc x, left_unit p e he N hN x hx]; rfl
  have h := MonoidAlgebra.coeff_mul_single_eq_coeff_mul (x := x) (m := g⁻¹) (m₁ := 1) (r := (1 : ℚ)) g
      (by intro m _; exact mul_inv_eq_one)
  rw [h3, h, mul_one] at h2
  have h4 := (Zloc p).mul_mem _ _ ((inv_mem p _ Fintype.card_ne_zero).2 hd) h2
  rwa [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at h4

lemma avg_mul_of (g : Γ) : avg Γ * MonoidAlgebra.of ℚ Γ g = avg Γ := by
  rw [avg, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
  simp [MonoidAlgebra.of, MonoidAlgebra.single_mul_single]

lemma of_mul_avg (g : Γ) : MonoidAlgebra.of ℚ Γ g * avg Γ = avg Γ := by
  rw [avg, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  simp [MonoidAlgebra.of, MonoidAlgebra.single_mul_single]

lemma ind {P : A Γ → Prop} (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y)) (hs : ∀ (q : ℚ) x, P x → P (q • x))
    (ho : ∀ g, P (MonoidAlgebra.of ℚ Γ g)) (x : A Γ) : P x := by
  have hx : x ∈ Submodule.span ℚ (Set.range (MonoidAlgebra.basis Γ ℚ)) := by
    rw [(MonoidAlgebra.basis Γ ℚ).span_eq]; trivial
  induction hx using Submodule.span_induction with
  | zero => exact h0
  | add a b _ _ h1 h2 => exact ha _ _ h1 h2
  | smul r a _ h1 => exact hs _ _ h1
  | mem a h => obtain ⟨g, rfl⟩ := h; simpa [MonoidAlgebra.of] using ho g

lemma avg_central (x : A Γ) : avg Γ * x = x * avg Γ := by
  induction x using ind with
  | h0 => simp
  | ha x y h1 h2 => rw [mul_add, add_mul, h1, h2]
  | hs q x h => rw [mul_smul_comm, smul_mul_assoc, h]
  | ho g => rw [avg_mul_of, of_mul_avg]

lemma avg_mul (x : A Γ) : ∃ q : ℚ, avg Γ * x = q • avg Γ := by
  induction x using ind with
  | h0 => exact ⟨0, by simp⟩
  | ha x y h1 h2 =>
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨a + b, by rw [mul_add, ha, hb, add_smul]⟩
  | hs q x h =>
    obtain ⟨a, ha⟩ := h
    exact ⟨q * a, by rw [mul_smul_comm, ha, mul_smul]⟩
  | ho g => exact ⟨1, by rw [avg_mul_of, one_smul]⟩

lemma avg_mul_latt (x : A Γ) (hx : x ∈ latt p) : ∃ q : Zloc p, avg Γ * x = q • avg Γ := by
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ h1 h2 =>
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨a + b, by rw [mul_add, ha, hb, add_smul]⟩
  | smul q a _ h =>
    obtain ⟨a, ha⟩ := h
    exact ⟨q * a, by rw [mul_smul_comm, ha, mul_smul]⟩
  | mem a h => obtain ⟨g, rfl⟩ := h; exact ⟨1, by rw [avg_mul_of, one_smul]⟩

lemma avg_coeff (g : Γ) : (avg Γ).coeff g = (Fintype.card Γ : ℚ)⁻¹ := by
  classical
  simp [avg, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

lemma avg_idem : avg Γ * avg Γ = avg Γ := by
  nth_rw 2 [avg]
  have h : ∀ g : Γ, (MonoidAlgebra.single g ((Fintype.card Γ : ℚ)⁻¹) : A Γ) =
      (Fintype.card Γ : ℚ)⁻¹ • MonoidAlgebra.of ℚ Γ g := by
    intro g; simp [MonoidAlgebra.of]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun g _ => by rw [h g, mul_smul_comm, avg_mul_of],
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

lemma avg_max : IsMaximalOrder p (avg Γ) (proj p (avg Γ)) := by
  refine ⟨proj_order p _ avg_idem avg_central, fun N hN hle => le_antisymm (fun x hx => ?_) hle⟩
  obtain ⟨q, hq⟩ := avg_mul x
  have hx' := left_unit p _ avg_idem N hN x hx
  have h := order_trace p _ N hN x hx
  rw [← hx', hq, MonoidAlgebra.coeff_smul_apply, avg_coeff, smul_eq_mul, mul_left_comm,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_one] at h
  refine ⟨(⟨q, h⟩ : Zloc p) • 1, Submodule.smul_mem _ _ (latt_one p), ?_⟩
  rw [map_smul, LinearMap.mulLeft_apply, mul_one, ← hx', hq]
  rfl

lemma not_max (hd : p ∣ Fintype.card Γ) : ¬ IsMaximalOrder p (1 : A Γ) (proj p 1) := by
  rintro ⟨h1, h2⟩
  have hpr : proj p (1 : A Γ) = latt p := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨x, hx, by simp⟩
  rw [hpr] at h1 h2
  have hN : IsOrder p (1 : A Γ) (latt p ⊔ Submodule.span (Zloc p) {avg Γ}) := by
    refine ⟨Submodule.mem_sup_left (latt_one p), ?_, h1.2.2.1.sup (Submodule.fg_span_singleton _), ?_⟩
    · intro a ha b hb
      obtain ⟨n, hn, z, hz, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hw
      obtain ⟨q, hq⟩ := avg_mul_latt p n hn
      obtain ⟨t, ht⟩ := avg_mul_latt p m hm
      have : (n + r • avg Γ) * (m + s • avg Γ) = n * m + (s * q + r * t + r * s) • avg Γ := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← avg_central n, hq, ht, avg_idem,
          add_smul, mul_smul]
        module
      rw [this]
      exact Submodule.mem_sup.2 ⟨_, latt_mul p n m hn hm,
          _, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), rfl⟩
    · have : LinearMap.range (LinearMap.mulLeft ℚ (1 : A Γ)) = ⊤ := by
        rw [← h1.2.2.2, span_latt]
      rw [this, eq_top_iff, ← span_latt p]
      exact Submodule.span_mono (show latt p ≤ _ from le_sup_left)
  have h3 := h2 _ hN le_sup_left
  have h4 : avg Γ ∈ latt p := h3 ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h5 := (mem_latt p _).1 h4 1
  rw [avg_coeff] at h5
  exact (inv_mem p _ Fintype.card_ne_zero).1 h5 hd

end P370739

open P370739 in
theorem OMA.solution : type_of% @OMA.S_mo_370739_c2.main := by
  intro Γ _ _ p _
  refine ⟨fun e he hc => ⟨fun hne h => hne ?_, max_of_not_dvd p e he hc⟩,
    ⟨fun h hd => not_max p hd h, max_of_not_dvd p 1 (one_mul 1) (fun x => by simp)⟩,
    avg_idem, avg_central, avg_max p⟩
  obtain ⟨y, -, hy⟩ := h.1
  have hy' : e * y = 1 := hy
  calc e = e * (e * y) := by rw [hy', mul_one]
    _ = 1 := by rw [← mul_assoc, he, hy']

import OMAStatements.S_mo_301660

namespace OMA.S_mo_301660.Sol
open MvPolynomial Filter OMA.S_mo_301660 Topology
noncomputable section

section Gen
variable {K : Type} [Field K] {σ : Type} 

theorem evalAeval (x : σ → K) (v : σ) (g : Polynomial K) :
    MvPolynomial.eval x (Polynomial.aeval (X v : MvPolynomial σ K) g) = Polynomial.eval (x v) g := by
  have h : (MvPolynomial.eval x).comp (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)).toRingHom
      = Polynomial.evalRingHom (x v) := by
    apply Polynomial.ringHom_ext
    · intro a; simp
    · simp
  exact congrArg (fun φ : Polynomial K →+* K => φ g) h

theorem aevalAeval (x : σ → K) (v : σ) (g : Polynomial K) :
    MvPolynomial.aeval x (Polynomial.aeval (R := K) (X v : MvPolynomial σ K) g) = Polynomial.eval (x v) g := by
  have h : (MvPolynomial.aeval x).toRingHom.comp (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)).toRingHom
      = Polynomial.evalRingHom (x v) := by
    apply Polynomial.ringHom_ext
    · intro a; simp
    · simp
  exact congrArg (fun φ : Polynomial K →+* K => φ g) h

/-- the closed point of the affine line at t -/
def pt (t : K) : PrimeSpectrum (Polynomial K) :=
  ⟨RingHom.ker (Polynomial.evalRingHom t), RingHom.ker_isPrime _⟩

theorem mem_pt (t : K) (g : Polynomial K) : g ∈ (pt t).asIdeal ↔ Polynomial.eval t g = 0 := by
  simp [pt, RingHom.mem_ker]

def proj (J : Ideal (MvPolynomial σ K)) (v : σ) : Set K :=
  {t | ∃ x ∈ MvPolynomial.zeroLocus K J, x v = t}

variable [IsAlgClosed K] [Finite σ]

theorem proj_iff (J : Ideal (MvPolynomial σ K)) (v : σ) (t : K) :
    t ∈ proj J v ↔ pt t ∈ PrimeSpectrum.comap
      (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)).toRingHom ''
        PrimeSpectrum.zeroLocus (J : Set (MvPolynomial σ K)) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨RingHom.ker (MvPolynomial.eval x), RingHom.ker_isPrime _⟩, ?_, ?_⟩
    · intro f hf
      have := (MvPolynomial.mem_zeroLocus_iff.mp hx) f hf
      simpa [RingHom.mem_ker] using this
    · ext g
      simp [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker, mem_pt, evalAeval]
  · rintro ⟨P, hP, hPt⟩
    obtain ⟨m, hm, hPm⟩ := Ideal.exists_le_maximal _ P.isPrime.ne_top
    obtain ⟨x, rfl⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton).mp hm
    refine ⟨x, ?_, ?_⟩
    · rw [MvPolynomial.mem_zeroLocus_iff]
      intro f hf
      have := hPm (hP hf)
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at this
      simpa using this
    · have h1 : (Polynomial.X - Polynomial.C t) ∈ (pt t).asIdeal := by simp [mem_pt]
      rw [← hPt] at h1
      have h2 := hPm h1
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at h2
      have h3 := h2
      simp only [PrimeSpectrum.comap_asIdeal, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h3
      rw [aevalAeval] at h3
      simpa [sub_eq_zero] using h3

theorem fp (v : σ) : (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)).toRingHom.FinitePresentation := by
  refine RingHom.FinitePresentation.of_comp_finiteType (algebraMap K (Polynomial K)) ?_ ?_
  · have : ((Polynomial.aeval (R := K) (X v : MvPolynomial σ K)).toRingHom).comp
        (algebraMap K (Polynomial K)) = algebraMap K (MvPolynomial σ K) := by
      ext a; simp
    rw [this, RingHom.finitePresentation_algebraMap]
    infer_instance
  · rw [RingHom.finiteType_algebraMap]; infer_instance

theorem piece (C : PrimeSpectrum.BasicConstructibleSetData (Polynomial K)) :
    {t : K | pt t ∈ C.toSet}.Finite ∨ {t : K | pt t ∈ C.toSet}ᶜ.Finite := by
  have hmem : ∀ t, pt t ∈ C.toSet ↔ (∀ i, Polynomial.eval t (C.g i) = 0) ∧
      Polynomial.eval t C.f ≠ 0 := by
    intro t
    simp [PrimeSpectrum.BasicConstructibleSetData.toSet, PrimeSpectrum.mem_zeroLocus,
      Set.range_subset_iff, mem_pt]
  by_cases hg : ∃ i, C.g i ≠ 0
  · obtain ⟨i, hi⟩ := hg
    left
    refine (Polynomial.finite_setOfPred_isRoot hi).subset ?_
    intro t ht
    exact ((hmem t).mp ht).1 i
  · push_neg at hg
    by_cases hf : C.f = 0
    · left
      refine Set.finite_empty.subset ?_
      intro t ht
      exact ((hmem t).mp ht).2 (by simp [hf])
    · right
      refine (Polynomial.finite_setOfPred_isRoot hf).subset ?_
      intro t ht
      by_contra h
      exact ht ((hmem t).mpr ⟨fun i => by simp [hg i], h⟩)

theorem proj_dich (J : Ideal (MvPolynomial σ K)) (v : σ) :
    (proj J v).Finite ∨ (proj J v)ᶜ.Finite := by
  have hc : IsConstructible (PrimeSpectrum.comap
      (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)).toRingHom ''
        PrimeSpectrum.zeroLocus (J : Set (MvPolynomial σ K))) := by
    refine PrimeSpectrum.isConstructible_comap_image (fp v) ?_
    rw [← isConstructible_compl]
    exact (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg
      (IsNoetherian.noetherian J)).isConstructible (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  obtain ⟨T, hT⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hc
  have he : proj J v = ⋃ C ∈ T, {t : K | pt t ∈ C.toSet} := by
    ext t
    rw [proj_iff, ← hT]
    simp [PrimeSpectrum.ConstructibleSetData.toSet]
  rw [he]
  by_cases hall : ∀ C ∈ T, {t : K | pt t ∈ C.toSet}.Finite
  · left
    exact Set.Finite.biUnion T.finite_toSet hall
  · push_neg at hall
    obtain ⟨C, hC, hfin⟩ := hall
    right
    refine ((piece C).resolve_left hfin).subset ?_
    exact Set.compl_subset_compl.mpr (Set.subset_biUnion_of_mem (u := fun C => {t : K | pt t ∈ C.toSet}) hC)

theorem proj_nonbot (J : Ideal (MvPolynomial σ K)) (v : σ) (hS : (proj J v).Finite) :
    J.comap (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)).toRingHom ≠ ⊥ := by
  set g : Polynomial K := ∏ t ∈ hS.toFinset, (Polynomial.X - Polynomial.C t)
  have hgm : g.Monic := Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C t)
  have hmem : (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) g ∈
      MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K J) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [aevalAeval]
    simp only [g, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := x v) ?_ (by simp)
    simp only [Set.Finite.mem_toFinset]
    exact ⟨x, hx, rfl⟩
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨n, hn⟩ := hmem
  intro hbot
  have : g ^ n ∈ J.comap (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)).toRingHom := by
    rw [Ideal.mem_comap]; simpa using hn
  rw [hbot, Ideal.mem_bot] at this
  exact pow_ne_zero n hgm.ne_zero this

theorem mem_comap_eval (J : Ideal (MvPolynomial σ K)) (v : σ) (u : Polynomial K)
    (hu : u ∈ J.comap (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)).toRingHom)
    (t : K) (ht : t ∈ proj J v) : Polynomial.eval t u = 0 := by
  obtain ⟨x, hx, rfl⟩ := ht
  rw [Ideal.mem_comap] at hu
  have := (MvPolynomial.mem_zeroLocus_iff.mp hx) _ hu
  rw [← aevalAeval]; exact this

end Gen

section Spec
variable {K : Type} [Field K]

theorem change_comp (M N : Mat K) (F : Form K) : change M (change N F) = change (N * M) F := by
  simp only [change]
  rw [bind₁_bind₁]
  congr 2
  funext i
  simp only [map_sum, map_mul, bind₁_C_right, bind₁_X_right, Matrix.mul_apply, C_mul, Finset.mul_sum,
    Finset.sum_mul, map_sum, mul_assoc]
  exact Finset.sum_comm

theorem change_one (F : Form K) : change (1 : Mat K) F = F := by
  have h : (fun i : V => ∑ j, C ((1 : Mat K) i j) * (X j : Form K)) = X := by
    funext i
    simp [Matrix.one_apply]
  simp only [change, h, bind₁_X_left, AlgHom.id_apply]

theorem change_C (M : Mat K) (a : K) (F : Form K) : change M (C a * F) = C a * change M F := by
  simp [change, bind₁_C_right]

theorem same_refl (F : Form K) : Same F F :=
  ⟨1, 1, by simp, one_ne_zero, by simp [change_one]⟩

theorem same_symm {F G : Form K} (h : Same F G) : Same G F := by
  obtain ⟨M, a, hM, ha, h⟩ := h
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  refine ⟨M⁻¹, a⁻¹, ?_, inv_ne_zero ha, ?_⟩
  · intro h0
    have := Matrix.det_nonsing_inv_mul_det (A := M) hu
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  · rw [← h, change_C, change_comp, Matrix.mul_nonsing_inv M hu, change_one, ← mul_assoc, ← C_mul,
      inv_mul_cancel₀ ha, C_1, one_mul]

theorem same_trans {F G L : Form K} (h1 : Same F G) (h2 : Same G L) : Same F L := by
  obtain ⟨M, a, hM, ha, h1⟩ := h1
  obtain ⟨N, b, hN, hb, h2⟩ := h2
  refine ⟨M * N, b * a, by rw [Matrix.det_mul]; exact mul_ne_zero hM hN, mul_ne_zero hb ha, ?_⟩
  rw [← h2, ← h1, change_C, change_comp, ← mul_assoc, ← C_mul]

def Mx (x : Index → K) : Mat K := fun i j => x (.inl (i, j))

theorem map_lift (x : Index → K) (p : Form K) :
    MvPolynomial.map (aeval x).toRingHom (liftForm p) = p := by
  rw [liftForm, MvPolynomial.map_map]
  have : (aeval x).toRingHom.comp (C : K →+* Rng K) = RingHom.id K := RingHom.ext (fun a => by simp)
  rw [this, MvPolynomial.map_id]

theorem map_change (x : Index → K) (F : Form (Rng K)) :
    MvPolynomial.map (aeval x).toRingHom (change (genericMatrix K) F) =
      change (Mx x) (MvPolynomial.map (aeval x).toRingHom F) := by
  simp only [change]
  rw [map_bind₁]
  congr 2
  funext i
  simp [map_sum, genericMatrix, Mx]

theorem map_difference (x : Index → K) (p q r s : Form K) :
    MvPolynomial.map (aeval x).toRingHom (difference p q r s) =
      C (x (.inr 1)) * change (Mx x) (member p q (x (.inr 0))) - member r s (x (.inr 0)) := by
  simp only [difference, family, member, map_sub, map_mul, map_add, map_change, map_lift, map_C]
  simp

theorem aeval_det (x : Index → K) : MvPolynomial.eval x (genericMatrix K).det = (Mx x).det := by
  have := RingHom.map_det (MvPolynomial.eval x) (genericMatrix K)
  rw [show (MvPolynomial.eval x).mapMatrix (genericMatrix K) = Mx x by
    ext i j; simp [genericMatrix, Mx]] at this
  simpa using this

theorem mem_zl_span (x : Index → K) (S : Set (Rng K)) :
    x ∈ MvPolynomial.zeroLocus K (Ideal.span S) ↔ ∀ f ∈ S, aeval x f = 0 := by
  rw [MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    exact h f (Ideal.subset_span hf)
  · intro h f hf
    have hle : Ideal.span S ≤ RingHom.ker (aeval x).toRingHom := by
      rw [Ideal.span_le]
      intro g hg
      have := h g hg
      simpa [RingHom.mem_ker] using this
    have := hle hf
    simpa [RingHom.mem_ker] using this

theorem mem_zl (x : Index → K) (p q r s : Form K) :
    x ∈ MvPolynomial.zeroLocus K (incidence p q r s) ↔
      x (.inr 2) * (x (.inr 1) * (Mx x).det) = 1 ∧
      C (x (.inr 1)) * change (Mx x) (member p q (x (.inr 0))) = member r s (x (.inr 0)) := by
  simp only [incidence]
  rw [mem_zl_span, Set.forall_mem_insert]
  apply and_congr
  · simp [invert, aeval_det, sub_eq_zero]
  · rw [← sub_eq_zero, ← map_difference]
    constructor
    · intro h
      ext m
      rw [coeff_map, coeff_zero]
      by_cases hm : m ∈ (difference p q r s).support
      · exact h _ ⟨m, hm, rfl⟩
      · rw [notMem_support_iff.mp hm, map_zero]
    · rintro h _ ⟨m, -, rfl⟩
      have := congrArg (coeff m) h
      rw [coeff_map, coeff_zero] at this
      exact this

variable [IsAlgClosed K]

theorem proj_incidence (p q r s : Form K) (t : K) :
    t ∈ proj (incidence p q r s) (.inr 0) ↔ Same (member p q t) (member r s t) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_zl] at hx
    obtain ⟨h1, h2⟩ := hx
    refine ⟨Mx x, x (.inr 1), ?_, ?_, h2⟩
    · intro h0; rw [h0] at h1; simp at h1
    · intro h0; rw [h0] at h1; simp at h1
  · rintro ⟨M, a, hM, ha, h⟩
    refine ⟨Sum.elim (fun ij => M ij.1 ij.2) ![t, a, (a * M.det)⁻¹], ?_, by simp⟩
    have hMx : Mx (Sum.elim (fun ij => M ij.1 ij.2) ![t, a, (a * M.det)⁻¹]) = M := by
      ext i j; simp [Mx]
    rw [mem_zl, hMx]
    refine ⟨?_, by simpa using h⟩
    simp only [Sum.elim_inr]
    simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.tail_cons,
      Matrix.head_cons]
    exact inv_mul_cancel₀ (mul_ne_zero ha hM)

end Spec
end

end OMA.S_mo_301660.Sol

open MvPolynomial Filter OMA.S_mo_301660 OMA.S_mo_301660.Sol

theorem OMA.solution : type_of% @OMA.S_mo_301660.main := by
  intro K _ _ _ p q
  have hP : ∀ t, t ∈ proj (incidence p q (p + q) q) (.inr 0) ↔
      Same (member p q t) (member p q (t + 1)) := by
    intro t
    rw [proj_incidence]
    have : member (p + q) q t = member p q (t + 1) := by
      simp only [member, map_add, C_1]; ring
    rw [this]
  have part2 : ∀ u ∈ eliminant p q, ∀ t : K, Same (member p q t) (member p q (t + 1)) →
      Polynomial.eval t u = 0 :=
    fun u hu t h => mem_comap_eval _ _ u hu t ((hP t).mpr h)
  have hC : ∀ t, {s | Same (member p q t) (member p q s)} =
      proj (incidence (member p q t) 0 p q) (.inr 0) := by
    intro t; ext s
    rw [proj_incidence]
    simp [member]
  have zero_of : ∀ A : Set K, Aᶜ.Finite →
      (∀ s ∈ A, s + 1 ∈ A → Same (member p q s) (member p q (s + 1))) → eliminant p q = ⊥ := by
    intro A hA hS
    rw [eq_bot_iff]
    intro u hu
    rw [Ideal.mem_bot]
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hfin : (Aᶜ ∪ (fun s : K => s + 1) ⁻¹' Aᶜ).Finite :=
      hA.union (hA.preimage (add_left_injective (1 : K)).injOn)
    refine (hfin.infinite_compl).mono ?_
    intro s hs
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or, not_not] at hs
    exact part2 u hu s (hS s hs.1 hs.2)
  refine ⟨⟨?_, ?_⟩, part2, ?_⟩
  · rintro ⟨t0, ht0⟩
    rw [eventually_cofinite] at ht0
    exact zero_of {s | Same (member p q t0) (member p q s)} ht0
      (fun s hs hs1 => same_trans (same_symm hs) hs1)
  · intro hE
    have hPc : (proj (incidence p q (p + q) q) (.inr 0))ᶜ.Finite := by
      rcases proj_dich (incidence p q (p + q) q) (.inr 0) with h | h
      · exact absurd hE (proj_nonbot _ _ h)
      · exact h
    have hN : {n : ℕ | (n : K) ∈ (proj (incidence p q (p + q) q) (.inr 0))ᶜ}.Finite :=
      hPc.preimage Nat.cast_injective.injOn
    obtain ⟨B, hB⟩ := hN.bddAbove
    have good : ∀ n : ℕ, Same (member p q ((B + 1 + n : ℕ) : K))
        (member p q (((B + 1 + n : ℕ) : K) + 1)) := by
      intro n
      rw [← hP]
      by_contra h
      have := hB (show (B + 1 + n) ∈ {n : ℕ | (n : K) ∈ (proj (incidence p q (p + q) q) (.inr 0))ᶜ}
        from h)
      omega
    have chain : ∀ n : ℕ, Same (member p q ((B + 1 : ℕ) : K)) (member p q ((B + 1 + n : ℕ) : K)) := by
      intro n
      induction n with
      | zero => simpa using same_refl _
      | succ n ih =>
        have := same_trans ih (good n)
        convert this using 2
        push_cast; ring
    refine ⟨((B + 1 : ℕ) : K), ?_⟩
    rw [eventually_cofinite]
    have hCt := proj_dich (incidence (member p q ((B + 1 : ℕ) : K)) 0 p q) (.inr 0)
    rw [← hC] at hCt
    rcases hCt with h | h
    · exfalso
      have hinf : Set.Infinite (Set.range (fun n : ℕ => ((B + 1 + n : ℕ) : K))) :=
        Set.infinite_range_of_injective (Nat.cast_injective.comp (add_right_injective (B + 1)))
      exact hinf (h.subset (by rintro _ ⟨n, rfl⟩; exact chain n))
    · exact h
  · intro hE t
    have hCt := proj_dich (incidence (member p q t) 0 p q) (.inr 0)
    rw [← hC] at hCt
    rcases hCt with h | h
    · exact h
    · exact absurd (zero_of _ h (fun s hs hs1 => same_trans (same_symm hs) hs1)) hE

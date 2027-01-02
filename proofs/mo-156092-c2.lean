import OMAStatements.S_mo_156092_c2
namespace LengthTwo
open Polynomial OMA.S_mo_156092_c2
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S]

lemma cone_test (T : Subsemiring R) (hT : ∀ x : R, x^2 ∈ T) (φ : A →+* R) :
    Set.MapsTo φ cone T ↔
    φ sumVar ∈ T ∧ φ prodVar ∈ T ∧ φ sumVar ^ 2 - 4 * φ prodVar ∈ T := by
  change cone ≤ T.comap φ ↔ _
  rw [cone,Subsemiring.closure_le]
  constructor
  · intro h
    have h₃ : φ (sumVar^2 - 4*prodVar) ∈ T := h (by simp)
    refine ⟨h (by simp),h (by simp),?_⟩
    simpa [map_ofNat] using h₃
  · rintro ⟨hs,hp,hd⟩ x hx
    change φ x ∈ T
    rcases hx with hx | ⟨a,rfl⟩
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl
      · exact hs
      · exact hp
      · simpa [map_ofNat] using hd
    · rw [_root_.map_pow]
      exact hT _

lemma specialization (s p : R) (g : R →+* S) :
    (Ideal.span {quad s p}).map (mapRingHom g) =
      Ideal.span {quad (g s) (g p)} := by
  rw [Ideal.map_span,Set.image_singleton]
  change Ideal.span {(quad s p).map g} = _
  simp [quad,lin]

lemma fiber_eq (φ : A →+* R) :
    fiber φ = Ideal.span {quad (φ sumVar) (φ prodVar)} :=
  specialization _ _ φ

lemma lin_le (u : R × R) : (lin u).natDegree ≤ 1 := by
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp)

lemma lin_inj : Function.Injective (lin (R := R)) := by
  intro u v h
  have h₀ := congrArg (fun f : R[X] => f.coeff 0) h
  have h₁ := congrArg (fun f : R[X] => f.coeff 1) h
  apply Prod.ext
  · simpa [lin,coeff_C] using h₁
  · simpa [lin,coeff_C] using h₀

variable [Nontrivial R]

lemma data_q (s p : R) : (quad s p).Monic ∧ (quad s p).natDegree = 2 := by
  have lt : (lin (s,p)).natDegree < (X^2 : R[X]).natDegree := by
    rw [natDegree_X_pow]
    exact Nat.lt_succ_of_le (lin_le _)
  exact ⟨(monic_X_pow _).sub_of_left (degree_lt_degree lt),
    (natDegree_sub_eq_left_of_natDegree_lt lt).trans (natDegree_X_pow _)⟩

lemma coordinates (s p : R) (f : R[X]) :
    ∃! u : R × R, f - lin u ∈ Ideal.span {quad s p} := by
  obtain ⟨hm,hd⟩ := data_q s p
  have reduce (u : R × R) :
      f - lin u ∈ Ideal.span {quad s p} ↔ f %ₘ quad s p = lin u := by
    have lt : (lin u).natDegree < (quad s p).natDegree := by
      rw [hd]
      exact Nat.lt_succ_of_le (lin_le _)
    rw [Ideal.mem_span_singleton,← modByMonic_eq_zero_iff_dvd hm, sub_modByMonic,
      (modByMonic_eq_self_iff hm).mpr (degree_lt_degree lt),sub_eq_zero]
  have ne : quad s p ≠ 1 := by
    intro h
    simp [h] at hd
  have lt := natDegree_modByMonic_lt f hm ne
  rw [hd] at lt
  let r := f %ₘ quad s p
  have dr : r.degree ≤ 1 := by
    simpa using degree_le_of_natDegree_le (show r.natDegree ≤ 1 from Nat.le_of_lt_succ lt)
  have e : r = lin (r.coeff 1, -r.coeff 0) := by
    simpa [lin,sub_eq_add_neg] using eq_X_add_C_of_degree_le_one dr
  exact ⟨_, (reduce _).mpr e, fun u hu => lin_inj (((reduce u).mp hu).symm.trans e)⟩

lemma canonical {I : Ideal R[X]} (h : ∀ f : R[X], ∃! u : R × R, f - lin u ∈ I)
    {s p : R} (hq : quad s p ∈ I) : I = Ideal.span {quad s p} := by
  have le : Ideal.span {quad s p} ≤ I := I.span_singleton_le_iff_mem.mpr hq
  refine le_antisymm ?_ le
  intro f hf
  obtain ⟨u,hu,_⟩ := coordinates s p f
  have z : f - lin (0,0) ∈ I := by simpa [lin]
  have he := (h f).unique (le hu) z
  simpa [he,lin] using hu

lemma recover {s p t v : R}
    (h : Ideal.span {quad s p} = Ideal.span {quad t v}) : s = t ∧ p = v := by
  have h1 : (X^2 : R[X]) - lin (s,p) ∈ Ideal.span {quad s p} := Ideal.subset_span (Set.mem_singleton _)
  have h2 : (X^2 : R[X]) - lin (t,v) ∈ Ideal.span {quad s p} := by
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact Prod.mk.inj ((coordinates s p (X^2)).unique h1 h2)

lemma classify (T : Subsemiring R) (hT : ∀ x : R, x^2 ∈ T) (I : Ideal R[X]) :
    family T I ↔ ∃! φ : A →+* R, Set.MapsTo φ cone T ∧ fiber φ = I := by
  constructor
  · rintro ⟨h,s,p,hs,hp,hd,hq⟩
    have eq := canonical h hq
    let φ : A →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun b => if b then p else s)
    have a : φ sumVar = s := MvPolynomial.eval₂Hom_X' _ _ _
    have b : φ prodVar = p := MvPolynomial.eval₂Hom_X' _ _ _
    refine ⟨φ,⟨(cone_test T hT φ).mpr ?_,?_⟩,?_⟩
    · rw [a,b]
      exact ⟨hs,hp,hd⟩
    · rw [fiber_eq,a,b,eq]
    · rintro ψ ⟨_,hy⟩
      rw [eq,fiber_eq] at hy
      obtain ⟨h₁,h₂⟩ := recover hy
      apply MvPolynomial.ringHom_ext
      · intro z
        exact DFunLike.congr_fun (RingHom.ext_int (ψ.comp MvPolynomial.C) (φ.comp MvPolynomial.C)) z
      · intro i
        cases i
        · exact h₁.trans a.symm
        · exact h₂.trans b.symm
  · rintro ⟨φ,⟨h,rfl⟩,_⟩
    obtain ⟨hs,hp,hd⟩ := (cone_test T hT φ).mp h
    rw [fiber_eq]
    exact ⟨coordinates _ _,_,_,hs,hp,hd,Ideal.subset_span (Set.mem_singleton _)⟩

lemma roots (φ : A →+* ℝ) :
    Set.MapsTo φ cone realCone ↔
      ∃! u : ℝ × ℝ, 0 ≤ u.1 ∧ u.1 ≤ u.2 ∧
        fiber φ = Ideal.span {(X - C u.1) * (X - C u.2)} := by
  rw [cone_test realCone (fun x => by change (0 : ℝ) ≤ x^2; exact sq_nonneg x),fiber_eq]
  let s := φ sumVar
  let p := φ prodVar
  have fac (a b : ℝ) : (X - C a) * (X - C b) = quad (a+b) (a*b) := by
    simp only [quad,lin,_root_.map_add,_root_.map_mul]
    ring
  simp_rw [fac]
  change (0 ≤ s ∧ 0 ≤ p ∧ 0 ≤ s^2 - 4*p) ↔ ∃! u : ℝ × ℝ, 0 ≤ u.1 ∧
    u.1 ≤ u.2 ∧ Ideal.span {quad s p} = Ideal.span {quad (u.1+u.2) (u.1*u.2)}
  constructor
  · rintro ⟨hs,hp,hd⟩
    let d := Real.sqrt (s^2 - 4*p)
    have d₀ : 0 ≤ d := Real.sqrt_nonneg _
    have d₂ : d^2 = s^2 - 4*p := Real.sq_sqrt hd
    have ds := (sq_le_sq₀ d₀ hs).mp (show d^2 ≤ s^2 by linarith)
    refine ⟨((s-d)/2,(s+d)/2),⟨?_,?_,?_⟩,?_⟩
    · try dsimp
      linarith
    · try dsimp
      linarith
    · try dsimp
      rw [show (s-d)/2 + (s+d)/2 = s by ring, show (s-d)/2 * ((s+d)/2) = p by nlinarith]
    · rintro ⟨a,b⟩ ⟨_,hab,e⟩
      obtain ⟨e₁,e₂⟩ := recover e
      try dsimp at e₁ e₂ hab
      have de : b - a = d := by
        apply (sq_eq_sq₀ (sub_nonneg.mpr hab) d₀).mp
        rw [d₂,e₁,e₂]
        ring
      apply Prod.ext <;> (try dsimp) <;> linarith
  · rintro ⟨⟨a,b⟩,⟨ha,hab,h⟩,_⟩
    obtain ⟨h₁,h₂⟩ := recover h
    rw [h₁,h₂]
    try dsimp at ha hab ⊢
    exact ⟨add_nonneg ha (ha.trans hab),mul_nonneg ha (ha.trans hab),by nlinarith [sq_nonneg (a-b)]⟩

end
end LengthTwo

open OMA.S_mo_156092_c2 LengthTwo Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_156092_c2.main := by
  have hc (x : A) : x^2 ∈ cone :=
    Subsemiring.subset_closure (Set.mem_union_right _ ⟨x,rfl⟩)
  refine ⟨hc,?_,?_,roots⟩
  · obtain ⟨hs,hp,hd⟩ := (cone_test cone hc (RingHom.id A)).mp (fun _ h => h)
    exact ⟨coordinates _ _,sumVar,prodVar,hs,hp,hd,Ideal.subset_span (Set.mem_singleton _)⟩
  · intro B _ _ T hT
    refine ⟨classify T hT,?_⟩
    intro φ
    let q := quad (φ sumVar) (φ prodVar)
    obtain ⟨hm,hd⟩ := data_q (φ sumVar) (φ prodVar)
    let b := AdjoinRoot.powerBasisAux' hm
    let _ : Module.Free B (AdjoinRoot q) := Module.Free.of_basis b
    refine ⟨fiber_eq _,⟨b.reindex (finCongr hd)⟩,Module.Flat.of_free,?_⟩
    intro D _ g
    rw [fiber_eq,fiber_eq,specialization]
    rfl

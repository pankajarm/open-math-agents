import OMAStatements.S_mo_418118
import Mathlib

namespace OMA_H_S
open OMA.S_mo_418118 MvPolynomial

variable {k A ι : Type} [Field k] [Ring A] [Algebra k A]

noncomputable def Φ (x : ι → A) : MonoidAlgebra k (FreeMonoid ι) →ₐ[k] A :=
  MonoidAlgebra.lift k A (FreeMonoid ι) (FreeMonoid.lift x)

lemma Φ_single (x : ι → A) (w : FreeMonoid ι) (r : k) :
    Φ x (MonoidAlgebra.single w r) = r • (w.toList.map x).prod := by
  simp [Φ, MonoidAlgebra.lift_single, FreeMonoid.lift_apply]

lemma Φ_surj (x : ι → A) (h : Algebra.adjoin k (Set.range x) = ⊤) : Function.Surjective (Φ (k := k) x) := by
  have : (Φ (k := k) x).range = ⊤ := by
    rw [eq_top_iff, ← h]
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact ⟨MonoidAlgebra.single (FreeMonoid.of i) 1, by simp [Φ_single]⟩
  exact AlgHom.range_eq_top _ |>.mp this

lemma word_mem (gr : ℕ → Submodule k A) [GradedAlgebra gr] (x : ι → A) (hx : ∀ i, x i ∈ gr 1) (w : List ι) :
    (w.map x).prod ∈ gr w.length := by
  induction w with
  | nil => simpa using SetLike.one_mem_graded gr
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact SetLike.mul_mem_graded (hx j) ih

lemma act (x : ι → A) {M : Type} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (c : ℕ × ι → k) (e : ℕ → M) (h : ∀ n i, x i • e n = c (n, i) • e (n + 1))
    [SMulCommClass A k M] (n : ℕ) (w : List ι) :
    (w.map x).prod • e n = eval c (wordPoly k n w) • e (n + w.length) := by
  induction w with
  | nil => simp [wordPoly]
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, mul_smul, ih, smul_comm, h, smul_smul]
    simp [wordPoly, mul_comm, Nat.add_assoc]

lemma comm_of_tower {M : Type} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] :
    SMulCommClass A k M := ⟨fun a r m => by
  rw [← algebraMap_smul A r m, ← algebraMap_smul A r (a • m), smul_smul, smul_smul, Algebra.commutes]⟩

lemma wp_zero (c : ℕ × ι → k) (n : ℕ) (hc : ∀ i, c (n, i) = 0) (w : List ι) (hw : n < w.length) :
    eval c (wordPoly k 0 w) = 0 := by
  induction w with
  | nil => simp at hw
  | cons j w ih =>
    rw [List.length_cons] at hw
    by_cases h : w.length = n
    · simp [wordPoly, h, hc]
    · simp [wordPoly, ih (by omega)]

lemma comp_eq (gr : ℕ → Submodule k A) [GradedAlgebra gr] (x : ι → A) (hx : ∀ i, x i ∈ gr 1)
    (f : MonoidAlgebra k (FreeMonoid ι)) (d : ℕ) :
    ∃ g : MonoidAlgebra k (FreeMonoid ι),
      g = ∑ w ∈ f.coeff.support with w.toList.length = d, MonoidAlgebra.single w (f.coeff w) ∧
      GradedAlgebra.proj gr d (Φ x f) = Φ x g := by
  classical
  refine ⟨_, rfl, ?_⟩
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Φ_single, map_smul, GradedAlgebra.proj_apply]
  have hm := word_mem gr x hx w.toList
  split
  · rename_i h
    subst h
    rw [DirectSum.decompose_of_mem_same gr hm]
  · rename_i h
    rw [DirectSum.decompose_of_mem_ne gr hm h, smul_zero]

lemma sum_act (x : ι → A) {M : Type} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    (c : ℕ × ι → k) (e : ℕ → M) (h : ∀ n i, x i • e n = c (n, i) • e (n + 1))
    (g : List ι →₀ k) (n d : ℕ) :
    (∑ w ∈ g.support with w.length = d, Φ x (MonoidAlgebra.single (FreeMonoid.ofList w) (g w))) • e n
      = eval c (equation g n d) • e (n + d) := by
  have := comm_of_tower (k := k) (A := A) (M := M)
  unfold equation
  rw [Finset.sum_smul, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  rw [Finset.mem_filter] at hw
  rw [Φ_single, FreeMonoid.toList_ofList, smul_assoc, act x c e h, smul_smul, map_mul, eval_C, hw.2]

end OMA_H_S

open OMA.S_mo_418118 MvPolynomial OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_418118.main := by
  intro k A ι _ _ _ _ gr _ x hx hgen
  have coord : ∀ P : PointModule k A gr, ∃ c, IsCoord x P c := by
    intro P
    have h1 : ∀ n, ∃ v : P.M, v ∈ P.piece n ∧ v ≠ 0 ∧ ∀ w ∈ P.piece n, ∃ r : k, r • v = w := by
      intro n
      obtain ⟨v, hv, h⟩ := finrank_eq_one_iff'.mp (P.dim_one n)
      refine ⟨v.1, v.2, fun h0 => hv (Subtype.ext h0), fun w hw => ?_⟩
      obtain ⟨r, hr⟩ := h ⟨w, hw⟩
      exact ⟨r, congrArg Subtype.val hr⟩
    choose e he hne hsp using h1
    have h2 : ∀ n i, ∃ r : k, r • e (n + 1) = x i • e n := by
      intro n i
      apply hsp
      rw [add_comm]
      exact P.graded 1 n _ _ (hx i) (he n)
    choose c hc using h2
    exact ⟨fun p => c p.1 p.2, e, fun n => ⟨he n, hne n⟩, fun n i => (hc n i).symm⟩
  have span1 : ∀ (P : PointModule k A gr) (n : ℕ) (v : P.M), v ∈ P.piece n → v ≠ 0 →
      P.piece n = Submodule.span k {v} := by
    intro P n v hv hne
    have : FiniteDimensional k (P.piece n) := FiniteDimensional.of_finrank_eq_succ (P.dim_one n)
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hne, P.dim_one]
  have pt : ∀ (P : PointModule k A gr) (c : ℕ × ι → k), IsCoord x P c → IsPoint x c := by
    rintro P c ⟨e, he, h⟩
    have := comm_of_tower (k := k) (A := A) (M := P.M)
    have hind := P.internal.submodule_iSupIndep
    constructor
    · intro n
      by_contra hc
      push Not at hc
      let N : Submodule k P.M := ⨆ (m) (_ : m ≠ n + 1), P.piece m
      have hN : ∀ a : A, a • e 0 ∈ N := by
        intro a
        obtain ⟨f, rfl⟩ := Φ_surj (k := k) x hgen a
        induction f using MonoidAlgebra.induction_linear with
        | zero => simp
        | add f g hf hg => rw [map_add, add_smul]; exact add_mem hf hg
        | single w r =>
          rw [Φ_single, smul_assoc, act x c e h]
          apply N.smul_mem
          by_cases hw : n < w.toList.length
          · rw [wp_zero c n hc _ hw, zero_smul]; exact zero_mem _
          · apply N.smul_mem
            have : 0 + w.toList.length ≠ n + 1 := by omega
            exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem this (he _).1)
      have hsub : Submodule.span A (P.piece 0 : Set P.M) ≤ Submodule.span A {e 0} := by
        rw [Submodule.span_le]
        intro v hv
        rw [SetLike.mem_coe, span1 P 0 (e 0) (he 0).1 (he 0).2, Submodule.mem_span_singleton] at hv
        obtain ⟨r, rfl⟩ := hv
        exact Submodule.smul_of_tower_mem _ _ (Submodule.mem_span_singleton_self _)
      rw [P.generated] at hsub
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hsub (Submodule.mem_top (x := e (n + 1))))
      have := Submodule.disjoint_def.mp (hind (n + 1)) _ (he (n + 1)).1 (ha ▸ hN a)
      exact (he (n + 1)).2 this
    · intro f hf n d
      let F : MonoidAlgebra k (FreeMonoid ι) := MonoidAlgebra.ofCoeff f
      have hF : Φ x F = 0 := by
        have : Φ x F = f.sum (fun w r => r • (w.map x).prod) := by
          conv_lhs => rw [← MonoidAlgebra.sum_coeff_single F]
          rw [map_finsuppSum]
          exact Finsupp.sum_congr (fun w _ => Φ_single x _ _)
        rw [this]; exact hf
      obtain ⟨g, hg, hp⟩ := comp_eq gr x hx F d
      rw [hF, map_zero] at hp
      have h0 : Φ x g • e n = 0 := by rw [← hp, zero_smul]
      have : Φ x g • e n = eval c (equation f n d) • e (n + d) := by
        rw [hg, map_sum]
        exact sum_act x c e h f n d
      rw [this] at h0
      exact (smul_eq_zero.mp h0).resolve_right (he _).2
  refine ⟨coord, pt, ?_, ?_⟩
  · intro c hc
    let e : ℕ → (ℕ →₀ k) := fun n => Finsupp.single n 1
    let b : Module.Basis ℕ k (ℕ →₀ k) := Finsupp.basisSingleOne
    have hb : ∀ n, b n = e n := fun n => by simp [b, e]
    let T : ι → Module.End k (ℕ →₀ k) := fun i => b.constr k (fun n => c (n, i) • e (n + 1))
    have hT : ∀ n i, T i • e n = c (n, i) • e (n + 1) := by
      intro n i
      rw [← hb]
      exact b.constr_basis k _ n
    have hact : ∀ (f : MonoidAlgebra k (FreeMonoid ι)) n d,
        (∑ w ∈ f.coeff.support with w.toList.length = d, Φ T (MonoidAlgebra.single w (f.coeff w))) • e n
          = eval c (equation (ι := ι) f.coeff n d) • e (n + d) := by
      intro f n d
      exact sum_act T c e hT f.coeff n d
    have hker : ∀ f : MonoidAlgebra k (FreeMonoid ι), Φ x f = 0 → Φ T f = 0 := by
      intro f hf
      have hrel : IsRelation x (ι := ι) f.coeff := by
        have : Φ x f = f.coeff.sum (fun w r => r • (w.toList.map x).prod) := by
          conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
          rw [map_finsuppSum]
          exact Finsupp.sum_congr (fun w _ => Φ_single x _ _)
        rw [this] at hf
        exact hf
      refine b.ext (fun n => ?_)
      rw [hb, LinearMap.zero_apply]
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
      rw [Finsupp.sum, map_sum, ← Finset.sum_fiberwise_of_maps_to
        (t := f.coeff.support.image (fun w => w.toList.length)) (g := fun w => w.toList.length)
        (fun w hw => Finset.mem_image_of_mem _ hw), LinearMap.sum_apply]
      refine Finset.sum_eq_zero (fun d _ => ?_)
      exact (hact f n d).trans (by rw [hc.2 _ hrel n d, zero_smul])
    have hsur := Φ_surj (k := k) x hgen
    let ρ : A →ₐ[k] Module.End k (ℕ →₀ k) :=
      (Ideal.Quotient.liftₐ (RingHom.ker (Φ (k := k) x)) (Φ T) (fun a ha => hker a ha)).comp
        (Ideal.quotientKerAlgEquivOfSurjective hsur).symm.toAlgHom
    have hρ : ∀ f, ρ (Φ (k := k) x f) = Φ (k := k) T f := by
      intro f
      have : (Ideal.quotientKerAlgEquivOfSurjective hsur).symm (Φ (k := k) x f) = Ideal.Quotient.mk _ f := by
        rw [AlgEquiv.symm_apply_eq]; rfl
      simp only [ρ, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgEquiv.coe_toAlgHom, this]
      rfl
    let mA : Module A (ℕ →₀ k) := Module.compHom (ℕ →₀ k) (ρ : A →+* Module.End k (ℕ →₀ k))
    have tw : IsScalarTower k A (ℕ →₀ k) := ⟨fun r a m => by
      change ρ (r • a) m = r • ρ a m
      rw [map_smul]; rfl⟩
    have hxe : ∀ n i, x i • e n = c (n, i) • e (n + 1) := by
      intro n i
      have : x i = Φ (k := k) x (MonoidAlgebra.single (FreeMonoid.of i) 1) := by simp [Φ_single]
      change ρ (x i) (e n) = _
      rw [this, hρ, Φ_single]
      simpa using hT n i
    have ene : ∀ n, e n ≠ 0 := fun n => by simp [e]
    let pc : ℕ → Submodule k (ℕ →₀ k) := fun n => Submodule.span k {e n}
    have hint : DirectSum.IsInternal pc := by
      apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      · have := b.linearIndependent.iSupIndep_span_singleton
        simpa only [hb] using this
      · have := b.span_eq
        rw [Submodule.span_range_eq_iSup] at this
        simpa only [hb] using this
    have hgr : ∀ (i n : ℕ) (a : A) (m : ℕ →₀ k), a ∈ gr i → m ∈ pc n → a • m ∈ pc (i + n) := by
      intro i n a m ha hm
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hm
      obtain ⟨f, rfl⟩ := hsur a
      obtain ⟨g, hg, hp⟩ := comp_eq gr x hx f i
      rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same gr ha] at hp
      change ρ (Φ x f) (r • e n) ∈ _
      rw [hp, hρ, map_smul]
      apply Submodule.smul_mem
      have h3 : Φ T g (e n) = eval c (equation (ι := ι) f.coeff n i) • e (n + i) := by
        rw [hg, map_sum]; exact hact f n i
      rw [h3, add_comm i]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hg : Submodule.span A (pc 0 : Set (ℕ →₀ k)) = ⊤ := by
      set S := Submodule.span A (pc 0 : Set (ℕ →₀ k))
      have he : ∀ n, e n ∈ S := by
        intro n
        induction n with
        | zero => exact Submodule.subset_span (Submodule.mem_span_singleton_self _)
        | succ n ih =>
          obtain ⟨i, hi⟩ := hc.1 n
          have : e (n + 1) = (c (n, i))⁻¹ • (x i • e n) := by
            rw [hxe, inv_smul_smul₀ hi]
          rw [this]
          exact Submodule.smul_of_tower_mem _ _ (S.smul_mem _ ih)
      rw [eq_top_iff]
      intro m _
      have : m ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; trivial
      refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ h1 h2 => add_mem h1 h2)
        (fun r _ _ h => Submodule.smul_of_tower_mem _ r h) this
      rintro _ ⟨n, rfl⟩
      rw [hb]; exact he n
    refine ⟨{ M := ℕ →₀ k, group := inferInstance, modk := inferInstance, modA := mA, tower := tw,
              piece := pc, internal := hint, graded := hgr,
              dim_one := fun n => finrank_span_singleton (ene n), generated := hg }, e, ?_, hxe⟩
    exact fun n => ⟨Submodule.mem_span_singleton_self _, ene n⟩
  · intro P Q c d hP hQ
    have hPc := (pt P c hP).1
    obtain ⟨e, he, h⟩ := hP
    obtain ⟨e', he', h'⟩ := hQ
    have := comm_of_tower (k := k) (A := A) (M := P.M)
    have := comm_of_tower (k := k) (A := A) (M := Q.M)
    constructor
    · rintro ⟨φ, hφ⟩ n
      have hu : ∀ n, ∃ u : k, u ≠ 0 ∧ φ (e n) = u • e' n := by
        intro n
        have h1 := hφ n _ (he n).1
        rw [span1 Q n (e' n) (he' n).1 (he' n).2, Submodule.mem_span_singleton] at h1
        obtain ⟨u, hu⟩ := h1
        refine ⟨u, fun h0 => (he n).2 ?_, hu.symm⟩
        rw [h0, zero_smul] at hu
        exact φ.injective (by rw [← hu, map_zero])
      choose u hu0 hu using hu
      refine ⟨u (n + 1) / u n, div_ne_zero (hu0 _) (hu0 _), fun i => ?_⟩
      have h1 := congrArg φ (h n i)
      have h2 : φ (c (n, i) • e (n + 1)) = c (n, i) • φ (e (n + 1)) := by
        rw [← algebraMap_smul A (c (n, i)), map_smul, algebraMap_smul]
      rw [h2, map_smul, hu, hu, smul_comm, h', smul_smul, smul_smul] at h1
      have h4 := smul_left_injective k (he' (n + 1)).2 h1
      field_simp [hu0 n]
      linear_combination h4
    · intro hs
      choose u hu0 hu using hs
      let a : ℕ → kˣ := fun n => ∏ m ∈ Finset.range n, Units.mk0 (u m) (hu0 m)
      have mkb : ∀ (R : PointModule k A gr) (v : ℕ → R.M), (∀ n, v n ∈ R.piece n ∧ v n ≠ 0) →
          ∃ b : Module.Basis ℕ k R.M, ∀ n, b n = v n := by
        intro R v hv
        have hli := R.internal.submodule_iSupIndep.linearIndependent _ (fun n => (hv n).1) (fun n => (hv n).2)
        have hsp : ⊤ ≤ Submodule.span k (Set.range v) := by
          rw [← R.internal.submodule_iSup_eq_top, Submodule.span_range_eq_iSup]
          exact iSup_mono (fun n => (span1 R n _ (hv n).1 (hv n).2).le)
        exact ⟨Module.Basis.mk hli hsp, fun n => Module.Basis.mk_apply _ _ _⟩
      obtain ⟨b, hb⟩ := mkb P e he
      obtain ⟨b', hb'⟩ := mkb Q e' he'
      let φ := b.equiv (b'.unitsSMul a) (Equiv.refl ℕ)
      have hφ : ∀ n, φ (e n) = (a n : k) • e' n := by
        intro n
        rw [← hb, b.equiv_apply, Equiv.refl_apply, Module.Basis.unitsSMul_apply, hb']
        rfl
      have hlin : ∀ (s : A) (m : P.M), φ (s • m) = s • φ m := by
        intro s
        have hs : s ∈ Algebra.adjoin k (Set.range x) := by rw [hgen]; trivial
        induction hs using Algebra.adjoin_induction with
        | mem s hs =>
          obtain ⟨i, rfl⟩ := hs
          intro m
          have : φ.toLinearMap ∘ₗ (DistribSMul.toLinearMap k P.M (x i))
              = (DistribSMul.toLinearMap k Q.M (x i)) ∘ₗ φ.toLinearMap := by
            refine b.ext (fun n => ?_)
            change φ (x i • b n) = x i • φ (b n)
            rw [hb, h, map_smul, hφ, hφ, smul_comm (x i), h', hu, smul_smul, smul_smul]
            congr 1
            simp only [a, Finset.prod_range_succ, Units.val_mul, Units.val_mk0]
            ring
          exact LinearMap.congr_fun this m
        | algebraMap r => intro m; rw [algebraMap_smul, algebraMap_smul, map_smul]
        | add s t _ _ hs ht => intro m; rw [add_smul, add_smul, map_add, hs, ht]
        | mul s t _ _ hs ht => intro m; rw [mul_smul, mul_smul, hs, ht]
      refine ⟨{ φ.toAddEquiv with map_smul' := fun s m => hlin s m }, fun n m hm => ?_⟩
      change φ m ∈ _
      rw [span1 P n (e n) (he n).1 (he n).2, Submodule.mem_span_singleton] at hm
      obtain ⟨r, rfl⟩ := hm
      rw [map_smul, hφ]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (he' n).1)

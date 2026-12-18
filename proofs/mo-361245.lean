import OMAStatements.S_mo_361245
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ExactSequence
import Mathlib.RingTheory.Finiteness.Basic

open CategoryTheory OMA.S_mo_361245

namespace OMA.P_mo_361245

universe u

section
variable {k : Type u} [Field k] (N : ℕ) (A : CDGA k)

private noncomputable def complZN : Submodule k (A.toComplex.X N) :=
  Classical.choose (Submodule.exists_isCompl (LinearMap.ker (A.toComplex.d N (N + 1)).hom))

private lemma isCompl_complZN :
    IsCompl (LinearMap.ker (A.toComplex.d N (N + 1)).hom) (complZN N A) :=
  Classical.choose_spec (Submodule.exists_isCompl (LinearMap.ker (A.toComplex.d N (N + 1)).hom))

private noncomputable def idealSub (n : ℕ) : Submodule k (A.toComplex.X n) :=
  if n < N then ⊥
  else if h : n = N then h ▸ complZN N A
  else ⊤

private lemma idealSub_lt {n : ℕ} (h : n < N) : idealSub N A n = ⊥ := by
  simp [idealSub, h]

private lemma idealSub_eq : idealSub N A N = complZN N A := by
  simp [idealSub]

private lemma idealSub_gt {n : ℕ} (h : N < n) : idealSub N A n = ⊤ := by
  have h1 : ¬ n < N := by omega
  have h2 : n ≠ N := by omega
  simp [idealSub, h1, h2]

private lemma d_maps_idealSub (i j : ℕ) :
    Submodule.map (A.toComplex.d i j).hom (idealSub N A i) ≤ idealSub N A j := by
  by_cases hij : j = i + 1
  · subst hij
    by_cases hi : i < N
    · rw [idealSub_lt N A hi, Submodule.map_bot]
      exact bot_le
    · rw [idealSub_gt N A (by omega : N < i + 1)]
      exact le_top
  · have hd0 : A.toComplex.d i j = 0 :=
      A.toComplex.shape i j (by simpa [ComplexShape.up_Rel] using Ne.symm hij)
    rw [hd0]
    intro y hy
    rcases hy with ⟨x, _, rfl⟩
    simp

private lemma idealSub_mul_left (hconn : ∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one)
    (i j : ℕ) (x : A.toComplex.X i) (y : A.toComplex.X j) (hy : y ∈ idealSub N A j) :
    A.mul i j x y ∈ idealSub N A (i + j) := by
  by_cases hj : j < N
  · rw [idealSub_lt N A hj, Submodule.mem_bot] at hy
    subst hy
    simp
  · by_cases hi : i = 0
    · subst hi
      obtain ⟨c, rfl⟩ := hconn x
      have h1 := A.one_mul j y
      have h0j : ∀ (m : ℕ) (hm : m = j) (z : A.toComplex.X m),
          DirectSum.of (fun n => (A.toComplex.X n : Type u)) m z =
            DirectSum.of (fun n => (A.toComplex.X n : Type u)) j y →
          z ∈ idealSub N A m := by
        rintro m rfl z hz
        have := DirectSum.of_injective (β := fun n => (A.toComplex.X n : Type u)) m hz
        rwa [this]
      rw [map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ c (h0j (0 + j) (Nat.zero_add j) _ h1)
    · rw [idealSub_gt N A (by omega)]
      trivial

private lemma idealSub_mul_right (hconn : ∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one)
    (i j : ℕ) (x : A.toComplex.X i) (y : A.toComplex.X j) (hx : x ∈ idealSub N A i) :
    A.mul i j x y ∈ idealSub N A (i + j) := by
  by_cases hi : i < N
  · rw [idealSub_lt N A hi, Submodule.mem_bot] at hx
    subst hx
    simp
  · by_cases hj : j = 0
    · subst hj
      obtain ⟨c, rfl⟩ := hconn y
      rw [map_smul, A.mul_one]
      exact Submodule.smul_mem _ c hx
    · rw [idealSub_gt N A (by omega)]
      trivial

private noncomputable def quotComplex : CochainComplex (ModuleCat.{u} k) ℕ where
  X n := ModuleCat.of k (A.toComplex.X n ⧸ idealSub N A n)
  d i j := ModuleCat.ofHom (Submodule.mapQ (idealSub N A i) (idealSub N A j)
    (A.toComplex.d i j).hom (Submodule.map_le_iff_le_comap.mp (d_maps_idealSub N A i j)))
  shape i j hij := by
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun a => ?_
    change Submodule.Quotient.mk ((A.toComplex.d i j).hom a) = 0
    rw [A.toComplex.shape i j hij]
    simp
  d_comp_d' i j l _ _ := by
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun a => ?_
    change Submodule.Quotient.mk ((A.toComplex.d j l).hom ((A.toComplex.d i j).hom a)) = 0
    have h0 : (A.toComplex.d j l).hom ((A.toComplex.d i j).hom a) = 0 := by
      change (A.toComplex.d i j ≫ A.toComplex.d j l) a = 0
      rw [A.toComplex.d_comp_d]
      rfl
    rw [h0]
    simp

private noncomputable def quotMul (hconn : ∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one)
    (i j : ℕ) :
    (quotComplex N A).X i →ₗ[k] (quotComplex N A).X j →ₗ[k] (quotComplex N A).X (i + j) :=
  Submodule.liftQ (idealSub N A i)
    { toFun := fun x =>
        Submodule.liftQ (idealSub N A j)
          ((Submodule.mkQ (idealSub N A (i + j))).comp (A.mul i j x))
          (by
            intro y hy
            change (Submodule.Quotient.mk (A.mul i j x y) :
              A.toComplex.X (i + j) ⧸ idealSub N A (i + j)) = 0
            exact (Submodule.Quotient.mk_eq_zero _).mpr (idealSub_mul_left N A hconn i j x y hy))
      map_add' := fun x₁ x₂ => by
        apply Submodule.linearMap_qext
        refine LinearMap.ext fun y => ?_
        change Submodule.Quotient.mk (A.mul i j (x₁ + x₂) y) =
          Submodule.Quotient.mk (A.mul i j x₁ y) + Submodule.Quotient.mk (A.mul i j x₂ y)
        rw [map_add, LinearMap.add_apply, Submodule.Quotient.mk_add]
      map_smul' := fun c x => by
        apply Submodule.linearMap_qext
        refine LinearMap.ext fun y => ?_
        change (Submodule.Quotient.mk (A.mul i j (c • x) y) :
            A.toComplex.X (i + j) ⧸ idealSub N A (i + j)) =
          c • Submodule.Quotient.mk (A.mul i j x y)
        rw [map_smul, LinearMap.smul_apply, Submodule.Quotient.mk_smul] }
    (by
      intro x hx
      rw [LinearMap.mem_ker]
      apply Submodule.linearMap_qext
      refine LinearMap.ext fun y => ?_
      change (Submodule.Quotient.mk (A.mul i j x y) :
        A.toComplex.X (i + j) ⧸ idealSub N A (i + j)) = 0
      exact (Submodule.Quotient.mk_eq_zero (R := k) (idealSub N A (i + j))).mpr
        (idealSub_mul_right N A hconn i j x y hx))

private noncomputable def quotMap : A.toComplex ⟶ quotComplex N A where
  f n := ModuleCat.ofHom (Submodule.mkQ (idealSub N A n))
  comm' i j _ := by
    ext x
    rfl

private lemma lmap_mkQ_of (m : ℕ) (z : A.toComplex.X m) :
    DirectSum.lmap (fun n => (idealSub N A n).mkQ)
      (DirectSum.of (fun n => (A.toComplex.X n : Type u)) m z) =
    DirectSum.of (fun n => ((quotComplex N A).X n : Type u)) m (Submodule.Quotient.mk z) :=
  DirectSum.lmap_lof (fun n => (idealSub N A n).mkQ) m z

private noncomputable def quotCDGA (hconn : ∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one) :
    CDGA k where
  toComplex := quotComplex N A
  mul := quotMul N A hconn
  one := Submodule.Quotient.mk A.one
  one_mul n x := by
    refine Submodule.Quotient.induction_on _ x fun a => ?_
    have h := congr_arg (DirectSum.lmap fun m => (idealSub N A m).mkQ) (A.one_mul n a)
    simp only [lmap_mkQ_of] at h
    exact h
  mul_one n x := by
    refine Submodule.Quotient.induction_on _ x fun a => ?_
    change Submodule.Quotient.mk (A.mul n 0 a A.one) = Submodule.Quotient.mk a
    rw [A.mul_one]
  mul_assoc i j l x y z := by
    refine Submodule.Quotient.induction_on _ x fun a => ?_
    refine Submodule.Quotient.induction_on _ y fun b => ?_
    refine Submodule.Quotient.induction_on _ z fun c => ?_
    have h := congr_arg (DirectSum.lmap fun m => (idealSub N A m).mkQ) (A.mul_assoc i j l a b c)
    simp only [lmap_mkQ_of] at h
    exact h
  mul_comm i j x y := by
    refine Submodule.Quotient.induction_on _ x fun a => ?_
    refine Submodule.Quotient.induction_on _ y fun b => ?_
    have h := congr_arg (DirectSum.lmap fun m => (idealSub N A m).mkQ) (A.mul_comm i j a b)
    simp only [map_smul, lmap_mkQ_of] at h
    exact h
  d_mul i j x y := by
    refine Submodule.Quotient.induction_on _ x fun a => ?_
    refine Submodule.Quotient.induction_on _ y fun b => ?_
    have h := congr_arg (DirectSum.lmap fun m => (idealSub N A m).mkQ) (A.d_mul i j a b)
    simp only [map_add, map_smul, lmap_mkQ_of] at h
    exact h

private noncomputable def quotCDGAHom (hconn : ∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one) :
    CDGAHom A (quotCDGA N A hconn) where
  toHom := quotMap N A
  map_one := rfl
  map_mul i j x y := rfl

private lemma quotCDGA_subsingleton (hconn : ∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one)
    (n : ℕ) (hn : N < n) : Subsingleton ((quotCDGA N A hconn).toComplex.X n) := by
  change Subsingleton (A.toComplex.X n ⧸ idealSub N A n)
  rw [idealSub_gt N A hn]
  infer_instance

private lemma quotCDGA_finite (hconn : ∀ x : A.toComplex.X 0, ∃ c : k, x = c • A.one)
    (hfin : ∀ n : ℕ, Module.Finite k (A.toComplex.X n)) :
    Module.Finite k (DirectSum ℕ (fun n => ((quotCDGA N A hconn).toComplex.X n : Type u))) := by
  haveI : ∀ n : Fin (N + 1), Module.Finite k ((quotCDGA N A hconn).toComplex.X n.val) := fun n =>
    Module.Finite.of_surjective (Submodule.mkQ (idealSub N A n.val)) (Submodule.mkQ_surjective _)
  let e : (∀ n : Fin (N + 1), (quotCDGA N A hconn).toComplex.X n.val) →ₗ[k]
      DirectSum ℕ (fun n => ((quotCDGA N A hconn).toComplex.X n : Type u)) :=
    { toFun := fun f => ∑ n : Fin (N + 1), DirectSum.lof k ℕ _ n.val (f n)
      map_add' := fun f g => by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [map_smul, Finset.smul_sum] }
  have he_surj : Function.Surjective e := by
    intro x
    refine ⟨fun n => x n.val, ?_⟩
    ext m
    have hsum : (e fun n => x n.val) m =
        ∑ n : Fin (N + 1), (DirectSum.of (fun m => ((quotCDGA N A hconn).toComplex.X m : Type u))
          n.val (x n.val)) m := by
      change (∑ n : Fin (N + 1), DirectSum.of (fun m => ((quotCDGA N A hconn).toComplex.X m : Type u))
        n.val (x n.val)) m = _
      exact DFinsupp.finsetSum_apply _ _ _
    rw [hsum]
    by_cases hm : m < N + 1
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · exact DirectSum.of_eq_same (β := fun m => ((quotCDGA N A hconn).toComplex.X m : Type u)) m (x m)
      · intro b _ hb
        have hne : m ≠ b.val := fun h => hb (Fin.ext h.symm)
        exact DirectSum.of_eq_of_ne (β := fun m => ((quotCDGA N A hconn).toComplex.X m : Type u))
          b.val m (x b.val) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsub : Subsingleton ((quotCDGA N A hconn).toComplex.X m) :=
        quotCDGA_subsingleton N A hconn m (by omega)
      exact Subsingleton.elim _ _
  exact Module.Finite.of_surjective e he_surj

private lemma quotMap_quasiIso (hvan : ∀ n : ℕ, N < n → Subsingleton (A.toComplex.homology n)) :
    QuasiIso (quotMap N A) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let S₁ := A.toComplex.sc n
  let S₂ := (quotComplex N A).sc n
  let φ : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} k) _ n).map (quotMap N A)
  change IsIso (ShortComplex.homologyMap φ)
  rw [ConcreteCategory.isIso_iff_bijective]
  by_cases hgt : N < n
  · haveI : Subsingleton S₁.homology := hvan n hgt
    haveI : Subsingleton S₂.X₂ := by
      change Subsingleton (A.toComplex.X n ⧸ idealSub N A n)
      rw [idealSub_gt N A hgt]
      infer_instance
    haveI : Subsingleton S₂.cycles :=
      Function.Injective.subsingleton ((ModuleCat.mono_iff_injective S₂.iCycles).mp inferInstance)
    haveI : Subsingleton S₂.homology :=
      Function.Surjective.subsingleton ((ModuleCat.epi_iff_surjective S₂.homologyπ).mp inferInstance)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · have hle : n ≤ N := by omega
    have hnext : (ComplexShape.up ℕ).next n = n + 1 :=
      ComplexShape.next_eq' (ComplexShape.up ℕ) rfl
    have hker_compl : ∀ a : A.toComplex.X n,
        (A.toComplex.d n ((ComplexShape.up ℕ).next n)).hom a = 0 →
        a ∈ idealSub N A n → a = 0 := by
      intro a ha hmem
      by_cases hlt : n < N
      · rw [idealSub_lt N A hlt, Submodule.mem_bot] at hmem
        exact hmem
      · have hnN : n = N := by omega
        subst hnN
        rw [hnext] at ha
        have ha' : a ∈ LinearMap.ker (A.toComplex.d n (n + 1)).hom := ha
        have hc : a ∈ complZN n A := by simpa [idealSub_eq] using hmem
        have hmem2 : a ∈ LinearMap.ker (A.toComplex.d n (n + 1)).hom ⊓ complZN n A := ⟨ha', hc⟩
        rw [(isCompl_complZN n A).disjoint.eq_bot] at hmem2
        exact hmem2
    have hπ₁_surj : Function.Surjective S₁.homologyπ :=
      (ModuleCat.epi_iff_surjective S₁.homologyπ).mp inferInstance
    have hπ₂_surj : Function.Surjective S₂.homologyπ :=
      (ModuleCat.epi_iff_surjective S₂.homologyπ).mp inferInstance
    have hi₁_inj : Function.Injective S₁.iCycles :=
      (ModuleCat.mono_iff_injective S₁.iCycles).mp inferInstance
    have hi₂_inj : Function.Injective S₂.iCycles :=
      (ModuleCat.mono_iff_injective S₂.iCycles).mp inferInstance
    constructor
    · -- Injectivity of H^n(φ)
      intro x₁ x₂ hx
      obtain ⟨c₁, rfl⟩ := hπ₁_surj x₁
      obtain ⟨c₂, rfl⟩ := hπ₁_surj x₂
      rw [← sub_eq_zero, ← map_sub]
      rw [← sub_eq_zero, ← map_sub, ← map_sub] at hx
      set c := c₁ - c₂
      have hcomm : ShortComplex.homologyMap φ (S₁.homologyπ c) =
          S₂.homologyπ (ShortComplex.cyclesMap φ c) := by
        rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality φ,
          ConcreteCategory.comp_apply]
      rw [hcomm] at hx
      have hmem_im : ∃ b : S₂.X₁, S₂.f b = S₂.iCycles (ShortComplex.cyclesMap φ c) := by
        let q : S₂.cycles ⟶ ModuleCat.of k (S₂.cycles ⧸ LinearMap.range S₂.toCycles.hom) :=
          ModuleCat.ofHom (Submodule.mkQ (LinearMap.range S₂.toCycles.hom))
        have hq0 : S₂.toCycles ≫ q = 0 := by
          apply ModuleCat.hom_ext
          refine LinearMap.ext fun b => ?_
          change Submodule.Quotient.mk (S₂.toCycles.hom b) =
            (0 : S₂.cycles ⧸ LinearMap.range S₂.toCycles.hom)
          exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, rfl⟩
        let d : S₂.homology ⟶ ModuleCat.of k (S₂.cycles ⧸ LinearMap.range S₂.toCycles.hom) :=
          S₂.homologyIsCokernel.desc (Limits.CokernelCofork.ofπ q hq0)
        have hqd : S₂.homologyπ ≫ d = q :=
          S₂.homologyIsCokernel.fac (Limits.CokernelCofork.ofπ q hq0) Limits.WalkingParallelPair.one
        have hqz : q (ShortComplex.cyclesMap φ c) = 0 := by
          rw [← hqd, ConcreteCategory.comp_apply, hx, map_zero]
        have hmem : ShortComplex.cyclesMap φ c ∈ LinearMap.range S₂.toCycles.hom :=
          (Submodule.Quotient.mk_eq_zero _).mp hqz
        obtain ⟨b, hb⟩ := hmem
        refine ⟨b, ?_⟩
        have := congr_arg S₂.iCycles hb
        rw [← ConcreteCategory.comp_apply, ShortComplex.toCycles_i] at this
        exact this
      obtain ⟨b, hb⟩ := hmem_im
      obtain ⟨a_prev, rfl⟩ := (Submodule.mkQ_surjective (idealSub N A ((ComplexShape.up ℕ).prev n))) b
      let a_prev' : S₁.X₁ := a_prev
      let diff : A.toComplex.X n := S₁.iCycles c - S₁.f a_prev'
      have hdiff_mem : diff ∈ idealSub N A n := by
        rw [← Submodule.Quotient.mk_eq_zero]
        have h1 : φ.τ₂ (S₁.iCycles c) = S₂.iCycles (ShortComplex.cyclesMap φ c) := by
          rw [← ConcreteCategory.comp_apply, ← ShortComplex.cyclesMap_i φ, ConcreteCategory.comp_apply]
        have h2 : φ.τ₂ (S₁.f a_prev') = S₂.f (φ.τ₁ a_prev') := by
          rw [← ConcreteCategory.comp_apply, ← φ.comm₁₂, ConcreteCategory.comp_apply]
        change φ.τ₂ (S₁.iCycles c - S₁.f a_prev') = 0
        rw [map_sub, h1, h2, ← hb]
        exact sub_self _
      have hdiff_ker : (A.toComplex.d n ((ComplexShape.up ℕ).next n)).hom diff = 0 := by
        have hc_ker : S₁.g (S₁.iCycles c) = 0 := by
          rw [← ConcreteCategory.comp_apply, S₁.iCycles_g]; rfl
        have hf_ker : S₁.g (S₁.f a_prev') = 0 := by
          rw [← ConcreteCategory.comp_apply, S₁.zero]; rfl
        change S₁.g (S₁.iCycles c - S₁.f a_prev') = 0
        rw [map_sub, hc_ker, hf_ker, sub_self]
      have hdiff_zero : diff = 0 := hker_compl diff hdiff_ker hdiff_mem
      have hc_eq : S₁.toCycles a_prev' = c := by
        apply hi₁_inj
        rw [← ConcreteCategory.comp_apply, S₁.toCycles_i]
        exact (sub_eq_zero.mp hdiff_zero).symm
      rw [← hc_eq, ← ConcreteCategory.comp_apply, S₁.toCycles_comp_homologyπ]
      rfl
    · -- Surjectivity of H^n(φ)
      intro y
      obtain ⟨c₂, rfl⟩ := hπ₂_surj y
      obtain ⟨a, ha⟩ := Submodule.mkQ_surjective (idealSub N A n) (S₂.iCycles c₂)
      have ha_lift : ∃ a' : A.toComplex.X n,
          (idealSub N A n).mkQ a' = S₂.iCycles c₂ ∧
          (A.toComplex.d n ((ComplexShape.up ℕ).next n)).hom a' = 0 := by
        by_cases hlt : n < N
        · refine ⟨a, ha, ?_⟩
          have hda_mem : (A.toComplex.d n ((ComplexShape.up ℕ).next n)).hom a ∈
              idealSub N A ((ComplexShape.up ℕ).next n) := by
            rw [← Submodule.Quotient.mk_eq_zero]
            let a₀ : S₁.X₂ := a
            have h1 : φ.τ₃ (S₁.g a₀) = S₂.g (φ.τ₂ a₀) := by
              rw [← ConcreteCategory.comp_apply, ← φ.comm₂₃, ConcreteCategory.comp_apply]
            have h2 : S₂.g (S₂.iCycles c₂) = 0 := by
              rw [← ConcreteCategory.comp_apply, S₂.iCycles_g]; rfl
            change φ.τ₃ (S₁.g a) = 0
            rw [h1]
            change S₂.g ((idealSub N A n).mkQ a) = 0
            rw [ha, h2]
          by_cases hlt2 : n + 1 < N
          · rw [hnext, idealSub_lt N A hlt2, Submodule.mem_bot] at hda_mem
            rw [hnext]
            exact hda_mem
          · have hnextN : n + 1 = N := by omega
            have hda_ker : (A.toComplex.d (n + 1) (n + 2)).hom
                ((A.toComplex.d n (n + 1)).hom a) = 0 := by
              change (A.toComplex.d n (n + 1) ≫ A.toComplex.d (n + 1) (n + 2)) a = 0
              rw [A.toComplex.d_comp_d]
              rfl
            rw [hnext] at hda_mem ⊢
            have hda_compl : (A.toComplex.d n (n + 1)).hom a ∈
                hnextN ▸ complZN N A := by
              cases hnextN
              simpa [idealSub_eq] using hda_mem
            cases hnextN
            have hmem2 : (A.toComplex.d n (n + 1)).hom a ∈
                LinearMap.ker (A.toComplex.d (n + 1) (n + 1 + 1)).hom ⊓ complZN (n + 1) A :=
              ⟨hda_ker, hda_compl⟩
            rw [(isCompl_complZN (n + 1) A).disjoint.eq_bot] at hmem2
            exact hmem2
        · have hnN : n = N := by omega
          subst hnN
          have hcod : a ∈ LinearMap.ker (A.toComplex.d n (n + 1)).hom ⊔ complZN n A := by
            rw [(isCompl_complZN n A).codisjoint.eq_top]; trivial
          rw [Submodule.mem_sup] at hcod
          obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := hcod
          refine ⟨a₁, ?_, by rw [hnext]; exact ha₁⟩
          have ha₂0 : (idealSub n A n).mkQ a₂ = 0 := by
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, idealSub_eq]
            exact ha₂
          rw [← ha, ← ha₁₂, map_add, ha₂0, add_zero]
      obtain ⟨a', ha'_mk, ha'_ker⟩ := ha_lift
      let a'' : S₁.X₂ := a'
      let v : ModuleCat.of k k ⟶ S₁.X₂ := ModuleCat.ofHom (LinearMap.toSpanSingleton k S₁.X₂ a'')
      have hv0 : v ≫ S₁.g = 0 := by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun x => ?_
        change S₁.g (x • a'') = 0
        rw [map_smul]
        have : S₁.g a'' = 0 := ha'_ker
        rw [this, smul_zero]
      let c₁ : S₁.cycles := S₁.liftCycles v hv0 (1 : k)
      have hc₁ : S₁.iCycles c₁ = a' := by
        change (S₁.liftCycles v hv0 ≫ S₁.iCycles) (1 : k) = a'
        rw [S₁.liftCycles_i]
        change (1 : k) • a' = a'
        rw [one_smul]
      refine ⟨S₁.homologyπ c₁, ?_⟩
      have hcomm : ShortComplex.homologyMap φ (S₁.homologyπ c₁) =
          S₂.homologyπ (ShortComplex.cyclesMap φ c₁) := by
        rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality φ,
          ConcreteCategory.comp_apply]
      rw [hcomm]
      congr 1
      apply hi₂_inj
      rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i φ, ConcreteCategory.comp_apply,
        hc₁]
      exact ha'_mk

end

end OMA.P_mo_361245

theorem OMA.solution : type_of% @OMA.S_mo_361245.main := by
  intro k _ N A hconn hfin hvan
  refine ⟨OMA.P_mo_361245.quotCDGA N A hconn, OMA.P_mo_361245.quotCDGAHom N A hconn,
    OMA.P_mo_361245.quotCDGA_subsingleton N A hconn,
    OMA.P_mo_361245.quotCDGA_finite N A hconn hfin,
    fun n => Submodule.mkQ_surjective _,
    OMA.P_mo_361245.quotMap_quasiIso N A hvan⟩

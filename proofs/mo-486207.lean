import OMAStatements.S_mo_486207
import Mathlib.RingTheory.Finiteness.Basic

namespace OMA.S_mo_486207_Proof

open OMA.S_mo_486207

private def repEquiv {A : Type} [CommRing A] {r s : ℕ} (D : Matrix (Fin s) (Fin r) A)
    (M : Type) [AddCommGroup M] [Module A M] :
    H0 D M ≃ₗ[A] (repMod D →ₗ[A] M) where
  toFun v :=
    Submodule.liftQ (LinearMap.range (Matrix.mulVecLin D.transpose))
      { toFun := fun w => ∑ j : Fin r, w j • v.1 j
        map_add' := fun w₁ w₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a w => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
      (by
        intro w hw
        rcases hw with ⟨y, rfl⟩
        rw [LinearMap.mem_ker]
        change ∑ j : Fin r, (Matrix.mulVecLin D.transpose y) j • v.1 j = 0
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        calc
          ∑ j : Fin r, (∑ i : Fin s, D i j * y i) • v.1 j
              = ∑ j : Fin r, ∑ i : Fin s, y i • (D i j • v.1 j) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_smul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [mul_comm, mul_smul]
          _ = ∑ i : Fin s, y i • (∑ j : Fin r, D i j • v.1 j) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.smul_sum]
          _ = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                have hv : ∑ j : Fin r, D i j • v.1 j = 0 := by
                  simpa [dM] using congr_fun (LinearMap.mem_ker.mp v.2) i
                rw [hv, smul_zero])
  map_add' v₁ v₂ := by
    apply Submodule.linearMap_qext
    ext w
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    apply Submodule.linearMap_qext
    ext w
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, SetLike.val_smul, Pi.smul_apply, RingHom.id_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  invFun φ :=
    ⟨fun j => φ (Submodule.Quotient.mk (Pi.single j (1 : A))), by
      rw [LinearMap.mem_ker]
      ext i
      change ∑ j : Fin r, D i j • φ (Submodule.Quotient.mk (Pi.single j (1 : A))) = 0
      simp_rw [← map_smul]
      rw [← map_sum]
      have hsum :
          (∑ j : Fin r, D i j • (Submodule.Quotient.mk (Pi.single j (1 : A)) : repMod D)) =
          Submodule.Quotient.mk (Matrix.mulVecLin D.transpose (Pi.single i (1 : A))) := by
        simp_rw [← Submodule.Quotient.mk_smul]
        change (∑ j : Fin r, Submodule.mkQ _ (D i j • Pi.single j (1 : A))) =
          Submodule.mkQ _ (Matrix.mulVecLin D.transpose (Pi.single i (1 : A)))
        rw [← map_sum]
        congr 1
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hsum]
      have h0 : (Submodule.Quotient.mk (Matrix.mulVecLin D.transpose (Pi.single i (1 : A))) : repMod D) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨Pi.single i 1, rfl⟩
      rw [h0, map_zero]⟩
  left_inv v := by
    ext j
    simp [Pi.single_apply]
  right_inv φ := by
    apply Submodule.linearMap_qext
    ext w
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.single_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma repEquiv_pullbackMap {A : Type} [CommRing A] {r s : ℕ}
    (D : Matrix (Fin s) (Fin r) A) (u : H0 D A)
    (M : Type) [AddCommGroup M] [Module A M] (m : M) (x : repMod D) :
    repEquiv D M (pullbackMap D u M m) x = dualUnit D u x • m := by
  induction x using Submodule.Quotient.induction_on with
  | _ w =>
      change ∑ j : Fin r, w j • (u.1 j • m) = (∑ j : Fin r, w j * u.1 j) • m
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _

private lemma part1 (A : Type) [CommRing A] (r s : ℕ) (D : Matrix (Fin s) (Fin r) A)
    (M : Type) [AddCommGroup M] [Module A M] :
    Nonempty (H0 D M ≃ₗ[A] (repMod D →ₗ[A] M)) ∧ Module.Finite A (repMod D) :=
  ⟨⟨repEquiv D M⟩, Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)⟩

private lemma part2 (A : Type) [CommRing A] (r s : ℕ) (D : Matrix (Fin s) (Fin r) A) (u : H0 D A)
    (hfib : ∀ (𝔪 : Ideal A) [𝔪.IsMaximal], Function.Bijective (pullbackMap D u (A ⧸ 𝔪))) :
    Function.Bijective (dualUnit D u) ∧
    (∀ (M : Type) [AddCommGroup M] [Module A M], Function.Bijective (pullbackMap D u M)) ∧
    (∀ (B : Type) [CommRing B] [Algebra A B], Function.Bijective (pullbackMap D u B)) := by
  have hsurj : Function.Surjective (dualUnit D u) := by
    have hrange : LinearMap.range (dualUnit D u) = ⊤ := by
      by_contra hne
      obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal (LinearMap.range (dualUnit D u)) hne
      have hinj := (hfib 𝔪).1
      have h10 : (1 : A ⧸ 𝔪) ≠ 0 := by
        intro h1
        have h1m : (1 : A) ∈ 𝔪 := (Ideal.Quotient.eq_zero_iff_mem).mp h1
        exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1m isUnit_one)
      have heq : pullbackMap D u (A ⧸ 𝔪) 1 = pullbackMap D u (A ⧸ 𝔪) 0 := by
        ext j
        simp only [pullbackMap, LinearMap.coe_mk, AddHom.coe_mk, smul_zero]
        have huj : u.1 j ∈ 𝔪 := by
          apply hle
          refine ⟨Submodule.Quotient.mk (Pi.single j 1), ?_⟩
          simp [dualUnit, Pi.single_apply]
        change Ideal.Quotient.mk 𝔪 (u.1 j * 1) = 0
        rw [mul_one]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr huj
      exact h10 (hinj heq)
    intro a
    have ha : a ∈ LinearMap.range (dualUnit D u) := hrange.symm ▸ Submodule.mem_top
    exact ha
  have hinj : Function.Injective (dualUnit D u) := by
    rw [← LinearMap.ker_eq_bot]
    obtain ⟨x₀, hx₀⟩ := hsurj 1
    let K := LinearMap.ker (dualUnit D u)
    let proj : repMod D →ₗ[A] K :=
      { toFun := fun x => ⟨x - dualUnit D u x • x₀, by
          rw [LinearMap.mem_ker, map_sub, map_smul, hx₀, smul_eq_mul, mul_one, sub_self]⟩
        map_add' := fun x y => by
          ext; simp [add_smul]; abel
        map_smul' := fun a x => by
          ext; simp [smul_sub, smul_smul] }
    have hproj_surj : Function.Surjective proj := by
      intro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      ext
      simp [proj, LinearMap.mem_ker.mp hk]
    have hK_fin : Module.Finite A K := by
      haveI : Module.Finite A (repMod D) :=
        Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
      exact Module.Finite.of_surjective proj hproj_surj
    by_contra hK_ne
    have hbot_ne : (⊥ : Submodule A K) ≠ ⊤ := by
      intro hbt
      apply hK_ne
      rw [eq_bot_iff]
      intro k hk
      have hmem : (⟨k, hk⟩ : K) ∈ (⊥ : Submodule A K) := hbt.symm ▸ Submodule.mem_top
      exact congrArg Subtype.val hmem
    obtain ⟨N, hN_max⟩ : ∃ N : Submodule A K, IsCoatom N := by
      obtain ⟨s, hs⟩ := hK_fin.fg_top
      have hzorn : ∃ N, Maximal (fun P : Submodule A K => P ∈ {P : Submodule A K | P ≠ ⊤}) N := by
        apply zorn_le₀
        intro c hc hchain
        by_cases hne : c.Nonempty
        · refine ⟨sSup c, ?_, fun P hP => le_sSup hP⟩
          intro htop
          have hsub : (s : Set K) ⊆ (sSup c : Submodule A K) := fun x _ => htop.symm ▸ Submodule.mem_top
          have hfin : ∀ t : Finset K, (t : Set K) ⊆ (sSup c : Submodule A K) → ∃ P ∈ c, (t : Set K) ⊆ P := by
            classical
            intro t
            induction t using Finset.induction_on with
            | empty =>
                intro _
                rcases hne with ⟨P, hP⟩
                exact ⟨P, hP, by simp⟩
            | @insert a t _ ih =>
                intro hsub'
                have ha : a ∈ sSup c := hsub' (Finset.mem_insert_self a t)
                rw [Submodule.mem_sSup_of_directed hne hchain.directedOn] at ha
                rcases ha with ⟨P₁, hP₁, haP₁⟩
                obtain ⟨P₂, hP₂, htP₂⟩ := ih (fun x hx => hsub' (Finset.mem_insert_of_mem hx))
                rcases hchain.total hP₁ hP₂ with h12 | h21
                · refine ⟨P₂, hP₂, ?_⟩
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hxt
                  · exact h12 haP₁
                  · exact htP₂ hxt
                · refine ⟨P₁, hP₁, ?_⟩
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hxt
                  · exact haP₁
                  · exact h21 (htP₂ hxt)
          rcases hfin s hsub with ⟨P, hP, hsP⟩
          apply hc hP
          rw [eq_top_iff, ← hs, Submodule.span_le]
          exact hsP
        · refine ⟨⊥, hbot_ne, fun P hP => absurd ⟨P, hP⟩ hne⟩
      rcases hzorn with ⟨N, hN_max⟩
      refine ⟨N, hN_max.1, fun P hNP => ?_⟩
      by_contra hP_ne
      exact hNP.not_ge (hN_max.2 hP_ne hNP.le)
    have hN_ne : N ≠ ⊤ := hN_max.1
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : K, k₀ ∉ N := by
      by_contra hall
      push Not at hall
      apply hN_ne
      rw [eq_top_iff]
      intro k _
      exact hall k
    let 𝔪 : Ideal A :=
      { carrier := {a : A | a • k₀ ∈ N}
        add_mem' := fun {a b} ha hb => by change (a + b) • k₀ ∈ N; rw [add_smul]; exact N.add_mem ha hb
        zero_mem' := by change (0 : A) • k₀ ∈ N; rw [zero_smul]; exact N.zero_mem
        smul_mem' := fun c {a} ha => by change (c * a) • k₀ ∈ N; rw [mul_smul]; exact N.smul_mem c ha }
    have h𝔪_mem : ∀ a : A, a ∈ 𝔪 ↔ a • k₀ ∈ N := fun _ => Iff.rfl
    have h𝔪_max : 𝔪.IsMaximal := by
      rw [Ideal.isMaximal_iff]
      refine ⟨fun h1 => hk₀ (by simpa using (h𝔪_mem 1).mp h1), ?_⟩
      intro J a hle ha hmem
      have hak : a • k₀ ∉ N := fun h => ha ((h𝔪_mem a).mpr h)
      have hsup : N ⊔ Submodule.span A {a • k₀} = ⊤ :=
        hN_max.2 _ (lt_of_le_of_ne le_sup_left (fun heq => hak (heq.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
      have hk0_mem : k₀ ∈ N ⊔ Submodule.span A {a • k₀} := hsup.symm ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hk0_mem
      rcases hk0_mem with ⟨n, hn, z, hz, hsum⟩
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨b, rfl⟩
      have h1 : (1 - b * a) • k₀ ∈ N := by
        have heq : (1 - b * a) • k₀ = n := by
          apply Subtype.ext
          simp only [SetLike.val_smul, sub_smul, one_smul, mul_smul]
          exact (congrArg Subtype.val (eq_sub_of_add_eq hsum)).symm
        rw [heq]
        exact hn
      have h1m : 1 - b * a ∈ J := hle ((h𝔪_mem _).mpr h1)
      have hba : b * a ∈ J := J.mul_mem_left b hmem
      have : (1 - b * a) + b * a ∈ J := J.add_mem h1m hba
      simpa using this
    letI : 𝔪.IsMaximal := h𝔪_max
    have hN_span : N ⊔ Submodule.span A {k₀} = ⊤ :=
      hN_max.2 _ (lt_of_le_of_ne le_sup_left (fun heq => hk₀ (heq.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
    let f : (A ⧸ 𝔪) →ₗ[A] (K ⧸ N) :=
      Submodule.liftQ 𝔪
        { toFun := fun a => Submodule.Quotient.mk (a • k₀)
          map_add' := fun a b => by simp [add_smul]
          map_smul' := fun a b => by simp [mul_smul] }
        (by
          intro a ha
          rw [LinearMap.mem_ker]
          change Submodule.Quotient.mk (a • k₀) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact (h𝔪_mem a).mp ha)
    have hf_bij : Function.Bijective f := by
      constructor
      · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro x hx
        induction x using Submodule.Quotient.induction_on with
        | _ a =>
            rw [LinearMap.mem_ker] at hx
            change Submodule.Quotient.mk (a • k₀) = 0 at hx
            rw [Submodule.Quotient.mk_eq_zero] at hx
            exact (Submodule.Quotient.mk_eq_zero _).mpr ((h𝔪_mem a).mpr hx)
      · intro y
        induction y using Submodule.Quotient.induction_on with
        | _ k =>
            have hk_mem : k ∈ N ⊔ Submodule.span A {k₀} := hN_span.symm ▸ Submodule.mem_top
            rw [Submodule.mem_sup] at hk_mem
            rcases hk_mem with ⟨n, hn, z, hz, hsum⟩
            rw [Submodule.mem_span_singleton] at hz
            rcases hz with ⟨a, rfl⟩
            refine ⟨Ideal.Quotient.mk 𝔪 a, ?_⟩
            change Submodule.Quotient.mk (a • k₀) = Submodule.Quotient.mk k
            rw [Submodule.Quotient.eq]
            have hsub : a • k₀ - k = -n := by
              rw [← hsum]
              abel
            rw [hsub]
            exact N.neg_mem hn
    let eKN : (K ⧸ N) ≃ₗ[A] (A ⧸ 𝔪) := (LinearEquiv.ofBijective f hf_bij).symm
    let ψ : repMod D →ₗ[A] (A ⧸ 𝔪) := eKN.toLinearMap.comp ((Submodule.mkQ N).comp proj)
    obtain ⟨m, hm⟩ := (hfib 𝔪).2 ((repEquiv D (A ⧸ 𝔪)).symm ψ)
    have hψ_eq : ∀ x : repMod D, ψ x = dualUnit D u x • m := by
      intro x
      have h1 := congrArg (fun v => repEquiv D (A ⧸ 𝔪) v x) hm
      rw [repEquiv_pullbackMap, LinearEquiv.apply_symm_apply] at h1
      exact h1.symm
    have hm0 : m = 0 := by
      have h0 := hψ_eq x₀
      rw [hx₀, one_smul] at h0
      have hproj0 : proj x₀ = 0 := by
        ext
        simp [proj, hx₀]
      have hψ0 : ψ x₀ = 0 := by
        simp [ψ, hproj0]
      rw [hψ0] at h0
      exact h0.symm
    have hψ_k0 : ψ k₀.1 = 0 := by
      rw [hψ_eq k₀.1, hm0, smul_zero]
    have hproj_k0 : proj k₀.1 = k₀ := by
      ext
      simp [proj, LinearMap.mem_ker.mp k₀.2]
    have hmk_k0 : Submodule.Quotient.mk (p := N) k₀ = 0 := by
      apply eKN.injective
      rw [map_zero]
      simpa [ψ, hproj_k0] using hψ_k0
    exact hk₀ ((Submodule.Quotient.mk_eq_zero _).mp hmk_k0)
  have hbij : Function.Bijective (dualUnit D u) := ⟨hinj, hsurj⟩
  have hmod : ∀ (M : Type) [AddCommGroup M] [Module A M], Function.Bijective (pullbackMap D u M) := by
    intro M _ _
    let eDual : repMod D ≃ₗ[A] A := LinearEquiv.ofBijective (dualUnit D u) hbij
    let eRep := repEquiv D M
    have hcomp : Function.Bijective (eRep.toLinearMap.comp (pullbackMap D u M)) := by
      constructor
      · intro m₁ m₂ h
        have h1 := congrArg (fun φ => φ (eDual.symm 1)) h
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
        rw [repEquiv_pullbackMap, repEquiv_pullbackMap] at h1
        have he1 : dualUnit D u (eDual.symm 1) = 1 := eDual.apply_symm_apply 1
        rw [he1, one_smul, one_smul] at h1
        exact h1
      · intro φ
        refine ⟨φ (eDual.symm 1), ?_⟩
        apply LinearMap.ext
        intro x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [repEquiv_pullbackMap]
        have hx : x = dualUnit D u x • eDual.symm 1 := by
          apply eDual.injective
          rw [map_smul, eDual.apply_symm_apply, smul_eq_mul, mul_one]
          rfl
        conv_rhs => rw [hx]
        rw [map_smul]
    exact ⟨fun m₁ m₂ h => hcomp.1 (congrArg eRep h),
      fun v => by
        obtain ⟨m, hm⟩ := hcomp.2 (eRep v)
        exact ⟨m, eRep.injective hm⟩⟩
  exact ⟨hbij, hmod, fun B _ _ => hmod B⟩

private lemma part3 :
    ((∀ (A : Type) [CommRing A] (r s : ℕ) (D : Matrix (Fin s) (Fin r) A) (u : H0 D A),
      (∀ (M : Type) [AddCommGroup M] [Module A M], Function.Bijective (pullbackMap D u M)) →
      (∀ (𝔪 : Ideal A) [𝔪.IsMaximal], Function.Bijective (pullbackMap D u (A ⧸ 𝔪)))) ∧
     (let D4 : Matrix (Fin 1) (Fin 1) (ZMod 4) := Matrix.of fun _ _ => (2 : ZMod 4)
      (∀ (𝔪 : Ideal (ZMod 4)) [𝔪.IsMaximal],
        Nonempty (H0 D4 (ZMod 4 ⧸ 𝔪) ≃ₗ[ZMod 4] (ZMod 4 ⧸ 𝔪))) ∧
      (∀ u : H0 D4 (ZMod 4), ¬ Function.Bijective (pullbackMap D4 u (ZMod 4))))) := by
  refine ⟨fun A _ r s D u hM 𝔪 _ => hM (A ⧸ 𝔪), ?_, ?_⟩
  · intro 𝔪 hmax
    have h2m : (2 : ZMod 4) ∈ 𝔪 := by
      have hsq : (2 : ZMod 4) * (2 : ZMod 4) ∈ 𝔪 := by
        have h0 : (2 : ZMod 4) * (2 : ZMod 4) = 0 := by decide
        rw [h0]
        exact 𝔪.zero_mem
      exact (hmax.isPrime.mem_or_mem hsq).elim id id
    refine ⟨{
      toFun := fun v => v.1 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨fun _ => x, by
        rw [LinearMap.mem_ker]
        ext i
        fin_cases i
        simp only [dM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Pi.zero_apply]
        induction x using Submodule.Quotient.induction_on with
        | _ a =>
            change Ideal.Quotient.mk 𝔪 (2 * a) = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (𝔪.mul_mem_right a h2m)⟩
      left_inv := fun v => by ext i; fin_cases i; rfl
      right_inv := fun _ => rfl }⟩
  · intro u hbij
    have hu : (2 : ZMod 4) * u.1 0 = 0 := by
      simpa [dM] using congr_fun (LinearMap.mem_ker.mp u.2) 0
    have heq : pullbackMap (Matrix.of fun (_ _ : Fin 1) => (2 : ZMod 4)) u (ZMod 4) 2 =
        pullbackMap (Matrix.of fun (_ _ : Fin 1) => (2 : ZMod 4)) u (ZMod 4) 0 := by
      ext i
      fin_cases i
      change u.1 0 * 2 = u.1 0 * 0
      rw [mul_zero, mul_comm]
      exact hu
    have h20 : (2 : ZMod 4) = 0 := hbij.1 heq
    exact absurd h20 (by decide)

private lemma part4 (A : Type) [CommRing A] (k : ℕ) [NeZero k]
    (M : Type) [AddCommGroup M] [Module A M] :
    Function.Bijective (pullbackMap (neronGonDiff A k) (neronGonUnit A k) M) ∧
    Nonempty (((Fin k → M) ⧸ LinearMap.range (dM (neronGonDiff A k) M)) ≃ₗ[A] M) := by
  have hdM : ∀ (v : Fin k → M) (i : Fin k),
      dM (neronGonDiff A k) M v i = v i - v (i + 1) := by
    intro v i
    change ∑ j : Fin k, ((if j = i then (1 : A) else 0) - (if j = i + 1 then (1 : A) else 0)) • v j =
      v i - v (i + 1)
    simp [sub_smul, Finset.sum_sub_distrib]
  constructor
  · constructor
    · intro m₁ m₂ h
      have h0 := congrArg (fun v => v.1 0) h
      simpa [pullbackMap, neronGonUnit] using h0
    · intro ⟨v, hv⟩
      refine ⟨v 0, ?_⟩
      ext i
      change (1 : A) • v 0 = v i
      rw [one_smul]
      have hstep : ∀ j : Fin k, v j = v (j + 1) := by
        intro j
        have h0 := congr_fun (LinearMap.mem_ker.mp hv) j
        rw [hdM] at h0
        exact sub_eq_zero.mp h0
      have hnat : ∀ t : ℕ, ∀ ht : t < k, v 0 = v ⟨t, ht⟩ := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t ih =>
            intro ht
            have ht' : t < k := Nat.lt_of_succ_lt ht
            rw [ih ht', hstep ⟨t, ht'⟩]
            congr 1
            ext
            simp [Fin.val_add, Nat.mod_eq_of_lt ht]
      exact hnat i.1 i.2
  · let sumMap : (Fin k → M) →ₗ[A] M :=
      { toFun := fun w => ∑ i : Fin k, w i
        map_add' := fun w₁ w₂ => Finset.sum_add_distrib
        map_smul' := fun a w => by simp [Finset.smul_sum] }
    have hker : LinearMap.range (dM (neronGonDiff A k) M) ≤ LinearMap.ker sumMap := by
      rintro w ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      change ∑ i : Fin k, dM (neronGonDiff A k) M v i = 0
      simp_rw [hdM]
      rw [Finset.sum_sub_distrib]
      have hshift : (∑ i : Fin k, v (i + 1)) = ∑ i : Fin k, v i :=
        Equiv.sum_comp (Equiv.addRight (1 : Fin k)) v
      rw [hshift, sub_self]
    let toF : ((Fin k → M) ⧸ LinearMap.range (dM (neronGonDiff A k) M)) →ₗ[A] M :=
      Submodule.liftQ (LinearMap.range (dM (neronGonDiff A k) M)) sumMap hker
    let invF : M →ₗ[A] ((Fin k → M) ⧸ LinearMap.range (dM (neronGonDiff A k) M)) :=
      { toFun := fun m => Submodule.Quotient.mk (Pi.single 0 m)
        map_add' := fun m₁ m₂ => by rw [← Submodule.Quotient.mk_add, Pi.single_add]
        map_smul' := fun a m => by rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Pi.single_smul] }
    refine ⟨LinearEquiv.ofLinear toF invF
      (by
        ext m
        simp [toF, invF, sumMap, Pi.single_apply])
      (by
        apply Submodule.linearMap_qext
        apply LinearMap.ext
        intro w
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply, toF, invF,
          Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, sumMap]
        rw [Submodule.Quotient.eq]
        let w' : Fin k → M := Pi.single 0 (∑ i : Fin k, w i) - w
        have hsum_w' : ∑ i : Fin k, w' i = 0 := by
          simp [w', Finset.sum_sub_distrib, Pi.single_apply]
        let v : Fin k → M := fun i => - ∑ j : Fin k, if j.1 < i.1 then w' j else 0
        refine ⟨v, ?_⟩
        ext i
        rw [hdM]
        by_cases hi : i.1 + 1 < k
        · have hval : (i + 1).1 = i.1 + 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt hi]
          have hdiff :
              (∑ j : Fin k, if j.1 < i.1 + 1 then w' j else 0) -
              (∑ j : Fin k, if j.1 < i.1 then w' j else 0) = w' i := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
            · simp
            · intro j _ hji
              have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
              by_cases hlt : j.1 < i.1
              · have hlt2 : j.1 < i.1 + 1 := Nat.lt_succ_of_lt hlt
                simp [hlt, hlt2]
              · have hlt2 : ¬ j.1 < i.1 + 1 := by omega
                simp [hlt, hlt2]
            · intro hi'; exact absurd (Finset.mem_univ i) hi'
          simp only [v, hval]
          have : -(∑ j : Fin k, if j.1 < i.1 then w' j else 0) -
              -(∑ j : Fin k, if j.1 < i.1 + 1 then w' j else 0) = w' i := by
            rw [sub_neg_eq_add, neg_add_eq_sub]
            exact hdiff
          exact this
        · have hi_eq : i.1 + 1 = k := by omega
          have hval : (i + 1).1 = 0 := by
            simp [Fin.val_add, hi_eq]
          have h0 : (∑ j : Fin k, if j.1 < 0 then w' j else 0) = 0 := by simp
          have hpart :
              (∑ j : Fin k, if j.1 < i.1 then w' j else 0) + w' i = ∑ j : Fin k, w' j := by
            have h1 : ∀ j : Fin k,
                (if j.1 < i.1 then w' j else 0) + (if j = i then w' j else 0) = w' j := by
              intro j
              by_cases hji : j = i
              · subst hji; simp
              · have hlt : j.1 < i.1 := by
                  have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
                  omega
                simp [hji, hlt]
            have hwi : w' i = ∑ j : Fin k, if j = i then w' j else 0 := by simp
            rw [hwi, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => h1 j
          simp only [v, hval, h0, neg_zero, sub_zero]
          rw [hsum_w'] at hpart
          exact neg_eq_of_add_eq_zero_right hpart)⟩

end OMA.S_mo_486207_Proof

open OMA.S_mo_486207 OMA.S_mo_486207_Proof

theorem OMA.solution : type_of% @OMA.S_mo_486207.main :=
  ⟨part1, part2, part3, part4⟩

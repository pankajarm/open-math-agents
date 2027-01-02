import OMAStatements.S_mo_409207_c2
import Mathlib

open CategoryTheory

namespace OMA.S_mo_409207_c2

theorem mono_sigma {A B : Type} (g : A ⟶ B) (hg : Function.Injective g) :
    Mono ((Limits.sigmaConst.obj (ModuleCat.of ℤ ℤ)).map g) := by
  classical
  let r : (Limits.sigmaConst.obj (ModuleCat.of ℤ ℤ)).obj B ⟶
      (Limits.sigmaConst.obj (ModuleCat.of ℤ ℤ)).obj A :=
    Limits.Sigma.desc fun j => if hj : ∃ i, g i = j then
      Limits.Sigma.ι (fun _ : A => ModuleCat.of ℤ ℤ) hj.choose else 0
  have hr : (Limits.sigmaConst.obj (ModuleCat.of ℤ ℤ)).map g ≫ r = 𝟙 _ := by
    refine Limits.Sigma.hom_ext _ _ fun i => ?_
    have hi : ∃ i', g i' = g i := ⟨i, rfl⟩
    have h2 : hi.choose = i := hg hi.choose_spec
    simp only [Limits.sigmaConst, r, Limits.Sigma.ι_comp_map'_assoc, Limits.Sigma.ι_desc]
    rw [dif_pos hi, h2]
    simp
  exact (SplitMono.mk r hr).mono

theorem mono_chains {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : Function.Injective f) :
    Mono (chains.map f) := by
  have : ∀ n, Mono ((chains.map f).f n) := by
    intro n
    refine mono_sigma ((TopCat.toSSet.map f).app (Opposite.op (SimplexCategory.mk n))) ?_
    have : Mono f := (TopCat.mono_iff_injective f).2 hf
    have h1 : Mono (TopCat.toSSet.map f) := inferInstance
    have h2 := (NatTrans.mono_iff_mono_app (TopCat.toSSet.map f)).1 h1
      (Opposite.op (SimplexCategory.mk n))
    exact (mono_iff_injective _).1 h2
  exact HomologicalComplex.mono_of_mono_f _ this

theorem les {T : Type} [TopologicalSpace T] {Z X : Set T} (h : Z ⊆ X) (n : ℕ) :
    ∃ (q : H n X →ₗ[ℤ] relH n h) (d : relH (n + 1) h →ₗ[ℤ] H n Z),
      (∀ y, q y = 0 → ∃ z, push n h z = y) ∧ (∀ z, q (push n h z) = 0) ∧
      (∀ x, push n h x = 0 → ∃ w, d w = x) ∧ (∀ w, push n h (d w) = 0) := by
  have : Mono (chains.map (incl h)) := mono_chains _ (Set.inclusion_injective h)
  let S : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
    ShortComplex.mk (chains.map (incl h)) (Limits.cokernel.π _) (Limits.cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (Limits.cokernelIsCokernel _)
      mono_f := this
      epi_g := inferInstanceAs (Epi (Limits.cokernel.π _)) }
  have e2 := hS.homology_exact₂ n
  have e1 := hS.homology_exact₁ (n + 1) n (by simp)
  rw [ShortComplex.moduleCat_exact_iff] at e1 e2
  refine ⟨(HomologicalComplex.homologyMap S.g n).hom, (hS.δ (n + 1) n (by simp)).hom,
    fun y hy => e2 y hy, fun z => ?_, fun x hx => e1 x hx, fun w => ?_⟩
  · have := (ShortComplex.mk (HomologicalComplex.homologyMap S.f n)
      (HomologicalComplex.homologyMap S.g n) (by rw [← HomologicalComplex.homologyMap_comp, S.zero,
        HomologicalComplex.homologyMap_zero])).zero
    exact congrArg (fun k => k.hom z) this
  · exact congrArg (fun k => k.hom w) (hS.δ_comp (n + 1) n (by simp))

theorem alg1 {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (i : A →+ B) (q : B →+ C) (d : D →+ A)
    (h1 : ∀ y, q y = 0 → ∃ z, i z = y) (h2 : ∀ z, q (i z) = 0) (h3 : ∀ x, i x = 0 → ∃ w, d w = x)
    (p : ℕ) (hC : ∀ u : C, p • u = 0 → u = 0) (hD : ∀ w : D, Divisible p w) (x : A)
    (hx : Divisible p (i x)) : Divisible p x := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨z, rfl⟩ := h1 y (hC _ (by rw [← map_nsmul, ← hy, h2]))
  obtain ⟨w, hw⟩ := h3 (x - p • z) (by rw [map_sub, map_nsmul, hy, sub_self])
  obtain ⟨w', rfl⟩ := hD w
  refine ⟨z + d w', ?_⟩
  rw [smul_add, ← map_nsmul, hw]; abel

theorem alg2 {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (i : A →+ B) (q : B →+ C) (d : D →+ A)
    (h1 : ∀ y, q y = 0 → ∃ z, i z = y) (h2 : ∀ z, q (i z) = 0) (h3 : ∀ x, i x = 0 → ∃ w, d w = x)
    (p : ℕ) (hp : p.Prime) (hC : ∀ u : C, p • u = 0 → u = 0) (hD : ∀ w : D, IsOfFinAddOrder w)
    (x : A) (hx : DivisibleModTorsion p (i x)) : DivisibleModTorsion p x := by
  have ker : ∀ a, i a = 0 → IsOfFinAddOrder a := by
    intro a ha
    obtain ⟨w, rfl⟩ := h3 a ha
    exact d.isOfFinAddOrder (hD w)
  have hC' : ∀ (a : ℕ) (u : C), p ^ a • u = 0 → u = 0 := by
    intro a
    induction a with
    | zero => intro u hu; simpa using hu
    | succ a ih => intro u hu; rw [pow_succ, mul_smul] at hu; exact hC _ (ih _ hu)
  obtain ⟨y, t, ht, hy⟩ := hx
  obtain ⟨k, hk, hkt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ht
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p hp.ne_one
  have e1 : q (m • t) = 0 := hC' a _ (by rw [← map_nsmul, smul_smul, hkt, map_zero])
  have e2 : q (m • y) = 0 := by
    apply hC
    have : q (m • i x) = 0 := by rw [map_nsmul, h2, smul_zero]
    rw [hy, smul_add, map_add, e1, add_zero, smul_comm, map_nsmul] at this
    exact this
  obtain ⟨z, hz⟩ := h1 _ e2
  have e3 : i (p ^ a • (m • x - p • z)) = 0 := by
    rw [map_nsmul, map_sub, map_nsmul, map_nsmul, hz, hy, smul_add, smul_comm m p y,
      add_sub_cancel_left, smul_smul, hkt]
  have e4 : IsOfFinAddOrder (m • x - p • z) := by
    obtain ⟨k, hk, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (ker _ e3)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2
      ⟨k * p ^ a, Nat.mul_pos hk (pow_pos hp.pos a), by rw [mul_smul, h]⟩
  have hc : IsCoprime (m : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨u • z + v • x, u • (m • x - p • z), ?_, ?_⟩
  · obtain ⟨k, hk, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 e4
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, hk, by rw [smul_comm, h, smul_zero]⟩
  · have : x = (u * (m : ℤ) + v * (p : ℤ)) • x := by rw [huv, one_smul]
    rw [← natCast_zsmul, ← natCast_zsmul, ← natCast_zsmul]
    nth_rewrite 1 [this]
    module

theorem push_retract {T : Type} [TopologicalSpace T] {Z X : Set T} (h : Z ⊆ X)
    (r : X → Z) (hr : Continuous r) (hz : ∀ z : Z, r (Set.inclusion h z) = z) (n : ℕ) :
    ∃ g : H n X →ₗ[ℤ] H n Z, ∀ x, g (push n h x) = x := by
  let R : TopCat.of X ⟶ TopCat.of Z := TopCat.ofHom ⟨r, hr⟩
  have hR : incl h ≫ R = 𝟙 _ := by ext z; exact congrArg Subtype.val (hz z)
  refine ⟨(HomologicalComplex.homologyMap (chains.map R) n).hom, fun x => ?_⟩
  have : HomologicalComplex.homologyMap (chains.map (incl h)) n ≫
      HomologicalComplex.homologyMap (chains.map R) n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, hR, CategoryTheory.Functor.map_id,
      HomologicalComplex.homologyMap_id]
  exact congrArg (fun k => k.hom x) this

end OMA.S_mo_409207_c2

open OMA.S_mo_409207_c2

theorem OMA.solution : type_of% @OMA.S_mo_409207_c2.main := by
  intro N Z X h _ _
  refine ⟨fun n p hp hC hD x hx hd => ?_, fun n p hp hC hD x hx => ?_, ?_⟩
  · obtain ⟨q, d, h1, h2, h3, -⟩ := les h n
    exact hx (alg1 (push n h).toAddMonoidHom q.toAddMonoidHom d.toAddMonoidHom h1 h2 h3 p hC hD x hd)
  · obtain ⟨q, d, h1, h2, h3, -⟩ := les h n
    have key := alg2 (push n h).toAddMonoidHom q.toAddMonoidHom d.toAddMonoidHom h1 h2 h3 p hp hC hD x
    refine ⟨fun ht => hx (key ⟨0, _, ht, by simp⟩), fun hd => hx (key hd)⟩
  · rintro ⟨r, hr, hz⟩ n
    obtain ⟨g, hg⟩ := push_retract h r hr hz n
    refine ⟨⟨g, hg⟩, fun p _ x hx hd => hx ?_⟩
    obtain ⟨y, hy⟩ := hd
    exact ⟨g y, by rw [← map_nsmul, ← hy, hg]⟩

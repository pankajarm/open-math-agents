import OMAStatements.S_mo_229245
import Mathlib

open scoped ComplexConjugate InnerProductSpace
open OMA.S_mo_229245 Module

theorem OMA.solution : type_of% @OMA.S_mo_229245.main := by
  intro V _ _ _ J hJ2 hJ K hre horth s t hst
  have hJJ : ∀ x y, ⟪J x, y⟫_ℂ = - ⟪J y, x⟫_ℂ := by
    intro x y
    have := hJ x (-(J y))
    rw [map_neg, hJ2, neg_neg, inner_neg_left] at this
    exact this
  have hsw : ∀ k ∈ K, ∀ l ∈ K, ⟪k, J l⟫_ℂ = 0 := by
    intro k hk l hl
    rw [← inner_conj_symm, horth l hl k hk, map_zero]
  have hsym : ∀ k ∈ K, ∀ l ∈ K, ⟪l, k⟫_ℂ = ⟪k, l⟫_ℂ := by
    intro k hk l hl
    rw [← inner_conj_symm, Complex.conj_eq_iff_im.2 (hre k hk l hl)]
  have hJgen : ∀ k, J (gen J s t k) = conj s • J k - conj t • k := by
    intro k
    simp only [gen, map_add, map_smulₛₗ, hJ2, smul_neg, sub_eq_add_neg]
  have hlev : ∀ k w, ⟪J (gen J s t k), w⟫_ℂ = s * ⟪J k, w⟫_ℂ - t * ⟪k, w⟫_ℂ := by
    intro k w
    rw [hJgen, inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_conj, Complex.conj_conj]
  have h1 : (↑(orbitTangent J (K : Set V) s t) ⊆ levelTangent J (K : Set V) s t) := by
    intro w hw k hk
    unfold orbitTangent at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      rw [hlev]
      simp only [gen, inner_add_right, inner_smul_right]
      rw [horth k hk l hl, hsw k hk l hl, hJ, hsym k hk l hl]
      ring
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have h2 : ∀ a ∈ harmonic J (K : Set V), gen J s t a ∈ levelTangent J (K : Set V) s t := by
    intro a ha k hk
    obtain ⟨ha1, ha2⟩ := ha k hk
    have e1 : ⟪J k, J a⟫_ℂ = 0 := by
      rw [hJ, ← inner_conj_symm, ha1, map_zero]
    have e2 : ⟪k, J a⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hJJ, ha2, neg_zero, map_zero]
    rw [hlev]
    simp only [gen, inner_add_right, inner_smul_right]
    rw [ha1, ha2, e1, e2]
    ring
  refine ⟨h1, h2, ?_⟩
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let b := finBasis ℝ K
  let e : Fin (finrank ℝ K) → V := fun i => (b i : V)
  have heK : ∀ i, e i ∈ K := fun i => (b i).2
  have hreal : ∀ r : Fin (finrank ℝ K) → ℝ, ∑ i, (r i : ℂ) • e i = 0 → ∀ i, r i = 0 := by
    intro r hr
    have : ∑ i, r i • b i = 0 := by
      apply Subtype.ext
      simpa [e, Complex.coe_smul] using hr
    exact Fintype.linearIndependent_iff.1 b.linearIndependent r this
  have hsumK : ∀ r : Fin (finrank ℝ K) → ℝ, ∑ i, (r i : ℂ) • e i ∈ K := by
    intro r
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Complex.coe_smul]; exact K.smul_mem _ (heK i)
  have hind : ∀ c : Fin (finrank ℝ K) → ℂ, ∑ i, c i • e i = 0 → ∀ i, c i = 0 := by
    intro c hc
    have split : ∑ i, c i • e i = ∑ i, ((c i).re : ℂ) • e i + Complex.I • ∑ i, ((c i).im : ℂ) • e i := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← add_smul, mul_comm, Complex.re_add_im]
    rw [split] at hc
    set p := ∑ i, ((c i).re : ℂ) • e i with hp
    set q := ∑ i, ((c i).im : ℂ) • e i with hq
    have hpK : p ∈ K := hsumK _
    have hqK : q ∈ K := hsumK _
    have hp0 : p = 0 := by
      have := congrArg (fun z => (⟪p, z⟫_ℂ).re) hc
      simp only [inner_add_right, inner_smul_right, inner_zero_right, Complex.add_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, hre p hpK q hqK, sub_zero, add_zero, Complex.zero_re] at this
      exact inner_self_eq_zero.1 (Complex.ext this (hre p hpK p hpK))
    have hq0 : q = 0 := by
      rw [hp0, zero_add] at hc
      exact (smul_eq_zero.1 hc).resolve_left Complex.I_ne_zero
    intro i
    exact Complex.ext (hreal _ hp0 i) (hreal _ hq0 i)
  have hJsum : ∀ c : Fin (finrank ℝ K) → ℂ, ∑ i, c i • J (e i) = J (∑ i, conj (c i) • e i) := by
    intro c
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ, Complex.conj_conj]
  have hJ0 : ∀ x, J x = 0 → x = 0 := by
    intro x hx
    have := hJ2 x
    rw [hx, map_zero] at this
    exact neg_eq_zero.1 this.symm
  let L := Submodule.span ℂ (Set.range e)
  let M := Submodule.span ℂ (Set.range fun i => J (e i))
  have hLM : ∀ x ∈ L, ∀ y ∈ M, ⟪x, y⟫_ℂ = 0 := by
    intro x hx y hy
    have : L ⟂ M := by
      rw [Submodule.isOrtho_span]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hsw _ (heK i) _ (heK j)
    exact Submodule.isOrtho_iff_inner_eq.1 this x hx y hy
  have hLi : LinearIndependent ℂ e := Fintype.linearIndependent_iff.2 hind
  have hMi : LinearIndependent ℂ (fun i => J (e i)) := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    rw [hJsum] at hc
    have := hind _ (hJ0 _ hc) i
    simpa using this
  let f := fun i => gen J s t (e i)
  have hfsum : ∀ c : Fin (finrank ℝ K) → ℂ, ∑ i, c i • f i = s • ∑ i, c i • e i + t • ∑ i, c i • J (e i) := by
    intro c
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, gen, smul_add, smul_comm (c i)]
  have hfi : LinearIndependent ℂ f := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    rw [hfsum] at hc
    have hx : ∑ i, c i • e i ∈ L := Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hy : ∑ i, c i • J (e i) ∈ M := Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hsx : s • ∑ i, c i • e i = 0 := by
      have := congrArg (fun z => ⟪s • ∑ i, c i • e i, z⟫_ℂ) hc
      simp only [inner_add_right, inner_zero_right] at this
      rw [hLM _ (L.smul_mem s hx) _ (M.smul_mem t hy), add_zero] at this
      exact inner_self_eq_zero.1 this
    rcases hst with hs | ht
    · exact hind c ((smul_eq_zero.1 hsx).resolve_left hs)
    · rw [hsx, zero_add] at hc
      exact Fintype.linearIndependent_iff.1 hMi c ((smul_eq_zero.1 hc).resolve_left ht)
  have hJfi : LinearIndependent ℂ (fun i => J (f i)) := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have : J (∑ i, conj (c i) • f i) = 0 := by
      rw [← hc, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ, Complex.conj_conj]
    have := Fintype.linearIndependent_iff.1 hfi _ (hJ0 _ this) i
    simpa using this
  let O := Submodule.span ℂ (Set.range f)
  let H := (L ⊔ M)ᗮ
  let W := (Submodule.span ℂ (Set.range fun i => J (f i)))ᗮ
  have hOrb : orbitTangent J (K : Set V) s t = O := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨k, hk, rfl⟩
      have hk' : k = ∑ i, ((b.repr ⟨k, hk⟩ i : ℝ) : ℂ) • e i := by
        have := congrArg Subtype.val (b.sum_repr ⟨k, hk⟩)
        rw [Submodule.coe_sum] at this
        exact this.symm.trans (Finset.sum_congr rfl fun i _ => (Complex.coe_smul _ _).symm)
      have : gen J s t k = ∑ i, ((b.repr ⟨k, hk⟩ i : ℝ) : ℂ) • f i := by
        rw [hfsum, hJsum]
        simp only [Complex.conj_ofReal]
        rw [← hk']; rfl
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨e i, heK i, rfl⟩
  have hHh : ∀ a ∈ H, a ∈ harmonic J (K : Set V) := by
    intro a ha k hk
    have hk' : k = ∑ i, ((b.repr ⟨k, hk⟩ i : ℝ) : ℂ) • e i := by
      have := congrArg Subtype.val (b.sum_repr ⟨k, hk⟩)
      rw [Submodule.coe_sum] at this
      exact this.symm.trans (Finset.sum_congr rfl fun i _ => (Complex.coe_smul _ _).symm)
    have hkL : k ∈ L := by
      rw [hk']
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hkM : J k ∈ M := by
      rw [hk', map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smulₛₗ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨ha k (Submodule.mem_sup_left hkL), ha (J k) (Submodule.mem_sup_right hkM)⟩
  have hhH : ∀ a ∈ harmonic J (K : Set V), a ∈ H := by
    intro a ha u hu
    have : L ⊔ M ≤ (Submodule.span ℂ {a})ᗮ := by
      refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨i, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 (ha _ (heK i)).1
      · rintro _ ⟨i, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 (ha _ (heK i)).2
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (this hu)
  have hWlev : ∀ w, w ∈ levelTangent J (K : Set V) s t → w ∈ W := by
    intro w hw u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hw _ (heK i)
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hOW : ∀ o ∈ O, o ∈ W := fun o ho => hWlev o (h1 (by rw [hOrb]; exact ho))
  have hHW : ∀ a ∈ H, gen J s t a ∈ W := fun a ha => hWlev _ (h2 a (hHh a ha))
  have huniq : ∀ a ∈ H, gen J s t a ∈ O → a = 0 := by
    intro a ha hgo
    have haa := hHh a ha
    have hJa : J a ∈ H := by
      apply hhH
      intro k hk
      obtain ⟨ha1, ha2⟩ := haa k hk
      exact ⟨by rw [← inner_conj_symm, hJJ, ha2, neg_zero, map_zero],
        by rw [hJ, ← inner_conj_symm, ha1, map_zero]⟩
    have hg : gen J s t a ∈ H := H.add_mem (H.smul_mem _ ha) (H.smul_mem _ hJa)
    have hOLM : O ≤ L ⊔ M := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact add_mem (Submodule.mem_sup_left (L.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)))
        (Submodule.mem_sup_right (M.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)))
    have g0 : gen J s t a = 0 := inner_self_eq_zero.1 (hg _ (hOLM hgo))
    have g1 : conj s • J a - conj t • a = 0 := by rw [← hJgen, g0, map_zero]
    have g2 : s • a + t • J a = 0 := g0
    have : (conj s * s + conj t * t) • a = 0 := by
      have := congrArg₂ (fun x y => conj s • x - t • y) g2 g1
      simp only [smul_zero, sub_zero] at this
      rw [← this]
      module
    refine (smul_eq_zero.1 this).resolve_left fun h => ?_
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self] at h
    have h' : Complex.normSq s + Complex.normSq t = 0 := by exact_mod_cast h
    have := Complex.normSq_nonneg s
    have := Complex.normSq_nonneg t
    rcases hst with hs | ht
    · exact hs (Complex.normSq_eq_zero.1 (by linarith))
    · exact ht (Complex.normSq_eq_zero.1 (by linarith))
  have hJr : ∀ (r : ℝ) (x : V), J (r • x) = r • J x := by
    intro r x
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
  let g : (H × O) →ₗ[ℝ] W :=
    { toFun := fun p => ⟨gen J s t p.1.1 + p.2.1, W.add_mem (hHW _ p.1.2) (hOW _ p.2.2)⟩
      map_add' := fun x y => by
        apply Subtype.ext
        simp only [gen, Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, smul_add]
        abel
      map_smul' := fun r x => by
        apply Subtype.ext
        simp only [gen, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, hJr, smul_add,
          RingHom.id_apply, smul_comm r] }
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨a, ha⟩, ⟨o, ho⟩⟩ h
    have h' : gen J s t a + o = 0 := congrArg Subtype.val h
    have hgo : gen J s t a ∈ O := by
      rw [eq_neg_of_add_eq_zero_left h']; exact O.neg_mem ho
    have a0 := huniq a ha hgo
    have o0 : o = 0 := by simpa [a0, gen] using h'
    simp [a0, o0]
  have hO : finrank ℂ O = finrank ℝ K := by
    rw [finrank_span_eq_card hfi, Fintype.card_fin]
  have hW : finrank ℝ K + finrank ℂ W = finrank ℂ V := by
    have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ (Set.range fun i => J (f i)))
    rwa [finrank_span_eq_card hJfi, Fintype.card_fin] at this
  have hH : finrank ℝ K + finrank ℝ K + finrank ℂ H = finrank ℂ V := by
    have := Submodule.finrank_add_finrank_orthogonal (L ⊔ M)
    have hd : Disjoint L M := by
      rw [Submodule.disjoint_def]
      intro x hx hy
      exact inner_self_eq_zero.1 (hLM x hx x hy)
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq L M
    rw [hd.eq_bot, finrank_bot, add_zero, finrank_span_eq_card hLi, finrank_span_eq_card hMi,
      Fintype.card_fin] at h3
    rwa [h3] at this
  have hdim : finrank ℝ (H × O) = finrank ℝ W := by
    rw [finrank_prod, finrank_real_of_complex, finrank_real_of_complex, finrank_real_of_complex]
    omega
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hginj
  intro w hw
  obtain ⟨⟨⟨a, ha⟩, ⟨o, ho⟩⟩, h⟩ := hsurj ⟨w, hWlev w hw⟩
  have h' : gen J s t a + o = w := congrArg Subtype.val h
  refine ⟨a, ⟨hHh a ha, ?_⟩, ?_⟩
  · rw [hOrb, ← h', add_sub_cancel_left]; exact ho
  · rintro a' ⟨ha', hmem⟩
    rw [hOrb] at hmem
    have hd : a - a' ∈ H := H.sub_mem ha (hhH a' ha')
    have : gen J s t (a - a') ∈ O := by
      have e : gen J s t (a - a') = (w - gen J s t a') - o := by
        rw [← h']
        simp only [gen, map_sub, smul_sub]
        abel
      rw [e]; exact O.sub_mem hmem ho
    exact (sub_eq_zero.1 (huniq _ hd this)).symm

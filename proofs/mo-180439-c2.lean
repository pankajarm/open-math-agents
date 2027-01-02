import OMAStatements.S_mo_180439_c2
import Mathlib.Tactic.Group

open OMA.S_mo_180439_c2 MvPolynomial Topology Filter

noncomputable section

variable {G E : Type} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : G →* Module.End ℝ E) (L : E →ₗ[ℝ] ℝ)

private lemma mulAct (g h : G) (x : E) : A (g*h) x = A g (A h x) := by
  rw [map_mul]
  rfl

private lemma singleStep (a b : G) (h : ∀ u v, L (step A a b u v) = 0) :
    (∀ x, L (A a x) = L x) ∧ (∀ x, L (A b x) = L x) := by
  have h₁ (x) : L (A (a*b*a⁻¹) x) = L x := by
    symm; simpa [step, sub_eq_zero] using h x 0
  have h₂ (x) : L (A a x) = L (A (commut a b) x) := by
    simpa [step, sub_eq_zero] using h 0 x
  have ab (x) : L (A a (A b x)) = L x := by
    rw [h₂, ← mulAct, commut, inv_mul_cancel_right, h₁]
  have aa (x) : L (A a x) = L x := by
    have e := h₁ (A a x)
    rw [← mulAct, inv_mul_cancel_right, mulAct, ab] at e
    exact e.symm
  exact ⟨aa,fun x => (aa (A b x)).symm.trans (ab x)⟩

private def lin (n : ℕ) (w : Handles n G) : Handles n E →ₗ[ℝ] E where
  toFun := variation A n w
  map_add' := by
    induction n with
    | zero => simp [variation]
    | succ n ih =>
      intro x y
      have t := ih (fun i => w i.succ) (fun i => x i.succ) (fun i => y i.succ)
      change variation A n _ (fun i => x i.succ + y i.succ) = _ at t
      simp only [variation, Pi.add_apply, Prod.fst_add, Prod.snd_add, t, step, map_add]
      abel
  map_smul' := by
    induction n with
    | zero => simp [variation]
    | succ n ih =>
      intro r x
      have t := ih (fun i => w i.succ) r (fun i => x i.succ)
      change variation A n _ (fun i => r • x i.succ) = _ at t
      simp only [variation, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, t, step, map_smul,
        RingHom.id_apply, smul_add, smul_sub]

private lemma preserved {n : ℕ} (w : Handles n G)
    (h : ∀ t, L (variation A n w t) = 0) :
    ∀ i x, L (A (w i).1 x) = L x ∧ L (A (w i).2 x) = L x := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let a := (w 0).1
    let b := (w 0).2
    let tail : Handles n G := fun i => w i.succ
    have e (t : E × E) (r : Handles n E) :
        L (step A a b t.1 t.2 + A (commut a b) (variation A n tail r)) = 0 := by
      simpa only [variation, Fin.cons_zero, Fin.cons_succ] using h (Fin.cons t r)
    have hh := singleStep A L a b (by
      intro u v
      have zero : variation A n tail 0 = 0 := (lin A n tail).map_zero
      simpa only [zero,map_zero,add_zero] using e (u,v) 0)
    have he (r : Handles n E) : L (variation A n tail r) = 0 := by
      have h0 := e 0 r
      have inv (g : G) (hg : ∀ x, L (A g x) = L x) (x : E) :
          L (A g⁻¹ x) = L x := by
        rw [← hg (A g⁻¹ x), ← mulAct, mul_inv_cancel, map_one]
        rfl
      have h1 : step A a b 0 0 = 0 := by simp [step]
      change L (step A a b 0 0 + _) = 0 at h0
      rwa [h1, zero_add, commut, mulAct, mulAct A (a*b), mulAct A a, hh.1, hh.2,
        inv a hh.1, inv b hh.2] at h0
    intro i x
    cases i using Fin.cases with
    | zero => exact ⟨hh.1 x, hh.2 x⟩
    | succ i => exact ih tail he i x

private lemma fromDense {n d : ℕ} (w : Handles n G) (b : Module.Basis (Fin d) ℝ E)
    (hd : denseAd A w b) (h : ∀ t, L (variation A n w t) = 0) :
    ∀ g x, L (A g x) = L x := by
  have sub (g : G) (hg : g ∈
      Subgroup.closure (Set.range (fun i => (w i).1) ∪ Set.range (fun i => (w i).2))) :
      ∀ x, L (A g x) = L x := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rintro x
      rcases hg with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact (preserved A L w h i x).1
      · exact (preserved A L w h i x).2
    | one => intro x; rw [map_one]; rfl
    | mul g g' _ _ hg hg' => intro x; rw [mulAct, hg, hg']
    | inv g _ hg =>
      intro x
      rw [← hg (A g⁻¹ x), ← mulAct, mul_inv_cancel, map_one]
      rfl
  intro g x
  have onbasis (j : Fin d) : L (A g (b j)) = L (b j) := by
    let P : MvPolynomial (Fin d × Fin d) ℝ := (∑ i, X (i,j) * C (L (b i))) - C (L (b j))
    have e (u : G) :
        eval (fun ij => b.repr (A u (b ij.2)) ij.1) P = L (A u (b j)) - L (b j) := by
      have s := congrArg L (b.sum_repr (A u (b j)))
      simp only [map_sum, map_smul, smul_eq_mul] at s
      simp only [P, map_sub, map_sum, map_mul, eval_X, eval_C, s]
    exact sub_eq_zero.mp ((e g).symm.trans (hd P (fun u hu => by rw [e, sub u hu, sub_self]) g))
  rw [← b.sum_repr x, map_sum, map_sum, map_sum]
  simp only [map_smul, onbasis]

theorem OMA.solution : type_of% @OMA.S_mo_180439_c2.main := by
  intro G E _ _ _ _ n d w A b rel hd simple
  have range : (lin A n w).range = ⊤ := by
    by_contra h
    obtain ⟨L,hne,hker⟩ := (lin A n w).range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
    exact hne (simple L (fromDense A L w b hd (fun t => hker ⟨t,rfl⟩)))
  have onto : Function.Surjective (variation A n w) := LinearMap.range_eq_top.mp range
  refine ⟨onto,?_⟩
  intro e log D h0 hlog dvar strict v hv
  let T := Handles n E
  have : CompleteSpace T := FiniteDimensional.complete ℝ T
  let f := fun t => log (relation n (deform e w t))
  have hf : HasStrictFDerivAt f D 0 := strict
  have hs : D.toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    obtain ⟨y,hy⟩ := onto x
    exact ⟨y,(dvar y).trans hy⟩
  let a : D.toLinearMap.ker := ⟨v,(dvar v).trans hv⟩
  let line := fun s : ℝ => s • a
  have hline : HasDerivAt line a 0 := by
    simpa [line] using (hasDerivAt_id' (0 : ℝ)).smul_const a
  have l0 : line 0 = 0 := zero_smul _ _
  let g := hf.implicitFunction f D hs (f 0)
  have e0 : deform e w 0 = w := by
    funext i
    simp [deform,h0]
  have zero : f 0 = 0 := by
    dsimp [f]
    rw [e0,rel]
    exact (hlog _).mpr rfl
  refine ⟨g ∘ line, ?_, ?_, ?_⟩
  · rw [Function.comp_apply,l0]
    exact hf.implicitFunction_apply_image hs
  · exact (hf.to_implicitFunction hs).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline l0.symm
  · have hlim : Tendsto line (𝓝 (0:ℝ)) (𝓝 0) := l0 ▸ hline.continuousAt
    have hlim' : Tendsto (fun s => (f 0,line s)) (𝓝 (0:ℝ)) (𝓝 (f 0,0)) :=
      tendsto_const_nhds.prodMk_nhds hlim
    filter_upwards [hlim'.eventually (hf.map_implicitFunction_eq hs)] with s h
    exact (hlog _).mp (h.trans zero)

end

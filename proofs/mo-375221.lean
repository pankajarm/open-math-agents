import OMAStatements.S_mo_375221
import Mathlib
namespace OMA_H_O
open Filter Topology Set OMA.S_mo_375221
open scoped ContDiff

lemma reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) (L : Submodule ℝ E)
    (h : ∀ p ∈ s, ∀ᶠ q in 𝓝 p, (q ∈ s ↔ q - p ∈ L)) : Regular s (fun _ => (L : Set E)) := by
  intro p hp
  refine ⟨L, fun q => q - p, fun v => v + p, by fun_prop, by fun_prop, by simp, ?_, by simp, ?_⟩
  · filter_upwards [h p hp] with q hq
    exact ⟨by simp, hq⟩
  · have : fderiv ℝ (fun v : E => v + p) 0 = ContinuousLinearMap.id ℝ E := by
      rw [fderiv_add_const]; exact fderiv_id'
    rw [this]; simp

def Xs : Fin 3 → Set (ℝ × ℝ)
  | 0 => {0}
  | 1 => {p | p.2 = 0 ∧ p.1 ≠ 0}
  | 2 => {p | 0 < p.2}
def XL : Fin 3 → Submodule ℝ (ℝ × ℝ)
  | 0 => ⊥
  | 1 => LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)
  | 2 => ⊤
def Ys : Bool → Set ℝ
  | false => {0}
  | true => Ioi 0
def YL : Bool → Submodule ℝ ℝ
  | false => ⊥
  | true => ⊤

lemma c0 : closure (Xs 0) ⊆ {0} := by simp [Xs]
lemma c1 : closure (Xs 1) ⊆ {p | p.2 = 0} :=
  closure_minimal (fun _ h => h.1) (isClosed_eq continuous_snd continuous_const)
lemma d2 (p : ℝ × ℝ) (hp : p.2 = 0) : p ∈ closure (Xs 2) := by
  have h : Tendsto (fun t : ℝ => (p.1, t)) (𝓝[>] 0) (𝓝 p) := by
    have : Continuous (fun t : ℝ => (p.1, t)) := by fun_prop
    have h := this.tendsto 0
    rw [show (p.1, (0:ℝ)) = p from Prod.ext rfl hp.symm] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ht
lemma d1 : (0 : ℝ × ℝ) ∈ closure (Xs 1) := by
  have h : Tendsto (fun t : ℝ => (t, (0:ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun t : ℝ => (t, (0:ℝ))) := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨rfl, ne_of_gt ht⟩

def X : Strat (ℝ × ℝ) (Fin 3) where
  s := Xs
  T := fun i _ => (XL i : Set (ℝ × ℝ))
  inhabited := by
    intro i
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨(1,0), rfl, one_ne_zero⟩
    · exact ⟨(0,1), show (0:ℝ) < 1 from one_pos⟩
  separate := by
    intro i j p hi hj
    fin_cases i <;> fin_cases j <;> simp_all [Xs]
  finiteNear := fun p _ => ⟨univ, univ_mem, toFinite _⟩
  regular := by
    intro i
    apply reg
    intro p hp
    fin_cases i
    · have hp : p = 0 := hp
      subst hp
      simp [Xs, XL]
    · have hp : p.2 = 0 ∧ p.1 ≠ 0 := hp
      filter_upwards [continuous_fst.continuousAt.eventually_ne hp.2] with q hq
      simp [Xs, XL, hp.1, hq]
    · have hp : 0 < p.2 := hp
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds (show p ∈ {q : ℝ × ℝ | 0 < q.2} from hp)] with q hq
      have hq : 0 < q.2 := hq
      simp [Xs, XL, hq]
  dimension := fun _ _ _ _ _ => rfl
  frontier := by
    intro i j h
    obtain ⟨p, hi, hj⟩ := h
    fin_cases i <;> fin_cases j
    · exact subset_closure
    · intro q hq
      have hq : q = 0 := hq
      subst hq; exact d1
    · intro q hq
      have hq : q = 0 := hq
      subst hq; exact d2 _ rfl
    · have := c0 hj
      have h2 : p = 0 := this
      subst h2
      exact absurd rfl hi.2
    · exact subset_closure
    · intro q hq; exact d2 _ hq.1
    · have h2 : p = 0 := c0 hj
      subst h2
      exact absurd hi (lt_irrefl (0:ℝ))
    · have h2 : p.2 = 0 := c1 hj
      have h3 : 0 < p.2 := hi
      exact absurd h2 h3.ne'
    · exact subset_closure
  whitney := by
    intro i j hij hc p hp ε he
    have key : ∀ z : ℝ × ℝ, ∀ w : ℝ × ℝ, z ∈ Xs i → w ∈ Xs j → w - z ∈ XL j := by
      intro z w hz hw
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · have hz : z = 0 := hz
        subst hz
        simpa [XL] using hw.1
      · trivial
      · have h2 : p = 0 := c0 (hc hp)
        subst h2
        exact absurd rfl hp.2
      · exact absurd rfl hij
      · trivial
      · have h2 : p = 0 := c0 (hc hp)
        subst h2
        exact absurd hp (lt_irrefl (0:ℝ))
      · have h2 : p.2 = 0 := c1 (hc hp)
        have h3 : 0 < p.2 := hp
        exact absurd h2 h3.ne'
      · trivial
    refine Eventually.of_forall fun z h1 h2 => ⟨z.2 - z.1, key _ _ h1 h2, ?_⟩
    simp only [sub_self, norm_zero]; positivity

def Y : Strat ℝ Bool where
  s := Ys
  T := fun i _ => (YL i : Set ℝ)
  inhabited := by
    intro i
    cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, show (0:ℝ) < 1 from one_pos⟩
  separate := by
    intro i j p hi hj
    cases i <;> cases j <;> simp_all [Ys]
  finiteNear := fun p _ => ⟨univ, univ_mem, toFinite _⟩
  regular := by
    intro i
    apply reg
    intro p hp
    cases i
    · have hp : p = 0 := hp
      subst hp
      simp [Ys, YL]
    · have hp : 0 < p := hp
      filter_upwards [lt_mem_nhds hp] with q hq
      simp [Ys, YL, hq]
  dimension := fun _ _ _ _ _ => rfl
  frontier := by
    intro i j h
    obtain ⟨p, hi, hj⟩ := h
    cases i <;> cases j
    · exact subset_closure
    · simp [Ys]
    · simp_all [Ys]
    · exact subset_closure
  whitney := by
    intro i j hij hc p hp ε he
    cases i <;> cases j
    · exact absurd rfl hij
    · refine Eventually.of_forall fun z h1 h2 => ⟨z.2 - z.1, trivial, ?_⟩
      simp only [sub_self, norm_zero]; positivity
    · have := hc hp
      simp_all [Ys]
    · exact absurd rfl hij

def B0 : Tube (Y.s false) (Y.T false) where
  u := univ
  proj := fun _ => 0
  r := fun x => x ^ 2
  op := isOpen_univ
  contains := subset_univ _
  into := fun _ _ => rfl
  fixes := fun x hx => (show x = 0 from hx).symm
  smooth := fun p _ => ⟨by fun_prop, by fun_prop⟩
  radius := fun p _ => ⟨sq_nonneg p, by simp [Y, Ys]⟩
  critical := by
    intro p hp
    have hp : p = 0 := hp
    subst hp
    ext; simp
  normal := by
    intro p hp v hv
    have hv : v ≠ 0 := fun h => hv (by simp [Y, YL, h])
    have h1 : (fun q : ℝ => fderiv ℝ (fun x : ℝ => x ^ 2) q v) = fun q => (2 * v) * q := by
      funext q
      have := (hasDerivAt_pow 2 q).hasFDerivAt.fderiv
      rw [this]; simp; ring
    rw [h1]
    have h2 := ((hasDerivAt_id p).const_mul (2 * v)).hasFDerivAt.fderiv
    simp only [id] at h2
    rw [h2]
    simp
    have := mul_self_pos.2 hv
    nlinarith

def B1 : Tube (Y.s true) (Y.T true) where
  u := Ioi 0
  proj := id
  r := fun _ => 0
  op := isOpen_Ioi
  contains := subset_rfl
  into := fun _ h => h
  fixes := fun _ _ => rfl
  smooth := fun p _ => ⟨contDiffAt_id, contDiffAt_const⟩
  radius := fun p hp => ⟨le_rfl, fun _ => hp, fun _ => rfl⟩
  critical := by intro p hp; simp
  normal := fun p hp v hv => absurd trivial hv

def B : Control Y where
  tube := fun i => match i with
    | false => B0
    | true => B1
  commute := by
    intro i j hij _ p hp h
    cases i <;> cases j
    · exact absurd rfl hij
    · exact ⟨rfl, rfl⟩
    · exact absurd h (lt_irrefl (0:ℝ))
    · exact absurd rfl hij

def f (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2
def a : Fin 3 → Bool
  | 0 => false
  | 1 => true
  | 2 => true

lemma fd (p v : ℝ × ℝ) : fderiv ℝ f p v = 2 * p.1 * v.1 + v.2 := by
  have h : HasFDerivAt f _ p := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).add hasFDerivAt_snd
  rw [h.fderiv]; simp

lemma morph : Morph X Y f a where
  smooth := by intro i p _; unfold f; fun_prop
  maps := by
    intro i p hp
    fin_cases i
    · have hp : p = 0 := hp
      subst hp
      show f 0 = 0
      simp [f]
    · have hp : p.2 = 0 ∧ p.1 ≠ 0 := hp
      show 0 < p.1 ^ 2 + p.2
      have := sq_pos_of_ne_zero hp.2
      linarith [hp.1]
    · have hp : 0 < p.2 := hp
      show 0 < p.1 ^ 2 + p.2
      positivity
  sub := by
    intro i p hp w hw
    fin_cases i
    · have hw : w = 0 := hw
      exact ⟨0, rfl, by simp [hw]⟩
    · have hp : p.2 = 0 ∧ p.1 ≠ 0 := hp
      refine ⟨(w / (2 * p.1), 0), rfl, ?_⟩
      rw [fd]
      have := hp.2
      field_simp
      simp
    · exact ⟨(0, w), trivial, by rw [fd]; simp⟩
  proper := by
    intro j K _ hK
    have e : {p : ℝ × ℝ | (∃ i, p ∈ X.s i) ∧ f p ∈ K} = {p | 0 ≤ p.2} ∩ f ⁻¹' K := by
      ext p
      constructor
      · rintro ⟨⟨i, hi⟩, h⟩
        refine ⟨?_, h⟩
        fin_cases i
        · have hp : p = 0 := hi
          subst hp; exact le_refl (0:ℝ)
        · exact (show p.2 = 0 from hi.1).ge
        · exact le_of_lt (show 0 < p.2 from hi)
      · rintro ⟨h0, h⟩
        refine ⟨?_, h⟩
        rcases (show 0 ≤ p.2 from h0).lt_or_eq with h1 | h1
        · exact ⟨2, h1⟩
        · by_cases h2 : p.1 = 0
          · exact ⟨0, Prod.ext h2 h1.symm⟩
          · exact ⟨1, h1.symm, h2⟩
    rw [e]
    obtain ⟨M, hM⟩ := hK.bddAbove
    have fc : Continuous f := by unfold f; fun_prop
    refine ((isCompact_Icc (a := -(M+1)) (b := M+1)).prod
      (isCompact_Icc (a := 0) (b := M))).of_isClosed_subset
      ((isClosed_le continuous_const continuous_snd).inter (hK.isClosed.preimage fc)) ?_
    rintro p ⟨h0, h⟩
    have h0 : 0 ≤ p.2 := h0
    have h1 : p.1 ^ 2 + p.2 ≤ M := hM h
    refine ⟨⟨?_, ?_⟩, h0, ?_⟩ <;> nlinarith [sq_nonneg (p.1 + 1), sq_nonneg (p.1 - 1), sq_nonneg p.1]

lemma key (A : Control X) (hA : Compatible f a A B) (x : ℝ) (hx : 0 < x)
    (h0 : (x, (0:ℝ)) ∈ (A.tube 0).u) :
    fderiv ℝ (A.tube 0).r (x, 0) (1, 0) = 2 * x * fderiv ℝ (A.tube 0).r (x, 0) (0, 1) := by
  have hs : (x, (0:ℝ)) ∈ X.s 1 := ⟨rfl, hx.ne'⟩
  have h1 := (A.tube 1).contains hs
  have hfix : (A.tube 1).proj (x, 0) = (x, 0) := (A.tube 1).fixes hs
  let γ : ℝ → ℝ × ℝ := fun t => (x - t, 2 * x * t - t ^ 2)
  have g0 : γ 0 = (x, 0) := by simp [γ]
  have gc : Tendsto γ (𝓝 0) (𝓝 (x, 0)) := by
    have : Continuous γ := by fun_prop
    simpa only [g0] using this.tendsto 0
  have pc : Tendsto (fun t => (A.tube 1).proj (γ t)) (𝓝 0) (𝓝 (x, 0)) := by
    have := ((A.tube 1).smooth _ h1).1.continuousAt.tendsto
    rw [hfix] at this
    exact this.comp gc
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), (A.tube 0).r (γ t) = (A.tube 0).r (x, 0) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gc ((A.tube 0).op.mem_nhds h0)),
      nhdsWithin_le_nhds (gc ((A.tube 1).op.mem_nhds h1)),
      nhdsWithin_le_nhds (pc ((A.tube 0).op.mem_nhds h0)),
      nhdsWithin_le_nhds (pc ((isOpen_lt continuous_const continuous_fst).mem_nhds (show (x, (0:ℝ)) ∈ {q : ℝ × ℝ | 0 < q.1} from hx))),
      nhdsWithin_le_nhds (gt_mem_nhds (show (0:ℝ) < 2 * x by positivity))] with t ht a0 a1 a2 a3 a4
    have ht : 0 < t := ht
    have fg : f (γ t) = x ^ 2 := by simp only [f, γ]; ring
    have h := hA 1 (γ t) a1 ⟨2, show 0 < 2 * x * t - t ^ 2 by nlinarith⟩
      (show 0 < f (γ t) by rw [fg]; positivity)
    have h : f ((A.tube 1).proj (γ t)) = f (γ t) := h
    have hm : ((A.tube 1).proj (γ t)).2 = 0 := ((A.tube 1).into a1).1
    have a3 : 0 < ((A.tube 1).proj (γ t)).1 := a3
    have hq : (A.tube 1).proj (γ t) = (x, 0) := by
      refine Prod.ext ?_ hm
      rw [fg, f, hm, add_zero] at h
      exact (pow_left_inj₀ a3.le hx.le two_ne_zero).1 h
    have hh := (A.commute 0 1 (by decide)
      (by intro q hq; have hq : q = 0 := hq; subst hq; exact d1) (γ t) ⟨a0, a1⟩ a2).2
    rw [hq] at hh
    exact hh.symm
  have gd : HasDerivAt γ (-1, 2 * x) 0 := by
    have u1 : HasDerivAt (fun t : ℝ => x - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_sub x
    have u2 : HasDerivAt (fun t : ℝ => 2 * x * t - t ^ 2) (2 * x) 0 := by
      exact (((hasDerivAt_id (0:ℝ)).const_mul (2 * x)).sub (hasDerivAt_pow 2 (0:ℝ))).congr_deriv (by simp)
    exact u1.prodMk u2
  have rd : HasFDerivAt (A.tube 0).r (fderiv ℝ (A.tube 0).r (x, 0)) (γ 0) := by
    rw [g0]
    exact (((A.tube 0).smooth _ h0).2.differentiableAt (by simp)).hasFDerivAt
  have D := (rd.comp_hasDerivAt 0 gd).hasDerivWithinAt (s := Ioi 0)
  have D2 : HasDerivWithinAt ((A.tube 0).r ∘ γ) 0 (Ioi 0) 0 :=
    (hasDerivWithinAt_const (0:ℝ) (Ioi 0) ((A.tube 0).r (x, 0))).congr_of_eventuallyEq ev
      (by simp [g0])
  have e := (uniqueDiffWithinAt_Ioi (0:ℝ)).eq_deriv _ D D2
  have v : ((-1 : ℝ), 2 * x) = (-1 : ℝ) • ((1:ℝ), (0:ℝ)) + (2 * x) • ((0:ℝ), (1:ℝ)) := by
    ext <;> simp
  rw [v, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
  linarith

lemma no (A : Control X) (hA : Compatible f a A B) : False := by
  have hs : (0 : ℝ × ℝ) ∈ X.s 0 := rfl
  have h0 := (A.tube 0).contains hs
  have cr := (A.tube 0).critical 0 hs
  have nm := (A.tube 0).normal 0 hs (1, 0) (by
    intro h
    have h : ((1:ℝ), (0:ℝ)) = 0 := h
    simp at h)
  have sm : ContDiffAt ℝ 1 (fderiv ℝ (A.tube 0).r) 0 :=
    ((A.tube 0).smooth _ h0).2.fderiv_right (by
      first
        | exact WithTop.coe_le_coe.2 (le_top : (1 + 1 : ℕ∞) ≤ ⊤)
        | (rw [one_add_one_eq_two]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
        | (norm_num; done)
        | simp)
  have dD := sm.differentiableAt (by simp)
  have ic : Tendsto (fun x : ℝ => (x, (0:ℝ))) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun x : ℝ => (x, (0:ℝ))) by fun_prop).tendsto 0
  have id' : HasDerivAt (fun x : ℝ => (x, (0:ℝ))) (1, 0) 0 :=
    (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const _ _)
  have dφ : DifferentiableAt ℝ (fun q => fderiv ℝ (A.tube 0).r q (1, 0)) 0 :=
    dD.clm_apply (differentiableAt_const _)
  have H := HasFDerivAt.comp_hasDerivAt (x := (0:ℝ)) (f := fun x : ℝ => (x, (0:ℝ))) dφ.hasFDerivAt id'
  have S := (hasDerivAt_iff_tendsto_slope_zero.1 H).mono_left
    (nhdsWithin_mono (0:ℝ) (fun t (ht : t ∈ Ioi (0:ℝ)) => ne_of_gt ht))
  have P : Tendsto (fun x : ℝ => 2 * fderiv ℝ (A.tube 0).r (x, 0) (0, 1)) (𝓝[>] 0) (𝓝 0) := by
    have c : ContinuousAt (fun q => fderiv ℝ (A.tube 0).r q (0, 1)) 0 :=
      sm.continuousAt.clm_apply continuousAt_const
    have := ((c.tendsto.comp ic).const_mul 2).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa [cr] using this
  have E := P.congr' (f₂ := fun t : ℝ => t⁻¹ • (((fun q => fderiv ℝ (A.tube 0).r q (1, 0)) ∘ fun x : ℝ => (x, (0:ℝ))) (0 + t) - ((fun q => fderiv ℝ (A.tube 0).r q (1, 0)) ∘ fun x : ℝ => (x, (0:ℝ))) 0)) (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ic ((A.tube 0).op.mem_nhds h0))] with x hx hu
    have hx : 0 < x := hx
    have k := key A hA x hx hu
    have z : fderiv ℝ (A.tube 0).r (0, 0) (1, 0) = 0 := by
      rw [show ((0:ℝ), (0:ℝ)) = 0 from rfl, cr]; rfl
    simp only [Function.comp, zero_add, smul_eq_mul]
    rw [k, z]
    field_simp
    simp)
  exact nm.ne' (tendsto_nhds_unique S E)
end OMA_H_O

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375221.main) := by
  intro h
  obtain ⟨A, hA⟩ := h (ℝ × ℝ) ℝ (Fin 3) Bool OMA_H_O.X OMA_H_O.Y OMA_H_O.f OMA_H_O.a OMA_H_O.morph OMA_H_O.B
  exact OMA_H_O.no A hA

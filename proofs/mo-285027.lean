import OMAStatements.S_mo_285027
import Mathlib

namespace OMA_H_S
open OMA.S_mo_285027

abbrev E2 := EuclideanSpace ℝ (Fin 2)

lemma null_of_lift {T : Type} [TopologicalSpace T] (f : C(T, Circle)) (θ : C(T, ℝ)) (h : ∀ t, f t = Circle.exp (θ t)) :
    ContinuousMap.Homotopic f (ContinuousMap.const T 1) := by
  refine ⟨{ toFun := fun p => Circle.exp ((1 - (p.1 : ℝ)) * θ p.2), continuous_toFun := by fun_prop, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro t; simp [h]
  · intro t; simp

lemma id_not_null (c : Circle) : ¬ ContinuousMap.Homotopic (ContinuousMap.id Circle) (ContinuousMap.const Circle c) := by
  intro hh
  obtain ⟨H⟩ := hh.symm
  have h0 : ∀ a, H (0, a) = Circle.exp (ContinuousMap.const Circle (Complex.arg c) a) := by
    intro a; simp [Circle.exp_arg]
  let L := Circle.isCoveringMap_exp.liftHomotopy H.toContinuousMap (ContinuousMap.const Circle (Complex.arg c)) h0
  have hL := Circle.isCoveringMap_exp.liftHomotopy_lifts H.toContinuousMap (ContinuousMap.const Circle (Complex.arg c)) h0
  let θ : Circle → ℝ := fun z => L (1, z)
  have hθc : Continuous θ := L.continuous.comp (by fun_prop : Continuous fun z : Circle => ((1 : unitInterval), z))
  have hθ : ∀ z, Circle.exp (θ z) = z := by
    intro z
    have := congrFun hL (1, z)
    simpa [θ, L] using this
  have hinj : Function.Injective θ := fun a b hab => by rw [← hθ a, ← hθ b, hab]
  let n : Circle → Circle := fun z => Circle.exp Real.pi * z
  have hn : ∀ z, n z ≠ z := by
    intro z hz
    have h1 : Circle.exp Real.pi = 1 := mul_right_cancel (b := z) (by simpa [n] using hz)
    have := congrArg (fun w : Circle => (w : ℂ)) h1
    simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
    norm_num at this
  have hnn : ∀ z, n (n z) = z := by
    intro z
    have : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
    simp only [n]
    rw [← mul_assoc, this, one_mul]
  let k : Circle → ℝ := fun z => θ (n z) - θ z
  have hkc : Continuous k := (hθc.comp (by fun_prop : Continuous n)).sub hθc
  have hk : ∀ z, k (n z) = - k z := by
    intro z; simp only [k, hnn]; ring
  have : PathConnectedSpace Circle := Circle.exp_surjective.pathConnectedSpace (by fun_prop)
  have hz : ∃ z, k z = 0 := by
    rcases le_total (k 1) 0 with h | h
    · have := intermediate_value_univ (1 : Circle) (n 1) hkc
      exact this ⟨h, by rw [hk]; linarith⟩
    · have := intermediate_value_univ (n 1) (1 : Circle) hkc
      exact this ⟨by rw [hk]; linarith, h⟩
  obtain ⟨z, hz⟩ := hz
  exact hn z (hinj (sub_eq_zero.mp hz))

noncomputable def V (d : E2) : E3 := !₂[d 0, d 1, Real.sqrt (1 - (d 0 ^2 + d 1 ^2))]
noncomputable def Φ (v : E3) : E3 × Matrix (Fin 3) (Fin 3) ℝ := (N - (2 * v 2) • v, Matrix.of fun i j => v i * v j)

lemma V_cont : Continuous V := by
  unfold V
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

lemma Φ_cont : Continuous Φ := by
  unfold Φ
  refine Continuous.prodMk (by fun_prop) ?_
  refine continuous_matrix fun i j => ?_
  simp only [Matrix.of_apply]
  fun_prop

lemma n2 (d : E2) : ‖d‖^2 = d 0 ^2 + d 1 ^2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

lemma n3 (d : E3) : ‖d‖^2 = d 0 ^2 + d 1 ^2 + d 2 ^2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

lemma V_norm (d : E2) (hd : ‖d‖ ≤ 1) : ‖V d‖ = 1 := by
  have h1 : d 0 ^2 + d 1 ^2 ≤ 1 := by
    rw [← n2]; nlinarith [norm_nonneg d]
  have : ‖V d‖^2 = 1 := by
    rw [n3]; simp [V, Real.sq_sqrt (sub_nonneg.2 h1)]
  nlinarith [norm_nonneg (V d)]

lemma line_unit (v : E3) (h : ‖v‖ = 1) : line v = (Φ v).2 := by
  ext i j; simp [line, Φ, h]

lemma Φ_neg (v : E3) : Φ (-v) = Φ v := by
  unfold Φ
  refine Prod.ext ?_ ?_
  · simp
  · ext i j; simp

lemma line_smul (c : ℝ) (hc : c ≠ 0) (v : E3) : line (c • v) = line v := by
  ext i j
  simp only [line, Matrix.of_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, PiLp.smul_apply, smul_eq_mul]
  rw [show c * v i * (c * v j) = c^2 * (v i * v j) by ring, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

abbrev D := Metric.closedBall (0 : E2) 1

lemma mem_D (d : D) : ‖(d : E2)‖ ≤ 1 := by
  exact mem_closedBall_zero_iff.1 d.2

lemma range_eq : Set.range (fun d : D => Φ (V d)) = Bl := by
  apply Set.Subset.antisymm
  · rintro y ⟨⟨d, hd⟩, rfl⟩
    have hsub : Set.MapsTo (fun d => Φ (V d)) (Metric.ball (0 : E2) 1)
        {y | y.1 ∈ X ∧ y.1 ≠ N ∧ y.2 = line (y.1 - N)} := by
      intro e he
      have he' : ‖e‖ < 1 := by simpa using he
      have hv := V_norm e he'.le
      have h2 : 0 < V e 2 := by
        have : e 0 ^2 + e 1 ^2 < 1 := by
          rw [← n2]; nlinarith [norm_nonneg e]
        simpa [V] using Real.sqrt_pos.2 (sub_pos.2 this)
      have hc : -(2 * V e 2) ≠ 0 := by
        have : 0 < 2 * V e 2 := by linarith
        linarith
      have hsubN : (Φ (V e)).1 - N = (-(2 * V e 2)) • V e := by
        simp only [Φ, neg_smul]; abel
      refine ⟨?_, ?_, ?_⟩
      · have h3 := n3 (V e)
        rw [hv] at h3
        have h4 : ‖(Φ (V e)).1‖^2 = 1 := by
          rw [n3]
          simp only [Φ, N, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
          simp
          linear_combination (-4 * (V e 2)^2) * h3
        have : ‖(Φ (V e)).1‖ = 1 := by nlinarith [norm_nonneg (Φ (V e)).1]
        simpa [X] using this
      · intro h
        rw [h, sub_self] at hsubN
        rcases smul_eq_zero.1 hsubN.symm with h' | h'
        · exact hc h'
        · rw [h', norm_zero] at hv; exact zero_ne_one hv
      · rw [hsubN, line_smul _ hc, line_unit _ hv]
    have hmem : d ∈ closure (Metric.ball (0 : E2) 1) := by
      rw [closure_ball _ one_ne_zero]; exact hd
    exact map_mem_closure (f := fun d => Φ (V d)) (Φ_cont.comp V_cont :) hmem hsub
  · refine closure_minimal ?_ (isCompact_range (Φ_cont.comp (V_cont.comp continuous_subtype_val))).isClosed
    rintro ⟨x, M⟩ ⟨hx, hne, hM⟩
    dsimp only at hx hne hM
    have hx1 : ‖x‖ = 1 := by simpa [X] using hx
    have hw : ‖x - N‖ ≠ 0 := by simpa [sub_eq_zero] using hne
    have key : ‖x - N‖^2 = 2 - 2 * x 2 := by
      have h3 := n3 x
      rw [hx1] at h3
      rw [n3]
      simp [N]
      linear_combination -h3
    let v : E3 := ‖x - N‖⁻¹ • (x - N)
    have hv : ‖v‖ = 1 := by
      simp [v, norm_smul, hw]
    have hP : Φ v = (x, M) := by
      refine Prod.ext ?_ ?_
      · have h2 : v 2 = ‖x - N‖⁻¹ * (x 2 - 1) := by simp [v, N]
        have hc : 2 * v 2 * ‖x - N‖⁻¹ = -1 := by
          rw [h2]
          field_simp
          linear_combination key
        show N - (2 * v 2) • v = x
        have : (2 * v 2) • v = (-1 : ℝ) • (x - N) := by
          rw [← hc]; exact (mul_smul _ _ _).symm
        rw [this, neg_one_smul]; abel
      · show (Φ v).2 = M
        rw [← line_unit v hv, hM]
        exact line_smul _ (inv_ne_zero hw) _
    have main : ∀ u : E3, ‖u‖ = 1 → 0 ≤ u 2 → Φ u ∈ Set.range (fun d : D => Φ (V d)) := by
      intro u hu h2
      have h3 := n3 u
      rw [hu] at h3
      let d : E2 := !₂[u 0, u 1]
      have hd : ‖d‖ ≤ 1 := by
        have : ‖d‖^2 ≤ 1 := by
          rw [n2]; simp [d]; nlinarith [sq_nonneg (u 2)]
        nlinarith [norm_nonneg d]
      refine ⟨⟨d, by simpa using hd⟩, ?_⟩
      have : V d = u := by
        ext i
        fin_cases i
        · simp [V, d]
        · simp [V, d]
        · simp [V, d]
          rw [show 1 - (u 0 ^ 2 + u 1 ^ 2) = (u 2)^2 by linear_combination h3]
          exact Real.sqrt_sq h2
      show Φ (V d) = Φ u
      rw [this]
    rw [← hP]
    rcases le_total 0 (v 2) with h | h
    · exact main v hv h
    · rw [← Φ_neg]
      exact main (-v) (by rw [norm_neg, hv]) (by simpa using h)

lemma Φ_inj (u v : E3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : Φ u = Φ v) : v = u ∨ v = -u := by
  have hm : ∀ i j, u i * u j = v i * v j := fun i j => by
    have := congrFun (congrFun (congrArg Prod.snd h) i) j
    simpa [Φ] using this
  have hu3 := n3 u
  have hv3 := n3 v
  rw [hu] at hu3
  rw [hv] at hv3
  let c := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
  have h1 : ∀ i, v i = c * u i := fun i => by
    simp only [c]
    linear_combination (v i) * hv3 - v 0 * hm i 0 - v 1 * hm i 1 - v 2 * hm i 2
  have hc : c^2 = 1 := by
    have : (1:ℝ) = c^2 * 1 := by
      calc (1:ℝ) = v 0 ^2 + v 1 ^2 + v 2 ^2 := by simpa using hv3
        _ = c^2 * (u 0 ^2 + u 1 ^2 + u 2 ^2) := by rw [h1 0, h1 1, h1 2]; ring
        _ = c^2 * 1 := by rw [← hu3]; ring
    linarith
  rcases sq_eq_one_iff.1 hc with h2 | h2
  · left; ext i; rw [h1 i, h2, one_mul]
  · right; ext i; rw [h1 i, h2]; simp

lemma Bl_null (f : C(Bl, Circle)) : ContinuousMap.Homotopic f (ContinuousMap.const Bl 1) := by
  have hmem : ∀ d : D, Φ (V d) ∈ Bl := fun d => by rw [← range_eq]; exact ⟨d, rfl⟩
  let q : C(D, Bl) := ⟨fun d => ⟨Φ (V d), hmem d⟩,
    (Φ_cont.comp (V_cont.comp continuous_subtype_val)).subtype_mk _⟩
  have hqs : Function.Surjective q := by
    rintro ⟨y, hy⟩
    rw [← range_eq] at hy
    obtain ⟨d, hd⟩ := hy
    exact ⟨d, Subtype.ext hd⟩
  have : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hq : Topology.IsQuotientMap q := IsClosedMap.isQuotientMap q.continuous.isClosedMap q.continuous hqs
  have : ContractibleSpace D := (convex_closedBall (0 : E2) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace D := (convex_closedBall (0 : E2) 1).locallyPathConnectedSpace
  let d0 : D := ⟨0, by simp⟩
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts (f.comp q) d0
    (Complex.arg (f (q d0))) (by simp [Circle.exp_arg])
  have hθ' : ∀ d, Circle.exp (θ d) = f (q d) := fun d => congrFun hθ d
  have hS : ∀ d ∈ Metric.sphere (0:E2) 1, d ∈ D := fun d hd => Metric.sphere_subset_closedBall hd
  have hbd : ∀ d e : D, ‖(d:E2)‖ = 1 → (e:E2) = -(d:E2) → θ e = θ d := by
    intro d e hd he
    let S := Metric.sphere (0:E2) 1
    let a : S → D := fun s => ⟨s.1, hS _ s.2⟩
    let b : S → D := fun s => ⟨-s.1, by
      have := s.2
      simpa [S, D] using this.le⟩
    let k : S → ℝ := fun s => θ (b s) - θ (a s)
    have hkc : Continuous k := by
      have ha : Continuous a := continuous_subtype_val.subtype_mk _
      have hb : Continuous b := continuous_subtype_val.neg.subtype_mk _
      exact (θ.continuous.comp hb).sub (θ.continuous.comp ha)
    have hqab : ∀ s : S, q (b s) = q (a s) := by
      intro s
      have hs : ‖s.1‖ = 1 := by simpa [S] using s.2
      have h0 : s.1 0 ^2 + s.1 1 ^2 = 1 := by rw [← n2, hs]; norm_num
      have : V (-s.1) = - V s.1 := by
        ext i
        fin_cases i <;> simp [V, h0]
      apply Subtype.ext
      show Φ (V (-s.1)) = Φ (V s.1)
      rw [this, Φ_neg]
    have hexp : ∀ s, Circle.exp (k s) = 1 := by
      intro s
      simp only [k]
      rw [Circle.exp_sub, hθ', hθ', hqab, div_self']
    have : ConnectedSpace S := by
      refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
      rw [← Module.finrank_eq_rank]
      simp
    let s : S := ⟨d.1, by simpa [S] using hd⟩
    let t : S := ⟨-d.1, by simpa [S] using hd⟩
    have hkt : k t = - k s := by
      have h1 : b t = a s := Subtype.ext (neg_neg _)
      have h2 : a t = b s := Subtype.ext rfl
      simp only [k, h1, h2]; ring
    have hks : k s = 0 := by
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (hexp s)
      by_contra hne
      have hn0 : n ≠ 0 := by
        rintro rfl; apply hne; simpa using hn
      have hpi : Real.pi ∈ Set.range k := by
        have hp := Real.pi_pos
        rcases lt_or_gt_of_ne hn0 with h | h
        · have h' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
          refine intermediate_value_univ s t hkc ⟨?_, ?_⟩
          · rw [hn]; nlinarith
          · rw [hkt, hn]; nlinarith
        · have h' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
          refine intermediate_value_univ t s hkc ⟨?_, ?_⟩
          · rw [hkt, hn]; nlinarith
          · rw [hn]; nlinarith
      obtain ⟨u, hu⟩ := hpi
      have := congrArg (fun w : Circle => (w : ℂ)) (hexp u)
      rw [hu] at this
      simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
      norm_num at this
    have h1 : b s = e := Subtype.ext he.symm
    have h2 : a s = d := Subtype.ext rfl
    simp only [k, h1, h2] at hks
    exact sub_eq_zero.1 hks
  have hfac : Function.FactorsThrough θ q := by
    intro d e h
    have h' : Φ (V d) = Φ (V e) := congrArg Subtype.val h
    rcases Φ_inj _ _ (V_norm _ (mem_D d)) (V_norm _ (mem_D e)) h' with h1 | h1
    · have : d = e := by
        apply Subtype.ext
        ext i
        have h0 := congrArg (fun w : E3 => w 0) h1
        have h01 := congrArg (fun w : E3 => w 1) h1
        simp [V] at h0 h01
        fin_cases i
        · exact h0.symm
        · exact h01.symm
      rw [this]
    · have h0 := congrArg (fun w : E3 => w 0) h1
      have h01 := congrArg (fun w : E3 => w 1) h1
      have h02 := congrArg (fun w : E3 => w 2) h1
      simp [V] at h0 h01 h02
      have hed : (e:E2) = -(d:E2) := by
        ext i
        fin_cases i
        · simpa using h0
        · simpa using h01
      have hle : d.1 0 ^2 + d.1 1 ^2 ≤ 1 := by
        rw [← n2]; nlinarith [norm_nonneg d.1, mem_D d]
      have hee : e.1 0 ^2 + e.1 1 ^2 = d.1 0 ^2 + d.1 1 ^2 := by rw [h0, h01]; ring
      rw [hee] at h02
      have hz : Real.sqrt (1 - (d.1 0 ^2 + d.1 1 ^2)) = 0 := by linarith
      rw [Real.sqrt_eq_zero (sub_nonneg.2 hle)] at hz
      have hd1 : ‖(d:E2)‖ = 1 := by
        have := n2 d.1
        nlinarith [norm_nonneg d.1]
      exact (hbd d e hd1 hed).symm
  let Θ : C(Bl, ℝ) := hq.lift θ hfac
  refine null_of_lift f Θ fun y => ?_
  obtain ⟨d, rfl⟩ := hqs y
  have : Θ (q d) = θ d := by
    exact DFunLike.congr_fun (hq.lift_comp θ hfac) d
  rw [this, hθ']

lemma part1 : ¬ Nonempty (H1 X × H1 Exc ≃ H1 Bl × H1 ({N} : Set E3)) := by
  rintro ⟨e⟩
  have s1 : Subsingleton (H1 Bl) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quot.ind with | _ f => ?_
    induction b using Quot.ind with | _ g => ?_
    exact Quot.sound ((Bl_null f).trans (Bl_null g).symm)
  have s2 : Subsingleton (H1 ({N} : Set E3)) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quot.ind with | _ f => ?_
    induction b using Quot.ind with | _ g => ?_
    have hn : ∀ f : C(({N} : Set E3), Circle), ContinuousMap.Homotopic f (ContinuousMap.const _ 1) := by
      intro f
      refine null_of_lift f (ContinuousMap.const _ (Complex.arg (f ⟨N, rfl⟩))) fun t => ?_
      have : t = ⟨N, rfl⟩ := Subsingleton.elim _ _
      simp [this, Circle.exp_arg]
    exact Quot.sound ((hn f).trans (hn g).symm)
  have hg : ∀ y : Exc, ‖(⟨y.1.2 0 0 - y.1.2 1 1, 2 * y.1.2 0 1⟩ : ℂ)‖ = 1 := by
    rintro ⟨y, hy, hyN⟩
    rw [← range_eq] at hy
    obtain ⟨d, hd⟩ := hy
    have hv := V_norm _ (mem_D d)
    have h3 := n3 (V d)
    rw [hv] at h3
    have h1 : (Φ (V d)).1 = N := by
      have := congrArg Prod.fst hd
      exact this.trans hyN
    have h2 : V d 2 = 0 := by
      have := congrArg (fun w : E3 => w 2) h1
      simp [Φ, N] at this
      exact this
    have hM : ∀ i j, y.2 i j = V d i * V d j := fun i j => by
      rw [← hd]; rfl
    have : ‖(⟨y.2 0 0 - y.2 1 1, 2 * y.2 0 1⟩ : ℂ)‖^2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      simp only [hM]
      rw [h2] at h3
      have h4 : V d 0 ^2 + V d 1 ^2 = 1 := by linear_combination -h3
      linear_combination (V d 0 ^2 + V d 1 ^2 + 1) * h4
    show ‖(⟨y.2 0 0 - y.2 1 1, 2 * y.2 0 1⟩ : ℂ)‖ = 1
    nlinarith [norm_nonneg (⟨y.2 0 0 - y.2 1 1, 2 * y.2 0 1⟩ : ℂ)]
  have hent : ∀ i j : Fin 3, Continuous fun y : Exc => y.1.2 i j := fun i j =>
    (continuous_snd.comp continuous_subtype_val).matrix_elem i j
  let g : C(Exc, Circle) := ⟨fun y => ⟨⟨y.1.2 0 0 - y.1.2 1 1, 2 * y.1.2 0 1⟩, mem_sphere_zero_iff_norm.2 (hg y)⟩, by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun y : Exc => ((y.1.2 0 0 - y.1.2 1 1 : ℝ) : ℂ) + ((2 * y.1.2 0 1 : ℝ) : ℂ) * Complex.I := by
      have h00 := hent 0 0
      have h11 := hent 1 1
      have h01 := hent 0 1
      fun_prop
    refine this.congr fun y => ?_
    exact (Complex.mk_eq_add_mul_I _ _).symm⟩
  let σv : ℝ → E3 := fun t => !₂[Real.cos t, Real.sin t, 0]
  have hs : ∀ z : Circle, ∃ y : Exc, g y = z ∧ y.1.2 = !![(1 + (z:ℂ).re)/2, (z:ℂ).im/2, 0; (z:ℂ).im/2, (1 - (z:ℂ).re)/2, 0; 0, 0, 0] := by
    intro z
    let t := Complex.arg z / 2
    have hz : Circle.exp (2 * t) = z := by
      rw [show 2 * t = Complex.arg z by simp [t]; ring, Circle.exp_arg]
    have hre : (z:ℂ).re = Real.cos (2*t) := by rw [← hz, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have him : (z:ℂ).im = Real.sin (2*t) := by rw [← hz, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hv : ‖σv t‖ = 1 := by
      have : ‖σv t‖^2 = 1 := by rw [n3]; simp [σv]
      nlinarith [norm_nonneg (σv t)]
    have hBl : Φ (σv t) ∈ Bl := by
      rw [← range_eq]
      let d : E2 := !₂[Real.cos t, Real.sin t]
      have hd : ‖d‖ = 1 := by
        have : ‖d‖^2 = 1 := by rw [n2]; simp [d]
        nlinarith [norm_nonneg d]
      refine ⟨⟨d, by simp [hd]⟩, ?_⟩
      have : V d = σv t := by
        ext i
        fin_cases i <;> simp [V, d, σv]
      show Φ (V d) = _
      rw [this]
    have hN : (Φ (σv t)).1 = N := by simp [Φ, σv]
    have hM : (Φ (σv t)).2 = !![(1 + (z:ℂ).re)/2, (z:ℂ).im/2, 0; (z:ℂ).im/2, (1 - (z:ℂ).re)/2, 0; 0, 0, 0] := by
      have hc := Real.cos_sq t
      have hs := Real.sin_sq t
      have h2 := Real.sin_two_mul t
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Φ, σv, hre, him]
      · linear_combination hc
      · linear_combination (-1/2 : ℝ) * h2
      · linear_combination (-1/2 : ℝ) * h2
      · rw [← sq, hs, hc]; ring
    refine ⟨⟨Φ (σv t), hBl, hN⟩, ?_, hM⟩
    apply Subtype.ext
    show (⟨(Φ (σv t)).2 0 0 - (Φ (σv t)).2 1 1, 2 * (Φ (σv t)).2 0 1⟩ : ℂ) = (z:ℂ)
    rw [hM]
    apply Complex.ext
    · simp; ring
    · simp; ring
  choose s hs1 hs2 using hs
  have sc : Continuous s := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    have : (fun z => (s z).1) = fun z : Circle => (N, !![(1 + (z:ℂ).re)/2, (z:ℂ).im/2, 0; (z:ℂ).im/2, (1 - (z:ℂ).re)/2, 0; 0, 0, 0]) :=
      funext fun z => Prod.ext (s z).2.2 (hs2 z)
    show Continuous fun z => (s z).1
    rw [this]
    refine continuous_const.prodMk (continuous_matrix fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hne : (Quot.mk _ g : H1 Exc) ≠ Quot.mk _ (ContinuousMap.const Exc 1) := by
    intro h
    have heq : Equivalence (fun f g : C(Exc, Circle) => ContinuousMap.Homotopic f g) := ContinuousMap.Homotopic.equivalence
    have h' := heq.eqvGen_iff.1 (Quot.eqvGen_exact h)
    have h'' := h'.comp (ContinuousMap.Homotopic.refl (⟨s, sc⟩ : C(Circle, Exc)))
    have e1 : g.comp ⟨s, sc⟩ = ContinuousMap.id Circle := by
      ext1 z; exact hs1 z
    rw [e1] at h''
    exact id_not_null 1 h''
  let x0 : H1 X := Quot.mk _ (ContinuousMap.const X 1)
  have := e.injective (Subsingleton.elim (e (x0, Quot.mk _ g)) (e (x0, Quot.mk _ (ContinuousMap.const Exc 1))))
  exact hne (congrArg Prod.snd this)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_285027.main := by
  refine ⟨OMA_H_S.part1, ?_⟩
  intro K _ HX HB HZ HE _ _ _ _ _ _ _ _ Q
  have inj : (∀ k w, Q.δ k w = 0) → ∀ k x, Q.f k x = 0 → Q.i k x = 0 → x = 0 := by
    intro hδ k x hf hi
    cases k with
    | zero => exact Q.exact_zero x hf hi
    | succ k =>
      obtain ⟨w, hw⟩ := (Q.exact_X k x).1 ⟨hf, hi⟩
      rw [← hw, hδ]
  constructor
  · intro r gys h hself hlow hgen k
    have surj : ∀ k (w : HE k), ∃ b z, Q.j k b - Q.p k z = w := by
      intro k w
      by_cases hk : k < r
      · obtain ⟨z, hz⟩ := hlow k hk w
        exact ⟨0, -z, by simp [hz]⟩
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + r := ⟨k - r, by omega⟩
        obtain ⟨z, w', hw⟩ := hgen m w
        exact ⟨gys m w', -z, by rw [hself, map_neg, sub_neg_eq_add]; exact (add_comm _ _).trans hw.symm⟩
    have hδ : ∀ k w, Q.δ k w = 0 := fun k w => (Q.exact_E k w).2 (surj k w)
    refine ⟨LinearMap.ext (hδ k), ?_⟩
    let φ : HX k →ₗ[K] HB k × HZ k := (Q.f k).prod (Q.i k)
    let ψ : HB k × HZ k →ₗ[K] HE k := (Q.j k).comp (LinearMap.fst K _ _) - (Q.p k).comp (LinearMap.snd K _ _)
    have hψ : LinearMap.range ψ = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro w
      obtain ⟨b, z, hw⟩ := surj k w
      exact ⟨(b, z), hw⟩
    obtain ⟨σ, hσ⟩ := ψ.exists_rightInverse_of_surjective hψ
    have hσ' : ∀ w, ψ (σ w) = w := fun w => LinearMap.congr_fun hσ w
    have hψφ : ∀ x, ψ (φ x) = 0 := by
      intro x
      have := (Q.exact_BZ k (Q.f k x) (Q.i k x)).2 ⟨x, rfl, rfl⟩
      show Q.j k (Q.f k x) - Q.p k (Q.i k x) = 0
      rw [this, sub_self]
    refine ⟨LinearEquiv.ofBijective (φ.coprod σ) ⟨?_, ?_⟩⟩
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, w⟩ h0
      rw [LinearMap.coprod_apply] at h0
      have hw : w = 0 := by
        have := congrArg ψ h0
        rwa [map_add, hψφ, hσ', zero_add, map_zero] at this
      subst hw
      rw [map_zero, add_zero] at h0
      have hx := inj hδ k x (congrArg Prod.fst h0) (congrArg Prod.snd h0)
      rw [hx]; rfl
    · intro y
      have h0 : ψ (y - σ (ψ y)) = 0 := by rw [map_sub, hσ', sub_self]
      have h1 : Q.j k (y - σ (ψ y)).1 = Q.p k (y - σ (ψ y)).2 := sub_eq_zero.1 h0
      obtain ⟨x, hx1, hx2⟩ := (Q.exact_BZ k _ _).1 h1
      refine ⟨(x, ψ y), ?_⟩
      rw [LinearMap.coprod_apply]
      have : φ x = y - σ (ψ y) := Prod.ext hx1 hx2
      rw [this, sub_add_cancel]
  · intro hp k
    have hδ : ∀ k w, Q.δ k w = 0 := by
      intro k w
      obtain ⟨z, hz⟩ := (hp k).2 w
      exact (Q.exact_E k w).2 ⟨0, -z, by simp [hz]⟩
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have h1 := (Q.exact_BZ k (Q.f k x) (Q.i k x)).2 ⟨x, rfl, rfl⟩
      rw [hx, map_zero] at h1
      have hi : Q.i k x = 0 := (hp k).1 (by rw [← h1, map_zero])
      exact inj hδ k x hx hi
    · intro b
      obtain ⟨z, hz⟩ := (hp k).2 (Q.j k b)
      obtain ⟨x, hx, -⟩ := (Q.exact_BZ k b z).1 hz.symm
      exact ⟨x, hx⟩

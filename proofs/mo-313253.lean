import OMAStatements.S_mo_313253
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Separation.Connected

open OMA.S_mo_313253

theorem W33_cof_empty (X : Type) [TopologicalSpace X] :
    IsCofibration (fun a : Empty => (a.elim : X)) := by
  refine ⟨continuous_of_discreteTopology, ?_⟩
  intro Y _ f H hf _ _
  exact ⟨fun q => f q.1, hf.comp continuous_fst, fun x => rfl, fun a => a.elim⟩

theorem W33_cof_bot (K : Type) [TopologicalSpace K] :
    IsCofibration (fun k : K => (k, (0 : unitInterval))) := by
  refine ⟨by fun_prop, ?_⟩
  intro Y _ F G hF hG hFG
  refine ⟨fun q => if (q.2 : ℝ) ≤ (q.1.2 : ℝ) then
      F (q.1.1, Set.projIcc 0 1 zero_le_one ((q.1.2 : ℝ) - q.2))
    else G (q.1.1, Set.projIcc 0 1 zero_le_one ((q.2 : ℝ) - q.1.2)), ?_, ?_, ?_⟩
  · apply Continuous.if_le
    · exact hF.comp (continuous_fst.comp continuous_fst |>.prodMk
        (continuous_projIcc.comp (by fun_prop)))
    · exact hG.comp (continuous_fst.comp continuous_fst |>.prodMk
        (continuous_projIcc.comp (by fun_prop)))
    · fun_prop
    · fun_prop
    · intro q hq
      simp only [hq, sub_self]
      have h0 : Set.projIcc (0:ℝ) 1 zero_le_one 0 = (0 : unitInterval) := by
        rw [Set.projIcc_of_mem]; rfl
      rw [h0, hFG]
  · intro x
    have hx : (0 : ℝ) ≤ (x.2 : ℝ) := x.2.2.1
    simp only [Set.Icc.coe_zero, sub_zero, hx, if_true]
    rw [Set.projIcc_val]
  · intro a t
    by_cases ht : (t : ℝ) ≤ 0
    · have ht0 : t = 0 := le_antisymm ht t.2.1 |> Subtype.ext
      subst ht0
      simp only [le_refl, if_true, sub_self]
      have h0 : Set.projIcc (0:ℝ) 1 zero_le_one 0 = (0 : unitInterval) := by
        rw [Set.projIcc_of_mem]; rfl
      rw [h0, hFG]
    · simp only [Set.Icc.coe_zero, ht, if_false, sub_zero]
      rw [Set.projIcc_val]


noncomputable def W33cl (r : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one r

theorem W33cl_cont : Continuous W33cl := continuous_projIcc (h := zero_le_one)

theorem W33cl_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (W33cl r : ℝ) = r := by
  simp [W33cl, Set.coe_projIcc, h0, h1]

noncomputable def W33rho {n : ℕ} (x : Fin n → unitInterval) : ℝ :=
  ‖fun j => ((x j : ℝ) - 1/2)‖

theorem W33rho_cont (n : ℕ) : Continuous (W33rho (n := n)) := by
  unfold W33rho
  exact continuous_norm.comp (continuous_pi fun j => by fun_prop)

theorem W33rho_le {n : ℕ} (x : Fin n → unitInterval) : W33rho x ≤ 1/2 := by
  unfold W33rho
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro j
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(x j).2.1, (x j).2.2]

theorem W33rho_ge {n : ℕ} (x : Fin n → unitInterval) (j : Fin n) :
    |(x j : ℝ) - 1/2| ≤ W33rho x := by
  have := norm_le_pi_norm (fun j => ((x j : ℝ) - 1/2)) j
  unfold W33rho
  simpa [Real.norm_eq_abs] using this

theorem W33rho_bd {n : ℕ} (x : Fin n → unitInterval) (hx : x ∈ cubeBoundary n) :
    W33rho x = 1/2 := by
  obtain ⟨j, hj⟩ := hx
  apply le_antisymm (W33rho_le x)
  have := W33rho_ge x j
  rcases hj with h | h
  · rw [h] at this; norm_num at this; linarith
  · rw [h] at this; norm_num at this; linarith

theorem W33rho_att {n : ℕ} (x : Fin n → unitInterval) (hpos : 0 < W33rho x) :
    ∃ j, |(x j : ℝ) - 1/2| = W33rho x := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exfalso
    unfold W33rho at hpos
    rw [Subsingleton.elim (fun j => ((x j : ℝ) - 1/2)) 0, norm_zero] at hpos
    exact lt_irrefl _ hpos
  · obtain ⟨j, hj⟩ := (IsGreatest.pi_norm (fun j => ((x j : ℝ) - 1/2))).1
    exact ⟨j, by unfold W33rho; simpa [Real.norm_eq_abs] using hj⟩

noncomputable def W33m {n : ℕ} (x : Fin n → unitInterval) : ℝ := max (W33rho x) (1/4)

theorem W33m_pos {n : ℕ} (x : Fin n → unitInterval) : 0 < W33m x :=
  lt_of_lt_of_le (by norm_num) (le_max_right _ _)

theorem W33m_cont (n : ℕ) : Continuous (W33m (n := n)) := by
  unfold W33m
  exact (W33rho_cont n).max continuous_const

noncomputable def W33bot {n : ℕ} (x : Fin n → unitInterval) (t : unitInterval) :
    Fin n → unitInterval :=
  fun j => W33cl (1/2 + 2 * ((x j : ℝ) - 1/2) / (2 - t))

noncomputable def W33sdx {n : ℕ} (x : Fin n → unitInterval) : Fin n → unitInterval :=
  fun j => W33cl (1/2 + ((x j : ℝ) - 1/2) / (2 * W33m x))

noncomputable def W33sdt {n : ℕ} (x : Fin n → unitInterval) (t : unitInterval) : unitInterval :=
  W33cl (2 - (2 - t) / (2 * W33m x))

theorem W33bot_cont (n : ℕ) :
    Continuous (fun q : (Fin n → unitInterval) × unitInterval => W33bot q.1 q.2) := by
  unfold W33bot
  apply continuous_pi
  intro j
  apply W33cl_cont.comp
  apply Continuous.add continuous_const
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro q
  linarith [q.2.2.2]

theorem W33sdx_cont (n : ℕ) : Continuous (W33sdx (n := n)) := by
  unfold W33sdx
  apply continuous_pi
  intro j
  apply W33cl_cont.comp
  apply Continuous.add continuous_const
  apply Continuous.div (g := fun x => 2 * W33m x) (by fun_prop)
    (continuous_const.mul (W33m_cont n))
  intro x
  linarith [W33m_pos x]

theorem W33sdt_cont (n : ℕ) :
    Continuous (fun q : (Fin n → unitInterval) × unitInterval => W33sdt q.1 q.2) := by
  unfold W33sdt
  apply W33cl_cont.comp
  apply Continuous.sub continuous_const
  apply Continuous.div (g := fun q : (Fin n → unitInterval) × unitInterval => 2 * W33m q.1)
    (by fun_prop) (continuous_const.mul ((W33m_cont n).comp continuous_fst))
  intro q
  linarith [W33m_pos q.1]

theorem W33side_bd {n : ℕ} (x : Fin n → unitInterval) (h : 1/4 ≤ W33rho x) :
    W33sdx x ∈ cubeBoundary n := by
  have hm : W33m x = W33rho x := max_eq_left h
  have hρ : 0 < W33rho x := by linarith
  obtain ⟨j, hj⟩ := W33rho_att x hρ
  refine ⟨j, ?_⟩
  unfold W33sdx
  rw [hm]
  rcases le_or_gt 0 ((x j : ℝ) - 1/2) with hs | hs
  · right
    rw [abs_of_nonneg hs] at hj
    apply Subtype.ext
    have hv : 1/2 + ((x j : ℝ) - 1/2) / (2 * W33rho x) = 1 := by
      rw [hj]; field_simp; ring
    rw [hv, W33cl_of_mem (by norm_num) (by norm_num)]
    rfl
  · left
    rw [abs_of_neg hs] at hj
    apply Subtype.ext
    have hv : 1/2 + ((x j : ℝ) - 1/2) / (2 * W33rho x) = 0 := by
      have : (x j : ℝ) - 1/2 = - W33rho x := by linarith
      rw [this]; field_simp; ring
    rw [hv, W33cl_of_mem (by norm_num) (by norm_num)]
    rfl

noncomputable def W33Gh {K Y : Type} {n : ℕ} (F : K × (Fin n → unitInterval) → Y)
    (G : (K × cubeBoundary n) × unitInterval → Y)
    (w : K × (Fin n → unitInterval) × unitInterval) : Y := by
  classical
  exact if hw : w.2.1 ∈ cubeBoundary n then G ((w.1, ⟨w.2.1, hw⟩), w.2.2) else F (w.1, w.2.1)

theorem W33Gh_of_mem {K Y : Type} {n : ℕ} (F : K × (Fin n → unitInterval) → Y)
    (G : (K × cubeBoundary n) × unitInterval → Y)
    (w : K × (Fin n → unitInterval) × unitInterval) (hw : w.2.1 ∈ cubeBoundary n) :
    W33Gh F G w = G ((w.1, ⟨w.2.1, hw⟩), w.2.2) := by
  unfold W33Gh
  rw [dif_pos hw]

theorem W33Gh_cont {K Y : Type} [TopologicalSpace K] [TopologicalSpace Y] {n : ℕ}
    (F : K × (Fin n → unitInterval) → Y)
    (G : (K × cubeBoundary n) × unitInterval → Y) (hG : Continuous G) :
    ContinuousOn (W33Gh F G) {w | w.2.1 ∈ cubeBoundary n} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : Set.domRestrict {w : K × (Fin n → unitInterval) × unitInterval | w.2.1 ∈ cubeBoundary n}
      (W33Gh F G) = fun w => G ((w.1.1, ⟨w.1.2.1, w.2⟩), w.1.2.2) := by
    funext w
    exact W33Gh_of_mem F G w.1 w.2
  rw [this]
  apply hG.comp
  apply Continuous.prodMk
  · apply Continuous.prodMk
    · exact continuous_fst.comp continuous_subtype_val
    · apply Continuous.subtype_mk
      exact continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  · exact continuous_snd.comp (continuous_snd.comp continuous_subtype_val)

theorem W33_cube_cof (K : Type) [TopologicalSpace K] (n : ℕ) :
    IsCofibration (fun q : K × cubeBoundary n => (q.1, q.2.1)) := by
  refine ⟨by fun_prop, ?_⟩
  intro Y _ F G hF hG hFG
  refine ⟨fun q => if (q.2 : ℝ) ≤ 2 - 4 * W33rho q.1.2 then F (q.1.1, W33bot q.1.2 q.2)
      else W33Gh F G (q.1.1, W33sdx q.1.2, W33sdt q.1.2 q.2), ?_, ?_, ?_⟩
  · apply continuous_if_le (f := fun q : (K × (Fin n → unitInterval)) × unitInterval => (q.2 : ℝ))
      (g := fun q : (K × (Fin n → unitInterval)) × unitInterval => 2 - 4 * W33rho q.1.2)
      (by fun_prop)
      (continuous_const.sub (continuous_const.mul ((W33rho_cont n).comp
        (continuous_snd.comp continuous_fst))))
    · apply Continuous.continuousOn
      apply hF.comp
      apply Continuous.prodMk (continuous_fst.comp continuous_fst)
      exact (W33bot_cont n).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    · apply (W33Gh_cont F G hG).comp
      · apply Continuous.continuousOn
        apply Continuous.prodMk (continuous_fst.comp continuous_fst)
        apply Continuous.prodMk
        · exact (W33sdx_cont n).comp (continuous_snd.comp continuous_fst)
        · exact (W33sdt_cont n).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      · intro q hq
        simp only [Set.mem_setOf_eq] at hq ⊢
        exact W33side_bd q.1.2 (by linarith [q.2.2.2])
    · intro q hq
      have hρ : W33rho q.1.2 = (2 - q.2) / 4 := by linarith
      have h14 : 1/4 ≤ W33rho q.1.2 := by linarith [q.2.2.2]
      have hm : W33m q.1.2 = W33rho q.1.2 := max_eq_left h14
      have hbd := W33side_bd q.1.2 h14
      have hsx : W33sdx q.1.2 = W33bot q.1.2 q.2 := by
        funext j
        unfold W33sdx W33bot
        rw [hm, hρ]
        congr 2
        have h2 : (2 : ℝ) - q.2 ≠ 0 := by linarith [q.2.2.2]
        field_simp
        ring
      have hst : W33sdt q.1.2 q.2 = 0 := by
        unfold W33sdt
        rw [hm, hρ]
        apply Subtype.ext
        have h2 : (2 : ℝ) - q.2 ≠ 0 := by linarith [q.2.2.2]
        have hv : (2 : ℝ) - (2 - q.2) / (2 * ((2 - q.2) / 4)) = 0 := by
          field_simp; ring
        rw [hv, W33cl_of_mem (by norm_num) (by norm_num)]
        rfl
      show F (q.1.1, W33bot q.1.2 q.2) = W33Gh F G (q.1.1, W33sdx q.1.2, W33sdt q.1.2 q.2)
      rw [W33Gh_of_mem F G _ hbd, hst, hFG]
      simp only [hsx]
  · intro x
    have h0 : ((0 : unitInterval) : ℝ) ≤ 2 - 4 * W33rho x.2 := by
      have := W33rho_le x.2
      simp only [Set.Icc.coe_zero]
      linarith
    simp only [h0, if_true]
    have hb0 : W33bot x.2 0 = x.2 := by
      funext j
      unfold W33bot
      apply Subtype.ext
      simp only [Set.Icc.coe_zero, sub_zero]
      have hv : (1:ℝ)/2 + 2 * ((x.2 j : ℝ) - 1/2) / 2 = x.2 j := by ring
      rw [hv, W33cl_of_mem (x.2 j).2.1 (x.2 j).2.2]
    rw [hb0]
  · intro a t
    have hb := W33rho_bd a.2.1 a.2.2
    by_cases ht : (t : ℝ) ≤ 0
    · have ht0 : t = 0 := Subtype.ext (le_antisymm ht t.2.1)
      subst ht0
      have h0 : ((0 : unitInterval) : ℝ) ≤ 2 - 4 * W33rho a.2.1 := by
        rw [hb]; norm_num
      simp only [h0, if_true]
      rw [hFG]
      congr 2
      funext j
      unfold W33bot
      apply Subtype.ext
      simp only [Set.Icc.coe_zero, sub_zero]
      have hv : (1:ℝ)/2 + 2 * ((a.2.1 j : ℝ) - 1/2) / 2 = a.2.1 j := by ring
      rw [hv, W33cl_of_mem (a.2.1 j).2.1 (a.2.1 j).2.2]
    · have h1 : ¬ ((t : ℝ) ≤ 2 - 4 * W33rho a.2.1) := by
        rw [hb]; intro h; apply ht; linarith
      simp only [h1, if_false]
      have hm : W33m a.2.1 = 1/2 := by
        unfold W33m; rw [hb]; norm_num
      have hsx : W33sdx a.2.1 = a.2.1 := by
        funext j
        unfold W33sdx
        rw [hm]
        apply Subtype.ext
        have hv : (1:ℝ)/2 + ((a.2.1 j : ℝ) - 1/2) / (2 * (1/2)) = a.2.1 j := by ring
        rw [hv, W33cl_of_mem (a.2.1 j).2.1 (a.2.1 j).2.2]
      have hst : W33sdt a.2.1 t = t := by
        unfold W33sdt
        rw [hm]
        apply Subtype.ext
        have hv : (2:ℝ) - (2 - t) / (2 * (1/2)) = t := by ring
        rw [hv, W33cl_of_mem t.2.1 t.2.2]
      rw [W33Gh_of_mem F G _ (by simp only [hsx]; exact a.2.2)]
      simp only [hsx, hst]

def W33B : Type := Option ℝ
def W33E : Type := Option ℝ

instance W33tB : TopologicalSpace W33B where
  IsOpen U := U = ∅ ∨ ((none : Option ℝ) ∈ U ∧ (Uᶜ).Countable)
  isOpen_univ := Or.inr ⟨Set.mem_univ _, by simp⟩
  isOpen_inter U V hU hV := by
    rcases hU with rfl | ⟨hU1, hU2⟩
    · left; simp
    rcases hV with rfl | ⟨hV1, hV2⟩
    · left; simp
    right
    exact ⟨⟨hU1, hV1⟩, by rw [Set.compl_inter]; exact hU2.union hV2⟩
  isOpen_sUnion S hS := by
    by_cases h : ∃ U ∈ S, U ≠ ∅
    · obtain ⟨U, hUS, hU⟩ := h
      rcases hS U hUS with h0 | ⟨h1, h2⟩
      · exact absurd h0 hU
      right
      exact ⟨Set.mem_sUnion.2 ⟨U, hUS, h1⟩,
        h2.mono (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hUS))⟩
    · left
      push_neg at h
      exact Set.sUnion_eq_empty.2 h

instance W33tE : TopologicalSpace W33E where
  IsOpen U := U = ∅ ∨ (none : Option ℝ) ∈ U
  isOpen_univ := Or.inr (Set.mem_univ _)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hU1
    · left; simp
    rcases hV with rfl | hV1
    · left; simp
    right
    exact ⟨hU1, hV1⟩
  isOpen_sUnion S hS := by
    by_cases h : ∃ U ∈ S, U ≠ ∅
    · obtain ⟨U, hUS, hU⟩ := h
      rcases hS U hUS with h0 | h1
      · exact absurd h0 hU
      right
      exact Set.mem_sUnion.2 ⟨U, hUS, h1⟩
    · left
      push_neg at h
      exact Set.sUnion_eq_empty.2 h

theorem W33B_isOpen (U : Set W33B) :
    IsOpen U ↔ (U = ∅ ∨ ((none : Option ℝ) ∈ U ∧ (Uᶜ).Countable)) := Iff.rfl

theorem W33E_isOpen (U : Set W33E) :
    IsOpen U ↔ (U = ∅ ∨ (none : Option ℝ) ∈ U) := Iff.rfl

def W33toE (b : W33B) : W33E := b
def W33p (e : W33E) : W33B := e

theorem W33_ctbl (X : Type) [TopologicalSpace X] [CompactSpace X] (g : X → W33B)
    (hg : Continuous g) : {r : ℝ | ((some r : Option ℝ) : W33B) ∈ Set.range g}.Countable := by
  by_contra hnc
  have hinf : {r : ℝ | ((some r : Option ℝ) : W33B) ∈ Set.range g}.Infinite :=
    fun hfin => hnc hfin.countable
  let e := hinf.natEmbedding
  let s : ℕ → ℝ := fun m => (e m : ℝ)
  have hs_inj : Function.Injective s := fun a b h => e.injective (Subtype.ext h)
  have hsS : ∀ m, ((some (s m) : Option ℝ) : W33B) ∈ Set.range g := fun m => (e m).2
  let U : ℕ → Set W33B := fun k => {b | ∀ m, k ≤ m → b ≠ ((some (s m) : Option ℝ) : W33B)}
  have hUo : ∀ k, IsOpen (U k) := by
    intro k
    rw [W33B_isOpen]
    right
    refine ⟨fun m _ h => Option.some_ne_none _ h.symm, ?_⟩
    apply (Set.countable_range (fun m => ((some (s m) : Option ℝ) : W33B))).mono
    intro b hb
    have hb' : ¬ (∀ m, k ≤ m → b ≠ ((some (s m) : Option ℝ) : W33B)) := hb
    push_neg at hb'
    obtain ⟨m, _, hm⟩ := hb'
    exact ⟨m, hm.symm⟩
  have hcov : Set.univ ⊆ ⋃ k, g ⁻¹' U k := by
    intro x _
    simp only [Set.mem_iUnion, Set.mem_preimage]
    by_contra hcon
    push_neg at hcon
    have h0 := hcon 0
    simp only [U, Set.mem_setOf_eq, not_forall, not_not] at h0
    obtain ⟨m0, _, hm0⟩ := h0
    have h1 := hcon (m0 + 1)
    simp only [U, Set.mem_setOf_eq, not_forall, not_not] at h1
    obtain ⟨m1, hm1, hm1'⟩ := h1
    have h01 : s m0 = s m1 := Option.some_injective _ (hm0.symm.trans hm1')
    have := hs_inj h01
    omega
  have hdir : Directed (· ⊆ ·) (fun k => g ⁻¹' U k) := by
    intro a b
    refine ⟨max a b, ?_, ?_⟩
    · intro x hx m hm
      exact hx m (le_trans (le_max_left a b) hm)
    · intro x hx m hm
      exact hx m (le_trans (le_max_right a b) hm)
  obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover (fun k => g ⁻¹' U k)
    (fun k => hg.isOpen_preimage _ (hUo k)) hcov hdir
  obtain ⟨x, hx⟩ := hsS k
  exact hk (Set.mem_univ x) k le_rfl hx

theorem W33_cont_E (X : Type) [TopologicalSpace X] [CompactSpace X] (g : X → W33B)
    (hg : Continuous g) : Continuous (fun x => W33toE (g x)) := by
  rw [continuous_def]
  intro V hV
  rw [W33E_isOpen] at hV
  rcases hV with rfl | hV1
  · simp
  · have hc := W33_ctbl X g hg
    let W : Set W33B := {b | W33toE b ∈ V ∨ b ∉ Set.range g}
    have hW : IsOpen W := by
      rw [W33B_isOpen]
      right
      refine ⟨Or.inl hV1, ?_⟩
      apply (hc.image (fun r => ((some r : Option ℝ) : W33B))).mono
      intro b hb
      have hb' : ¬ (W33toE b ∈ V ∨ b ∉ Set.range g) := hb
      rw [not_or, not_not] at hb'
      obtain ⟨hbV, hbr⟩ := hb'
      cases b with
      | none => exact absurd hV1 hbV
      | some r => exact ⟨r, hbr, rfl⟩
    have hpre : (fun x => W33toE (g x)) ⁻¹' V = g ⁻¹' W := by
      ext x
      simp [W, Set.mem_range_self]
    rw [hpre]
    exact hg.isOpen_preimage _ hW

theorem W33_part6 : ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B) (p : E → B),
      Continuous p ∧ Function.Bijective p ∧ HasRLPCompactCofib p ∧ ¬ IsHurewiczFibration p := by
  refine ⟨W33E, W33B, inferInstance, inferInstance, W33p, ?_, ?_, ?_, ?_⟩
  · rw [continuous_def]
    intro U hU
    rw [W33B_isOpen] at hU
    rw [W33E_isOpen]
    rcases hU with h | ⟨h1, _⟩
    · left; exact h
    · right; exact h1
  · exact ⟨fun a b h => h, fun b => ⟨b, rfl⟩⟩
  · intro A X _ _ _ _ _ _ i _ f g hf hg hfg
    exact ⟨fun x => W33toE (g x), W33_cont_E X g hg, fun a => (hfg a).symm, fun x => rfl⟩
  · intro hF
    let gg : W33B × unitInterval → W33B := fun q => if (q.2 : ℝ) < 1 then (none : Option ℝ) else q.1
    have hgg : Continuous gg := by
      rw [continuous_def]
      intro U hU
      have hU' := hU
      rw [W33B_isOpen] at hU
      rcases hU with rfl | ⟨h1, _⟩
      · have : gg ⁻¹' (∅ : Set W33B) = ∅ := Set.preimage_empty
        rw [this]; exact isOpen_empty
      · have : gg ⁻¹' U = {q : W33B × unitInterval | (q.2 : ℝ) < 1} ∪ (U ×ˢ Set.univ) := by
          ext q
          by_cases hq : (q.2 : ℝ) < 1
          · simp only [gg, Set.mem_preimage, hq, if_true, Set.mem_union, Set.mem_setOf_eq,
              true_or, iff_true]
            exact h1
          · simp only [gg, Set.mem_preimage, hq, ↓reduceIte, Set.mem_union, Set.mem_setOf_eq,
              false_or, Set.mem_prod, Set.mem_univ, and_true]
        rw [this]
        exact (isOpen_lt (by fun_prop) continuous_const).union (hU'.prod isOpen_univ)
    have hcomm : ∀ a : W33B, W33p ((fun _ => ((none : Option ℝ) : W33E)) a) = gg (a, 0) := by
      intro a
      simp only [gg, W33p, Set.Icc.coe_zero, zero_lt_one, ↓reduceIte]
      rfl
    obtain ⟨h, hc, -, hp⟩ := hF W33B (fun _ => ((none : Option ℝ) : W33E)) gg continuous_const hgg hcomm
    have hid : Continuous (fun y : W33B => W33toE y) := by
      have : (fun y : W33B => W33toE y) = fun y => h (y, 1) := by
        funext y
        have := hp (y, 1)
        simp only [gg, W33p, Set.Icc.coe_one, lt_irrefl, ↓reduceIte] at this
        exact this.symm
      rw [this]
      exact hc.comp (continuous_id.prodMk continuous_const)
    have hV : IsOpen ({(none : Option ℝ), some 0} : Set W33E) := by
      rw [W33E_isOpen]; right; exact Set.mem_insert _ _
    have hpre := hid.isOpen_preimage _ hV
    rw [W33B_isOpen] at hpre
    rcases hpre with h0 | ⟨_, hcount⟩
    · have : ((none : Option ℝ) : W33B) ∈ (fun y : W33B => W33toE y) ⁻¹' ({(none : Option ℝ), some 0} : Set W33E) := by
        show W33toE none ∈ ({(none : Option ℝ), some 0} : Set W33E)
        exact Set.mem_insert _ _
      rw [h0] at this
      exact this
    · apply Cardinal.not_countable_real
      have h1 : (Set.univ : Set ℝ) ⊆ {0} ∪ (fun r : ℝ => (((some r) : Option ℝ) : W33B)) ⁻¹'
          ((fun y : W33B => W33toE y) ⁻¹' ({(none : Option ℝ), some 0} : Set W33E))ᶜ := by
        intro r _
        by_cases hr : r = 0
        · left; exact hr
        · right
          intro hmem
          have hmem' : W33toE (some r) ∈ ({(none : Option ℝ), some 0} : Set W33E) := hmem
          rcases Set.mem_insert_iff.mp hmem' with h | h
          · exact Option.some_ne_none r h
          · exact hr (Option.some_injective ℝ (Set.mem_singleton_iff.mp h))
      exact ((Set.countable_singleton 0).union (hcount.preimage (Option.some_injective ℝ))).mono h1

theorem W33_cube_closed (n : ℕ) : IsClosed (cubeBoundary n) := by
  have : cubeBoundary n = ⋃ j : Fin n, ({x | x j = 0} ∪ {x | x j = 1}) := by
    ext x
    simp [cubeBoundary]
  rw [this]
  apply isClosed_iUnion_of_finite
  intro j
  exact (isClosed_eq (continuous_apply j) continuous_const).union
    (isClosed_eq (continuous_apply j) continuous_const)

theorem W33_cube_compact (n : ℕ) : CompactSpace (cubeBoundary n) :=
  isCompact_iff_compactSpace.mp (W33_cube_closed n).isCompact

theorem W33_part3 {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : E → B)
    (hp : HasRLPCompactCofib p) : Function.Surjective p := by
  intro b
  obtain ⟨h, -, -, h2⟩ := hp Empty Unit (fun a => a.elim) (W33_cof_empty Unit)
    (fun a => a.elim) (fun _ => b) continuous_of_discreteTopology continuous_const
    (fun a => a.elim)
  exact ⟨h (), h2 ()⟩

theorem W33_part4 {E B K : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (p : E → B) (f₀ f₁ : K → E)
    (hpc : Continuous p) (hp : HasRLPCompactCofib p) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁)
    (hpf : ∀ k, p (f₀ k) = p (f₁ k)) :
    ∃ H : K × unitInterval → E, Continuous H ∧
      (∀ k, H (k, 0) = f₀ k) ∧ (∀ k, H (k, 1) = f₁ k) ∧ (∀ k t, p (H (k, t)) = p (f₀ k)) := by
  haveI : CompactSpace (cubeBoundary 1) := W33_cube_compact 1
  have hR := hp (K × cubeBoundary 1) (K × (Fin 1 → unitInterval)) (fun q => (q.1, q.2.1))
    (W33_cube_cof K 1)
  have hcont : Continuous (fun q : K × cubeBoundary 1 =>
      if ((q.2.1 0 : unitInterval) : ℝ) ≤ 1/2 then f₀ q.1 else f₁ q.1) := by
    apply Continuous.if_le (hf₀.comp continuous_fst) (hf₁.comp continuous_fst)
      (continuous_subtype_val.comp ((continuous_apply 0).comp
        (continuous_subtype_val.comp continuous_snd)))
      continuous_const
    intro q hq
    exfalso
    obtain ⟨j, hj⟩ := q.2.2
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have hq' : ((q.2.1 0 : unitInterval) : ℝ) = 1/2 := hq
    rcases hj with h | h
    · rw [h] at hq'; norm_num at hq'
    · rw [h] at hq'; norm_num at hq'
  obtain ⟨h', hc, h1, h2⟩ := hR _ (fun q => p (f₀ q.1)) hcont
    ((hpc.comp hf₀).comp continuous_fst) (fun q => by
      simp only
      split_ifs
      · rfl
      · exact (hpf q.1).symm)
  refine ⟨fun q => h' (q.1, fun _ => q.2),
    hc.comp (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)), ?_, ?_, ?_⟩
  · intro k
    have hmem : (fun _ : Fin 1 => (0 : unitInterval)) ∈ cubeBoundary 1 := ⟨0, Or.inl rfl⟩
    have := h1 (k, ⟨_, hmem⟩)
    simp only [Set.Icc.coe_zero] at this
    rw [if_pos (by norm_num)] at this
    exact this
  · intro k
    have hmem : (fun _ : Fin 1 => (1 : unitInterval)) ∈ cubeBoundary 1 := ⟨0, Or.inr rfl⟩
    have := h1 (k, ⟨_, hmem⟩)
    simp only [Set.Icc.coe_one] at this
    rw [if_neg (by norm_num)] at this
    exact this
  · intro k t
    exact h2 (k, fun _ => t)

theorem W33_part7 (R : Type) [TopologicalSpace R]
    (hR : HasRLPCompactCofib (fun _ : R => ())) : PathConnectedSpace R := by
  obtain ⟨r0, -⟩ := W33_part3 (fun _ : R => ()) hR ()
  refine ⟨⟨r0⟩, fun x y => ?_⟩
  obtain ⟨H, hH, h0', h1', -⟩ := W33_part4 (K := Unit) (fun _ : R => ()) (fun _ => x) (fun _ => y)
    continuous_const hR continuous_const continuous_const (fun _ => rfl)
  exact ⟨{ toFun := fun t => H ((), t),
           continuous_toFun := hH.comp (continuous_const.prodMk continuous_id),
           source' := h0' (),
           target' := h1' () }⟩

theorem OMA.solution : type_of% @OMA.S_mo_313253.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, W33_part6, ?_, ?_, ?_, ?_, ?_⟩
  · intro E B _ _ p hp n
    haveI : CompactSpace (cubeBoundary n) := W33_cube_compact n
    have hR := hp (Unit × cubeBoundary n) (Unit × (Fin n → unitInterval)) (fun q => (q.1, q.2.1))
      (W33_cube_cof Unit n)
    intro f g hf hg hfg
    obtain ⟨h', hc, h1, h2⟩ := hR (fun q => f q.2) (fun q => g q.2) (hf.comp continuous_snd)
      (hg.comp continuous_snd) (fun q => hfg q.2)
    exact ⟨fun x => h' ((), x), hc.comp (continuous_const.prodMk continuous_id),
      fun a => h1 ((), a), fun x => h2 ((), x)⟩
  · intro E B _ _ p hp K _ _ _
    exact hp K (K × unitInterval) (fun k => (k, 0)) (W33_cof_bot K)
  · intro E B _ _ p hp
    exact W33_part3 p hp
  · intro E B K _ _ _ _ _ p f₀ f₁ hpc hp hf₀ hf₁ hpf
    exact W33_part4 p f₀ f₁ hpc hp hf₀ hf₁ hpf
  · intro E B _ _ _ _ p hp
    obtain ⟨h, hc, -, h2⟩ := hp Empty B (fun a => a.elim) (W33_cof_empty B) (fun a => a.elim) id
      continuous_of_discreteTopology continuous_id (fun a => a.elim)
    exact ⟨h, hc, h2⟩
  · exact W33_part7
  · intro hB
    have hpc := W33_part7 Bool hB
    obtain ⟨γ⟩ := hpc.joined false true
    have hc : IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
    have := hc.subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩
    exact Bool.false_ne_true this
  · intro E₁ E₂ B _ _ _ p₁ p₂ hp₁c h₁ h₂ A X _ _ _ _ _ _ i hi f g hf hg hfg
    obtain ⟨k, hk, hk1, hk2⟩ := h₂ A X i hi (p₁ ∘ f) g (hp₁c.comp hf) hg hfg
    obtain ⟨h, hh, hh1, hh2⟩ := h₁ A X i hi f k hf hk (fun a => (hk1 a).symm)
    exact ⟨h, hh, hh1, fun x => by simp [Function.comp, hh2 x, hk2 x]⟩
  · intro E B B' _ _ _ p u hu hp A X _ _ _ _ _ _ i hi f g hf hg hfg
    have hf2 : Continuous (fun a => (f a).1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp hf)
    obtain ⟨h2, hh2c, hh2i, hh2p⟩ := hp A X i hi (fun a => (f a).1.2) (u ∘ g) hf2 (hu.comp hg)
      (fun a => by
        have e1 := (f a).2
        have e2 := hfg a
        simp only [Function.comp] at e2 ⊢
        rw [← e1, e2])
    refine ⟨fun x => ⟨(g x, h2 x), (hh2p x).symm⟩, (hg.prodMk hh2c).subtype_mk _, ?_, fun x => rfl⟩
    intro a
    apply Subtype.ext
    apply Prod.ext
    · exact (hfg a).symm
    · exact hh2i a
  · intro E₁ B₁ E₂ B₂ _ _ _ _ p₁ p₂ sE rE sB rB hsE hrE hsB hrsE hrsB hp2s hp1r h2
      A X _ _ _ _ _ _ i hi f g hf hg hfg
    obtain ⟨h, hh, hh1, hh2⟩ := h2 A X i hi (sE ∘ f) (sB ∘ g) (hsE.comp hf) (hsB.comp hg)
      (fun a => by simp [Function.comp, hp2s, hfg a])
    exact ⟨rE ∘ h, hrE.comp hh, fun a => by simp [Function.comp, hh1 a, hrsE],
      fun x => by simp [Function.comp, hp1r, hh2 x, hrsB]⟩

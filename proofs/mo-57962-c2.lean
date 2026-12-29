import OMAStatements.S_mo_57962_c2
import Mathlib

namespace OMA.P_mo_57962_c2

open Filter Topology OMA.S_mo_57962_c2

variable {m n : ℕ}

/-! ### Part A: existence of a scaling, by minimizing a potential -/

/-- The potential whose minimizers give the column factors. -/
noncomputable def g (M : Matrix (Fin m) (Fin n) ℝ) (a : Fin n → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i, Real.log (∑ k, M i k * a k) - (1 / (n : ℝ)) * ∑ k, Real.log (a k)

lemma rpos (M : Matrix (Fin m) (Fin n) ℝ) (hM : ∀ i j, 0 < M i j) (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∀ j, 0 < a j) (i : Fin m) : 0 < ∑ k, M i k * a k :=
  Finset.sum_pos (fun k _ => mul_pos (hM i k) (ha k)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

lemma g_homog (M : Matrix (Fin m) (Fin n) ℝ) (hM : ∀ i j, 0 < M i j) (hm : 0 < m) (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∀ j, 0 < a j) (s : ℝ) (hs : 0 < s) :
    g M (fun j => s * a j) = g M a := by
  unfold g
  have h1 : ∀ i, Real.log (∑ k, M i k * (s * a k)) =
      Real.log s + Real.log (∑ k, M i k * a k) := by
    intro i
    have : ∑ k, M i k * (s * a k) = s * ∑ k, M i k * a k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [this, Real.log_mul hs.ne' (ne_of_gt (rpos M hM hn a ha i))]
  have h2 : ∀ k, Real.log (s * a k) = Real.log s + Real.log (a k) :=
    fun k => Real.log_mul hs.ne' (ha k).ne'
  simp only [h1, h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

lemma exists_min (M : Matrix (Fin m) (Fin n) ℝ) (hM : ∀ i j, 0 < M i j) (hm : 0 < m)
    (hn : 0 < n) :
    ∃ a : Fin n → ℝ, (∀ j, 0 < a j) ∧ ∀ b : Fin n → ℝ, (∀ j, 0 < b j) → g M a ≤ g M b := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m × Fin n))
    (fun p => M p.1 p.2) ⟨(⟨0, hm⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  set c : ℝ := M p.1 p.2 with hc
  have hcpos : 0 < c := hM _ _
  have hcle : ∀ i j, c ≤ M i j := fun i j => hp (i, j) (Finset.mem_univ _)
  set u : Fin n → ℝ := fun _ => 1 / (n : ℝ) with hu
  set ε : ℝ := min (1 / (n : ℝ)) (Real.exp (n * (Real.log c - g M u))) with hε
  have hεpos : 0 < ε := lt_min (by positivity) (Real.exp_pos _)
  set K : Set (Fin n → ℝ) := {a | (∀ j, ε ≤ a j) ∧ ∑ j, a j = 1} with hK
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := fun _ : Fin n => ε)
      (b := fun _ : Fin n => (1 : ℝ))) ?_ ?_
    · have h1 : IsClosed {a : Fin n → ℝ | ∀ j, ε ≤ a j} := by
        have : {a : Fin n → ℝ | ∀ j, ε ≤ a j} = ⋂ j, {a : Fin n → ℝ | ε ≤ a j} := by
          ext a; simp
        rw [this]
        exact isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))
      have h2 : IsClosed {a : Fin n → ℝ | ∑ j, a j = 1} :=
        isClosed_eq (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const
      exact h1.inter h2
    · intro a ha
      refine ⟨fun j => ha.1 j, fun j => ?_⟩
      have : a j ≤ ∑ k, a k :=
        Finset.single_le_sum (fun k _ => (hεpos.le.trans (ha.1 k))) (Finset.mem_univ j)
      rw [ha.2] at this
      exact this
  have huK : u ∈ K := by
    refine ⟨fun j => min_le_left _ _, ?_⟩
    simp [hu, hn'.ne']
  have hcont : ContinuousOn (g M) K := by
    unfold g
    refine ContinuousOn.sub (ContinuousOn.mul continuousOn_const
      (continuousOn_finsetSum _ (fun i _ => ?_))) (ContinuousOn.mul continuousOn_const
      (continuousOn_finsetSum _ (fun k _ => ?_)))
    · refine ContinuousOn.log (Continuous.continuousOn (by fun_prop)) (fun a ha => ?_)
      exact ne_of_gt (rpos M hM hn a (fun j => hεpos.trans_le (ha.1 j)) i)
    · refine ContinuousOn.log (Continuous.continuousOn (by fun_prop)) (fun a ha => ?_)
      exact ne_of_gt (hεpos.trans_le (ha.1 k))
  obtain ⟨a0, ha0K, ha0⟩ := hKc.exists_isMinOn ⟨u, huK⟩ hcont
  refine ⟨a0, fun j => hεpos.trans_le (ha0K.1 j), fun b hb => ?_⟩
  set s : ℝ := ∑ j, b j with hs
  have hspos : 0 < s := Finset.sum_pos (fun k _ => hb k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set b' : Fin n → ℝ := fun j => b j / s with hb'
  have hb'pos : ∀ j, 0 < b' j := fun j => div_pos (hb j) hspos
  have hb'sum : ∑ j, b' j = 1 := by
    simp only [hb', ← Finset.sum_div]
    exact div_self hspos.ne'
  have hgb : g M b = g M b' := by
    have := g_homog M hM hm hn b' hb'pos s hspos
    rw [← this]
    congr 1
    funext j
    simp only [hb']
    field_simp
  rw [hgb]
  by_cases hbK : ∀ j, ε ≤ b' j
  · exact ha0 ⟨hbK, hb'sum⟩
  · push Not at hbK
    obtain ⟨j, hj⟩ := hbK
    refine (ha0 huK).trans ?_
    have hle1 : ∀ k, b' k ≤ 1 := by
      intro k
      have : b' k ≤ ∑ k, b' k :=
        Finset.single_le_sum (fun k _ => (hb'pos k).le) (Finset.mem_univ k)
      rwa [hb'sum] at this
    have hA : ∀ i, Real.log c ≤ Real.log (∑ k, M i k * b' k) := by
      intro i
      refine Real.log_le_log hcpos ?_
      calc c = ∑ k, c * b' k := by rw [← Finset.mul_sum, hb'sum, mul_one]
        _ ≤ ∑ k, M i k * b' k :=
          Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hcle i k) (hb'pos k).le)
    have hA' : Real.log c ≤ (1 / (m : ℝ)) * ∑ i, Real.log (∑ k, M i k * b' k) := by
      have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hA i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hm']
      linarith
    have hB : ∑ k, Real.log (b' k) ≤ Real.log ε := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have h1 : Real.log (b' j) ≤ Real.log ε := Real.log_le_log (hb'pos j) hj.le
      have h2 : ∑ k ∈ Finset.univ.erase j, Real.log (b' k) ≤ 0 :=
        Finset.sum_nonpos (fun k _ => Real.log_nonpos (hb'pos k).le (hle1 k))
      linarith
    have hC : Real.log ε ≤ n * (Real.log c - g M u) :=
      (Real.log_le_iff_le_exp hεpos).2 (min_le_right _ _)
    have hD : (1 / (n : ℝ)) * ∑ k, Real.log (b' k) ≤ Real.log c - g M u := by
      rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hn']
      linarith
    show g M u ≤ g M b'
    have : g M b' = (1 / (m : ℝ)) * ∑ i, Real.log (∑ k, M i k * b' k) -
        (1 / (n : ℝ)) * ∑ k, Real.log (b' k) := rfl
    rw [this]
    linarith

lemma critical (M : Matrix (Fin m) (Fin n) ℝ) (hM : ∀ i j, 0 < M i j) (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∀ j, 0 < a j)
    (hmin : ∀ b : Fin n → ℝ, (∀ j, 0 < b j) → g M a ≤ g M b) (j : Fin n) :
    (1 / (m : ℝ)) * ∑ i, M i j / (∑ k, M i k * a k) = (1 / (n : ℝ)) / a j := by
  set e : Fin n → ℝ := Pi.single j 1 with he
  set f : ℝ → ℝ := fun t => g M (fun k => a k + t * e k) with hf
  have hd : HasDerivAt f ((1 / (m : ℝ)) * ∑ i, (∑ k, M i k * e k) / (∑ k, M i k * a k)
      - (1 / (n : ℝ)) * ∑ k, e k / a k) 0 := by
    have h1 : ∀ i, HasDerivAt (fun t : ℝ => Real.log (∑ k, M i k * (a k + t * e k)))
        ((∑ k, M i k * e k) / (∑ k, M i k * a k)) 0 := by
      intro i
      have hs : HasDerivAt (fun t : ℝ => ∑ k, M i k * (a k + t * e k)) (∑ k, M i k * e k) 0 := by
        refine HasDerivAt.fun_sum (fun k _ => ?_)
        have := (((hasDerivAt_id (0 : ℝ)).mul_const (e k)).const_add (a k)).const_mul (M i k)
        simpa using this
      have := hs.log (by simpa using (rpos M hM hn a ha i).ne')
      simpa using this
    have h2 : ∀ k, HasDerivAt (fun t : ℝ => Real.log (a k + t * e k)) (e k / a k) 0 := by
      intro k
      have hs : HasDerivAt (fun t : ℝ => a k + t * e k) (e k) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).mul_const (e k)).const_add (a k)
        simpa using this
      have := hs.log (by simpa using (ha k).ne')
      simpa using this
    exact ((HasDerivAt.fun_sum (fun i _ => h1 i)).const_mul _).sub
      ((HasDerivAt.fun_sum (fun k _ => h2 k)).const_mul _)
  have hloc : IsLocalMin f 0 := by
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ k, 0 < a k + t * e k := by
      refine eventually_all.2 (fun k => ?_)
      have hc : ContinuousAt (fun t : ℝ => a k + t * e k) 0 := by fun_prop
      exact hc.eventually (lt_mem_nhds (by simpa using ha k))
    filter_upwards [hev] with t ht
    have h0 : f 0 = g M a := by simp [hf]
    rw [h0]
    exact hmin _ ht
  have hz := hloc.hasDerivAt_eq_zero hd
  have e1 : ∀ i, ∑ k, M i k * e k = M i j := by
    intro i; simp [he, Pi.single_apply]
  have e2 : ∑ k, e k / a k = 1 / a j := by
    simp [he, Pi.single_apply, ite_div]
  simp only [e1, e2] at hz
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have haj := (ha j).ne'
  rw [div_div, ← one_div_mul_one_div]
  linarith

lemma exists_scaling (M : Matrix (Fin m) (Fin n) ℝ) (hM : ∀ i j, 0 < M i j) (hm : 0 < m)
    (hn : 0 < n) : ∃ a : Fin n → ℝ, IsScaling M (rowFac M a) a := by
  obtain ⟨a, ha, hmin⟩ := exists_min M hM hm hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := rpos M hM hn a ha
  refine ⟨a, fun i => ?_, ha, fun i => ?_, fun j => ?_⟩
  · exact one_div_pos.2 (mul_pos hm' (hr i))
  · have : ∑ j, rowFac M a i * a j * M i j = rowFac M a i * ∑ k, M i k * a k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [this]
    unfold rowFac
    have := (hr i).ne'
    field_simp
  · have hc := critical M hM hn a ha hmin j
    have : ∑ i, rowFac M a i * a j * M i j =
        a j * ((1 / (m : ℝ)) * ∑ i, M i j / (∑ k, M i k * a k)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold rowFac
      have := (hr i).ne'
      field_simp
    rw [this, hc]
    have := (ha j).ne'
    field_simp

/-! ### Part B: one round of the iteration, seen from a fixed scaling -/

lemma core (P Q : Fin m → Fin n → ℝ) (w : ℝ) (hnw : (n : ℝ) * w ≤ 1)
    (hP : ∀ i j, w ≤ P i j) (hPs : ∀ i, ∑ j, P i j = 1)
    (hQ : ∀ i j, 0 < Q i j) (hQs : ∀ j, ∑ i, Q i j = 1)
    (y : Fin n → ℝ) (lo hi : ℝ) (hw : 0 < w) (hlo : 0 < lo) (hy : ∀ j, lo ≤ y j ∧ y j ≤ hi) :
    lo ≤ w * ∑ j, y j + (1 - n * w) * lo ∧ w * ∑ j, y j + (1 - n * w) * hi ≤ hi ∧
    ∀ j, w * ∑ j, y j + (1 - n * w) * lo ≤ 1 / (∑ i, Q i j / (∑ k, P i k * y k)) ∧
      1 / (∑ i, Q i j / (∑ k, P i k * y k)) ≤ w * ∑ j, y j + (1 - n * w) * hi := by
  have hsum_lo : (n : ℝ) * lo ≤ ∑ j, y j := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => (hy j).1)
    simpa using this
  have hsum_hi : ∑ j, y j ≤ (n : ℝ) * hi := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => (hy j).2)
    simpa using this
  have h1 : lo ≤ w * ∑ j, y j + (1 - n * w) * lo := by nlinarith
  have h2 : w * ∑ j, y j + (1 - n * w) * hi ≤ hi := by nlinarith
  refine ⟨h1, h2, fun j => ?_⟩
  set lo' := w * ∑ j, y j + (1 - n * w) * lo with hlo'
  set hi' := w * ∑ j, y j + (1 - n * w) * hi with hhi'
  have hlohi : lo ≤ hi := (hy j).1.trans (hy j).2
  have hlo'pos : 0 < lo' := lt_of_lt_of_le hlo h1
  have hlh' : lo' ≤ hi' := by
    have : 0 ≤ (1 - n * w) * (hi - lo) := mul_nonneg (by linarith) (by linarith)
    rw [hlo', hhi']; linarith
  have hhi'pos : 0 < hi' := lt_of_lt_of_le hlo'pos hlh'
  have hu : ∀ i, lo' ≤ ∑ k, P i k * y k ∧ ∑ k, P i k * y k ≤ hi' := by
    intro i
    have e : ∑ k, P i k * y k = w * ∑ k, y k + ∑ k, (P i k - w) * y k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have e2 : ∑ k, (P i k - w) = 1 - n * w := by
      rw [Finset.sum_sub_distrib, hPs i]; simp
    have a1 : (1 - n * w) * lo ≤ ∑ k, (P i k - w) * y k := by
      rw [← e2, Finset.sum_mul]
      exact Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (hy k).1 (by linarith [hP i k]))
    have a2 : ∑ k, (P i k - w) * y k ≤ (1 - n * w) * hi := by
      rw [← e2, Finset.sum_mul]
      exact Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (hy k).2 (by linarith [hP i k]))
    rw [e]
    constructor <;> linarith
  have hV1 : ∑ i, Q i j / (∑ k, P i k * y k) ≤ 1 / lo' := by
    rw [← hQs j, Finset.sum_div]
    exact Finset.sum_le_sum (fun i _ =>
      div_le_div_of_nonneg_left (hQ i j).le hlo'pos (hu i).1)
  have hV2 : 1 / hi' ≤ ∑ i, Q i j / (∑ k, P i k * y k) := by
    rw [← hQs j, Finset.sum_div]
    exact Finset.sum_le_sum (fun i _ =>
      div_le_div_of_nonneg_left (hQ i j).le (hlo'pos.trans_le (hu i).1) (hu i).2)
  have hV : 0 < ∑ i, Q i j / (∑ k, P i k * y k) := lt_of_lt_of_le (one_div_pos.2 hhi'pos) hV2
  constructor
  · rw [le_div_iff₀ hV]
    have := (le_div_iff₀ hlo'pos).1 hV1
    linarith
  · rw [div_le_iff₀ hV]
    have := (div_le_iff₀ hhi'pos).1 hV2
    linarith

/-- One round of the iteration in the coordinates `y j = (column factor j) / a j`. -/
noncomputable def Sm (M : Matrix (Fin m) (Fin n) ℝ) (l : Fin m → ℝ) (a : Fin n → ℝ)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  fun j => 1 / (∑ i, ((n : ℝ) * (l i * a j * M i j)) / (∑ k, ((m : ℝ) * (l i * a k * M i k)) * y k))

lemma keyS (M : Matrix (Fin m) (Fin n) ℝ) (hM : ∀ i j, 0 < M i j) (hm : 0 < m) (hn : 0 < n)
    (l : Fin m → ℝ) (a : Fin n → ℝ) (hS : IsScaling M l a) :
    ∃ w : ℝ, 0 < w ∧ (n : ℝ) * w ≤ 1 ∧ ∀ (y : Fin n → ℝ) (lo hi : ℝ), 0 < lo →
      (∀ j, lo ≤ y j ∧ y j ≤ hi) →
      lo ≤ w * ∑ j, y j + (1 - n * w) * lo ∧ w * ∑ j, y j + (1 - n * w) * hi ≤ hi ∧
      ∀ j, w * ∑ j, y j + (1 - n * w) * lo ≤ Sm M l a y j ∧
        Sm M l a y j ≤ w * ∑ j, y j + (1 - n * w) * hi := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hl, ha, hrow, hcol⟩ := hS
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m × Fin n))
    (fun p => (m : ℝ) * (l p.1 * a p.2 * M p.1 p.2)) ⟨(⟨0, hm⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  set w : ℝ := (m : ℝ) * (l p.1 * a p.2 * M p.1 p.2) with hw
  have hwpos : 0 < w := mul_pos hm' (mul_pos (mul_pos (hl _) (ha _)) (hM _ _))
  have hPle : ∀ i j, w ≤ (m : ℝ) * (l i * a j * M i j) :=
    fun i j => hp (i, j) (Finset.mem_univ _)
  have hPs : ∀ i, ∑ j, (m : ℝ) * (l i * a j * M i j) = 1 := by
    intro i
    rw [← Finset.mul_sum, hrow i]
    field_simp
  have hQs : ∀ j, ∑ i, (n : ℝ) * (l i * a j * M i j) = 1 := by
    intro j
    rw [← Finset.mul_sum, hcol j]
    field_simp
  have hnw : (n : ℝ) * w ≤ 1 := by
    have := Finset.sum_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hPle ⟨0, hm⟩ j)
    rw [hPs] at this
    simpa using this
  refine ⟨w, hwpos, hnw, fun y lo hi hlo hy => ?_⟩
  exact core (fun i j => (m : ℝ) * (l i * a j * M i j)) (fun i j => (n : ℝ) * (l i * a j * M i j))
    w hnw hPle hPs (fun i j => mul_pos hn' (mul_pos (mul_pos (hl i) (ha j)) (hM i j))) hQs
    y lo hi hwpos hlo hy

lemma rel (M : Matrix (Fin m) (Fin n) ℝ) (hM : ∀ i j, 0 < M i j) (hm : 0 < m) (hn : 0 < n)
    (l : Fin m → ℝ) (a : Fin n → ℝ) (hS : IsScaling M l a) (y : Fin n → ℝ)
    (hy : ∀ j, 0 < y j) (j : Fin n) :
    colFac M (rowFac M (fun j => a j * y j)) j = a j * Sm M l a y j := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hl, ha, hrow, hcol⟩ := hS
  have hD : ∀ i, 0 < ∑ k, M i k * (a k * y k) :=
    fun i => rpos M hM hn _ (fun k => mul_pos (ha k) (hy k)) i
  have hu : ∀ i, ∑ k, ((m : ℝ) * (l i * a k * M i k)) * y k =
      l i * ((m : ℝ) * ∑ k, M i k * (a k * y k)) := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hsum : ∑ i, ((n : ℝ) * (l i * a j * M i j)) /
      (∑ k, ((m : ℝ) * (l i * a k * M i k)) * y k) =
      a j * ((n : ℝ) * ∑ i, 1 / ((m : ℝ) * ∑ k, M i k * (a k * y k)) * M i j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hu i]
    have h1 := (hl i).ne'
    have h2 := (hD i).ne'
    field_simp
  unfold colFac rowFac Sm
  rw [hsum]
  have haj := (ha j).ne'
  show 1 / ((n : ℝ) * ∑ i, 1 / ((m : ℝ) * ∑ k, M i k * (a k * y k)) * M i j) =
    a j * (1 / (a j * ((n : ℝ) * ∑ i, 1 / ((m : ℝ) * ∑ k, M i k * (a k * y k)) * M i j)))
  have key : ∀ X : ℝ, 1 / X = a j * (1 / (a j * X)) := by
    intro X
    rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ haj, one_mul]
  exact key _

lemma rowFac_eq (M : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m)
    (l : Fin m → ℝ) (a : Fin n → ℝ) (hS : IsScaling M l a) : rowFac M a = l := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hl, ha, hrow, hcol⟩ := hS
  funext i
  have h := hrow i
  have e : ∑ j, l i * a j * M i j = l i * ∑ j, M i j * a j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [e] at h
  have hli := (hl i).ne'
  have hs : ∑ j, M i j * a j = 1 / ((m : ℝ) * l i) := by
    field_simp
    field_simp at h
    linarith
  unfold rowFac
  rw [hs]
  field_simp

lemma colFac_eq (M : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (l : Fin m → ℝ) (a : Fin n → ℝ) (hS : IsScaling M l a) : colFac M l = a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hl, ha, hrow, hcol⟩ := hS
  funext j
  have h := hcol j
  have e : ∑ i, l i * a j * M i j = a j * ∑ i, l i * M i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [e] at h
  have haj := (ha j).ne'
  have hs : ∑ i, l i * M i j = 1 / ((n : ℝ) * a j) := by
    field_simp
    field_simp at h
    linarith
  unfold colFac
  rw [hs]
  field_simp

lemma scale (M : Matrix (Fin m) (Fin n) ℝ)
    (l : Fin m → ℝ) (a : Fin n → ℝ) (hS : IsScaling M l a) (c : ℝ) (hc : 0 < c) :
    IsScaling M (fun i => l i / c) (fun j => a j * c) := by
  obtain ⟨hl, ha, hrow, hcol⟩ := hS
  have e : ∀ i j, l i / c * (a j * c) * M i j = l i * a j * M i j := by
    intro i j
    field_simp
  refine ⟨fun i => div_pos (hl i) hc, fun j => mul_pos (ha j) hc, fun i => ?_, fun j => ?_⟩
  · simp only [e]; exact hrow i
  · simp only [e]; exact hcol j

lemma iter_pos (M : Matrix (Fin m) (Fin n) ℝ) (hM : ∀ i j, 0 < M i j) (hm : 0 < m) (hn : 0 < n)
    (k : ℕ) : ∀ j, 0 < iter M k j := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction k with
  | zero => intro j; simp [iter]
  | succ k ih =>
    intro j
    have hr : ∀ i, 0 < rowFac M (iter M k) i :=
      fun i => one_div_pos.2 (mul_pos hm' (rpos M hM hn _ ih i))
    show 0 < colFac M (rowFac M (iter M k)) j
    exact one_div_pos.2 (mul_pos hn'
      (Finset.sum_pos (fun i _ => mul_pos (hr i) (hM i j)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩))

/-- The recursion of the lower and upper bounds. -/
noncomputable def bd (s : ℕ → ℝ) (ρ b0 : ℝ) : ℕ → ℝ
  | 0 => b0
  | k + 1 => s k + ρ * bd s ρ b0 k

lemma bd_diff (s : ℕ → ℝ) (ρ b0 b1 : ℝ) (k : ℕ) :
    bd s ρ b1 k - bd s ρ b0 k = ρ ^ k * (b1 - b0) := by
  induction k with
  | zero => simp [bd]
  | succ k ih =>
    have : bd s ρ b1 (k + 1) - bd s ρ b0 (k + 1) = ρ * (bd s ρ b1 k - bd s ρ b0 k) := by
      simp only [bd]; ring
    rw [this, ih]; ring

lemma converge (M : Matrix (Fin m) (Fin n) ℝ) (hM : ∀ i j, 0 < M i j) (hm : 0 < m) (hn : 0 < n)
    (l : Fin m → ℝ) (a : Fin n → ℝ) (hS : IsScaling M l a) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, Tendsto (fun k => iter M k j) atTop (𝓝 (a j * c)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨w, hw, hnw, hkey⟩ := keyS M hM hm hn l a hS
  have ha := hS.2.1
  set z : ℕ → Fin n → ℝ := fun k j => iter M k j / a j with hz
  have hzpos : ∀ k j, 0 < z k j := fun k j => div_pos (iter_pos M hM hm hn k j) (ha j)
  have hiz : ∀ k j, iter M k j = a j * z k j := by
    intro k j
    simp only [hz]
    have := (ha j).ne'
    field_simp
  have hzrec : ∀ k j, z (k + 1) j = Sm M l a (z k) j := by
    intro k j
    have h1 : iter M (k + 1) j = colFac M (rowFac M (fun j => a j * z k j)) j := by
      have : (fun j => a j * z k j) = iter M k := funext (fun j => (hiz k j).symm)
      rw [this]; rfl
    rw [rel M hM hm hn l a hS (z k) (hzpos k) j] at h1
    have h2 := hiz (k + 1) j
    rw [h1] at h2
    exact (mul_left_cancel₀ (ha j).ne' h2).symm
  obtain ⟨j1, -, hj1⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun j => z 0 j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j2, -, hj2⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun j => z 0 j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set ρ : ℝ := 1 - n * w with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by
    have : 0 < (n : ℝ) * w := mul_pos hn' hw
    rw [hρ]; linarith
  set s : ℕ → ℝ := fun k => w * ∑ j, z k j with hs
  set lo : ℕ → ℝ := bd s ρ (z 0 j1) with hlo
  set hi : ℕ → ℝ := bd s ρ (z 0 j2) with hhi
  have hinv : ∀ k, 0 < lo k ∧ lo k ≤ lo (k + 1) ∧ hi (k + 1) ≤ hi k ∧
      ∀ j, lo k ≤ z k j ∧ z k j ≤ hi k := by
    intro k
    induction k with
    | zero =>
      have hb : ∀ j, lo 0 ≤ z 0 j ∧ z 0 j ≤ hi 0 :=
        fun j => ⟨hj1 j (Finset.mem_univ _), hj2 j (Finset.mem_univ _)⟩
      have hp : 0 < lo 0 := hzpos 0 j1
      obtain ⟨h1, h2, -⟩ := hkey (z 0) (lo 0) (hi 0) hp hb
      exact ⟨hp, h1, h2, hb⟩
    | succ k ih =>
      obtain ⟨hp, h1, h2, hb⟩ := ih
      obtain ⟨-, -, h3⟩ := hkey (z k) (lo k) (hi k) hp hb
      have hb' : ∀ j, lo (k + 1) ≤ z (k + 1) j ∧ z (k + 1) j ≤ hi (k + 1) := by
        intro j
        rw [hzrec k j]
        exact h3 j
      have hp' : 0 < lo (k + 1) := lt_of_lt_of_le hp h1
      obtain ⟨h1', h2', -⟩ := hkey (z (k + 1)) (lo (k + 1)) (hi (k + 1)) hp' hb'
      exact ⟨hp', h1', h2', hb'⟩
  have hmono : Monotone lo := monotone_nat_of_le_succ (fun k => (hinv k).2.1)
  have hanti : Antitone hi := antitone_nat_of_succ_le (fun k => (hinv k).2.2.1)
  have hlohi : ∀ k, lo k ≤ hi k := fun k =>
    ((hinv k).2.2.2 j1).1.trans ((hinv k).2.2.2 j1).2
  have hbdd : BddAbove (Set.range lo) :=
    ⟨hi 0, by rintro _ ⟨k, rfl⟩; exact (hlohi k).trans (hanti (Nat.zero_le k))⟩
  have hlo_t : Tendsto lo atTop (𝓝 (⨆ k, lo k)) := tendsto_atTop_ciSup hmono hbdd
  set c : ℝ := ⨆ k, lo k with hc
  have hcpos : 0 < c := lt_of_lt_of_le (hinv 0).1 (le_ciSup hbdd 0)
  have hhi_eq : ∀ k, hi k = lo k + ρ ^ k * (z 0 j2 - z 0 j1) := by
    intro k
    have := bd_diff s ρ (z 0 j1) (z 0 j2) k
    simp only [hlo, hhi]
    linarith
  have hhi_t : Tendsto hi atTop (𝓝 c) := by
    have h0 : Tendsto (fun k => lo k + ρ ^ k * (z 0 j2 - z 0 j1)) atTop
        (𝓝 (c + 0 * (z 0 j2 - z 0 j1))) :=
      hlo_t.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const _)
    have h1 : hi = fun k => lo k + ρ ^ k * (z 0 j2 - z 0 j1) := funext hhi_eq
    rw [h1]
    simpa using h0
  refine ⟨c, hcpos, fun j => ?_⟩
  have hz_t : Tendsto (fun k => z k j) atTop (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_t hhi_t
      (fun k => ((hinv k).2.2.2 j).1) (fun k => ((hinv k).2.2.2 j).2)
  have h1 : (fun k => iter M k j) = fun k => a j * z k j := funext (fun k => hiz k j)
  rw [h1]
  exact hz_t.const_mul (a j)

lemma unique (M : Matrix (Fin m) (Fin n) ℝ) (hM : ∀ i j, 0 < M i j) (hm : 0 < m) (hn : 0 < n)
    (l l' : Fin m → ℝ) (a a' : Fin n → ℝ) (hS : IsScaling M l a) (hS' : IsScaling M l' a') :
    ∃ c : ℝ, 0 < c ∧ (∀ i, l' i = c * l i) ∧ (∀ j, a' j = a j / c) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨w, hw, hnw, hkey⟩ := keyS M hM hm hn l a hS
  have ha := hS.2.1
  have ha' := hS'.2.1
  set y : Fin n → ℝ := fun j => a' j / a j with hy
  have hypos : ∀ j, 0 < y j := fun j => div_pos (ha' j) (ha j)
  have hay : (fun j => a j * y j) = a' := by
    funext j
    simp only [hy]
    have := (ha j).ne'
    field_simp
  have hfix : ∀ j, Sm M l a y j = y j := by
    intro j
    have h := rel M hM hm hn l a hS y hypos j
    rw [hay, rowFac_eq M hm l' a' hS', colFac_eq M hn l' a' hS'] at h
    have h2 : a j * y j = a' j := congrFun hay j
    rw [← h2] at h
    exact (mul_left_cancel₀ (ha j).ne' h).symm
  obtain ⟨j1, -, hj1⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    y ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j2, -, hj2⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    y ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨-, -, h3⟩ := hkey y (y j1) (y j2) (hypos j1)
    (fun j => ⟨hj1 j (Finset.mem_univ _), hj2 j (Finset.mem_univ _)⟩)
  have hA := (h3 j1).1
  have hB := (h3 j2).2
  rw [hfix] at hA hB
  have h12 : y j1 ≤ y j2 := hj1 j2 (Finset.mem_univ _)
  have heq : y j2 = y j1 := by
    have hnw' : 0 < (n : ℝ) * w := mul_pos hn' hw
    nlinarith
  have hconst : ∀ j, y j = y j1 := fun j =>
    le_antisymm ((hj2 j (Finset.mem_univ _)).trans heq.le) (hj1 j (Finset.mem_univ _))
  set t : ℝ := y j1 with ht
  have htpos : 0 < t := hypos j1
  have ha't : a' = fun j => a j * t := by
    rw [← hay]; funext j; rw [hconst j]
  refine ⟨1 / t, one_div_pos.2 htpos, fun i => ?_, fun j => ?_⟩
  · have h1 : rowFac M a' = l' := rowFac_eq M hm l' a' hS'
    have h2 : rowFac M (fun j => a j * t) = fun i => l i / t :=
      rowFac_eq M hm _ _ (scale M l a hS t htpos)
    rw [ha't, h2] at h1
    have := congrFun h1 i
    rw [← this]
    field_simp
  · rw [congrFun ha't j]
    field_simp

end OMA.P_mo_57962_c2

theorem OMA.solution : type_of% @OMA.S_mo_57962_c2.main := by
  intro m n M hm hn hM
  refine ⟨?_, fun l l' a a' hS hS' => OMA.P_mo_57962_c2.unique M hM hm hn l l' a a' hS hS'⟩
  obtain ⟨a, hS⟩ := OMA.P_mo_57962_c2.exists_scaling M hM hm hn
  obtain ⟨c, hc, ht⟩ := OMA.P_mo_57962_c2.converge M hM hm hn _ a hS
  refine ⟨fun j => a j * c, ht, ?_⟩
  have h := OMA.P_mo_57962_c2.scale M _ a hS c hc
  have h2 := OMA.P_mo_57962_c2.rowFac_eq M hm _ _ h
  rw [h2]
  exact h

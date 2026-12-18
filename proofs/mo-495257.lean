import OMAStatements.S_mo_495257
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

namespace OMA.S_mo_495257

open Set

private def U4 : Set (Fin 4 → ℝ) :=
  {x | x 0 ^ 2 + x 1 ^ 2 ≠ 0 ∧ x 2 ^ 2 + x 3 ^ 2 ≠ 0}

private lemma isOpen_U4 : IsOpen U4 := by
  have h1 : IsOpen {x : Fin 4 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).pow 2 |>.add ((continuous_apply 1).pow 2))
  have h2 : IsOpen {x : Fin 4 → ℝ | x 2 ^ 2 + x 3 ^ 2 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 2).pow 2 |>.add ((continuous_apply 3).pow 2))
  exact h1.inter h2

private noncomputable def alpha4 (x : Fin 4 → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => -x 1 / (x 0 ^ 2 + x 1 ^ 2)
  | ⟨1, _⟩ => x 0 / (x 0 ^ 2 + x 1 ^ 2)
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

private noncomputable def beta4 (x : Fin 4 → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => -x 3 / (x 2 ^ 2 + x 3 ^ 2)
  | ⟨3, _⟩ => x 2 / (x 2 ^ 2 + x 3 ^ 2)

private noncomputable def connA (t : ℝ) (x : Fin 4 → ℝ) (a b : Fin 2) (i : Fin 4) : ℝ :=
  match a.val, b.val with
  | 0, 0 => (t / 2) * alpha4 x i
  | 0, 1 => beta4 x i
  | 1, 0 => beta4 x i
  | _, _ => -(t / 2) * alpha4 x i

private lemma contDiffOn_alpha4 (i : Fin 4) : ContDiffOn ℝ ⊤ (fun x => alpha4 x i) U4 := by
  fin_cases i
  · change ContDiffOn ℝ ⊤ (fun x : Fin 4 → ℝ => -x 1 / (x 0 ^ 2 + x 1 ^ 2)) U4
    exact ((contDiff_apply ℝ ℝ (1 : Fin 4)).neg.contDiffOn).div
      (((contDiff_apply ℝ ℝ (0 : Fin 4)).pow 2).add ((contDiff_apply ℝ ℝ (1 : Fin 4)).pow 2)).contDiffOn
      (fun x hx => hx.1)
  · change ContDiffOn ℝ ⊤ (fun x : Fin 4 → ℝ => x 0 / (x 0 ^ 2 + x 1 ^ 2)) U4
    exact ((contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffOn).div
      (((contDiff_apply ℝ ℝ (0 : Fin 4)).pow 2).add ((contDiff_apply ℝ ℝ (1 : Fin 4)).pow 2)).contDiffOn
      (fun x hx => hx.1)
  · exact contDiffOn_const
  · exact contDiffOn_const

private lemma contDiffOn_beta4 (i : Fin 4) : ContDiffOn ℝ ⊤ (fun x => beta4 x i) U4 := by
  fin_cases i
  · exact contDiffOn_const
  · exact contDiffOn_const
  · change ContDiffOn ℝ ⊤ (fun x : Fin 4 → ℝ => -x 3 / (x 2 ^ 2 + x 3 ^ 2)) U4
    exact ((contDiff_apply ℝ ℝ (3 : Fin 4)).neg.contDiffOn).div
      (((contDiff_apply ℝ ℝ (2 : Fin 4)).pow 2).add ((contDiff_apply ℝ ℝ (3 : Fin 4)).pow 2)).contDiffOn
      (fun x hx => hx.2)
  · change ContDiffOn ℝ ⊤ (fun x : Fin 4 → ℝ => x 2 / (x 2 ^ 2 + x 3 ^ 2)) U4
    exact ((contDiff_apply ℝ ℝ (2 : Fin 4)).contDiffOn).div
      (((contDiff_apply ℝ ℝ (2 : Fin 4)).pow 2).add ((contDiff_apply ℝ ℝ (3 : Fin 4)).pow 2)).contDiffOn
      (fun x hx => hx.2)

private lemma contDiffOn_connA (a b : Fin 2) (i : Fin 4) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × (Fin 4 → ℝ) => connA p.1 p.2 a b i) (Set.univ ×ˢ U4) := by
  have hα : ContDiffOn ℝ ⊤ (fun p : ℝ × (Fin 4 → ℝ) => alpha4 p.2 i) (Set.univ ×ˢ U4) :=
    (contDiffOn_alpha4 i).comp contDiff_snd.contDiffOn (fun p hp => hp.2)
  have hβ : ContDiffOn ℝ ⊤ (fun p : ℝ × (Fin 4 → ℝ) => beta4 p.2 i) (Set.univ ×ˢ U4) :=
    (contDiffOn_beta4 i).comp contDiff_snd.contDiffOn (fun p hp => hp.2)
  have ht : ContDiffOn ℝ ⊤ (fun p : ℝ × (Fin 4 → ℝ) => p.1 / 2) (Set.univ ×ˢ U4) :=
    (contDiff_fst.div_const 2).contDiffOn
  fin_cases a <;> fin_cases b
  · exact ht.mul hα
  · exact hβ
  · exact hβ
  · exact ht.neg.mul hα

/-! ### Partial derivative helpers -/

private lemma partialDeriv_eq_deriv {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    partialDeriv f x i = deriv (fun s : ℝ => f (x + s • Pi.single i (1 : ℝ))) 0 := by
  unfold partialDeriv
  have hg : HasDerivAt (fun s : ℝ => x + s • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ)) |>.const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => f (x + s • Pi.single i (1 : ℝ)))
      (fderiv ℝ f x (Pi.single i (1 : ℝ))) 0 := hf'.comp_hasDerivAt 0 hg
  exact hcomp.deriv.symm

private lemma partialDeriv_const {d : ℕ} (c : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    partialDeriv (fun _ => c) x i = 0 := by
  simp [partialDeriv]

private lemma partialDeriv_const_mul {d : ℕ} (c : ℝ) {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    partialDeriv (fun y => c * f y) x i = c * partialDeriv f x i := by
  unfold partialDeriv
  rw [fderiv_const_mul hf]
  rfl

private lemma partialDeriv_mul {d : ℕ} {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    partialDeriv (fun y => f y * g y) x i =
      partialDeriv f x i * g x + f x * partialDeriv g x i := by
  unfold partialDeriv
  rw [fderiv_fun_mul hf hg]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma partialDeriv_sub {d : ℕ} {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    partialDeriv (fun y => f y - g y) x i = partialDeriv f x i - partialDeriv g x i := by
  unfold partialDeriv
  rw [fderiv_fun_sub hf hg]
  rfl

private lemma diffAt_alpha4 {x : Fin 4 → ℝ} (hx : x ∈ U4) (i : Fin 4) :
    DifferentiableAt ℝ (fun y => alpha4 y i) x :=
  ((contDiffOn_alpha4 i).differentiableOn (by simp)).differentiableAt (isOpen_U4.mem_nhds hx)

private lemma diffAt_beta4 {x : Fin 4 → ℝ} (hx : x ∈ U4) (i : Fin 4) :
    DifferentiableAt ℝ (fun y => beta4 y i) x :=
  ((contDiffOn_beta4 i).differentiableOn (by simp)).differentiableAt (isOpen_U4.mem_nhds hx)

private lemma alpha4_closed {x : Fin 4 → ℝ} (hx : x ∈ U4) (i j : Fin 4) :
    partialDeriv (fun y => alpha4 y j) x i = partialDeriv (fun y => alpha4 y i) x j := by
  have hd0 := hx.1
  have h_deriv : ∀ (f : (Fin 4 → ℝ) → ℝ) (hf : DifferentiableAt ℝ f x) (k : Fin 4) (v : ℝ),
      HasDerivAt (fun s : ℝ => f (x + s • Pi.single k (1 : ℝ))) v 0 →
      partialDeriv f x k = v := by
    intro f hf k v hv
    rw [partialDeriv_eq_deriv hf k, hv.deriv]
  have h01 : partialDeriv (fun y => alpha4 y 1) x 0 =
      (x 1 ^ 2 - x 0 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    apply h_deriv _ (diffAt_alpha4 hx 1) 0
    have hfun : (fun s : ℝ => alpha4 (x + s • Pi.single (0 : Fin 4) (1 : ℝ)) 1) =
        (fun s : ℝ => (x 0 + s) / ((x 0 + s) ^ 2 + x 1 ^ 2)) := by
      ext s; simp [alpha4]
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ => x 0 + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have h2 : HasDerivAt (fun s : ℝ => (x 0 + s) ^ 2 + x 1 ^ 2) (2 * x 0) 0 := by
      have := (h1.pow 2).add_const (x 1 ^ 2)
      simpa [mul_comm] using this
    have hq := h1.div h2 (by simpa using hd0)
    refine hq.congr_deriv ?_
    simp only [add_zero]; ring
  have h10 : partialDeriv (fun y => alpha4 y 0) x 1 =
      (x 1 ^ 2 - x 0 ^ 2) / (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by
    apply h_deriv _ (diffAt_alpha4 hx 0) 1
    have hfun : (fun s : ℝ => alpha4 (x + s • Pi.single (1 : Fin 4) (1 : ℝ)) 0) =
        (fun s : ℝ => -(x 1 + s) / (x 0 ^ 2 + (x 1 + s) ^ 2)) := by
      ext s; simp [alpha4]
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ => -(x 1 + s)) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (x 1)).neg
    have h2 : HasDerivAt (fun s : ℝ => x 0 ^ 2 + (x 1 + s) ^ 2) (2 * x 1) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_add (x 1)).pow 2).const_add (x 0 ^ 2)
      simpa [mul_comm] using this
    have hq := h1.div h2 (by simpa using hd0)
    refine hq.congr_deriv ?_
    simp only [add_zero]; ring
  have h_zero_k : ∀ (k : Fin 4) (m : Fin 4), (k = 2 ∨ k = 3) →
      partialDeriv (fun y => alpha4 y m) x k = 0 := by
    intro k m hk
    apply h_deriv _ (diffAt_alpha4 hx m) k
    have hconst : (fun s : ℝ => alpha4 (x + s • Pi.single k (1 : ℝ)) m) = (fun _ => alpha4 x m) := by
      ext s
      rcases hk with rfl | rfl <;> fin_cases m <;> simp [alpha4]
    rw [hconst]
    exact hasDerivAt_const 0 _
  fin_cases i <;> fin_cases j
  · rfl
  · exact h01.trans h10.symm
  · exact (partialDeriv_const 0 x 0).trans (h_zero_k 2 0 (Or.inl rfl)).symm
  · exact (partialDeriv_const 0 x 0).trans (h_zero_k 3 0 (Or.inr rfl)).symm
  · exact h10.trans h01.symm
  · rfl
  · exact (partialDeriv_const 0 x 1).trans (h_zero_k 2 1 (Or.inl rfl)).symm
  · exact (partialDeriv_const 0 x 1).trans (h_zero_k 3 1 (Or.inr rfl)).symm
  · exact (h_zero_k 2 0 (Or.inl rfl)).trans (partialDeriv_const 0 x 0).symm
  · exact (h_zero_k 2 1 (Or.inl rfl)).trans (partialDeriv_const 0 x 1).symm
  · rfl
  · exact (partialDeriv_const 0 x 2).trans (partialDeriv_const 0 x 3).symm
  · exact (h_zero_k 3 0 (Or.inr rfl)).trans (partialDeriv_const 0 x 0).symm
  · exact (h_zero_k 3 1 (Or.inr rfl)).trans (partialDeriv_const 0 x 1).symm
  · exact (partialDeriv_const 0 x 3).trans (partialDeriv_const 0 x 2).symm
  · rfl

private lemma beta4_closed {x : Fin 4 → ℝ} (hx : x ∈ U4) (i j : Fin 4) :
    partialDeriv (fun y => beta4 y j) x i = partialDeriv (fun y => beta4 y i) x j := by
  have hd2 := hx.2
  have h_deriv : ∀ (f : (Fin 4 → ℝ) → ℝ) (hf : DifferentiableAt ℝ f x) (k : Fin 4) (v : ℝ),
      HasDerivAt (fun s : ℝ => f (x + s • Pi.single k (1 : ℝ))) v 0 →
      partialDeriv f x k = v := by
    intro f hf k v hv
    rw [partialDeriv_eq_deriv hf k, hv.deriv]
  have h23 : partialDeriv (fun y => beta4 y 3) x 2 =
      (x 3 ^ 2 - x 2 ^ 2) / (x 2 ^ 2 + x 3 ^ 2) ^ 2 := by
    apply h_deriv _ (diffAt_beta4 hx 3) 2
    have hfun : (fun s : ℝ => beta4 (x + s • Pi.single (2 : Fin 4) (1 : ℝ)) 3) =
        (fun s : ℝ => (x 2 + s) / ((x 2 + s) ^ 2 + x 3 ^ 2)) := by
      ext s; simp [beta4]
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ => x 2 + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2)
    have h2 : HasDerivAt (fun s : ℝ => (x 2 + s) ^ 2 + x 3 ^ 2) (2 * x 2) 0 := by
      have := (h1.pow 2).add_const (x 3 ^ 2)
      simpa [mul_comm] using this
    have hq := h1.div h2 (by simpa using hd2)
    refine hq.congr_deriv ?_
    simp only [add_zero]; ring
  have h32 : partialDeriv (fun y => beta4 y 2) x 3 =
      (x 3 ^ 2 - x 2 ^ 2) / (x 2 ^ 2 + x 3 ^ 2) ^ 2 := by
    apply h_deriv _ (diffAt_beta4 hx 2) 3
    have hfun : (fun s : ℝ => beta4 (x + s • Pi.single (3 : Fin 4) (1 : ℝ)) 2) =
        (fun s : ℝ => -(x 3 + s) / (x 2 ^ 2 + (x 3 + s) ^ 2)) := by
      ext s; simp [beta4]
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ => -(x 3 + s)) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (x 3)).neg
    have h2 : HasDerivAt (fun s : ℝ => x 2 ^ 2 + (x 3 + s) ^ 2) (2 * x 3) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_add (x 3)).pow 2).const_add (x 2 ^ 2)
      simpa [mul_comm] using this
    have hq := h1.div h2 (by simpa using hd2)
    refine hq.congr_deriv ?_
    simp only [add_zero]; ring
  have h_zero_k : ∀ (k : Fin 4) (m : Fin 4), (k = 0 ∨ k = 1) →
      partialDeriv (fun y => beta4 y m) x k = 0 := by
    intro k m hk
    apply h_deriv _ (diffAt_beta4 hx m) k
    have hconst : (fun s : ℝ => beta4 (x + s • Pi.single k (1 : ℝ)) m) = (fun _ => beta4 x m) := by
      ext s
      rcases hk with rfl | rfl <;> fin_cases m <;> simp [beta4]
    rw [hconst]
    exact hasDerivAt_const 0 _
  fin_cases i <;> fin_cases j
  · rfl
  · exact (partialDeriv_const 0 x 0).trans (partialDeriv_const 0 x 1).symm
  · exact (h_zero_k 0 2 (Or.inl rfl)).trans (partialDeriv_const 0 x 2).symm
  · exact (h_zero_k 0 3 (Or.inl rfl)).trans (partialDeriv_const 0 x 3).symm
  · exact (partialDeriv_const 0 x 1).trans (partialDeriv_const 0 x 0).symm
  · rfl
  · exact (h_zero_k 1 2 (Or.inr rfl)).trans (partialDeriv_const 0 x 2).symm
  · exact (h_zero_k 1 3 (Or.inr rfl)).trans (partialDeriv_const 0 x 3).symm
  · exact (partialDeriv_const 0 x 2).trans (h_zero_k 0 2 (Or.inl rfl)).symm
  · exact (partialDeriv_const 0 x 2).trans (h_zero_k 1 2 (Or.inr rfl)).symm
  · rfl
  · exact h23.trans h32.symm
  · exact (partialDeriv_const 0 x 3).trans (h_zero_k 0 3 (Or.inl rfl)).symm
  · exact (partialDeriv_const 0 x 3).trans (h_zero_k 1 3 (Or.inr rfl)).symm
  · exact h32.trans h23.symm
  · rfl

private lemma curvature_connA (t : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ U4) (a b : Fin 2) (i j : Fin 4) :
    @curvature 2 connA t x a b i j =
      match a.val, b.val with
      | 0, 0 => 0
      | 0, 1 => t * (alpha4 x i * beta4 x j - alpha4 x j * beta4 x i)
      | 1, 0 => -(t * (alpha4 x i * beta4 x j - alpha4 x j * beta4 x i))
      | _, _ => 0 := by
  unfold curvature
  rw [Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp only [connA, Fin.val_zero, Fin.val_one]
  · rw [partialDeriv_const_mul _ (diffAt_alpha4 hx j), partialDeriv_const_mul _ (diffAt_alpha4 hx i),
        alpha4_closed hx i j]
    ring
  · rw [beta4_closed hx i j]; ring
  · rw [beta4_closed hx i j]; ring
  · rw [partialDeriv_const_mul _ (diffAt_alpha4 hx j), partialDeriv_const_mul _ (diffAt_alpha4 hx i),
        alpha4_closed hx i j]
    ring

private lemma curvature_connA_skew (t : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ U4)
    (a b : Fin 2) (i j : Fin 4) :
    @curvature 2 connA t x a b i j = -@curvature 2 connA t x b a i j := by
  rw [curvature_connA t hx a b i j, curvature_connA t hx b a i j]
  fin_cases a <;> fin_cases b <;> simp

private lemma pfaffian_connA_closed (t : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ U4) (i j k : Fin 4) :
    partialDeriv (fun y => @pfaffian 2 connA t y j k) x i +
    partialDeriv (fun y => @pfaffian 2 connA t y k i) x j +
    partialDeriv (fun y => @pfaffian 2 connA t y i j) x k = 0 := by
  have heq : ∀ p q : Fin 4,
      partialDeriv (fun y => @pfaffian 2 connA t y p q) x =
      partialDeriv (fun y => t * (alpha4 y p * beta4 y q - alpha4 y q * beta4 y p)) x := by
    intro p q
    ext r
    unfold partialDeriv
    have hloc : (fun y => @pfaffian 2 connA t y p q) =ᶠ[nhds x]
        (fun y => t * (alpha4 y p * beta4 y q - alpha4 y q * beta4 y p)) := by
      filter_upwards [isOpen_U4.mem_nhds hx] with y hy
      exact curvature_connA t hy 0 1 p q
    rw [hloc.fderiv_eq]
  rw [heq j k, heq k i, heq i j]
  have hpd : ∀ p q r : Fin 4,
      partialDeriv (fun y => t * (alpha4 y p * beta4 y q - alpha4 y q * beta4 y p)) x r =
        t * ((partialDeriv (fun y => alpha4 y p) x r * beta4 x q +
              alpha4 x p * partialDeriv (fun y => beta4 y q) x r) -
             (partialDeriv (fun y => alpha4 y q) x r * beta4 x p +
              alpha4 x q * partialDeriv (fun y => beta4 y p) x r)) := by
    intro p q r
    have h1 : DifferentiableAt ℝ (fun y => alpha4 y p * beta4 y q) x :=
      (diffAt_alpha4 hx p).mul (diffAt_beta4 hx q)
    have h2 : DifferentiableAt ℝ (fun y => alpha4 y q * beta4 y p) x :=
      (diffAt_alpha4 hx q).mul (diffAt_beta4 hx p)
    have h3 : DifferentiableAt ℝ (fun y => alpha4 y p * beta4 y q - alpha4 y q * beta4 y p) x :=
      h1.sub h2
    rw [partialDeriv_const_mul t h3, partialDeriv_sub h1 h2,
        partialDeriv_mul (diffAt_alpha4 hx p) (diffAt_beta4 hx q),
        partialDeriv_mul (diffAt_alpha4 hx q) (diffAt_beta4 hx p)]
  rw [hpd j k i, hpd k i j, hpd i j k]
  rw [alpha4_closed hx j i, alpha4_closed hx k j, alpha4_closed hx i k,
      beta4_closed hx j i, beta4_closed hx k j, beta4_closed hx i k]
  ring

/-! ### Torus integration argument -/

private noncomputable def torusMap (θ φ : ℝ) : Fin 4 → ℝ :=
  ![Real.cos θ, Real.sin θ, Real.cos φ, Real.sin φ]

private lemma torusMap_mem_U4 (θ φ : ℝ) : torusMap θ φ ∈ U4 := by
  constructor <;> simp [torusMap, Real.cos_sq_add_sin_sq]

private lemma hasDerivAt_torusMap_theta (θ φ : ℝ) :
    HasDerivAt (fun t => torusMap t φ)
      (-Real.sin θ • Pi.single (0 : Fin 4) (1 : ℝ) + Real.cos θ • Pi.single (1 : Fin 4) (1 : ℝ)) θ := by
  have heq : (fun t => torusMap t φ) = fun t =>
      (Real.cos t • Pi.single (0 : Fin 4) (1 : ℝ) + Real.sin t • Pi.single (1 : Fin 4) (1 : ℝ)) +
      (Real.cos φ • Pi.single (2 : Fin 4) (1 : ℝ) + Real.sin φ • Pi.single (3 : Fin 4) (1 : ℝ)) := by
    ext t i; fin_cases i <;> simp [torusMap]
  rw [heq]
  exact (((Real.hasDerivAt_cos θ).smul_const (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)).add
    ((Real.hasDerivAt_sin θ).smul_const (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ))).add_const _

private lemma hasDerivAt_torusMap_phi (θ φ : ℝ) :
    HasDerivAt (fun s => torusMap θ s)
      (-Real.sin φ • Pi.single (2 : Fin 4) (1 : ℝ) + Real.cos φ • Pi.single (3 : Fin 4) (1 : ℝ)) φ := by
  have heq : (fun s => torusMap θ s) = fun s =>
      (Real.cos θ • Pi.single (0 : Fin 4) (1 : ℝ) + Real.sin θ • Pi.single (1 : Fin 4) (1 : ℝ)) +
      (Real.cos s • Pi.single (2 : Fin 4) (1 : ℝ) + Real.sin s • Pi.single (3 : Fin 4) (1 : ℝ)) := by
    ext s i; fin_cases i <;> simp [torusMap]
  rw [heq]
  exact (((Real.hasDerivAt_cos φ).smul_const (Pi.single (2 : Fin 4) (1 : ℝ) : Fin 4 → ℝ)).add
    ((Real.hasDerivAt_sin φ).smul_const (Pi.single (3 : Fin 4) (1 : ℝ) : Fin 4 → ℝ))).const_add _

private lemma not_exact_alpha_wedge_beta :
    ¬ ∃ η : (Fin 4 → ℝ) → Fin 4 → ℝ,
        (∀ i, ContDiffOn ℝ ⊤ (fun x => η x i) U4) ∧
        ∀ x ∈ U4, ∀ i j,
          partialDeriv (fun y => η y j) x i - partialDeriv (fun y => η y i) x j =
            @pfaffian 2 connA 1 x i j - @pfaffian 2 connA 0 x i j := by
  rintro ⟨η, hη_smooth, hη_eq⟩
  have hη_diff : ∀ i, ∀ x ∈ U4, DifferentiableAt ℝ (fun y => η y i) x := fun i x hx =>
    ((hη_smooth i).differentiableOn (by simp)).differentiableAt (isOpen_U4.mem_nhds hx)
  let P : ℝ → ℝ → ℝ := fun θ φ =>
    -Real.sin θ * η (torusMap θ φ) 0 + Real.cos θ * η (torusMap θ φ) 1
  let Q : ℝ → ℝ → ℝ := fun θ φ =>
    -Real.sin φ * η (torusMap θ φ) 2 + Real.cos φ * η (torusMap θ φ) 3
  let dQ : ℝ → ℝ → ℝ := fun θ φ =>
    -Real.sin φ * (-Real.sin θ * partialDeriv (fun y => η y 2) (torusMap θ φ) 0 +
                   Real.cos θ * partialDeriv (fun y => η y 2) (torusMap θ φ) 1) +
    Real.cos φ * (-Real.sin θ * partialDeriv (fun y => η y 3) (torusMap θ φ) 0 +
                  Real.cos θ * partialDeriv (fun y => η y 3) (torusMap θ φ) 1)
  let dP : ℝ → ℝ → ℝ := fun θ φ =>
    -Real.sin θ * (-Real.sin φ * partialDeriv (fun y => η y 0) (torusMap θ φ) 2 +
                   Real.cos φ * partialDeriv (fun y => η y 0) (torusMap θ φ) 3) +
    Real.cos θ * (-Real.sin φ * partialDeriv (fun y => η y 1) (torusMap θ φ) 2 +
                  Real.cos φ * partialDeriv (fun y => η y 1) (torusMap θ φ) 3)
  have hdQ : ∀ θ φ, HasDerivAt (fun t => Q t φ) (dQ θ φ) θ := by
    intro θ φ
    have hc2 := (hη_diff 2 _ (torusMap_mem_U4 θ φ)).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_torusMap_theta θ φ)
    have hc3 := (hη_diff 3 _ (torusMap_mem_U4 θ φ)).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_torusMap_theta θ φ)
    simp only [map_add, map_smul, smul_eq_mul] at hc2 hc3
    exact (hc2.const_mul (-Real.sin φ)).add (hc3.const_mul (Real.cos φ))
  have hdP : ∀ θ φ, HasDerivAt (fun s => P θ s) (dP θ φ) φ := by
    intro θ φ
    have hc0 := (hη_diff 0 _ (torusMap_mem_U4 θ φ)).hasFDerivAt.comp_hasDerivAt φ
      (hasDerivAt_torusMap_phi θ φ)
    have hc1 := (hη_diff 1 _ (torusMap_mem_U4 θ φ)).hasFDerivAt.comp_hasDerivAt φ
      (hasDerivAt_torusMap_phi θ φ)
    simp only [map_add, map_smul, smul_eq_mul] at hc0 hc1
    exact (hc0.const_mul (-Real.sin θ)).add (hc1.const_mul (Real.cos θ))
  have hdiff_eq_one : ∀ θ φ, dQ θ φ - dP θ φ = 1 := by
    intro θ φ
    have hx := torusMap_mem_U4 θ φ
    have h02 := hη_eq _ hx 0 2
    have h03 := hη_eq _ hx 0 3
    have h12 := hη_eq _ hx 1 2
    have h13 := hη_eq _ hx 1 3
    simp only [pfaffian, curvature_connA 1 hx, curvature_connA 0 hx,
               Fin.val_zero, Fin.val_one, one_mul, zero_mul] at h02 h03 h12 h13
    have ha0 : alpha4 (torusMap θ φ) 0 = -Real.sin θ := by simp [alpha4, torusMap, Real.cos_sq_add_sin_sq]
    have ha1 : alpha4 (torusMap θ φ) 1 = Real.cos θ := by simp [alpha4, torusMap, Real.cos_sq_add_sin_sq]
    have ha2 : alpha4 (torusMap θ φ) 2 = 0 := rfl
    have ha3 : alpha4 (torusMap θ φ) 3 = 0 := rfl
    have hb0 : beta4 (torusMap θ φ) 0 = 0 := rfl
    have hb1 : beta4 (torusMap θ φ) 1 = 0 := rfl
    have hb2 : beta4 (torusMap θ φ) 2 = -Real.sin φ := by simp [beta4, torusMap, Real.cos_sq_add_sin_sq]
    have hb3 : beta4 (torusMap θ φ) 3 = Real.cos φ := by simp [beta4, torusMap, Real.cos_sq_add_sin_sq]
    rw [ha0, ha2, hb0, hb2] at h02
    rw [ha0, ha3, hb0, hb3] at h03
    rw [ha1, ha2, hb1, hb2] at h12
    rw [ha1, ha3, hb1, hb3] at h13
    calc dQ θ φ - dP θ φ
        = (-Real.sin φ * -Real.sin θ) * (partialDeriv (fun y => η y 2) (torusMap θ φ) 0 - partialDeriv (fun y => η y 0) (torusMap θ φ) 2) +
          (Real.cos φ * -Real.sin θ) * (partialDeriv (fun y => η y 3) (torusMap θ φ) 0 - partialDeriv (fun y => η y 0) (torusMap θ φ) 3) +
          (-Real.sin φ * Real.cos θ) * (partialDeriv (fun y => η y 2) (torusMap θ φ) 1 - partialDeriv (fun y => η y 1) (torusMap θ φ) 2) +
          (Real.cos φ * Real.cos θ) * (partialDeriv (fun y => η y 3) (torusMap θ φ) 1 - partialDeriv (fun y => η y 1) (torusMap θ φ) 3) := by
            dsimp only [dQ, dP]; ring
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
            rw [h02, h03, h12, h13]; ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, one_mul]
  have hcont_torus : Continuous (fun p : ℝ × ℝ => torusMap p.1 p.2) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact Real.continuous_cos.comp continuous_fst
    · exact Real.continuous_sin.comp continuous_fst
    · exact Real.continuous_cos.comp continuous_snd
    · exact Real.continuous_sin.comp continuous_snd
  have hcont_pd : ∀ i j : Fin 4, Continuous (fun p : ℝ × ℝ =>
      partialDeriv (fun y => η y j) (torusMap p.1 p.2) i) := by
    intro i j
    have hfd : ContinuousOn (fderiv ℝ (fun y => η y j)) U4 :=
      (hη_smooth j).continuousOn_fderiv_of_isOpen isOpen_U4 (by simp)
    have h1 : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun y => η y j) (torusMap p.1 p.2)) :=
      hfd.comp_continuous hcont_torus (fun p => torusMap_mem_U4 p.1 p.2)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp h1
  have hcont_dQ : Continuous (fun p : ℝ × ℝ => dQ p.1 p.2) := by
    dsimp only [dQ]
    fun_prop (disch := assumption)
  have hcont_dP : Continuous (fun p : ℝ × ℝ => dP p.1 p.2) := by
    dsimp only [dP]
    fun_prop (disch := assumption)
  have hI_Q : ∀ φ, (∫ θ in (0 : ℝ)..(2 * Real.pi), dQ θ φ) = 0 := by
    intro φ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hdQ θ φ)
      ((hcont_dQ.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 (2 * Real.pi))
    rw [hftc]
    have hper : torusMap (2 * Real.pi) φ = torusMap 0 φ := by
      ext i; fin_cases i <;> simp [torusMap]
    simp [Q, hper]
  have hI_P : ∀ θ, (∫ φ in (0 : ℝ)..(2 * Real.pi), dP θ φ) = 0 := by
    intro θ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun φ _ => hdP θ φ)
      ((hcont_dP.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (2 * Real.pi))
    rw [hftc]
    have hper : torusMap θ (2 * Real.pi) = torusMap θ 0 := by
      ext i; fin_cases i <;> simp [torusMap]
    simp [P, hper]
  have hswap : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi), dQ θ φ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..(2 * Real.pi), dQ θ φ := by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp_rw [intervalIntegral.integral_of_le h2pi]
    have hint : MeasureTheory.Integrable (Function.uncurry dQ)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
         (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact (hcont_dQ.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint
  have h_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) = 0 := by
    have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi), (dQ θ φ - dP θ φ) := by
      simp_rw [hdiff_eq_one]
    rw [h1]
    have h2 : ∀ θ, (∫ φ in (0 : ℝ)..(2 * Real.pi), (dQ θ φ - dP θ φ)) =
        (∫ φ in (0 : ℝ)..(2 * Real.pi), dQ θ φ) - (∫ φ in (0 : ℝ)..(2 * Real.pi), dP θ φ) := by
      intro θ
      exact intervalIntegral.integral_sub
        ((hcont_dQ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        ((hcont_dP.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    simp_rw [h2, hI_P, sub_zero]
    rw [hswap]
    simp [hI_Q]
  have h_pos : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) =
      (2 * Real.pi) * (2 * Real.pi) := by
    simp; ring
  rw [h_pos] at h_zero
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

end OMA.S_mo_495257

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495257.main) := by
  intro hmain
  have h := hmain 2 (by omega) OMA.S_mo_495257.U4 OMA.S_mo_495257.isOpen_U4 OMA.S_mo_495257.connA
    OMA.S_mo_495257.contDiffOn_connA
    (fun t x hx a b i j => OMA.S_mo_495257.curvature_connA_skew t hx a b i j)
    (fun t x hx i j k => OMA.S_mo_495257.pfaffian_connA_closed t hx i j k)
    0 1
  exact OMA.S_mo_495257.not_exact_alpha_wedge_beta h

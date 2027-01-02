import OMAStatements.S_arxiv_2608_29400_c2
import Mathlib

namespace FramedQuiver

open OMA.S_arxiv_2608_29400_c2 Module

/-- nondegeneracy of the trace pairing -/
lemma trace_nondeg {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] (X : A →ₗ[ℂ] B)
    (h : ∀ δ : B →ₗ[ℂ] A, LinearMap.trace ℂ B (X ∘ₗ δ) = 0) : X = 0 := by
  ext x
  rw [LinearMap.zero_apply, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have h1 := h (φ.smulRight x)
  have h2 : X ∘ₗ φ.smulRight x = φ.smulRight (X x) := by ext y; simp
  rw [h2] at h1
  simpa using h1

section
variable {Q E : Type} {s t : E → Q} {U V W : Q → Type}
  [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

lemma gen_I (m : Rep s t U V W) (i : Q) (v : V i) : m.I i v ∈ m.gen i :=
  Submodule.subset_span ⟨i, LinearMap.id, v, .nil, rfl⟩

lemma gen_sub (m : Rep s t U V W) : m.IsSub m.gen ⊤ := by
  refine ⟨?_, ?_, ?_, fun i c _ v => Submodule.smul_mem _ _ (gen_I m i v), fun _ _ _ _ => trivial,
    fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  · intro i x hx
    have : m.gen i ≤ (m.gen i).comap (m.B₁ i) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, f, v, hf, rfl⟩
      exact Submodule.subset_span ⟨k, _, v, .b₁ _ _ hf, rfl⟩
    exact this hx
  · intro e x hx
    have : m.gen (s e) ≤ (m.gen (t e)).comap (m.B₂ e) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, f, v, hf, rfl⟩
      exact Submodule.subset_span ⟨k, _, v, .b₂ _ _ hf, rfl⟩
    exact this hx
  · intro e x hx
    have : m.gen (t e) ≤ (m.gen (s e)).comap (m.B₃ e) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, f, v, hf, rfl⟩
      exact Submodule.subset_span ⟨k, _, v, .b₃ _ _ hf, rfl⟩
    exact this hx

/-- `gen` is the smallest invariant family containing the image of `I`. -/
lemma gen_le (m : Rep s t U V W) (S : ∀ i, Submodule ℂ (U i)) (h1 : ∀ i, ∀ x ∈ S i, m.B₁ i x ∈ S i)
    (h2 : ∀ e, ∀ x ∈ S (s e), m.B₂ e x ∈ S (t e)) (h3 : ∀ e, ∀ x ∈ S (t e), m.B₃ e x ∈ S (s e))
    (h4 : ∀ i v, m.I i v ∈ S i) (j : Q) : m.gen j ≤ S j := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, f, v, hf, rfl⟩
  induction hf with
  | nil => exact h4 i v
  | b₁ j f _ ih => exact h1 _ _ ih
  | b₂ e f _ ih => exact h2 _ _ ih
  | b₃ e f _ ih => exact h3 _ _ ih

lemma semistable_iff [Fintype Q] [∀ i, FiniteDimensional ℂ (U i)] (m : Rep s t U V W) :
    m.Semistable ↔ ∀ j, m.gen j = ⊤ := by
  constructor
  · intro h j
    have h1 := h m.gen ⊤ (gen_sub m)
    rw [finrank_top, finrank_self] at h1
    have h2 : ∀ i ∈ Finset.univ, finrank ℂ (m.gen i) ≤ finrank ℂ (U i) := fun i _ => Submodule.finrank_le _
    have h3 := (Finset.sum_eq_sum_iff_of_le h2).1 (le_antisymm (Finset.sum_le_sum h2) (by omega)) j (Finset.mem_univ j)
    exact Submodule.eq_top_of_finrank_eq h3
  · rintro h S F ⟨h1, h2, h3, h4, -⟩
    rcases eq_bot_or_eq_top F with rfl | rfl
    · simp
    · have hS : ∀ i, S i = ⊤ := fun i => by
        rw [← top_le_iff, ← h i]
        exact gen_le m S h1 h2 h3 (fun i v => by simpa using h4 i 1 trivial v) i
      have h5 : ∀ i, finrank ℂ (S i) = finrank ℂ (U i) := fun i => by rw [hS i, finrank_top]
      simp [h5]

def zeroRep : Rep s t U V W := ⟨0, 0, 0, 0, 0, 0, 0⟩

lemma deriv_affine (c L : ℂ) (f : ℂ → ℂ) (h : ∀ z, f z = c + z * L) (h0 : deriv f 0 = 0) : L = 0 := by
  have : f = fun z => c + z * L := funext h
  rw [this] at h0
  have h1 : HasDerivAt (fun z : ℂ => c + z * L) (1 * L) 0 := ((hasDerivAt_id (0 : ℂ)).mul_const L).const_add c
  rw [h1.deriv] at h0
  simpa using h0

variable [Fintype Q] [Fintype E] [∀ i, FiniteDimensional ℂ (U i)] [∀ i, FiniteDimensional ℂ (V i)]
  {ξ₂ : ∀ e, V (s e) →ₗ[ℂ] V (t e)} {ξ₃ : ∀ e, V (t e) →ₗ[ℂ] V (s e)} {ι : ∀ i, W i →ₗ[ℂ] V i}

lemma rel_J₂ {m : Rep s t U V W} (h : m.Critical ξ₂ ξ₃ ι) (e : E) :
    m.B₂ e ∘ₗ m.I (s e) - m.I (t e) ∘ₗ ξ₂ e = 0 := by
  classical
  refine trace_nondeg _ fun δ => ?_
  have h1 := deriv_affine (m.pot ξ₂ ξ₃ ι) (∑ e', LinearMap.trace ℂ (V (s e')) ((Pi.single e δ : ∀ e, U (t e) →ₗ[ℂ] V (s e)) e' ∘ₗ
    (m.B₂ e' ∘ₗ m.I (s e') - m.I (t e') ∘ₗ ξ₂ e'))) _ (fun z => ?_) (h { zeroRep with J₂ := Pi.single e δ })
  · rw [Finset.sum_eq_single e (fun b _ hb => by rw [Pi.single_eq_of_ne hb]; simp) (by simp)] at h1
    rw [Pi.single_eq_same] at h1
    rw [LinearMap.trace_comp_comm']; exact h1
  · unfold Rep.pot Rep.line zeroRep
    simp only [Pi.zero_apply, smul_zero, add_zero, LinearMap.add_comp, LinearMap.smul_comp, map_add, map_smul, smul_eq_mul]
    rw [Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring

lemma rel_J₃ {m : Rep s t U V W} (h : m.Critical ξ₂ ξ₃ ι) (e : E) :
    m.B₃ e ∘ₗ m.I (t e) - m.I (s e) ∘ₗ ξ₃ e = 0 := by
  classical
  refine trace_nondeg _ fun δ => ?_
  have h1 := deriv_affine (m.pot ξ₂ ξ₃ ι) (∑ e', LinearMap.trace ℂ (V (t e')) ((Pi.single e δ : ∀ e, U (s e) →ₗ[ℂ] V (t e)) e' ∘ₗ
    (m.B₃ e' ∘ₗ m.I (t e') - m.I (s e') ∘ₗ ξ₃ e'))) _ (fun z => ?_) (h { zeroRep with J₃ := Pi.single e δ })
  · rw [Finset.sum_eq_single e (fun b _ hb => by rw [Pi.single_eq_of_ne hb]; simp) (by simp)] at h1
    rw [Pi.single_eq_same] at h1
    rw [LinearMap.trace_comp_comm']; exact h1
  · unfold Rep.pot Rep.line zeroRep
    simp only [Pi.zero_apply, smul_zero, add_zero, LinearMap.add_comp, LinearMap.smul_comp, map_add, map_smul, smul_eq_mul]
    rw [Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring

lemma rel_B₃ {m : Rep s t U V W} (h : m.Critical ξ₂ ξ₃ ι) (e : E) :
    m.B₁ (t e) ∘ₗ m.B₂ e - m.B₂ e ∘ₗ m.B₁ (s e) + m.I (t e) ∘ₗ m.J₃ e = 0 := by
  classical
  refine trace_nondeg _ fun δ => ?_
  let D : ∀ e, U (t e) →ₗ[ℂ] U (s e) := Pi.single e δ
  have h1 := deriv_affine (m.pot ξ₂ ξ₃ ι) (∑ e', (LinearMap.trace ℂ (U (t e')) (m.B₁ (t e') ∘ₗ m.B₂ e' ∘ₗ D e')
      - LinearMap.trace ℂ (U (s e')) (m.B₁ (s e') ∘ₗ D e' ∘ₗ m.B₂ e')
      + LinearMap.trace ℂ (V (t e')) (m.J₃ e' ∘ₗ D e' ∘ₗ m.I (t e')))) _ (fun z => ?_) (h { zeroRep with B₃ := D })
  · rw [Finset.sum_eq_single e (fun b _ hb => by simp only [D]; rw [Pi.single_eq_of_ne hb]; simp) (by simp)] at h1
    simp only [D] at h1
    rw [Pi.single_eq_same] at h1
    rw [← h1, LinearMap.add_comp, LinearMap.sub_comp, map_add, map_sub]
    congr 1
    · congr 1
      exact LinearMap.trace_comp_comm' (m.B₁ (s e) ∘ₗ δ) (m.B₂ e)
    · exact LinearMap.trace_comp_comm' (m.J₃ e ∘ₗ δ) (m.I (t e))
  · unfold Rep.pot Rep.line zeroRep
    simp only [Pi.zero_apply, smul_zero, add_zero, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_sub,
      LinearMap.comp_smul, LinearMap.smul_comp, map_add, map_sub, map_smul, smul_eq_mul]
    rw [Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring

lemma rel_B₂ {m : Rep s t U V W} (h : m.Critical ξ₂ ξ₃ ι) (e : E) :
    m.B₃ e ∘ₗ m.B₁ (t e) - m.B₁ (s e) ∘ₗ m.B₃ e + m.I (s e) ∘ₗ m.J₂ e = 0 := by
  classical
  refine trace_nondeg _ fun δ => ?_
  let D : ∀ e, U (s e) →ₗ[ℂ] U (t e) := Pi.single e δ
  have h1 := deriv_affine (m.pot ξ₂ ξ₃ ι) (∑ e', (LinearMap.trace ℂ (U (t e')) (m.B₁ (t e') ∘ₗ D e' ∘ₗ m.B₃ e')
      - LinearMap.trace ℂ (U (s e')) (m.B₁ (s e') ∘ₗ m.B₃ e' ∘ₗ D e')
      + LinearMap.trace ℂ (V (s e')) (m.J₂ e' ∘ₗ D e' ∘ₗ m.I (s e')))) _ (fun z => ?_) (h { zeroRep with B₂ := D })
  · rw [Finset.sum_eq_single e (fun b _ hb => by simp only [D]; rw [Pi.single_eq_of_ne hb]; simp) (by simp)] at h1
    simp only [D] at h1
    rw [Pi.single_eq_same] at h1
    rw [← h1, LinearMap.add_comp, LinearMap.sub_comp, map_add, map_sub]
    congr 1
    · congr 1
      exact LinearMap.trace_comp_comm' (m.B₁ (t e) ∘ₗ δ) (m.B₃ e)
    · exact LinearMap.trace_comp_comm' (m.J₂ e ∘ₗ δ) (m.I (s e))
  · unfold Rep.pot Rep.line zeroRep
    simp only [Pi.zero_apply, smul_zero, add_zero, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_sub,
      LinearMap.comp_smul, LinearMap.smul_comp, map_add, map_sub, map_smul, smul_eq_mul]
    rw [Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring

omit [Fintype Q] [Fintype E] [∀ i, FiniteDimensional ℂ (U i)] [∀ i, FiniteDimensional ℂ (V i)] in
lemma gen₁_pow (m : Rep s t U V W) (j : Q) (k : ℕ) (v : V j) : (m.B₁ j ^ k) (m.I j v) ∈ m.gen₁ j :=
  Submodule.subset_span ⟨k, v, rfl⟩

omit [Fintype Q] [Fintype E] [∀ i, FiniteDimensional ℂ (U i)] [∀ i, FiniteDimensional ℂ (V i)] in
lemma gen₁_B₁ (m : Rep s t U V W) (j : Q) : ∀ x ∈ m.gen₁ j, m.B₁ j x ∈ m.gen₁ j := by
  have : m.gen₁ j ≤ (m.gen₁ j).comap (m.B₁ j) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, v, rfl⟩
    exact Submodule.subset_span ⟨k + 1, v, by rw [pow_succ']; rfl⟩
  exact fun x hx => this hx

lemma gen_eq {m : Rep s t U V W} (h : m.Critical ξ₂ ξ₃ ι) (j : Q) : m.gen j = m.gen₁ j := by
  have hI : ∀ i v, m.I i v ∈ m.gen₁ i := fun i v => by simpa using gen₁_pow m i 0 v
  refine le_antisymm (gen_le m m.gen₁ (gen₁_B₁ m) ?_ ?_ hI j) ?_
  · intro e x hx
    have : m.gen₁ (s e) ≤ (m.gen₁ (t e)).comap (m.B₂ e) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, v, rfl⟩
      change m.B₂ e _ ∈ m.gen₁ (t e)
      induction k with
      | zero =>
        have := LinearMap.congr_fun (rel_J₂ h e) v
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, sub_eq_zero] at this
        rw [pow_zero, Module.End.one_apply, this]; exact hI _ _
      | succ k ih =>
        have := LinearMap.congr_fun (rel_B₃ h e) ((m.B₁ (s e) ^ k) (m.I (s e) v))
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply] at this
        rw [pow_succ', Module.End.mul_apply]
        rw [sub_add_eq_add_sub, sub_eq_zero] at this
        rw [← this]
        exact Submodule.add_mem _ (gen₁_B₁ m _ _ ih) (hI _ _)
    exact this hx
  · intro e x hx
    have : m.gen₁ (t e) ≤ (m.gen₁ (s e)).comap (m.B₃ e) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, v, rfl⟩
      change m.B₃ e _ ∈ m.gen₁ (s e)
      induction k with
      | zero =>
        have := LinearMap.congr_fun (rel_J₃ h e) v
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, sub_eq_zero] at this
        rw [pow_zero, Module.End.one_apply, this]; exact hI _ _
      | succ k ih =>
        have := LinearMap.congr_fun (rel_B₂ h e) ((m.B₁ (t e) ^ k) (m.I (t e) v))
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply] at this
        rw [pow_succ', Module.End.mul_apply]
        rw [sub_add_eq_add_sub, sub_eq_zero] at this
        rw [eq_sub_of_add_eq this]
        exact Submodule.sub_mem _ (gen₁_B₁ m _ _ ih) (hI _ _)
    exact this hx
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, v, rfl⟩
    induction k with
    | zero => simpa using gen_I m j v
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact (gen_sub m).1 _ _ ih

end

end FramedQuiver

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_29400_c2.main := by
  intro Q E _ _ s t U V W _ _ _ _ _ _ _ _ _ m
  refine ⟨FramedQuiver.semistable_iff m, fun ξ₂ ξ₃ ι h => ⟨FramedQuiver.gen_eq h, ?_⟩⟩
  rw [FramedQuiver.semistable_iff m]
  exact forall_congr' fun j => by rw [FramedQuiver.gen_eq h j]

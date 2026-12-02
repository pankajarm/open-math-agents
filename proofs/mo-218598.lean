import OMAStatements.S_mo_218598
import Mathlib

namespace OMA.W207
open OMA.S_mo_218598

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

noncomputable def sphereIso {m : ℕ} (L : E m ≃ₗᵢ[ℝ] E m) : Sphere m ≃ᵢ Sphere m where
  toFun x := ⟨L x, by simp⟩
  invFun x := ⟨L.symm x, by simp⟩
  left_inv x := by ext1; simp
  right_inv x := by ext1; simp
  isometry_toFun := by
    intro x y
    simp only [Subtype.edist_eq]
    exact L.isometry x y

lemma sphereIso_apply {m : ℕ} (L : E m ≃ₗᵢ[ℝ] E m) (x : Sphere m) :
    ((sphereIso L x : Sphere m) : E m) = L x := rfl

/-- Gram condition: unit vectors with a common inner product `c ≠ 1` for distinct indices. -/
def Equi {m n : ℕ} (v : Fin n → E m) (c : ℝ) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ (∀ i j, i ≠ j → inner ℝ (v i) (v j) = c) ∧ c ≠ 1

lemma equi_sym {m n : ℕ} (v : Fin n → E m) (c : ℝ) (hv : Equi v c)
    (hs : ∀ i, v i ∈ Metric.sphere (0 : E m) 1) :
    IsSymmetricTuple (fun i => (⟨v i, hs i⟩ : Sphere m)) := by
  obtain ⟨hn, hi, hc⟩ := hv
  refine ⟨?_, ?_⟩
  · intro i j hij
    by_contra hne
    have h1 : v i = v j := congrArg Subtype.val hij
    have := hi i j hne
    rw [h1, real_inner_self_eq_norm_sq, hn] at this
    exact hc (by simpa using this.symm)
  · intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact ⟨IsometryEquiv.refl _, fun i => rfl⟩
    | swap_mul f x y hxy ih =>
      obtain ⟨g, hg⟩ := ih
      set L : E m ≃ₗᵢ[ℝ] E m := (ℝ ∙ (v x - v y))ᗮ.reflection
      have hx : L (v x) = v y := Submodule.reflection_sub (by rw [hn, hn])
      have hy : L (v y) = v x := by
        rw [← hx]; exact Submodule.reflection_reflection _ _
      have hz : ∀ z, z ≠ x → z ≠ y → L (v z) = v z := by
        intro z hzx hzy
        apply Submodule.reflection_mem_subspace_eq_self
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
          hi x z (Ne.symm hzx), hi y z (Ne.symm hzy), sub_self]
      refine ⟨g.trans (sphereIso L), fun i => ?_⟩
      apply Subtype.ext
      simp only [IsometryEquiv.trans_apply, hg i, sphereIso_apply, Equiv.Perm.mul_apply]
      by_cases h1 : f i = x
      · rw [h1, Equiv.swap_apply_left, hx]
      · by_cases h2 : f i = y
        · rw [h2, Equiv.swap_apply_right, hy]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hz _ h1 h2]

lemma equi_card {m n : ℕ} (v : Fin (n + 1) → E m) (c : ℝ) (hv : Equi v c) : n ≤ m + 1 := by
  obtain ⟨hn, hi, hc⟩ := hv
  set w : Fin n → E m := fun i => v i.succ - v 0
  have gram : ∀ i j, inner ℝ (w i) (w j) = (1 - c) * (if i = j then 2 else 1) := by
    intro i j
    simp only [w, inner_sub_left, inner_sub_right]
    rw [hi i.succ 0 (Fin.succ_ne_zero i), hi 0 j.succ (Fin.succ_ne_zero j).symm,
      real_inner_self_eq_norm_sq, hn]
    by_cases h : i = j
    · subst h
      rw [real_inner_self_eq_norm_sq, hn]; simp; ring
    · rw [hi i.succ j.succ (fun e => h (Fin.succ_injective _ e))]; simp [h]
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hc' : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    have key : ∀ j, g j = -∑ i, g i := by
      intro j
      have h0 := congrArg (fun z => inner ℝ z (w j)) hg
      simp only [sum_inner, real_inner_smul_left, gram, inner_zero_left] at h0
      have : ∑ i, g i * ((1 - c) * (if i = j then 2 else 1)) = (1 - c) * (∑ i, g i + g j) := by
        have e : ∀ i, g i * ((1 - c) * (if i = j then (2 : ℝ) else 1))
            = (1 - c) * g i + (1 - c) * (if i = j then g i else 0) := by
          intro i; split_ifs <;> ring
        simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        ring
      rw [this] at h0
      have := (mul_eq_zero.mp h0).resolve_left hc'
      linarith
    have hS : ∑ i, g i = 0 := by
      have h1 : ∑ j, g j = ∑ j : Fin n, (-∑ i, g i) := Finset.sum_congr rfl (fun j _ => key j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have : ((n : ℝ) + 1) * ∑ i, g i = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    intro i
    rw [key i, hS, neg_zero]
  have := hli.fintype_card_le_finrank
  simpa [finrank_euclideanSpace] using this

lemma perm_exists {n : ℕ} (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin n), σ i = k ∧ σ j = l := by
  set j' := Equiv.swap i k j
  have hj' : k ≠ j' := by
    intro h
    have : Equiv.swap i k i = Equiv.swap i k j := by rw [Equiv.swap_apply_left]; exact h
    exact hij ((Equiv.swap i k).injective this)
  refine ⟨Equiv.swap j' l * Equiv.swap i k, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hj' hkl
  · simp only [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left _ _

lemma upper {m n : ℕ} (p : Fin n → Sphere m) (hp : IsSymmetricTuple p) : n ≤ m + 2 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · omega
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set v : Fin (n' + 1) → E m := fun i => (p i : E m)
  have hn : ∀ i, ‖v i‖ = 1 := fun i => mem_sphere_zero_iff_norm.mp (p i).2
  set a : Fin (n' + 1) := 0
  set b : Fin (n' + 1) := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hd : ∀ i j, i ≠ j → ‖v i - v j‖ = ‖v a - v b‖ := by
    intro i j hij
    obtain ⟨σ, h1, h2⟩ := perm_exists a b i j hab hij
    obtain ⟨f, hf⟩ := hp.2 σ
    have := f.dist_eq (p a) (p b)
    rw [hf a, hf b, h1, h2] at this
    simpa [Subtype.dist_eq, dist_eq_norm] using this
  have hin : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = inner ℝ (v a) (v b) := by
    intro i j hij
    have e1 := norm_sub_sq_real (v i) (v j)
    have e2 := norm_sub_sq_real (v a) (v b)
    rw [hd i j hij, hn, hn] at e1
    rw [hn, hn] at e2
    linarith
  have hc : inner ℝ (v a) (v b) ≠ 1 := by
    intro h1
    have e2 := norm_sub_sq_real (v a) (v b)
    rw [hn, hn, h1] at e2
    have : v a - v b = 0 := by
      have : ‖v a - v b‖ = 0 := by nlinarith [norm_nonneg (v a - v b)]
      exact norm_eq_zero.mp this
    exact hab (hp.1 (Subtype.ext (sub_eq_zero.mp this)))
  have := equi_card v _ ⟨hn, hin, hc⟩
  omega

lemma q_inner (m : ℕ) (t : ℝ) (i j : Fin (m + 2)) :
    inner ℝ (WithLp.toLp 2 (fun k : Fin (m + 2) => (if k = i then (1 : ℝ) else 0) - t))
      (WithLp.toLp 2 (fun k : Fin (m + 2) => (if k = j then (1 : ℝ) else 0) - t))
      = (if i = j then 1 else 0) - 2 * t + (m + 2) * t ^ 2 := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  have e : ∀ k : Fin (m + 2), ((if k = j then (1 : ℝ) else 0) - t) * ((if k = i then (1 : ℝ) else 0) - t)
      = (if k = j then (if j = i then 1 else 0) else 0) - t * (if k = j then 1 else 0)
        - t * (if k = i then 1 else 0) + t ^ 2 := by
    intro k
    by_cases h1 : k = j <;> by_cases h2 : k = i <;> subst_vars <;> simp_all <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h, Ne.symm h]; ring

lemma exists_equi (m : ℕ) : ∃ (v : Fin (m + 2) → E m) (c : ℝ), Equi v c := by
  set F := EuclideanSpace ℝ (Fin (m + 2))
  set one : F := WithLp.toLp 2 (fun _ => (1 : ℝ))
  set H : Submodule ℝ F := (ℝ ∙ one)ᗮ
  have hone : one ≠ 0 := by
    intro h
    have := congrArg (fun z : F => z 0) h
    simp [one] at this
  have : Fact (Module.finrank ℝ F = (m + 1) + 1) := ⟨by simp [F]⟩
  have hH : Module.finrank ℝ H = m + 1 := Submodule.finrank_orthogonal_span_singleton hone
  let φ : H ≃ₗᵢ[ℝ] E m :=
    (stdOrthonormalBasis ℝ H).repr.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hH))
  set t : ℝ := 1 / ((m : ℝ) + 2)
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have htm : ((m : ℝ) + 2) * t = 1 := by
    simp only [t]; field_simp
  let q : Fin (m + 2) → F := fun i => WithLp.toLp 2 (fun k => (if k = i then (1 : ℝ) else 0) - t)
  have hq : ∀ i, q i ∈ H := by
    intro i
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, star_trivial, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  have hqq : ∀ i j, inner ℝ (q i) (q j) = (if i = j then 1 else 0) - t := by
    intro i j
    rw [q_inner]
    have : ((m : ℝ) + 2) * t ^ 2 = t := by rw [pow_two, ← mul_assoc, htm, one_mul]
    rw [this]; ring
  set r : ℝ := Real.sqrt (1 - t)
  have hr : r ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hr0 : r ≠ 0 := by
    intro h; rw [h] at hr; linarith
  let v : Fin (m + 2) → E m := fun i => r⁻¹ • φ ⟨q i, hq i⟩
  have hvv : ∀ i j, inner ℝ (v i) (v j) = ((if i = j then 1 else 0) - t) / (1 - t) := by
    intro i j
    simp only [v, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map,
      Submodule.coe_inner, hqq]
    rw [← hr]; field_simp
  refine ⟨v, -t / (1 - t), ?_, ?_, ?_⟩
  · intro i
    have h1 := hvv i i
    rw [if_pos rfl, div_self (by linarith), real_inner_self_eq_norm_sq] at h1
    have h2 : ‖v i‖ = 1 ∨ ‖v i‖ = -1 := by
      have : (‖v i‖ - 1) * (‖v i‖ + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases h2 with h | h
    · exact h
    · linarith [norm_nonneg (v i)]
  · intro i j hij
    rw [hvv, if_neg hij, zero_sub]
  · intro h
    rw [div_eq_one_iff_eq (by linarith)] at h
    linarith

end OMA.W207

theorem OMA.solution : type_of% @OMA.S_mo_218598.main := by
  intro m
  refine ⟨?_, ?_⟩
  · obtain ⟨v, c, hv⟩ := OMA.W207.exists_equi m
    have hs : ∀ i, v i ∈ Metric.sphere (0 : OMA.W207.E m) 1 :=
      fun i => mem_sphere_zero_iff_norm.mpr (hv.1 i)
    exact ⟨_, OMA.W207.equi_sym v c hv hs⟩
  · rintro n ⟨p, hp⟩
    exact OMA.W207.upper p hp

import OMAStatements.S_arxiv_2308_04015_c2
import Mathlib

namespace PfHur
open Polynomial OMA.S_arxiv_2308_04015_c2

lemma sum_form {ι : Type*} (S : Finset ι) (e : ι → ℕ) (h : ∀ s ∈ S, e s = 1 ∨ e s = 2) (k : ℚ) :
    C k * ∑ s ∈ S, (X : ℚ[X]) ^ e s =
      C (k * (S.filter (fun s => e s = 1)).card) * X + C (k * (S.filter (fun s => e s = 2)).card) * X ^ 2 := by
  classical
  have h2 : S.filter (fun s => ¬ e s = 1) = S.filter (fun s => e s = 2) := by
    apply Finset.filter_congr
    intro s hs
    have := h s hs
    omega
  have e1 : ∑ s ∈ S.filter (fun s => e s = 1), (X : ℚ[X]) ^ e s = ∑ s ∈ S.filter (fun s => e s = 1), X :=
    Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.1 hs).2, pow_one])
  have e2 : ∑ s ∈ S.filter (fun s => e s = 2), (X : ℚ[X]) ^ e s = ∑ s ∈ S.filter (fun s => e s = 2), X ^ 2 :=
    Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.1 hs).2])
  rw [← Finset.sum_filter_add_sum_filter_not S (fun s => e s = 1), h2, e1, e2]
  simp [mul_add, mul_assoc]

lemma rr (a b : ℚ) (h : C a * X + C b * X ^ 2 ≠ (0 : ℚ[X])) : RealRooted (C a * X + C b * X ^ 2) := by
  intro z hz
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_X, Polynomial.map_pow, eval_add, eval_mul,
    eval_C, eval_X, eval_pow] at hz
  have hz' : z * ((a : ℂ) + b * z) = 0 := by
    simp only [eq_ratCast] at hz
    linear_combination hz
  rcases mul_eq_zero.1 hz' with h0 | h0
  · simp [h0]
  · by_cases hb : b = 0
    · subst hb
      have : a = 0 := by
        have : (a : ℂ) = 0 := by simpa using h0
        exact_mod_cast this
      subst this
      simp at h
    · have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
      have : z = ((-a / b : ℚ) : ℂ) := by
        push_cast
        field_simp
        linear_combination h0
      rw [this]
      exact Complex.ratCast_im _

lemma card_pos {d : ℕ} (hd : 0 < d) (s : Equiv.Perm (Fin d)) : 1 ≤ (allCycleLengths s).card := by
  unfold allCycleLengths
  rw [Multiset.card_add, Multiset.card_replicate]
  by_cases h : s.cycleType = 0
  · rw [h]; simp; omega
  · have := Multiset.card_pos.2 h
    omega

lemma edge_pos {n : ℕ} (μ : Fin n → ℕ) (hn : 1 ≤ n) (h : ∀ i, 1 ≤ μ i) : 0 < edgeCount μ := by
  unfold edgeCount
  exact Finset.sum_pos (fun i _ => h i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

lemma edge_inc {n : ℕ} (μ : Fin n → ℕ) (i : Fin n) : edgeCount (inc μ i) = edgeCount μ + 1 := by
  simp [edgeCount, inc, Finset.sum_add_distrib]

lemma hur {n : ℕ} (g : ℕ) (μ : Fin n → ℕ) (σ : Equiv.Perm (Fin (edgeCount μ))) (hd : edgeCount μ ≤ 3)
    (h : hurwitz g μ σ ≠ 0) : RealRooted (hurwitz g μ σ) := by
  classical
  by_cases hr : edgeCount μ + 2 * g + n - 2 = 0
  · have hE : IsEmpty (Fin (edgeCount μ + 2 * g + n - 2)) := by rw [hr]; infer_instance
    have : ∃ c : ℚ, hurwitz g μ σ = C c := by
      unfold hurwitz
      simp only [Finset.univ_eq_empty, Finset.image_empty, Finset.card_empty, pow_zero, Finset.sum_const]
      exact ⟨_, by rw [nsmul_eq_mul, mul_one, ← C_eq_natCast, ← C_mul]⟩
    obtain ⟨c, hc⟩ := this
    rw [hc] at h ⊢
    intro z hz
    simp at hz
    simp [hz] at h
  · have : ∃ a b : ℚ, hurwitz g μ σ = C a * X + C b * X ^ 2 := by
      unfold hurwitz
      refine ⟨_, _, sum_form _ _ ?_ _⟩
      intro ab hab
      have h1 := (Finset.mem_filter.1 hab).2.1
      have hpos : 0 < (Finset.univ.image (fun i => (ab i).2)).card :=
        Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hr⟩)⟩
      have hle : (Finset.univ.image (fun i => (ab i).2)).card ≤ 2 := by
        have hsub : (Finset.univ.image (fun i => (ab i).2)).image (fun x => x.val) ⊆ Finset.Icc 1 2 := by
          intro x hx
          simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and] at hx
          obtain ⟨i, rfl⟩ := hx
          have := h1 i
          rw [Fin.lt_def] at this
          have := (ab i).2.isLt
          rw [Finset.mem_Icc]
          omega
        have := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective] at this
        simpa using this
      omega
    obtain ⟨a, b, hab⟩ := this
    rw [hab] at h ⊢
    exact rr a b h

lemma ccl_conj {d : ℕ} (σ b : Equiv.Perm (Fin d)) : allCycleLengths (σ⁻¹ * b * σ) = allCycleLengths b := by
  have : (σ⁻¹ * b * σ).cycleType = b.cycleType := by
    have := Equiv.Perm.cycleType_conj (σ := b) (τ := σ⁻¹)
    simpa using this
  simp [allCycleLengths, this]

lemma trans_flip {d : ℕ} (σ b : Equiv.Perm (Fin d))
    (h : Transitive ({b, b⁻¹ * σ} : Set (Equiv.Perm (Fin d)))) :
    Transitive ({b⁻¹ * σ, (b⁻¹ * σ)⁻¹ * σ} : Set (Equiv.Perm (Fin d))) := by
  intro x y
  obtain ⟨p, hp, hxy⟩ := h x y
  refine ⟨p, ?_, hxy⟩
  refine (Subgroup.closure_le _).2 ?_ hp
  set K := Subgroup.closure ({b⁻¹ * σ, (b⁻¹ * σ)⁻¹ * σ} : Set (Equiv.Perm (Fin d)))
  have h1 : b⁻¹ * σ ∈ K := Subgroup.subset_closure (by simp)
  have h2 : (b⁻¹ * σ)⁻¹ * σ ∈ K := Subgroup.subset_closure (by simp)
  have h3 : σ ∈ K := by
    have := K.mul_mem h1 h2
    rwa [mul_inv_cancel_left] at this
  have h4 : b ∈ K := by
    have := K.mul_mem h3 (K.inv_mem h1)
    have e : σ * (b⁻¹ * σ)⁻¹ = b := by group
    rwa [e] at this
  intro q hq
  rcases hq with rfl | rfl
  · exact h4
  · exact h1

open Classical in
noncomputable def rot {d : ℕ} (σ : Equiv.Perm (Fin d)) (n g : ℕ) : Finset (Equiv.Perm (Fin d)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin d))).filter
      (fun b => Transitive ({b, b⁻¹ * σ} : Set (Equiv.Perm (Fin d))) ∧
        (allCycleLengths b).card + (allCycleLengths (b⁻¹ * σ)).card + n + 2 * g = d + 2)

lemma mem_rot {d : ℕ} (σ b : Equiv.Perm (Fin d)) (n g : ℕ) : b ∈ rot σ n g ↔
    Transitive ({b, b⁻¹ * σ} : Set (Equiv.Perm (Fin d))) ∧
        (allCycleLengths b).card + (allCycleLengths (b⁻¹ * σ)).card + n + 2 * g = d + 2 := by
  simp [rot]

lemma flip_mem {d : ℕ} {σ b : Equiv.Perm (Fin d)} {n g : ℕ} (h : b ∈ rot σ n g) : b⁻¹ * σ ∈ rot σ n g := by
  rw [mem_rot] at h ⊢
  refine ⟨trans_flip σ b h.1, ?_⟩
  have e : (b⁻¹ * σ)⁻¹ * σ = σ⁻¹ * b * σ := by group
  rw [e, ccl_conj]
  omega

lemma flip_card {d : ℕ} (σ : Equiv.Perm (Fin d)) (n g i j : ℕ) (h : i + j + n + 2 * g = d + 2) :
    ((rot σ n g).filter (fun b => (allCycleLengths b).card = i)).card ≤
    ((rot σ n g).filter (fun b => (allCycleLengths b).card = j)).card := by
  apply Finset.card_le_card_of_injOn (fun b => b⁻¹ * σ)
  · intro b hb
    have hb := Finset.mem_filter.1 hb
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨flip_mem hb.1, ?_⟩)
    have := ((mem_rot _ _ _ _).1 hb.1).2
    have := hb.2
    change (allCycleLengths (b⁻¹ * σ)).card = j
    omega
  · intro b _ c _ hbc
    simpa using hbc

lemma dess_form {n : ℕ} (g : ℕ) (μ : Fin n → ℕ) (σ : Equiv.Perm (Fin (edgeCount μ))) (h0 : 0 < edgeCount μ)
    (hd : edgeCount μ ≤ 2 * g + n + 1) : ∃ k : ℚ, dessin g μ σ =
      C (k * ((rot σ n g).filter (fun s => (allCycleLengths s).card = 1)).card) * X +
      C (k * ((rot σ n g).filter (fun s => (allCycleLengths s).card = 2)).card) * X ^ 2 := by
  refine ⟨_, sum_form (rot σ n g) _ ?_ _⟩
  intro b hb
  have := ((mem_rot _ _ _ _).1 hb).2
  have := card_pos h0 b
  have := card_pos h0 (b⁻¹ * σ)
  omega

lemma inter (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Interlaces (C a * X) (C b * X + C b * X ^ 2) := by
  have hQ : (C b * X + C b * X ^ 2 : ℚ[X]) = C b * (X * (X + C 1)) := by simp; ring
  have hm : (X * (X + C 1) : ℚ[X]).Monic := monic_X.mul (monic_X_add_C 1)
  refine ⟨1, fun _ => 0, ![-1, 0], by simpa using ha, ?_, ?_, ?_, ?_⟩
  · rw [hQ]
    exact mul_ne_zero (by simpa using hb) hm.ne_zero
  · simp
  · rw [hQ, leadingCoeff_mul, hm.leadingCoeff]
    simp [Fin.prod_univ_succ, -mul_eq_mul_left_iff]
    ring
  · intro i
    fin_cases i
    simp

end PfHur

open OMA.S_arxiv_2308_04015_c2 PfHur Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_04015_c2.main := by
  intro g n μ hn hμ σ _
  have h0 := edge_pos μ hn hμ
  refine ⟨hur g μ σ, ?_, ?_⟩
  · intro hd h
    obtain ⟨k, hk⟩ := dess_form g μ σ h0 hd
    rw [hk] at h ⊢
    exact rr _ _ h
  · intro hd i τ _ hP hQ
    have hi := edge_inc μ i
    obtain ⟨k, hk⟩ := dess_form g μ σ h0 (by omega)
    obtain ⟨l, hl⟩ := dess_form g (inc μ i) τ (by omega) (by omega)
    have e0 : ((rot σ n g).filter (fun s => (allCycleLengths s).card = 2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb
      have := ((mem_rot _ _ _ _).1 hb).2
      have := card_pos h0 (b⁻¹ * σ)
      omega
    have e1 := le_antisymm (flip_card τ n g 1 2 (by omega)) (flip_card τ n g 2 1 (by omega))
    rw [e0] at hk
    rw [e1] at hl
    simp only [Nat.cast_zero, mul_zero, C_0, zero_mul, add_zero] at hk
    rw [hk] at hP ⊢
    rw [hl] at hQ ⊢
    apply inter
    · rintro h; rw [h] at hP; simp at hP
    · rintro h; rw [h] at hQ; simp at hQ

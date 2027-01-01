import OMAStatements.S_mo_160865_c2
import Mathlib

namespace P160865

private lemma koszul {A : Type} [CommRing A] : ∀ (r : ℕ) (g : Fin r → A),
    (∀ i : Fin r, ∀ x : A, g i * x ∈ Ideal.span (g '' {j | j < i}) →
      x ∈ Ideal.span (g '' {j | j < i})) →
    ∀ a : Fin r → A, ∑ i, a i * g i = 0 →
      ∃ c : Fin r → Fin r → A, (∀ i, c i i = 0) ∧ (∀ i j, c i j = -c j i) ∧
        ∀ i, a i = ∑ j, c i j * g j := by
  intro r
  induction r with
  | zero => intro g _ a _; exact ⟨fun _ _ => 0, fun i => rfl, by simp, fun i => i.elim0⟩
  | succ n ih =>
    intro g hg a ha
    have himg : ∀ i : Fin (n+1), g '' {j | j < i} = g '' {j | j < i} := fun _ => rfl
    have hlast : g '' {j | j < Fin.last n} = Set.range (fun i : Fin n => g i.castSucc) := by
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j.castLT hj, by simp⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.castSucc, Fin.castSucc_lt_last j, rfl⟩
    have hcast : ∀ i : Fin n, g '' {j | j < i.castSucc}
        = (fun i : Fin n => g i.castSucc) '' {j | j < i} := by
      intro i
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hj' : j.val < n := lt_trans hj i.2
        exact ⟨j.castLT hj', hj, by simp⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j.castSucc, hj, rfl⟩
    rw [Fin.sum_univ_castSucc] at ha
    have h1 : a (Fin.last n) ∈ Ideal.span (g '' {j | j < Fin.last n}) := by
      apply hg
      have : g (Fin.last n) * a (Fin.last n) = -∑ i : Fin n, a i.castSucc * g i.castSucc := by
        linear_combination ha
      rw [this, hlast]
      exact neg_mem (Ideal.sum_mem _ fun i _ =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    rw [hlast, Ideal.mem_span_range_iff_exists_fun] at h1
    obtain ⟨d, hd⟩ := h1
    obtain ⟨c, hc0, hc1, hc2⟩ := ih (fun i => g i.castSucc)
      (fun i x hx => by rw [← hcast] at hx ⊢; exact hg _ x hx)
      (fun i => a i.castSucc + d i * g (Fin.last n)) (by
        have : ∑ i : Fin n, (a i.castSucc + d i * g (Fin.last n)) * g i.castSucc
            = ∑ i : Fin n, a i.castSucc * g i.castSucc
              + (∑ i, d i * g i.castSucc) * g (Fin.last n) := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, hd]; exact ha)
    refine ⟨fun i j => Fin.lastCases (Fin.lastCases 0 (fun j => d j) j)
      (fun i => Fin.lastCases (-d i) (fun j => c i j) j) i, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [hc0]
    · intro i j
      induction i using Fin.lastCases with
      | last => induction j using Fin.lastCases with
        | last => simp
        | cast j => simp
      | cast i => induction j using Fin.lastCases with
        | last => simp
        | cast j => simpa using hc1 i j
    · intro i
      rw [Fin.sum_univ_castSucc]
      induction i using Fin.lastCases with
      | last => simp [hd]
      | cast i =>
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        rw [← hc2 i]; ring

private lemma reg {A : Type} [CommRing A] (r : ℕ) (g : Fin r → A)
    (h : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn g)) (i : Fin r) (x : A)
    (hx : g i * x ∈ Ideal.span (g '' {j | j < i})) : x ∈ Ideal.span (g '' {j | j < i}) := by
  have h1 := h.regular_mod_prev i.1 (by simp)
  have e : (Ideal.ofList ((List.ofFn g).take i.1) • (⊤ : Submodule A A))
      = Ideal.span (g '' {j | j < i}) := by
    rw [smul_eq_mul, Ideal.mul_top]
    unfold Ideal.ofList
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_take_iff_getElem, List.length_ofFn,
      List.getElem_ofFn]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, by omega⟩, by show j < i.1; omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.1, by have : j.1 < i.1 := hj; omega, rfl⟩
  rw [isSMulRegular_iff_right_eq_zero_of_smul] at h1
  have h2 := h1 (Submodule.Quotient.mk x) (by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, e]
    simpa using hx)
  rw [Submodule.Quotient.mk_eq_zero, e] at h2
  exact h2

end P160865

theorem OMA.solution : type_of% @OMA.S_mo_160865_c2.main := by
  intro B _ J r f hreg
  have h1 : ∀ a : Fin r → B, ∑ i, a i * f i ∈ J →
        ∃ c : Fin r → Fin r → B, (∀ i, c i i = 0) ∧ (∀ i j, c i j = -c j i) ∧
          ∀ i, a i - ∑ j, c i j * f j ∈ J := by
    intro a ha
    have hreg' : RingTheory.Sequence.IsWeaklyRegular (B ⧸ J)
        (List.ofFn fun i => Ideal.Quotient.mk J (f i)) := hreg
    obtain ⟨c, hc0, hc1, hc2⟩ := P160865.koszul r (fun i => Ideal.Quotient.mk J (f i))
      (P160865.reg r _ hreg') (fun i => Ideal.Quotient.mk J (a i)) (by
        rw [← Ideal.Quotient.eq_zero_iff_mem] at ha
        simpa using ha)
    choose l hl using fun i j => Ideal.Quotient.mk_surjective (I := J) (c i j)
    refine ⟨fun i j => if i < j then l i j else if j < i then -l j i else 0, ?_, ?_, ?_⟩
    · intro i; simp
    · intro i j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.not_gt]
      · subst h; simp
      · simp [h, h.not_gt]
    · intro i
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, hc2 i, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      rcases lt_trichotomy i j with h | h | h
      · simp [h, hl]
      · subst h; simp [hc0]
      · simp [h, h.not_gt, hl, hc1 i j]
  refine ⟨h1, ?_, ?_⟩
  · apply le_antisymm
    · rintro x ⟨hxJ, hx⟩
      obtain ⟨a, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hx
      obtain ⟨c, hc0, hc1, hc2⟩ := h1 a hxJ
      have hz : ∑ i, (∑ j, c i j * f j) * f i = 0 := by
        have e1 : ∑ i, (∑ j, c i j * f j) * f i = ∑ i, ∑ j, c i j * (f j * f i) :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [e1, ← Finset.sum_product']
        refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · rintro ⟨i, j⟩ _
          simp only
          rw [hc1 i j]; ring
        · rintro ⟨i, j⟩ _ hne heq
          have : j = i := (Prod.ext_iff.1 heq).1
          subst this
          simp [hc0] at hne
        · simp
        · simp
      have : ∑ i, a i * f i = ∑ i, (a i - ∑ j, c i j * f j) * f i := by
        simp only [sub_mul, Finset.sum_sub_distrib, hz, sub_zero]
      rw [this]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hc2 i) (Ideal.subset_span ⟨i, rfl⟩)
    · exact Ideal.mul_le_inf
  · rintro ⟨n, hn⟩ I hf hmap hflat
    have hS : Ideal.span (Set.range f) ≤ I := by
      rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hf i
    have hstep : I ≤ Ideal.span (Set.range f) ⊔ J * I := by
      intro x hx
      have hx' : Ideal.Quotient.mk J x ∈ (Ideal.span (Set.range f)).map (Ideal.Quotient.mk J) := by
        rw [← hmap]; exact Ideal.mem_map_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx'
      have hd : x - y ∈ J := (Ideal.Quotient.eq.1 hyx.symm)
      have := hflat ⟨I.sub_mem hx (hS hy), hd⟩
      have e : x = y + (x - y) := by ring
      rw [e]
      exact Submodule.add_mem_sup hy this
    have hit : ∀ k : ℕ, I ≤ Ideal.span (Set.range f) ⊔ J ^ k * I := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        refine ih.trans (sup_le le_sup_left ?_)
        calc J ^ k * I ≤ J ^ k * (Ideal.span (Set.range f) ⊔ J * I) := Ideal.mul_mono_right hstep
          _ = J ^ k * Ideal.span (Set.range f) ⊔ J ^ (k+1) * I := by
            rw [Ideal.mul_sup, ← mul_assoc, pow_succ]
          _ ≤ _ := sup_le_sup_right Ideal.mul_le_right _
    refine le_antisymm ?_ hS
    have := hit n
    rw [hn] at this
    simpa using this

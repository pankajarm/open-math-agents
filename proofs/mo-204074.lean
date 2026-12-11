import OMAStatements.S_mo_204074
import Mathlib

namespace OMA.P235_204074
open OMA.S_mo_204074 Matrix

noncomputable def KS (k : ℕ) (K : Set (Fin k → ℝ)) : ℕ → Set (Fin k → ℝ)
  | 0 => K
  | j + 1 => if h : j < k then {x | x ∈ KS k K j ∧ ∀ y ∈ KS k K j, x ⟨j, h⟩ ≤ y ⟨j, h⟩}
      else KS k K j

theorem KS_succ_sub (k : ℕ) (K : Set (Fin k → ℝ)) (j : ℕ) : KS k K (j + 1) ⊆ KS k K j := by
  intro x hx
  simp only [KS] at hx
  split_ifs at hx with h
  · exact hx.1
  · exact hx

theorem KS_sub (k : ℕ) (K : Set (Fin k → ℝ)) (j : ℕ) : KS k K j ⊆ K := by
  induction j with
  | zero => exact fun x hx => hx
  | succ j ih => exact (KS_succ_sub k K j).trans ih

theorem KS_good (k : ℕ) (K : Set (Fin k → ℝ)) (hK : IsCompact K) (hne : K.Nonempty) (j : ℕ) :
    IsCompact (KS k K j) ∧ (KS k K j).Nonempty := by
  induction j with
  | zero => exact ⟨hK, hne⟩
  | succ j ih =>
    simp only [KS]
    split_ifs with h
    · have hcl : IsClosed {x : Fin k → ℝ | ∀ y ∈ KS k K j, x ⟨j, h⟩ ≤ y ⟨j, h⟩} := by
        simp only [Set.ofPred_forall]
        exact isClosed_biInter fun y _ => isClosed_le (continuous_apply _) continuous_const
      refine ⟨ih.1.inter_right hcl, ?_⟩
      obtain ⟨x, hx, hmin⟩ := ih.1.exists_isMinOn ih.2
        (continuous_apply (⟨j, h⟩ : Fin k)).continuousOn
      exact ⟨x, hx, fun y hy => hmin hy⟩
    · exact ih

theorem KS_mem (k : ℕ) (K : Set (Fin k → ℝ)) (j : ℕ) (x y : Fin k → ℝ) (hx : x ∈ KS k K j)
    (hy : y ∈ K) (hxy : ∀ l : Fin k, l.val < j → y l = x l) : y ∈ KS k K j := by
  induction j with
  | zero => exact hy
  | succ j ih =>
    have hx' := KS_succ_sub k K j hx
    have hyj := ih hx' (fun l hl => hxy l (by omega))
    simp only [KS] at hx ⊢
    split_ifs at hx ⊢ with h
    · refine ⟨hyj, fun z hz => ?_⟩
      rw [hxy ⟨j, h⟩ (by simp)]
      exact hx.2 z hz
    · exact hyj

theorem KS_min (k : ℕ) (K : Set (Fin k → ℝ)) (j : ℕ) (x y : Fin k → ℝ) (hx : x ∈ KS k K j)
    (hy : y ∈ K) (i : Fin k) (hi : i.val < j) (hxy : ∀ l : Fin k, l < i → y l = x l) :
    x i ≤ y i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hx' := KS_succ_sub k K j hx
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact ih hx' h
    · have hyj : y ∈ KS k K j := KS_mem k K j x y hx' hy (fun l hl => hxy l (by
        rw [Fin.lt_def]; omega))
      simp only [KS] at hx
      have hjk : j < k := h ▸ i.isLt
      rw [dif_pos hjk] at hx
      have := hx.2 y hyj
      have hi' : i = ⟨j, hjk⟩ := Fin.ext h
      subst hi'
      exact this

theorem lex_min (k : ℕ) (K : Set (Fin k → ℝ)) (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, ¬ toLex y < toLex x := by
  obtain ⟨x, hx⟩ := (KS_good k K hK hne k).2
  refine ⟨x, KS_sub k K k hx, fun y hy => ?_⟩
  rintro ⟨i, hi1, hi2⟩
  have := KS_min k K k x y hx hy i i.isLt (fun l hl => hi1 l hl)
  exact absurd hi2 (not_lt.2 this)



theorem adm_one (d : ℕ) (proper : Bool) : Admissible proper (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨one_mem _, fun _ => det_one⟩

theorem adm_mul {d : ℕ} {proper : Bool} {Q R : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Admissible proper Q) (hR : Admissible proper R) : Admissible proper (R * Q) :=
  ⟨mul_mem hR.1 hQ.1, fun h => by rw [det_mul, hR.2 h, hQ.2 h, one_mul]⟩

theorem adm_tr {d : ℕ} {proper : Bool} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Admissible proper Q) : Admissible proper Qᵀ := by
  refine ⟨?_, fun h => by rw [det_transpose, hQ.2 h]⟩
  rw [mem_orthogonalGroup_iff, transpose_transpose, ← mem_orthogonalGroup_iff']
  exact hQ.1

theorem eqv_refl {n d : ℕ} (proper : Bool) (A : Config n d) : Equivalent proper A A :=
  ⟨1, 1, adm_one d proper, fun i => by simp⟩

theorem eqv_symm {n d : ℕ} {proper : Bool} {A B : Config n d} (h : Equivalent proper A B) :
    Equivalent proper B A := by
  obtain ⟨Q, p, hQ, hB⟩ := h
  refine ⟨Qᵀ, p⁻¹, adm_tr hQ, fun i => ?_⟩
  rw [hB, mulVec_mulVec, (mem_orthogonalGroup_iff' _ _).1 hQ.1]
  simp

theorem eqv_trans {n d : ℕ} {proper : Bool} {A B C : Config n d} (h1 : Equivalent proper A B)
    (h2 : Equivalent proper B C) : Equivalent proper A C := by
  obtain ⟨Q, p, hQ, hB⟩ := h1
  obtain ⟨R, q, hR, hC⟩ := h2
  refine ⟨R * Q, p * q, adm_mul hQ hR, fun i => ?_⟩
  rw [hC, hB, mulVec_mulVec]
  rfl

theorem adm_compact (d : ℕ) (proper : Bool) :
    IsCompact {Q : Matrix (Fin d) (Fin d) ℝ | Admissible proper Q} := by
  have hsub : {Q : Matrix (Fin d) (Fin d) ℝ | Admissible proper Q} ⊆
      (Set.Icc (-1 : ℝ) 1).matrix := by
    intro Q hQ i j
    have h1 := congrFun (congrFun ((mem_orthogonalGroup_iff' _ _).1 hQ.1) j) j
    simp only [mul_apply, transpose_apply, one_apply_eq] at h1
    have h2 : Q i j * Q i j ≤ 1 := by
      rw [← h1]
      exact Finset.single_le_sum (f := fun l => Q l j * Q l j)
        (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
    constructor <;> nlinarith
  refine (isCompact_Icc.matrix).of_isClosed_subset ?_ hsub
  have hc1 : IsClosed {Q : Matrix (Fin d) (Fin d) ℝ | Qᵀ * Q = 1} :=
    isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  have hc2 : IsClosed {Q : Matrix (Fin d) (Fin d) ℝ | proper = true → Q.det = 1} := by
    cases proper
    · simp
    · simpa using isClosed_eq (continuous_id.matrix_det) continuous_const
  have : {Q : Matrix (Fin d) (Fin d) ℝ | Admissible proper Q} =
      {Q | Qᵀ * Q = 1} ∩ {Q | proper = true → Q.det = 1} := by
    ext Q
    simp [Admissible, mem_orthogonalGroup_iff']
  rw [this]
  exact hc1.inter hc2

theorem orbit_compact {n d : ℕ} (proper : Bool) (A : Config n d) :
    IsCompact {B | Equivalent proper A B} := by
  have : {B | Equivalent proper A B} = ⋃ p : Equiv.Perm (Fin n),
      (fun Q : Matrix (Fin d) (Fin d) ℝ => fun i => Q *ᵥ A (p i)) ''
        {Q | Admissible proper Q} := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Equivalent]
    constructor
    · rintro ⟨Q, p, hQ, hB⟩
      exact ⟨p, Q, hQ, funext fun i => (hB i).symm⟩
    · rintro ⟨p, Q, hQ, rfl⟩
      exact ⟨Q, p, hQ, fun i => rfl⟩
  rw [this]
  exact isCompact_iUnion fun p => (adm_compact d proper).image
    (continuous_pi fun i => continuous_id.matrix_mulVec continuous_const)

theorem coord_cont (n d : ℕ) : Continuous (coordinates : Config n d → Fin (n * d) → ℝ) :=
  continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _)

theorem orbit_min {n d : ℕ} (proper : Bool) (A : Config n d) :
    ∃ x ∈ {B | Equivalent proper A B}, ∀ y ∈ {B | Equivalent proper A B}, ¬ Earlier y x := by
  obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := lex_min (n * d) (coordinates '' {B | Equivalent proper A B})
    ((orbit_compact proper A).image (coord_cont n d)) ⟨coordinates A, A, eqv_refl proper A, rfl⟩
  exact ⟨x, hx, fun y hy => hz _ ⟨y, hy, rfl⟩⟩

noncomputable def lexMinSet {n d : ℕ} (S : Set (Config n d)) : Config n d := by
  classical
  exact if h : ∃ x ∈ S, ∀ y ∈ S, ¬ Earlier y x then Classical.choose h else 0

theorem lexMinSet_spec {n d : ℕ} (S : Set (Config n d)) (h : ∃ x ∈ S, ∀ y ∈ S, ¬ Earlier y x) :
    lexMinSet S ∈ S ∧ ∀ y ∈ S, ¬ Earlier y (lexMinSet S) := by
  unfold lexMinSet
  rw [dif_pos h]
  exact Classical.choose_spec h

end OMA.P235_204074

open OMA.S_mo_204074 OMA.P235_204074 in
theorem OMA.solution : type_of% @OMA.S_mo_204074.main := by
  intro n d proper
  have orbit_eq : ∀ A B : Config n d, Equivalent proper A B →
      {C | Equivalent proper A C} = {C | Equivalent proper B C} := by
    intro A B h
    ext C
    exact ⟨fun hC => eqv_trans (eqv_symm h) hC, fun hC => eqv_trans h hC⟩
  have hN : ∀ A : Config n d, Equivalent proper A (lexMinSet {C | Equivalent proper A C}) ∧
      ∀ B, Equivalent proper A B → ¬ Earlier B (lexMinSet {C | Equivalent proper A C}) :=
    fun A => lexMinSet_spec _ (orbit_min proper A)
  have hcl : ∀ A B : Config n d, lexMinSet {C | Equivalent proper A C} =
      lexMinSet {C | Equivalent proper B C} ↔ Equivalent proper A B := by
    intro A B
    constructor
    · intro h
      exact eqv_trans (hN A).1 (h ▸ eqv_symm (hN B).1)
    · intro h
      rw [orbit_eq A B h]
  refine ⟨fun A => lexMinSet {C | Equivalent proper A C}, fun A => (hN A).1,
    fun A B h => (hN A).2 B h, hcl, fun A => ?_⟩
  exact ((hcl _ _).2 (hN A).1).symm


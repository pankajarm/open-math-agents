import OMAStatements.S_arxiv_2602_06011_c2
import Mathlib

namespace ATExc
open OMA.S_arxiv_2602_06011_c2 Finset

theorem re_sq (s : ℤˣ) : re s * re s = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [re]

theorem re_mul (s t : ℤˣ) : re (s * t) = re s * re t := by simp [re]

theorem re_pow_sum (n : ℕ) : ∑ s : ℤˣ, re s ^ n = if Even n then 2 else 0 := by
  have : (univ : Finset ℤˣ) = {1, -1} := by decide
  rw [this, sum_pair (by decide)]
  rcases Nat.even_or_odd n with h | h
  · simp [re, h, h.neg_one_pow]; norm_num
  · have h' : ¬ Even n := Nat.not_even_iff_odd.mpr h
    simp [re, h', h.neg_one_pow]

theorem char_sum {W : Type} [Fintype W] [DecidableEq W] (d : W → ℕ) :
    ∑ s : W → ℤˣ, ∏ w, re (s w) ^ d w = if ∀ w, Even (d w) then (2:ℝ) ^ Fintype.card W else 0 := by
  have h := Finset.prod_univ_sum (fun _ : W => (univ : Finset ℤˣ)) (fun w s => re s ^ d w)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp only [re_pow_sum]
  split_ifs with h1
  · rw [prod_congr rfl (fun w _ => if_pos (h1 w))]; simp
  · push Not at h1
    obtain ⟨w, hw⟩ := h1
    exact prod_eq_zero (mem_univ w) (if_neg hw)

theorem prod_fib {I W : Type} [Fintype W] [DecidableEq W] (A : Finset I) (m : I → W) (g : W → ℝ) :
    ∏ v ∈ A, g (m v) = ∏ w, g w ^ (A.filter fun v => m v = w).card := by
  rw [← prod_fiberwise A m]
  refine prod_congr rfl fun w _ => ?_
  rw [prod_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2]), prod_const]

section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (src tgt : E → V) (J U : ℝ)

noncomputable instance (ω : Finset E) : Fintype (Cluster src tgt ω) := Fintype.ofFinite _
noncomputable instance (ω : Finset E) : DecidableEq (Cluster src tgt ω) := Classical.decEq _

theorem edge_id (a b : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    Real.exp (J * (a + a * b) + U * (a * (a * b))) =
      Real.exp (-U) * (1 + (if b = 1 then 1 else 0) *
        (Real.exp (2 * U) * Real.sinh (2 * J) * a + (Real.exp (2 * U) * Real.cosh (2 * J) - 1))) := by
  have e1 : Real.exp (-U) * Real.exp (2 * U) = Real.exp U := by rw [← Real.exp_add]; ring_nf
  rcases hb with rfl | rfl
  · rw [if_pos rfl]
    have : Real.exp (-U) * (1 + 1 * (Real.exp (2 * U) * Real.sinh (2 * J) * a + (Real.exp (2 * U) * Real.cosh (2 * J) - 1)))
      = Real.exp (-U) * Real.exp (2 * U) * (Real.sinh (2 * J) * a + Real.cosh (2 * J)) := by ring
    rw [this, e1]
    rcases ha with rfl | rfl
    · rw [show Real.sinh (2 * J) * 1 + Real.cosh (2 * J) = Real.exp (2 * J) by rw [← Real.sinh_add_cosh]; ring,
        ← Real.exp_add]
      ring_nf
    · rw [show Real.sinh (2 * J) * (-1) + Real.cosh (2 * J) = Real.exp (-(2 * J)) by rw [← Real.cosh_sub_sinh]; ring,
        ← Real.exp_add]
      ring_nf
  · rw [if_neg (by norm_num)]
    rcases ha with rfl | rfl <;> norm_num

/-- number of cluster sign assignments giving `τ` -/
noncomputable def cnt (ω : Finset E) (τ : V → ℤˣ) : ℝ :=
  (Nat.card {s : Cluster src tgt ω → ℤˣ // ∀ v, s (Quot.mk _ v) = τ v} : ℝ)

theorem cnt_eq (ω : Finset E) (τ : V → ℤˣ) : cnt src tgt ω τ =
    ∏ e ∈ ω, (if re (τ (src e)) * re (τ (tgt e)) = 1 then (1:ℝ) else 0) := by
  have key : ∀ e, re (τ (src e)) * re (τ (tgt e)) = 1 ↔ τ (src e) = τ (tgt e) := by
    intro e
    rcases Int.units_eq_one_or (τ (src e)) with h | h <;> rcases Int.units_eq_one_or (τ (tgt e)) with h' | h' <;>
      rw [h, h'] <;> norm_num [re] <;> decide
  simp only [key]
  by_cases h : ∀ e ∈ ω, τ (src e) = τ (tgt e)
  · rw [prod_congr rfl (fun e he => if_pos (h e he)), prod_const_one]
    unfold cnt
    have : Nat.card {s : Cluster src tgt ω → ℤˣ // ∀ v, s (Quot.mk _ v) = τ v} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun s t => Subtype.ext (funext fun c => ?_)⟩, ⟨⟨Quot.lift τ ?_, fun v => rfl⟩⟩⟩
      · induction c using Quot.ind with | _ v => rw [s.2, t.2]
      · rintro _ _ ⟨e, he, rfl, rfl⟩; exact h e he
    rw [this]; simp
  · push Not at h
    obtain ⟨e, he, hne⟩ := h
    rw [prod_eq_zero he (if_neg hne)]
    unfold cnt
    have : IsEmpty {s : Cluster src tgt ω → ℤˣ // ∀ v, s (Quot.mk _ v) = τ v} := by
      refine ⟨fun s => hne ?_⟩
      rw [← s.2, ← s.2]
      exact congrArg s.1 (Quot.sound ⟨e, he, rfl, rfl⟩)
    simp

open Classical in
noncomputable def w0 (ω : Finset E) : ℝ :=
  ∑ η ∈ ω.powerset.filter (IsEven src tgt),
    (Real.exp (2 * U) * Real.sinh (2 * J)) ^ η.card * (Real.exp (2 * U) * Real.cosh (2 * J) - 1) ^ (ω \ η).card

theorem sum_even (η : Finset E) [Decidable (IsEven src tgt η)] :
    ∑ σ : V → ℤˣ, ∏ e ∈ η, (re (σ (src e)) * re (σ (tgt e))) =
      if IsEven src tgt η then (2:ℝ) ^ Fintype.card V else 0 := by
  have : ∀ σ : V → ℤˣ, ∏ e ∈ η, (re (σ (src e)) * re (σ (tgt e))) =
      ∏ v, re (σ v) ^ ((η.filter fun e => src e = v).card + (η.filter fun e => tgt e = v).card) := by
    intro σ
    rw [prod_mul_distrib, prod_fib η src (fun v => re (σ v)), prod_fib η tgt (fun v => re (σ v)), ← prod_mul_distrib]
    simp only [pow_add]
  simp only [this, char_sum]
  unfold IsEven
  congr 1

theorem core (τ : V → ℤˣ) : ∑ σ : V → ℤˣ, atWeight src tgt J U σ (σ * τ) =
    (2:ℝ) ^ Fintype.card V * Real.exp (-U) ^ Fintype.card E * ∑ ω, w0 src tgt J U ω * cnt src tgt ω τ := by
  classical
  have s1 : ∀ σ : V → ℤˣ, atWeight src tgt J U σ (σ * τ) = Real.exp (-U) ^ Fintype.card E *
      ∑ ω : Finset E, cnt src tgt ω τ * ∑ η ∈ ω.powerset,
        ((Real.exp (2 * U) * Real.sinh (2 * J)) ^ η.card * (∏ e ∈ η, (re (σ (src e)) * re (σ (tgt e))))) *
          (Real.exp (2 * U) * Real.cosh (2 * J) - 1) ^ (ω \ η).card := by
    intro σ
    unfold atWeight
    rw [Real.exp_sum]
    have pm : ∀ s t : ℤˣ, re s * re t = 1 ∨ re s * re t = -1 := by
      intro s t
      rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;> simp [re]
    have s2 : ∀ e, Real.exp (J * (re (σ (src e)) * re (σ (tgt e)) + re ((σ * τ) (src e)) * re ((σ * τ) (tgt e))) +
        U * (re (σ (src e)) * re (σ (tgt e)) * (re ((σ * τ) (src e)) * re ((σ * τ) (tgt e))))) =
        Real.exp (-U) * (1 + (if re (τ (src e)) * re (τ (tgt e)) = 1 then 1 else 0) *
        (Real.exp (2 * U) * Real.sinh (2 * J) * (re (σ (src e)) * re (σ (tgt e))) +
          (Real.exp (2 * U) * Real.cosh (2 * J) - 1))) := by
      intro e
      rw [← edge_id J U _ _ (pm _ _) (pm _ _)]
      congr 1
      simp only [Pi.mul_apply, re_mul]
      ring
    simp only [s2]
    rw [prod_mul_distrib, prod_const, card_univ, prod_one_add, powerset_univ]
    congr 1
    refine sum_congr rfl fun ω _ => ?_
    rw [prod_mul_distrib, ← cnt_eq, prod_add]
    congr 1
    refine sum_congr rfl fun η _ => ?_
    rw [prod_mul_distrib, prod_const, prod_const]
  simp only [s1]
  rw [← mul_sum, sum_comm]
  have s3 : ∀ ω : Finset E, ∑ σ : V → ℤˣ, cnt src tgt ω τ * ∑ η ∈ ω.powerset,
        ((Real.exp (2 * U) * Real.sinh (2 * J)) ^ η.card * (∏ e ∈ η, (re (σ (src e)) * re (σ (tgt e))))) *
          (Real.exp (2 * U) * Real.cosh (2 * J) - 1) ^ (ω \ η).card =
        (2:ℝ) ^ Fintype.card V * (w0 src tgt J U ω * cnt src tgt ω τ) := by
    intro ω
    rw [← mul_sum, sum_comm]
    have : ∀ η, ∑ σ : V → ℤˣ, ((Real.exp (2 * U) * Real.sinh (2 * J)) ^ η.card * (∏ e ∈ η, (re (σ (src e)) * re (σ (tgt e))))) *
          (Real.exp (2 * U) * Real.cosh (2 * J) - 1) ^ (ω \ η).card =
        if IsEven src tgt η then (2:ℝ) ^ Fintype.card V * ((Real.exp (2 * U) * Real.sinh (2 * J)) ^ η.card *
          (Real.exp (2 * U) * Real.cosh (2 * J) - 1) ^ (ω \ η).card) else 0 := by
      intro η
      rw [← sum_mul, ← mul_sum, sum_even]
      split_ifs <;> ring
    simp only [this]
    rw [← sum_filter, ← mul_sum, w0]
    ring
  simp only [s3, ← mul_sum]
  ring

theorem cnt_sum (ω : Finset E) (F : (V → ℤˣ) → ℝ) : ∑ τ, cnt src tgt ω τ * F τ =
    ∑ s : Cluster src tgt ω → ℤˣ, F (fun v => s (Quot.mk _ v)) := by
  classical
  rw [← sum_fiberwise univ (fun (s : Cluster src tgt ω → ℤˣ) => (fun v => s (Quot.mk _ v) : V → ℤˣ))]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_congr rfl (fun s hs => by rw [(mem_filter.mp hs).2]), sum_const, nsmul_eq_mul, cnt,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [funext_iff]

theorem cardSign (ω : Finset E) : (Nat.card (Cluster src tgt ω → ℤˣ) : ℝ) = 2 ^ Nat.card (Cluster src tgt ω) := by
  rw [Nat.card_fun]; simp

theorem num (τ : V → ℤˣ) :
    (∑ σ : V → ℤˣ, ∑ σ' : V → ℤˣ, if σ * σ' = τ then atWeight src tgt J U σ σ' else 0) =
    ∑ σ : V → ℤˣ, atWeight src tgt J U σ (σ * τ) := by
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single (σ * τ)]
  · have : σ * (σ * τ) = τ := by rw [← mul_assoc]; funext v; simp
    rw [if_pos this]
  · intro b _ hb
    rw [if_neg]
    rintro rfl
    apply hb; funext v; simp [← mul_assoc]
  · simp

theorem Z_eq : atZ src tgt J U = (2:ℝ) ^ Fintype.card V * Real.exp (-U) ^ Fintype.card E *
    ∑ ω, edgeWeight src tgt J U ω := by
  have h1 : atZ src tgt J U = ∑ τ, ∑ σ : V → ℤˣ, atWeight src tgt J U σ (σ * τ) := by
    unfold atZ
    rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    exact (Equiv.sum_comp (Equiv.mulLeft σ) (fun σ' => atWeight src tgt J U σ σ')).symm
  rw [h1]
  simp only [core, ← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_sum]
  have := cnt_sum src tgt ω (fun _ => 1)
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at this
  rw [this, ← Nat.card_eq_fintype_card, cardSign, edgeWeight, w0, mul_comm]

theorem ew_nonneg (hJ : 0 ≤ J) (h : 1 ≤ Real.exp (2 * U) * Real.cosh (2 * J)) (ω : Finset E) :
    0 ≤ edgeWeight src tgt J U ω := by
  unfold edgeWeight
  have h1 : 0 ≤ Real.sinh (2 * J) := Real.sinh_nonneg_iff.mpr (by linarith)
  have h2 : 0 ≤ Real.exp (2 * U) * Real.cosh (2 * J) - 1 := by linarith
  exact mul_nonneg (by positivity) (sum_nonneg fun η _ => by positivity)

theorem sum_pos' : 0 < ∑ ω, edgeWeight src tgt J U ω := by
  have h : 0 < atZ src tgt J U := by
    unfold atZ
    exact sum_pos (fun σ _ => sum_pos (fun σ' _ => Real.exp_pos _) univ_nonempty) univ_nonempty
  rw [Z_eq] at h
  exact (pos_iff_pos_of_mul_pos h).mp (by positivity)

theorem law (τ : V → ℤˣ) : polLaw src tgt J U τ = ∑ ω, edgeLaw src tgt J U ω *
        (cnt src tgt ω τ / Nat.card (Cluster src tgt ω → ℤˣ)) := by
  have hp := sum_pos' src tgt J U
  unfold polLaw
  rw [num, core, Z_eq, mul_div_mul_left _ _ (by positivity), sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [cardSign, edgeLaw, edgeWeight, ← w0]
  have : (2:ℝ) ^ Nat.card (Cluster src tgt ω) ≠ 0 := by positivity
  field_simp

theorem corr (A : Finset V) : ∑ τ : V → ℤˣ, polLaw src tgt J U τ * ∏ v ∈ A, re (τ v) =
        ∑ ω, edgeLaw src tgt J U ω *
          Set.indicator {ω | ∀ c : Cluster src tgt ω, Even (Nat.card {v // v ∈ A ∧ Quot.mk _ v = c})} 1 ω := by
  classical
  simp only [law, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  have h1 : ∀ τ : V → ℤˣ, edgeLaw src tgt J U ω * (cnt src tgt ω τ / Nat.card (Cluster src tgt ω → ℤˣ)) * ∏ v ∈ A, re (τ v) =
      edgeLaw src tgt J U ω / Nat.card (Cluster src tgt ω → ℤˣ) * (cnt src tgt ω τ * ∏ v ∈ A, re (τ v)) := by
    intro τ; ring
  simp only [h1]
  rw [← mul_sum, cnt_sum src tgt ω (fun τ => ∏ v ∈ A, re (τ v))]
  have h2 : ∀ s : Cluster src tgt ω → ℤˣ, ∏ v ∈ A, re (s (Quot.mk _ v)) =
      ∏ c, re (s c) ^ (A.filter fun v => (Quot.mk _ v : Cluster src tgt ω) = c).card :=
    fun s => prod_fib A (fun v => (Quot.mk _ v : Cluster src tgt ω)) (fun c => re (s c))
  simp only [h2, char_sum]
  have h3 : ∀ c : Cluster src tgt ω, Nat.card {v // v ∈ A ∧ Quot.mk _ v = c} =
      (A.filter fun v => (Quot.mk _ v : Cluster src tgt ω) = c).card := by
    intro c
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext v; simp
  rw [cardSign, Set.indicator_apply]
  simp only [Set.mem_ofPred_eq, h3, Pi.one_apply]
  rw [Nat.card_eq_fintype_card]
  have : (2:ℝ) ^ Fintype.card (Cluster src tgt ω) ≠ 0 := by positivity
  split_ifs
  · field_simp
  · simp

end

theorem crit (J U : ℝ) (h : Real.sinh (2 * J) = Real.exp (-2 * U)) :
    0 ≤ J ∧ 1 ≤ Real.exp (2 * U) * Real.cosh (2 * J) := by
  constructor
  · have := Real.sinh_nonneg_iff.mp (h ▸ (Real.exp_pos _).le : 0 ≤ Real.sinh (2 * J))
    linarith
  · have h1 : Real.sinh (2 * J) < Real.cosh (2 * J) := Real.sinh_lt_cosh _
    have h2 : Real.exp (2 * U) * Real.exp (-2 * U) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    rw [h] at h1
    nlinarith [Real.exp_pos (2 * U)]

end ATExc

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06011_c2.main := by
  refine ⟨ATExc.crit, fun V E _ _ _ _ src tgt J U hJ h => ⟨fun ω => ?_, ?_, fun τ => ?_, fun A => ?_⟩⟩
  · exact div_nonneg (ATExc.ew_nonneg src tgt J U hJ h ω) (ATExc.sum_pos' src tgt J U).le
  · simp only [OMA.S_arxiv_2602_06011_c2.edgeLaw]
    rw [← Finset.sum_div, div_self (ATExc.sum_pos' src tgt J U).ne']
  · exact ATExc.law src tgt J U τ
  · exact ATExc.corr src tgt J U A

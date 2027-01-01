import OMAStatements.S_arxiv_2307_15248_c2
import Mathlib

namespace SwanSq
open OMA.S_arxiv_2307_15248_c2
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma mem_sym (t : V ⊗[ℂ] V) : t ∈ symTensors V ↔ TensorProduct.comm ℂ V V t = t := by
  simp [symTensors, sub_eq_zero]

lemma mem_alt (t : V ⊗[ℂ] V) : t ∈ altTensors V ↔ TensorProduct.comm ℂ V V t = -t := by
  simp [altTensors, add_eq_zero_iff_eq_neg]

lemma comm_comm (t : V ⊗[ℂ] V) : TensorProduct.comm ℂ V V (TensorProduct.comm ℂ V V t) = t := by
  induction t with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp [hx, hy]

lemma compl : IsCompl (symTensors V) (altTensors V) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro t h1 h2
    rw [mem_sym] at h1
    rw [mem_alt, h1] at h2
    have h3 : (2 : ℂ) • t = 0 := by rw [two_smul]; nth_rw 1 [h2]; simp
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  · rw [codisjoint_iff, eq_top_iff]
    intro t _
    have : t = (1 / 2 : ℂ) • (t + TensorProduct.comm ℂ V V t) + (1 / 2 : ℂ) • (t - TensorProduct.comm ℂ V V t) := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ t, smul_smul]; norm_num
    rw [this]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [mem_sym, map_add, comm_comm, add_comm]
    · rw [mem_alt, map_sub, comm_comm, neg_sub]

lemma repr_comm {n : ℕ} (b : Module.Basis (Fin n) ℂ V) (t : V ⊗[ℂ] V) (i j : Fin n) :
    (b.tensorProduct b).equivFun (TensorProduct.comm ℂ V V t) (i, j) = (b.tensorProduct b).equivFun t (j, i) := by
  induction t with
  | zero => simp
  | tmul x y => simp [Module.Basis.equivFun_apply, mul_comm]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

lemma fr_sym [FiniteDimensional ℂ V] :
    Module.finrank ℂ (symTensors V) = (Module.finrank ℂ V + 1).choose 2 := by
  let b := Module.finBasis ℂ V
  let e := (b.tensorProduct b).equivFun
  let L : (Sym2 (Fin (Module.finrank ℂ V)) → ℂ) →ₗ[ℂ] V ⊗[ℂ] V :=
    e.symm.toLinearMap ∘ₗ LinearMap.funLeft ℂ ℂ (fun x : Fin _ × Fin _ => s(x.1, x.2))
  have hL : Function.Injective L := by
    intro f g h
    have h1 := e.symm.injective h
    ext x
    induction x using Sym2.ind with
    | _ i j => exact congrFun h1 (i, j)
  have hr : LinearMap.range L = symTensors V := by
    ext t
    rw [mem_sym, LinearMap.mem_range]
    constructor
    · rintro ⟨f, rfl⟩
      apply e.injective
      ext ⟨i, j⟩
      rw [repr_comm b]
      change e (e.symm _) _ = e (e.symm _) _
      rw [LinearEquiv.apply_symm_apply]
      simp [LinearMap.funLeft_apply, Sym2.eq_swap]
    · intro h
      refine ⟨fun x => Sym2.lift ⟨fun i j => e t (i, j), fun i j => ?_⟩ x, ?_⟩
      · change e t (i, j) = e t (j, i)
        rw [← repr_comm b, h]
      · apply e.injective
        change e (e.symm _) = _
        rw [LinearEquiv.apply_symm_apply]
        ext ⟨i, j⟩
        simp [LinearMap.funLeft_apply]
  rw [← hr, LinearMap.finrank_range_of_inj hL, Module.finrank_pi, Sym2.card, Fintype.card_fin]

lemma fr_symQ [FiniteDimensional ℂ V] :
    (Module.finrank ℂ (symTensors V) : ℚ) = ((Module.finrank ℂ V : ℚ) + 1) / 2 * Module.finrank ℂ V := by
  rw [fr_sym, Nat.cast_choose_two]; push_cast; ring

lemma fr_altQ [FiniteDimensional ℂ V] :
    (Module.finrank ℂ (altTensors V) : ℚ) = ((Module.finrank ℂ V : ℚ) - 1) / 2 * Module.finrank ℂ V := by
  have h := Submodule.finrank_add_eq_of_isCompl (compl (V := V))
  rw [Module.finrank_tensorProduct] at h
  have h' : (Module.finrank ℂ (symTensors V) : ℚ) + Module.finrank ℂ (altTensors V) =
    Module.finrank ℂ V * Module.finrank ℂ V := by exact_mod_cast h
  rw [fr_symQ] at h'
  linarith

variable {Γ : Type} [Group Γ]

lemma mem_fixed {U : Type} [AddCommGroup U] [Module ℂ U] (σ : Representation ℂ Γ U) (H : Subgroup Γ) (u : U) :
    u ∈ fixedBy σ H ↔ ∀ g ∈ H, σ g u = u := by
  unfold fixedBy
  rw [Representation.mem_invariants]
  exact ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩

lemma dich (ρ : Representation ℂ Γ V) (hρ : ρ.IsIrreducible) (H : Subgroup Γ) (hH : H.Normal) :
    fixedBy ρ H = ⊥ ∨ fixedBy ρ H = ⊤ := by
  let S : Subrepresentation ρ := ⟨fixedBy ρ H, by
    intro g v hv
    rw [mem_fixed] at hv ⊢
    intro h hh
    have h1 := hv _ (hH.conj_mem h hh g⁻¹)
    have : ρ h (ρ g v) = ρ g (ρ (g⁻¹ * h * g⁻¹⁻¹) v) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]; congr 2; group
    rw [this, h1]⟩
  rcases hρ.eq_bot_or_eq_top S with h | h
  · left; exact congrArg Subrepresentation.toSubmodule h
  · right; exact congrArg Subrepresentation.toSubmodule h

lemma fix_top (ρ : Representation ℂ Γ V) (H : Subgroup Γ) (h : fixedBy ρ H = ⊤) : fixedBy (ρ.tprod ρ) H = ⊤ := by
  rw [eq_top_iff]
  intro t _
  rw [mem_fixed]
  intro g hg
  have h1 : ρ g = LinearMap.id := by
    ext v
    exact (mem_fixed ρ H v).1 (h ▸ Submodule.mem_top) g hg
  rw [Representation.tprod_apply, h1, TensorProduct.map_id]; rfl

lemma common (f : Γ → V →ₗ[ℂ] V) (v0 : V) (hv0 : v0 ≠ 0) (S : Finset Γ)
    (h2 : ∀ g ∈ S, ∀ v, f g (f g v) = v) (hc : ∀ g ∈ S, ∀ h ∈ S, ∀ v, f g (f h v) = f h (f g v)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ S, f g v = v ∨ f g v = -v := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨v0, hv0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨v, hv, hS⟩ := ih (fun g hg => h2 g (Finset.mem_insert_of_mem hg))
      (fun g hg h hh => hc g (Finset.mem_insert_of_mem hg) h (Finset.mem_insert_of_mem hh))
    by_cases h : v + f a v = 0
    · refine ⟨v, hv, fun g hg => ?_⟩
      rcases Finset.mem_insert.1 hg with rfl | hg
      · right; exact (neg_eq_of_add_eq_zero_right h).symm
      · exact hS g hg
    · refine ⟨_, h, fun g hg => ?_⟩
      rcases Finset.mem_insert.1 hg with rfl | hg'
      · left; rw [map_add, h2 g hg, add_comm]
      · rw [map_add, hc g hg a (Finset.mem_insert_self _ _)]
        rcases hS g hg' with h | h <;> rw [h]
        · left; rfl
        · right; rw [map_neg, neg_add]

lemma term_le [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V) (hρ : ρ.IsIrreducible) (H : Subgroup Γ) (hH : H.Normal)
    (W : Submodule ℂ (V ⊗[ℂ] V)) (c : ℚ) (hW : (Module.finrank ℂ W : ℚ) = c * Module.finrank ℂ V) :
    (Module.finrank ℂ W : ℚ) - Module.finrank ℂ (W ⊓ fixedBy (ρ.tprod ρ) H : Submodule ℂ (V ⊗[ℂ] V)) ≤
      c * ((Module.finrank ℂ (⊤ : Submodule ℂ V) : ℚ) - Module.finrank ℂ (⊤ ⊓ fixedBy ρ H : Submodule ℂ V)) := by
  rw [top_inf_eq, finrank_top]
  rcases dich ρ hρ H hH with h | h
  · rw [h, finrank_bot, hW]
    have : (0 : ℚ) ≤ Module.finrank ℂ (W ⊓ fixedBy (ρ.tprod ρ) H : Submodule ℂ (V ⊗[ℂ] V)) := Nat.cast_nonneg _
    push_cast
    linarith
  · rw [fix_top ρ H h, h, inf_top_eq, finrank_top]; simp

lemma sum_le [FiniteDimensional ℂ V] {p : ℕ} (F : RamificationFiltration p Γ) (ρ : Representation ℂ Γ V)
    (hρ : ρ.IsIrreducible) (W : Submodule ℂ (V ⊗[ℂ] V)) (c : ℚ) (hW : (Module.finrank ℂ W : ℚ) = c * Module.finrank ℂ V) :
    swan F (ρ.tprod ρ) W ≤ c * swan F ρ ⊤ := by
  unfold swan
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (term_le ρ hρ _ (F.normal i) W c hW) (by positivity)

lemma last [FiniteDimensional ℂ V] {p : ℕ} (F : RamificationFiltration p Γ) (ρ : Representation ℂ Γ V)
    (hρ : ρ.IsIrreducible) (h : 0 < swan F ρ ⊤) :
    ∃ j ∈ Finset.Ico 1 F.len, fixedBy ρ (F.grp j) = ⊥ ∧ fixedBy ρ (F.grp (j + 1)) = ⊤ := by
  classical
  have h1 : ∃ i ∈ Finset.Ico 1 F.len, fixedBy ρ (F.grp i) ≠ ⊤ := by
    by_contra hcon
    push Not at hcon
    refine h.ne' (Finset.sum_eq_zero fun i hi => ?_)
    rw [hcon i hi, top_inf_eq, sub_self, mul_zero]
  let S := (Finset.Ico 1 F.len).filter (fun i => fixedBy ρ (F.grp i) ≠ ⊤)
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hi'⟩ := h1
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hi'⟩⟩
  have hj := Finset.mem_filter.1 (S.max'_mem hS)
  refine ⟨S.max' hS, hj.1, (dich ρ hρ _ (F.normal _)).resolve_right hj.2, ?_⟩
  by_contra hne
  by_cases hl : S.max' hS + 1 < F.len
  · have : S.max' hS + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, hl⟩, hne⟩
    have := S.le_max' _ this
    omega
  · apply hne
    rw [F.trivial _ (by omega), eq_top_iff]
    intro v _
    rw [mem_fixed]
    intro g hg
    rw [Subgroup.mem_bot.1 hg]; simp

end SwanSq

open OMA.S_arxiv_2307_15248_c2 SwanSq in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_15248_c2.main := by
  intro p Γ _ _ F V _ _ _ ρ hρ
  refine ⟨sum_le F ρ hρ _ _ fr_symQ, sum_le F ρ hρ _ _ fr_altQ, ?_⟩
  rintro rfl hpos
  obtain ⟨j, hj, hbot, htop⟩ := last F ρ hρ hpos
  have hj1 := (Finset.mem_Ico.1 hj).1
  have hnt : Nontrivial V := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    have : (⊤ : Submodule ℂ V) = ⊥ := Subsingleton.elim _ _
    refine hpos.ne' (Finset.sum_eq_zero fun i _ => ?_)
    rw [Subsingleton.elim (⊤ ⊓ fixedBy ρ (F.grp i)) (⊤ : Submodule ℂ V)]; simp
  obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
  have hone : ∀ g ∈ F.grp (j + 1), ∀ v, ρ g v = v := fun g hg v =>
    (mem_fixed ρ _ v).1 (htop ▸ Submodule.mem_top) g hg
  have hfin : (F.grp j : Set Γ).Finite := Set.toFinite _
  obtain ⟨v, hv, hev⟩ := common (fun g => ρ g) v0 hv0 hfin.toFinset
    (by
      intro g hg v
      have := hone _ (F.pow j hj1 g (by simpa using hg)) v
      rwa [pow_two, map_mul] at this)
    (by
      intro g hg h hh v
      have := hone _ (F.comm j hj1 g (by simpa using hg) h (by simpa using hh)) (ρ h (ρ g v))
      rw [← this]
      simp only [← Module.End.mul_apply, ← map_mul]
      congr 2; group)
  have hmem : v ⊗ₜ[ℂ] v ∈ symTensors V ⊓ fixedBy (ρ.tprod ρ) (F.grp j) := by
    refine ⟨by rw [SetLike.mem_coe, mem_sym]; simp, ?_⟩
    rw [SetLike.mem_coe, mem_fixed]
    intro g hg
    rw [Representation.tprod_apply, TensorProduct.map_tmul]
    rcases hev g (by simpa using hg) with h | h
    · rw [h]
    · rw [h, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
  have hne : v ⊗ₜ[ℂ] v ≠ 0 := by
    intro h
    let b := Module.finBasis ℂ V
    apply hv
    apply b.equivFun.injective
    ext i
    have h1 := congrFun (congrArg (b.tensorProduct b).equivFun h) (i, i)
    simpa [Module.Basis.equivFun_apply] using h1
  have hfr : 0 < Module.finrank ℂ (symTensors V ⊓ fixedBy (ρ.tprod ρ) (F.grp j) : Submodule ℂ _) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨_, hmem⟩, fun h => hne (congrArg Subtype.val h)⟩
  unfold swan
  rw [Finset.mul_sum]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, hj, ?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (term_le ρ hρ _ (F.normal i) _ _ fr_symQ) (by positivity)
  · rw [mul_left_comm]
    have hc1 : (0 : ℚ) < Nat.card (F.grp j) := by exact_mod_cast Nat.card_pos
    have hc2 : (0 : ℚ) < Nat.card (F.grp 0) := by exact_mod_cast Nat.card_pos
    refine mul_lt_mul_of_pos_left ?_ (div_pos hc1 hc2)
    rw [top_inf_eq, hbot, finrank_bot, finrank_top, fr_symQ]
    have : (0 : ℚ) < Module.finrank ℂ (symTensors V ⊓ fixedBy (ρ.tprod ρ) (F.grp j) : Submodule ℂ _) := by
      exact_mod_cast hfr
    push_cast
    linarith

import OMAStatements.S_mo_296443_c2
import Mathlib

namespace FrobSplit
open OMA.S_mo_296443_c2 Polynomial

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

lemma stable_aeval {F : Module.End K V} {C : Submodule K V} (h : ∀ c ∈ C, F c ∈ C)
    (q : K[X]) : ∀ c ∈ C, aeval F q c ∈ C := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    intro c hc
    rw [map_add, LinearMap.add_apply]
    exact C.add_mem (ha c hc) (hb c hc)
  | monomial n a =>
    intro c hc
    have hp : ∀ n : ℕ, (F ^ n) c ∈ C := by
      intro n
      induction n with
      | zero => simpa using hc
      | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact h _ ih
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact C.smul_mem _ (hp n)

lemma bez {F : Module.End K V} {p q : K[X]} (h : IsCoprime p q) :
    ∃ a b : K[X], ∀ v, aeval F a (aeval F p v) + aeval F b (aeval F q v) = v := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨a, b, fun v => ?_⟩
  have := congrArg (fun r => aeval F r v) hab
  simpa [Module.End.mul_apply] using this

lemma comm_ap (F : Module.End K V) (a b : K[X]) (v : V) :
    aeval F a (aeval F b v) = aeval F b (aeval F a v) := by
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]

lemma ker_split {W : Submodule K V} {F : Module.End K V} {p q : K[X]}
    (h : HasWeights W F p q) : IsStableSplitting W F (LinearMap.ker (aeval F q)) := by
  obtain ⟨hc, hW, hp, hq⟩ := h
  obtain ⟨a, b, hab⟩ := bez (F := F) hc
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    have := hab x
    rw [hp x hx, LinearMap.mem_ker.1 hx'] at this
    simpa using this.symm
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    rw [Submodule.mem_sup]
    refine ⟨aeval F b (aeval F q v), stable_aeval hW b _ (hq v), aeval F a (aeval F p v), ?_, ?_⟩
    · rw [LinearMap.mem_ker, comm_ap F q a, comm_ap F q p, hp _ (hq v), map_zero]
    · rw [add_comm]; exact hab v
  · intro c hc'
    have := comm_ap F q X c
    rw [aeval_X] at this
    rw [LinearMap.mem_ker, this, LinearMap.mem_ker.1 hc', map_zero]

lemma uniq {W : Submodule K V} {F : Module.End K V} {p q : K[X]}
    (h : HasWeights W F p q) {C : Submodule K V} (hC : IsStableSplitting W F C) :
    C = LinearMap.ker (aeval F q) := by
  have hk := ker_split h
  have hle : C ≤ LinearMap.ker (aeval F q) := by
    intro c hc
    exact (Submodule.disjoint_def.1 hC.1.1) _ (h.2.2.2 c) (stable_aeval hC.2 q c hc)
  refine le_antisymm hle ?_
  intro x hx
  obtain ⟨w, hw, c, hc, rfl⟩ := Submodule.mem_sup.1
    ((codisjoint_iff.1 hC.1.2) ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule K V)))
  have : w ∈ LinearMap.ker (aeval F q) := by
    have := Submodule.sub_mem _ hx (hle hc)
    simpa using this
  rw [(Submodule.disjoint_def.1 hk.1.1) w hw this, zero_add]
  exact hc

lemma comm_case {W : Submodule K V} {F G : Module.End K V} {p q p' q' : K[X]}
    (h : HasWeights W F p q) (h' : HasWeights W G p' q') (hc : Commute F G)
    {C C' : Submodule K V} (hC : IsStableSplitting W F C) (hC' : IsStableSplitting W G C') :
    C = C' := by
  rw [uniq h' hC']
  refine uniq h' ⟨hC.1, ?_⟩
  rw [uniq h hC]
  intro c hc'
  have hcomm : Commute (aeval F q) G := by
    have := Polynomial.aeval_mem_adjoin_singleton K F (p := q)
    exact ((Algebra.commute_of_mem_adjoin_singleton_of_commute this hc.symm)).symm
  rw [LinearMap.mem_ker, ← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply,
    LinearMap.mem_ker.1 hc', map_zero]

/-- the upper triangular operator `(x, y) ↦ (x + t y, 2 y)` -/
noncomputable def op (t : ℂ) : Module.End ℂ (ℂ × ℂ) where
  toFun z := (z.1 + t * z.2, 2 * z.2)
  map_add' a b := by ext <;> simp <;> ring
  map_smul' c a := by ext <;> simp <;> ring

noncomputable def line : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)

lemma op_apply (t : ℂ) (z : ℂ × ℂ) : op t z = (z.1 + t * z.2, 2 * z.2) := rfl

lemma op_unit (t : ℂ) : IsUnit (op t) := by
  rw [Module.End.isUnit_iff]
  constructor
  · intro a b h
    rw [op_apply, op_apply, Prod.mk.injEq] at h
    have h2 : a.2 = b.2 := by simpa using h.2
    have h1 := h.1
    rw [h2] at h1
    exact Prod.ext (by simpa using h1) h2
  · intro b
    refine ⟨(b.1 - t * (b.2 / 2), b.2 / 2), ?_⟩
    rw [op_apply]
    ext <;> simp <;> ring

lemma op_weights (t : ℂ) : HasWeights line (op t) (X - C 1) (X - C 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨1, -1, by rw [show (C (2:ℂ) : ℂ[X]) = C 1 + C 1 by rw [← C_add]; norm_num, C_1]; ring⟩
  · intro w hw
    have : w.2 = 0 := hw
    change (op t w).2 = 0
    simp [op_apply, this]
  · intro w hw
    have : w.2 = 0 := hw
    ext <;> simp [op_apply, this]
  · intro v
    change (aeval (op t) (X - C 2) v).2 = 0
    simp [op_apply, Algebra.algebraMap_eq_smul_one, Module.algebraMap_end_apply]

lemma counter : LinearMap.ker (aeval (op 0) (X - C (2:ℂ))) ≠
    LinearMap.ker (aeval (op 1) (X - C (2:ℂ))) := by
  intro h
  have h0 : ((0:ℂ), (1:ℂ)) ∈ LinearMap.ker (aeval (op 0) (X - C (2:ℂ))) := by
    rw [LinearMap.mem_ker]
    ext <;> simp [op_apply]
  rw [h, LinearMap.mem_ker] at h0
  have := congrArg Prod.fst h0
  simp [op_apply] at this

end FrobSplit

theorem OMA.solution : type_of% @OMA.S_mo_296443_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ W F p q h C
    exact ⟨fun hC => FrobSplit.uniq h hC, fun hC => hC ▸ FrobSplit.ker_split h⟩
  · intro K V _ _ _ W F G p q p' q' h h' hc C C' hC hC'
    exact FrobSplit.comm_case h h' hc hC hC'
  · exact ⟨FrobSplit.line, FrobSplit.op 0, FrobSplit.op 1, _, _, FrobSplit.op_unit 0,
      FrobSplit.op_unit 1, FrobSplit.op_weights 0, FrobSplit.op_weights 1, _, _,
      FrobSplit.ker_split (FrobSplit.op_weights 0), FrobSplit.ker_split (FrobSplit.op_weights 1),
      FrobSplit.counter⟩

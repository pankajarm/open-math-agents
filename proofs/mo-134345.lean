import OMAStatements.S_mo_134345
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_134345

lemma mk_isOpenMap (m n : ℕ) : IsOpenMap (Quotient.mk (symSetoid m n)) := by
  intro U hU
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  have h : Quotient.mk (symSetoid m n) ⁻¹' (Quotient.mk (symSetoid m n) '' U) =
      ⋃ σ : Equiv.Perm (Fin m), (fun y : Fin m → Fin n → ℂ => fun i => y (σ i)) ⁻¹' U := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨σ, hσ⟩ := Quotient.exact hxy
      refine ⟨σ⁻¹, ?_⟩
      convert hx using 1
      funext j
      rw [hσ]; simp
    · rintro ⟨σ, hσ⟩
      refine ⟨_, hσ, Quotient.sound ⟨σ⁻¹, fun i => ?_⟩⟩
      simp
  change IsOpen (Quotient.mk (symSetoid m n) ⁻¹' (Quotient.mk (symSetoid m n) '' U))
  rw [h]
  exact isOpen_iUnion fun σ => hU.preimage (continuous_pi fun i => continuous_apply (σ i))

lemma mk_isOpenQuotientMap (m n : ℕ) : IsOpenQuotientMap (Quotient.mk (symSetoid m n)) :=
  ⟨Quotient.mk_surjective, continuous_quotient_mk', mk_isOpenMap m n⟩

noncomputable def scaleQ (m n : ℕ) (t : ℝ) : SymProd m n → SymProd m n :=
  Quotient.map (fun x => t • x) (by
    rintro x y ⟨σ, hσ⟩
    exact ⟨σ, fun i => by simp [hσ i]⟩)

lemma scaleQ_mk (m n : ℕ) (t : ℝ) (x : Fin m → Fin n → ℂ) :
    scaleQ m n t (Quotient.mk _ x) = Quotient.mk _ (t • x) := rfl

lemma cont_H (m n : ℕ) :
    Continuous (fun p : unitInterval × SymProd m n => scaleQ m n (1 - (p.1 : ℝ)) p.2) := by
  have hq := (IsOpenQuotientMap.id (X := unitInterval)).prodMap (mk_isOpenQuotientMap m n)
  rw [hq.isQuotientMap.continuous_iff]
  change Continuous (fun p : unitInterval × (Fin m → Fin n → ℂ) =>
    Quotient.mk (symSetoid m n) ((1 - (p.1 : ℝ)) • p.2))
  apply continuous_quotient_mk'.comp
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst))).smul continuous_snd

instance contr (m n : ℕ) : ContractibleSpace (SymProd m n) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨Quotient.mk _ 0, ⟨{
    toFun := fun p => scaleQ m n (1 - (p.1 : ℝ)) p.2
    continuous_toFun := cont_H m n
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro x
    induction x using Quotient.ind with
    | _ x => simp [scaleQ_mk]
  · intro x
    induction x using Quotient.ind with
    | _ x => simp [scaleQ_mk]

theorem solution_aux : ∀ m n : ℕ, SimplyConnectedSpace (SymProd m n) := by
  intro m n
  infer_instance

end OMA.S_mo_134345

theorem OMA.solution : type_of% @OMA.S_mo_134345.main := OMA.S_mo_134345.solution_aux

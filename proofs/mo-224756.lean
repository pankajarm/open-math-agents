import OMAStatements.S_mo_224756
import Mathlib

namespace OMA.W3007

open FirstOrder FirstOrder.Language

universe u v w

theorem snoc_fin0 {M : Type u} (xs : Fin 0 → M) (a : M) :
    (Fin.snoc xs a : Fin 1 → M) = fun _ => a := by
  funext i
  fin_cases i
  simp [Fin.snoc]

theorem nbhd_preimage {S : FirstOrder.Language.{v, w}} {K L : Type u}
    [S.Structure K] [S.Structure L] {n : ℕ} (φ : S.BoundedFormula (Fin n) 1)
    (g : K ↪ₑ[S] L) (c : Fin n → K) :
    g ⁻¹' OMA.S_mo_224756.neighborhood φ (g ∘ c) = OMA.S_mo_224756.neighborhood φ c := by
  ext x
  simp only [Set.mem_preimage, OMA.S_mo_224756.neighborhood, Set.mem_ofPred_eq]
  have h := g.map_boundedFormula φ c (fun _ => x)
  have e2 : (g ∘ fun _ : Fin 1 => x) = fun _ => g x := rfl
  rw [e2] at h
  exact h

theorem nbhd_transfer {S : FirstOrder.Language.{v, w}} {K L : Type u}
    [S.Structure K] [S.Structure L] {n : ℕ} (φ : S.BoundedFormula (Fin n) 1)
    (g : K ↪ₑ[S] L) (c c' : Fin n → K)
    (h : OMA.S_mo_224756.neighborhood φ c = OMA.S_mo_224756.neighborhood φ c') :
    OMA.S_mo_224756.neighborhood φ (g ∘ c) = OMA.S_mo_224756.neighborhood φ (g ∘ c') := by
  let ψ : S.BoundedFormula (Fin n ⊕ Fin n) 0 :=
    BoundedFormula.all ((φ.subst (fun i => Term.var (Sum.inl i))).iff
      (φ.subst (fun i => Term.var (Sum.inr i))))
  have hK : ψ.Realize (Sum.elim c c') (Fin.elim0 : Fin 0 → K) := by
    simp only [ψ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_subst, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    intro a
    rw [snoc_fin0]
    have := congrArg (fun s : Set K => a ∈ s) h
    simpa [OMA.S_mo_224756.neighborhood] using this
  have hL := (g.map_boundedFormula ψ (Sum.elim c c') (Fin.elim0 : Fin 0 → K)).2 hK
  simp only [ψ, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_subst, Term.realize_var, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr] at hL
  ext x
  simp only [OMA.S_mo_224756.neighborhood, Set.mem_ofPred_eq]
  have := hL x
  rw [snoc_fin0] at this
  exact this

end OMA.W3007

open FirstOrder FirstOrder.Language in
open scoped FirstOrder Topology in
theorem OMA.solution : type_of% @OMA.S_mo_224756.main := by
  intro S i _ T n φ _ hMC K L _ _ _ _ _ _ _ _ _ _ _ _ e selected _ hComp hCan t ht c
  obtain ⟨g, hg⟩ := hMC K L e
  have hge : (g : K → L) = e := funext hg
  obtain ⟨W, hW, hWV⟩ := hComp.1 (OMA.S_mo_224756.neighborhood φ c) ⟨c, rfl⟩
  obtain ⟨c', rfl⟩ := hCan W hW
  have hpre := OMA.W3007.nbhd_preimage φ g c'
  have hcomp : (g ∘ c') = (e ∘ c') := by rw [hge]
  rw [hcomp] at hpre
  have hge' : (g ⁻¹' OMA.S_mo_224756.neighborhood φ (e ∘ c')) =
      e ⁻¹' OMA.S_mo_224756.neighborhood φ (e ∘ c') := by rw [hge]
  rw [hge'] at hpre
  rw [hpre] at hWV
  have key := OMA.W3007.nbhd_transfer φ g c c' hWV.symm
  have h1 : (g ∘ c) = (e ∘ c) := by rw [hge]
  rw [h1, hcomp] at key
  rw [key]
  exact ht _ hW

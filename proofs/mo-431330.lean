import OMAStatements.S_mo_431330
import Mathlib

namespace OMA.W271c

open FreeGroup

noncomputable def code (n r : ℕ) (g : FreeGroup (Fin (n + 1))) :
    Fin (r + 2) × (Fin (r + 1) → Fin (n + 1) × Bool) :=
  (⟨min g.toWord.length (r + 1), by omega⟩, fun k => g.toWord.getD k (0, true))

lemma code_inj (n r : ℕ) {g h : FreeGroup (Fin (n + 1))} (hg : FreeGroup.norm g ≤ r + 1)
    (hh : FreeGroup.norm h ≤ r + 1) (he : code n r g = code n r h) : g = h := by
  unfold FreeGroup.norm at hg hh
  apply toWord_injective
  have h1 := congrArg (fun p => (p.1 : ℕ)) he
  have h2 := congrArg Prod.snd he
  simp only [code] at h1 h2
  have hlen : g.toWord.length = h.toWord.length := by omega
  apply List.ext_getElem hlen
  intro k hk1 hk2
  have := congrFun h2 ⟨k, by omega⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
    List.getElem?_eq_getElem hk2, Option.getD_some] at this
  exact this

noncomputable def iota (n : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin (n + 1)) :=
  FreeGroup.map Fin.succ

noncomputable def phi (n : ℕ) (u : FreeGroup (Fin (n + 1))) :
    FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)) :=
  FreeGroup.lift (fun i => if i = 0 then of 0 * u else of i)

lemma phi_of (n : ℕ) (u : FreeGroup (Fin (n + 1))) (i : Fin (n + 1)) :
    phi n u (of i) = if i = 0 then of 0 * u else of i := by
  simp [phi, lift_apply_of]

lemma phi_iota (n : ℕ) (u : FreeGroup (Fin (n + 1))) (x : FreeGroup (Fin n)) :
    phi n u (iota n x) = iota n x := by
  have : (phi n u).comp (iota n) = iota n := by
    apply FreeGroup.ext_hom
    intro a
    simp only [MonoidHom.comp_apply, iota, map.of, phi_of, Fin.succ_ne_zero, if_false]
  exact congrArg (fun f => f x) this

noncomputable def autE (n : ℕ) (v : FreeGroup (Fin n)) :
    FreeGroup (Fin (n + 1)) ≃* FreeGroup (Fin (n + 1)) :=
  MonoidHom.toMulEquiv (phi n (iota n v)) (phi n (iota n v⁻¹))
    (by
      apply FreeGroup.ext_hom
      intro a
      by_cases ha : a = 0
      · subst ha
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        rw [phi_of, if_pos rfl, _root_.map_mul, phi_of, if_pos rfl, phi_iota, _root_.map_inv,
          mul_assoc, inv_mul_cancel, mul_one]
      · simp [phi_of, ha])
    (by
      apply FreeGroup.ext_hom
      intro a
      by_cases ha : a = 0
      · subst ha
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        rw [phi_of, if_pos rfl, _root_.map_mul, phi_of, if_pos rfl, phi_iota, _root_.map_inv,
          mul_assoc, mul_inv_cancel, mul_one]
      · simp [phi_of, ha])

lemma autE_apply (n : ℕ) (v : FreeGroup (Fin n)) (x : FreeGroup (Fin (n + 1))) :
    autE n v x = phi n (iota n v) x := rfl

def wordL (n r : ℕ) (w : Fin r → Fin n) : List (Fin n × Bool) := List.ofFn (fun k => (w k, true))

lemma wordL_red (n r : ℕ) (w : Fin r → Fin n) : FreeGroup.IsReduced (wordL n r w) := by
  unfold FreeGroup.IsReduced
  apply List.Pairwise.isChain
  apply List.pairwise_of_forall_mem_list
  intro a ha b hb _
  simp only [wordL, List.mem_ofFn] at ha hb
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  rfl

lemma wordL_inj (n r : ℕ) {w w' : Fin r → Fin n}
    (h : FreeGroup.mk (wordL n r w) = FreeGroup.mk (wordL n r w')) : w = w' := by
  rw [FreeGroup.Red.exact] at h
  obtain ⟨L, h1, h2⟩ := h
  rw [(wordL_red n r w).red_iff_eq] at h1
  rw [(wordL_red n r w').red_iff_eq] at h2
  have h3 : wordL n r w = wordL n r w' := h1.symm.trans h2
  unfold wordL at h3
  rw [List.ofFn_inj] at h3
  funext k
  exact congrArg Prod.fst (congrFun h3 k)

noncomputable def chi (n : ℕ) : FreeGroup (Fin (n + 1)) →* Multiplicative ℤ :=
  FreeGroup.lift (fun j => if j = 0 then Multiplicative.ofAdd (1 : ℤ) else 1)

lemma chi_iota (n : ℕ) (x : FreeGroup (Fin n)) : chi n (iota n x) = 1 := by
  have : (chi n).comp (iota n) = 1 := by
    apply FreeGroup.ext_hom
    intro a
    simp [chi, iota, map.of, lift_apply_of, Fin.succ_ne_zero]
  exact congrArg (fun f => f x) this

lemma norm_iota_word (n r : ℕ) (w : Fin r → Fin n) :
    FreeGroup.norm (iota n (FreeGroup.mk (wordL n r w))) ≤ r := by
  rw [iota, map.mk]
  refine le_trans FreeGroup.norm_mk_le ?_
  simp [wordL]

lemma upper_inj (n r : ℕ) :
    Function.Injective (fun S : OMA.S_mo_431330.BasisSets n (r + 1) =>
      fun i : Fin (n + 1) => code n r (Classical.choose S.2.1 (of i))) := by
  intro S T hST
  have hS := Classical.choose_spec S.2.1
  have hT := Classical.choose_spec T.2.1
  have mS : ∀ i, Classical.choose S.2.1 (of i) ∈ S.1 := by
    intro i; rw [Set.ext_iff] at hS; exact (hS _).mpr ⟨i, rfl⟩
  have mT : ∀ i, Classical.choose T.2.1 (of i) ∈ T.1 := by
    intro i; rw [Set.ext_iff] at hT; exact (hT _).mpr ⟨i, rfl⟩
  have key : ∀ i, Classical.choose S.2.1 (of i) = Classical.choose T.2.1 (of i) := by
    intro i
    exact code_inj n r (S.2.2 _ (mS i)) (T.2.2 _ (mT i)) (congrFun hST i)
  apply Subtype.ext
  rw [hS, hT]
  ext g
  simp only [Set.mem_range, key]

end OMA.W271c

open FreeGroup OMA.W271c in
theorem OMA.solution : type_of% @OMA.S_mo_431330.main := by
  intro n r
  have hinj := upper_inj n r
  have hfin : Finite (OMA.S_mo_431330.BasisSets n (r + 1)) := Finite.of_injective _ hinj
  have hup : Nat.card (OMA.S_mo_431330.BasisSets n (r + 1)) ≤
      ((r + 2) * ((n + 1) * 2) ^ (r + 1)) ^ (n + 1) := by
    have := Nat.card_le_card_of_injective _ hinj
    refine le_trans this (le_of_eq ?_)
    simp [Nat.card_eq_fintype_card, Fintype.card_prod]
  refine ⟨?_, hup⟩
  let F : (Fin r → Fin n) → OMA.S_mo_431330.BasisSets n (r + 1) := fun w =>
    ⟨Set.range (fun i => autE n (FreeGroup.mk (wordL n r w)) (of i)),
      ⟨autE n (FreeGroup.mk (wordL n r w)), rfl⟩, by
        rintro g ⟨i, rfl⟩
        change FreeGroup.norm (phi n _ (of i)) ≤ r + 1
        rw [phi_of]
        split_ifs
        · refine le_trans (FreeGroup.norm_mul_le _ _) ?_
          rw [FreeGroup.norm_of]
          have := norm_iota_word n r w
          omega
        · rw [FreeGroup.norm_of]; omega⟩
  have hF : Function.Injective F := by
    intro w w' h
    have h1 := congrArg Subtype.val h
    have hmem : (of 0 * iota n (FreeGroup.mk (wordL n r w))) ∈
        Set.range (fun i => autE n (FreeGroup.mk (wordL n r w')) (of i)) := by
      have : (of 0 * iota n (FreeGroup.mk (wordL n r w))) ∈
          Set.range (fun i => autE n (FreeGroup.mk (wordL n r w)) (of i)) :=
        ⟨0, by simp only [autE_apply]; rw [phi_of, if_pos rfl]⟩
      simp only [F] at h1
      rwa [h1] at this
    obtain ⟨i, hi⟩ := hmem
    simp only [autE_apply] at hi
    rw [phi_of] at hi
    split_ifs at hi with hi0
    · have h2 := mul_left_cancel hi
      rw [iota, map.mk, map.mk] at h2
      have h3 : FreeGroup.mk (wordL (n + 1) r (fun k => Fin.succ (w' k))) =
          FreeGroup.mk (wordL (n + 1) r (fun k => Fin.succ (w k))) := by
        simpa [wordL, List.map_ofFn, Function.comp_def] using h2
      have h4 := wordL_inj (n + 1) r h3
      funext k
      exact (Fin.succ_injective _ (congrFun h4 k)).symm
    · exfalso
      have := congrArg (chi n) hi
      simp only [_root_.map_mul, chi_iota, mul_one] at this
      simp [chi, lift_apply_of, hi0] at this
      exact one_ne_zero (ofAdd_eq_one.mp this.symm)
  have := Nat.card_le_card_of_injective F hF
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using this

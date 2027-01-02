import OMAStatements.S_mo_79443_c2
import Mathlib

namespace P79443
open OMA.S_mo_79443_c2 Matroid

lemma coe_rk (M : FinMat) (A : Set ℕ) : ((rk M A : ℕ) : ℕ∞) = M.1.eRk A := by
  refine ENat.natCast_toNat (ne_top_of_le_ne_top ?_ ((M.1.eRk_le_eRank A).trans M.1.eRank_le_encard_ground))
  exact Set.encard_ne_top_iff.2 M.2

lemma rk_mono (M : FinMat) {A B : Set ℕ} (h : A ⊆ B) : rk M A ≤ rk M B := by
  have := M.1.eRk_mono h
  rw [← coe_rk, ← coe_rk] at this
  exact_mod_cast this

lemma rk_le_card (M : FinMat) (A : Finset ℕ) : rk M A ≤ A.card := by
  have := M.1.eRk_le_encard A
  rw [← coe_rk, Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this

lemma rk_del (M : FinMat) (e : ℕ) {A : Set ℕ} (h : A ⊆ M.1.E \ {e}) : rk (del M e) A = rk M A := by
  unfold rk; exact congrArg _ (M.1.restrict_eRk_eq h)

lemma rk_insert_of_mem (M : FinMat) (e : ℕ) {A : Set ℕ} (h : e ∈ M.1.closure A) : rk M (insert e A) = rk M A := by
  unfold rk
  rw [← M.1.eRk_closure_eq (insert e A), closure_insert_eq_of_mem_closure h, eRk_closure_eq]

lemma rk_insert_of_notMem (M : FinMat) (e : ℕ) {A : Set ℕ} (hA : A ⊆ M.1.E) (he : e ∈ M.1.E)
    (h : e ∉ M.1.closure A) : rk M (insert e A) = rk M A + 1 := by
  obtain ⟨I, hI⟩ := M.1.exists_isBasis A
  have h1 : e ∉ M.1.closure I := by rwa [hI.closure_eq_closure]
  have h2 : M.1.Indep (insert e I) := (hI.indep.notMem_closure_iff he).1 h1 |>.1
  have h3 : e ∉ I := fun h' => h1 (M.1.mem_closure_of_mem h' hI.indep.subset_ground)
  have h4 : M.1.eRk (insert e A) = M.1.eRk A + 1 := by
    rw [← hI.eRk_eq_eRk_insert, h2.eRk_eq_encard, Set.encard_insert_of_notMem h3, hI.eRk_eq_encard]
  rw [← coe_rk, ← coe_rk] at h4
  exact_mod_cast h4

lemma rk_con (M : FinMat) (e : ℕ) (he : M.1.Indep {e}) {A : Set ℕ} (h : A ⊆ M.1.E \ {e}) :
    rk M (insert e A) = rk (con M e) A + 1 := by
  obtain ⟨J, hJ⟩ := (M.1 ／ {e}).exists_isBasis A h
  have h1 := he.union_isBasis_union_of_contract_isBasis hJ
  have h3 : e ∉ J := fun h' => (h (hJ.subset h')).2 rfl
  have h4 : M.1.eRk (insert e A) = (con M e).1.eRk A + 1 := by
    have h5 := h1.eRk_eq_encard
    rw [Set.union_singleton, Set.union_singleton, Set.encard_insert_of_notMem h3] at h5
    rw [h5]; exact congrArg (· + 1) hJ.eRk_eq_encard.symm
  rw [← coe_rk, ← coe_rk] at h4
  exact_mod_cast h4

noncomputable def g (M : FinMat) (A : Finset ℕ) : MvPolynomial (Fin 2) ℤ :=
  (MvPolynomial.X 0 - 1) ^ (rk M M.1.E - rk M A) * (MvPolynomial.X 1 - 1) ^ (A.card - rk M A)

lemma split (M : FinMat) (e : ℕ) (he : e ∈ M.1.E) :
    tutte M = ∑ A ∈ (M.2.toFinset.erase e).powerset, (g M A + g M (insert e A)) := by
  have h : M.2.toFinset = insert e (M.2.toFinset.erase e) := (Finset.insert_erase (by simpa using he)).symm
  show ∑ A ∈ M.2.toFinset.powerset, g M A = _
  conv_lhs => rw [h]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase e _), Finset.sum_add_distrib]

lemma sub_of {M : FinMat} {e : ℕ} {A : Finset ℕ} (h : A ∈ (M.2.toFinset.erase e).powerset) :
    (A : Set ℕ) ⊆ M.1.E \ {e} := by
  intro a ha
  have := Finset.mem_powerset.1 h ha
  simp only [Finset.mem_erase, Set.Finite.mem_toFinset] at this
  exact ⟨this.2, this.1⟩

lemma minor_eq {M N : FinMat} {e : ℕ} (h : N.1.E = M.1.E \ {e}) :
    tutte N = ∑ A ∈ (M.2.toFinset.erase e).powerset, g N A := by
  have : N.2.toFinset = M.2.toFinset.erase e := by
    ext a; simp [h, and_comm]
  show ∑ A ∈ N.2.toFinset.powerset, g N A = _
  rw [this]

lemma insE {M : FinMat} {e : ℕ} (he : e ∈ M.1.E) : insert e (M.1.E \ {e}) = M.1.E := by
  simp [he]

lemma t_coloop (M : FinMat) (e : ℕ) (h : M.1.IsColoop e) :
    tutte M = MvPolynomial.X 0 * tutte (del M e) := by
  have he := h.mem_ground
  have hcl : ∀ A : Set ℕ, A ⊆ M.1.E \ {e} → rk M (insert e A) = rk M A + 1 := fun A hA =>
    rk_insert_of_notMem M e (hA.trans Set.sdiff_subset) he fun h' =>
      (hA (isColoop_iff_forall_mem_closure_iff_mem.1 h A |>.1 h')).2 rfl
  rw [split M e he, minor_eq (M := M) (N := del M e) (e := e) rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hs := sub_of hA
  have hr : rk M M.1.E = rk M (M.1.E \ {e}) + 1 := by rw [← hcl _ subset_rfl, insE he]
  have hle := rk_mono M hs
  have hn : e ∉ A := fun h' => (hs h').2 rfl
  unfold g
  rw [Finset.coe_insert, hcl A hs, hr, Finset.card_insert_of_notMem hn, rk_del M e hs,
    show rk (del M e) (del M e).1.E = rk M (M.1.E \ {e}) from rk_del M e subset_rfl,
    Nat.add_sub_add_right, Nat.add_sub_add_right, Nat.sub_add_comm hle, pow_succ]
  ring

lemma t_loop (M : FinMat) (e : ℕ) (h : M.1.IsLoop e) :
    tutte M = MvPolynomial.X 1 * tutte (del M e) := by
  have he := h.mem_ground
  have hcl : ∀ A : Set ℕ, rk M (insert e A) = rk M A := fun A =>
    rk_insert_of_mem M e (h.mem_closure A)
  rw [split M e he, minor_eq (M := M) (N := del M e) (e := e) rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hs := sub_of hA
  have hr : rk M M.1.E = rk M (M.1.E \ {e}) := by rw [← hcl (M.1.E \ {e}), insE he]
  have hle := rk_le_card M A
  have hn : e ∉ A := fun h' => (hs h').2 rfl
  unfold g
  rw [Finset.coe_insert, hcl A, hr, Finset.card_insert_of_notMem hn, rk_del M e hs,
    show rk (del M e) (del M e).1.E = rk M (M.1.E \ {e}) from rk_del M e subset_rfl,
    Nat.sub_add_comm hle, pow_succ]
  ring

lemma t_dc (M : FinMat) (e : ℕ) (he : e ∈ M.1.E) (h1 : ¬ M.1.IsLoop e) (h2 : ¬ M.1.IsColoop e) :
    tutte M = tutte (del M e) + tutte (con M e) := by
  have hi : M.1.Indep {e} := indep_singleton.2 ((not_isLoop_iff he).1 h1)
  have hcl : e ∈ M.1.closure (M.1.E \ {e}) := by
    by_contra h'
    exact h2 ((isColoop_iff_notMem_closure_compl he).2 h')
  rw [split M e he, minor_eq (M := M) (N := del M e) (e := e) rfl, minor_eq (M := M) (N := con M e) (e := e) rfl,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hs := sub_of hA
  have hn : e ∉ A := fun h' => (hs h').2 rfl
  have hr : rk M M.1.E = rk M (M.1.E \ {e}) := by rw [← rk_insert_of_mem M e hcl, insE he]
  have hr' : rk M M.1.E = rk (con M e) (M.1.E \ {e}) + 1 := by rw [← rk_con M e hi subset_rfl, insE he]
  congr 1
  · unfold g
    rw [rk_del M e hs, show rk (del M e) (del M e).1.E = rk M (M.1.E \ {e}) from rk_del M e subset_rfl, hr]
  · unfold g
    rw [Finset.coe_insert, rk_con M e hi hs, hr', Finset.card_insert_of_notMem hn, Nat.add_sub_add_right,
      Nat.add_sub_add_right]
    rfl

lemma t_empty : tutte empty = 1 := by
  have : empty.2.toFinset = ∅ := by
    ext a; simp [empty]
  unfold tutte
  rw [this]
  simp [rk, empty]

lemma empty_of (M : FinMat) (h : M.1.E = ∅) : M = empty :=
  Subtype.ext (ground_eq_empty_iff.1 h)

lemma isthmus_coloop : isthmus.1.IsColoop 0 := by
  rw [isColoop_iff_forall_mem_isBase]
  intro B hB
  have : B = {0} := (freeOn_isBase_iff).1 hB
  simp [this]

lemma loop_loop : loop.1.IsLoop 0 := by
  rw [isLoop_iff]
  have : (loopyOn ({0} : Set ℕ)).loops = {0} := by simp [loops]
  show 0 ∈ (loopyOn ({0} : Set ℕ)).loops
  rw [this]; rfl

lemma t_isthmus : tutte isthmus = MvPolynomial.X 0 := by
  have h : del isthmus 0 = empty := empty_of _ (by simp [del, isthmus])
  rw [t_coloop _ 0 isthmus_coloop, h, t_empty, mul_one]

lemma t_loop1 : tutte loop = MvPolynomial.X 1 := by
  have h : del loop 0 = empty := empty_of _ (by simp [del, loop])
  rw [t_loop _ 0 loop_loop, h, t_empty, mul_one]

lemma cls_rel {p q : MvPolynomial FinMat ℤ} (h : Rel p q) :
    (Ideal.Quotient.mk (Ideal.ofRel Rel) p) = Ideal.Quotient.mk _ q := by
  rw [Ideal.Quotient.eq]
  exact Submodule.subset_span ⟨p, q, h, by ring⟩

noncomputable def ev : MvPolynomial FinMat ℤ →+* MvPolynomial (Fin 2) ℤ :=
  (MvPolynomial.aeval (R := ℤ) tutte).toRingHom

lemma ev_sym (M : FinMat) : ev (sym M) = tutte M := by
  show MvPolynomial.aeval tutte (MvPolynomial.X M) = _
  simp

noncomputable def Phi : K0 →+* MvPolynomial (Fin 2) ℤ :=
  Ideal.Quotient.lift _ ev fun a ha => by
    have : Ideal.ofRel Rel ≤ RingHom.ker ev := by
      refine Submodule.span_le.2 ?_
      rintro x ⟨p, q, h, hx⟩
      have hpq : ev p = ev q := by
        cases h with
        | one => rw [ev_sym, t_empty, map_one]
        | deletion_contraction M e he h1 h2 => rw [map_add, ev_sym, ev_sym, ev_sym, t_dc M e he h1 h2]
        | isthmus M e h => rw [map_mul, ev_sym, ev_sym, ev_sym, t_coloop M e h, t_isthmus]
        | loop M e h => rw [map_mul, ev_sym, ev_sym, ev_sym, t_loop M e h, t_loop1]
      show ev x = 0
      have h' := congrArg ev hx
      rw [map_add, hpq] at h'
      simpa using h'
    exact this ha

lemma Phi_cls (M : FinMat) : Phi (cls M) = tutte M := ev_sym M

noncomputable def Psi : MvPolynomial (Fin 2) ℤ →+* K0 :=
  (MvPolynomial.aeval (R := ℤ) ![cls isthmus, cls loop]).toRingHom

lemma Psi0 : Psi (MvPolynomial.X 0) = cls isthmus := by
  show MvPolynomial.aeval _ _ = _; simp
lemma Psi1 : Psi (MvPolynomial.X 1) = cls loop := by
  show MvPolynomial.aeval _ _ = _; simp

lemma Psi_tutte : ∀ (n : ℕ) (M : FinMat), M.2.toFinset.card = n → Psi (tutte M) = cls M := by
  intro n
  induction n with
  | zero =>
    intro M hM
    have : M.1.E = ∅ := by simpa using hM
    rw [empty_of M this, t_empty, map_one]
    exact (cls_rel Rel.one).symm
  | succ n ih =>
    intro M hM
    obtain ⟨e, he⟩ : ∃ e, e ∈ M.2.toFinset := Finset.card_pos.1 (by omega)
    have he' : e ∈ M.1.E := by simpa using he
    have hc : (M.2.toFinset.erase e).card = n := by rw [Finset.card_erase_of_mem he]; omega
    have hN : ∀ N : FinMat, N.1.E = M.1.E \ {e} → Psi (tutte N) = cls N := fun N hN => ih N (by
      rw [← hc]; congr 1; ext a; simp [hN, and_comm])
    have hd := hN (del M e) rfl
    have hk := hN (con M e) rfl
    by_cases h1 : M.1.IsLoop e
    · rw [t_loop M e h1, map_mul, Psi1, hd]
      exact (cls_rel (Rel.loop M e h1)).symm
    by_cases h2 : M.1.IsColoop e
    · rw [t_coloop M e h2, map_mul, Psi0, hd]
      exact (cls_rel (Rel.isthmus M e h2)).symm
    · rw [t_dc M e he' h1 h2, map_add, hd, hk]
      exact (cls_rel (Rel.deletion_contraction M e he' h1 h2)).symm

lemma left : Psi.comp Phi = RingHom.id K0 := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun M => ?_)
  show Psi (Phi (cls M)) = cls M
  rw [Phi_cls, Psi_tutte _ M rfl]

lemma right : Phi.comp Psi = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
  show Phi (Psi (MvPolynomial.X i)) = MvPolynomial.X i
  fin_cases i
  · show Phi (Psi (MvPolynomial.X 0)) = MvPolynomial.X 0
    rw [Psi0, Phi_cls, t_isthmus]
  · show Phi (Psi (MvPolynomial.X 1)) = MvPolynomial.X 1
    rw [Psi1, Phi_cls, t_loop1]

end P79443

theorem OMA.solution : type_of% @OMA.S_mo_79443_c2.main := by
  have key : ∀ M, P79443.Phi (OMA.S_mo_79443_c2.cls M) = OMA.S_mo_79443_c2.tutte M := P79443.Phi_cls
  refine ⟨⟨RingEquiv.ofRingHom P79443.Phi P79443.Psi P79443.right P79443.left,
    (key _).trans P79443.t_isthmus, (key _).trans P79443.t_loop1, key⟩, fun M N => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← key, ← key, h]
  · rw [← P79443.Psi_tutte _ M rfl, ← P79443.Psi_tutte _ N rfl, h]

import OMAStatements.S_mo_21923

namespace OMA.S_mo_21923_Proof

open OMA.S_mo_21923

private lemma add_left_cancel_G (G : AbGroup) {a b c : G.Carrier}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (fun z => G.add (G.neg a) z) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_comm (G.neg a) a, G.add_neg_cancel,
      G.zero_add, G.zero_add] at h1
  exact h1

private lemma sub_eq_zero_iff_G (G : AbGroup) (x y : G.Carrier) :
    G.add x (G.neg y) = G.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => G.add z y) h
    rw [G.add_assoc, G.add_comm (G.neg y) y, G.add_neg_cancel, G.add_zero, G.zero_add] at h1
    exact h1
  · rintro rfl
    exact G.add_neg_cancel x

private lemma I_comp_a (E : DiffKExactSeq) (ω : E.Form.Carrier) :
    E.I.toFun (E.a.toFun ω) = E.K_top.zero :=
  (E.exact_at_Khat (E.a.toFun ω)).2 ⟨ω, rfl⟩

private lemma a_eq_iff (E : DiffKExactSeq) (ω₁ ω₂ : E.Form.Carrier) :
    E.a.toFun ω₁ = E.a.toFun ω₂ ↔
      ∃ x : E.K_prev.Carrier, E.ch.toFun x = E.Form.add ω₁ (E.Form.neg ω₂) := by
  rw [← sub_eq_zero_iff_G E.K_hat, ← E.a.map_neg, ← E.a.map_add, E.exact_at_Form]

private lemma decomp_exists (E : DiffKExactSeq) (s : AbHom E.K_top E.K_hat)
    (hs : ∀ y : E.K_top.Carrier, E.I.toFun (s.toFun y) = y) (u : E.K_hat.Carrier) :
    ∃ (y : E.K_top.Carrier) (ω : E.Form.Carrier),
      E.K_hat.add (s.toFun y) (E.a.toFun ω) = u := by
  refine ⟨E.I.toFun u, ?_⟩
  have hker : E.I.toFun (E.K_hat.add u (E.K_hat.neg (s.toFun (E.I.toFun u)))) = E.K_top.zero := by
    rw [E.I.map_add, E.I.map_neg, hs, E.K_top.add_neg_cancel]
  rcases (E.exact_at_Khat _).1 hker with ⟨ω, hω⟩
  refine ⟨ω, ?_⟩
  rw [hω, E.K_hat.add_comm (s.toFun (E.I.toFun u)), E.K_hat.add_assoc,
      E.K_hat.add_comm (E.K_hat.neg _), E.K_hat.add_neg_cancel, E.K_hat.add_zero]

private lemma decomp_eq_iff (E : DiffKExactSeq) (s : AbHom E.K_top E.K_hat)
    (hs : ∀ y : E.K_top.Carrier, E.I.toFun (s.toFun y) = y)
    (y₁ y₂ : E.K_top.Carrier) (ω₁ ω₂ : E.Form.Carrier) :
    E.K_hat.add (s.toFun y₁) (E.a.toFun ω₁) = E.K_hat.add (s.toFun y₂) (E.a.toFun ω₂) ↔
      y₁ = y₂ ∧ ∃ x : E.K_prev.Carrier, E.ch.toFun x = E.Form.add ω₁ (E.Form.neg ω₂) := by
  constructor
  · intro h
    have hy : y₁ = y₂ := by
      have hI := congrArg E.I.toFun h
      rw [E.I.map_add, E.I.map_add, hs, hs, I_comp_a, I_comp_a,
          E.K_top.add_zero, E.K_top.add_zero] at hI
      exact hI
    subst hy
    have ha : E.a.toFun ω₁ = E.a.toFun ω₂ := add_left_cancel_G E.K_hat h
    exact ⟨rfl, (a_eq_iff E ω₁ ω₂).1 ha⟩
  · rintro ⟨rfl, hch⟩
    have ha : E.a.toFun ω₁ = E.a.toFun ω₂ := (a_eq_iff E ω₁ ω₂).2 hch
    rw [ha]

private lemma part1 (E : DiffKExactSeq) (hForm : ∀ ω : E.Form.Carrier, ω = E.Form.zero) :
    (∀ u v : E.K_hat.Carrier, E.I.toFun u = E.I.toFun v → u = v) ∧
    (∀ y : E.K_top.Carrier, ∃ u : E.K_hat.Carrier, E.I.toFun u = y) := by
  refine ⟨?_, E.I_surj⟩
  intro u v huv
  have hker : E.I.toFun (E.K_hat.add u (E.K_hat.neg v)) = E.K_top.zero := by
    rw [E.I.map_add, E.I.map_neg, huv, E.K_top.add_neg_cancel]
  rcases (E.exact_at_Khat _).1 hker with ⟨ω, hω⟩
  rw [hForm ω, E.a.map_zero] at hω
  exact (sub_eq_zero_iff_G E.K_hat u v).1 hω.symm

private lemma part2 (E : DiffKExactSeq) (hTop : ∀ y : E.K_top.Carrier, y = E.K_top.zero) :
    (∀ u : E.K_hat.Carrier, ∃ ω : E.Form.Carrier, E.a.toFun ω = u) ∧
    (∀ ω₁ ω₂ : E.Form.Carrier,
      E.a.toFun ω₁ = E.a.toFun ω₂ ↔
        ∃ x : E.K_prev.Carrier, E.ch.toFun x = E.Form.add ω₁ (E.Form.neg ω₂)) :=
  ⟨fun u => (E.exact_at_Khat u).1 (hTop (E.I.toFun u)), a_eq_iff E⟩

private lemma part3 (E : DiffKExactSeq) (hPrev : ∀ x : E.K_prev.Carrier, x = E.K_prev.zero)
    (s : AbHom E.K_top E.K_hat) (hs : ∀ y : E.K_top.Carrier, E.I.toFun (s.toFun y) = y) :
    (∀ ω₁ ω₂ : E.Form.Carrier, E.a.toFun ω₁ = E.a.toFun ω₂ → ω₁ = ω₂) ∧
    (∀ y₁ y₂ : E.K_top.Carrier, ∀ ω₁ ω₂ : E.Form.Carrier,
      E.K_hat.add (s.toFun y₁) (E.a.toFun ω₁) = E.K_hat.add (s.toFun y₂) (E.a.toFun ω₂) →
      y₁ = y₂ ∧ ω₁ = ω₂) ∧
    (∀ u : E.K_hat.Carrier, ∃ (y : E.K_top.Carrier) (ω : E.Form.Carrier),
      E.K_hat.add (s.toFun y) (E.a.toFun ω) = u) := by
  have ha_inj : ∀ ω₁ ω₂ : E.Form.Carrier, E.a.toFun ω₁ = E.a.toFun ω₂ → ω₁ = ω₂ := by
    intro ω₁ ω₂ h
    rcases (a_eq_iff E ω₁ ω₂).1 h with ⟨x, hx⟩
    rw [hPrev x, E.ch.map_zero] at hx
    exact (sub_eq_zero_iff_G E.Form ω₁ ω₂).1 hx.symm
  refine ⟨ha_inj, ?_, decomp_exists E s hs⟩
  intro y₁ y₂ ω₁ ω₂ h
  rcases (decomp_eq_iff E s hs y₁ y₂ ω₁ ω₂).1 h with ⟨hy, x, hx⟩
  rw [hPrev x, E.ch.map_zero] at hx
  exact ⟨hy, (sub_eq_zero_iff_G E.Form ω₁ ω₂).1 hx.symm⟩

private lemma part4 (E : DiffKExactSeq) :
    ((∀ ω : E.Form.Carrier, ∃ x : E.K_prev.Carrier, E.ch.toFun x = ω) →
      (∀ ω : E.Form.Carrier, E.a.toFun ω = E.K_hat.zero) ∧
      (∀ u v : E.K_hat.Carrier, E.I.toFun u = E.I.toFun v → u = v) ∧
      (∀ y : E.K_top.Carrier, ∃ u : E.K_hat.Carrier, E.I.toFun u = y)) ∧
    (∀ s : AbHom E.K_top E.K_hat, (∀ y : E.K_top.Carrier, E.I.toFun (s.toFun y) = y) →
      (∀ u : E.K_hat.Carrier, ∃ (y : E.K_top.Carrier) (ω : E.Form.Carrier),
        E.K_hat.add (s.toFun y) (E.a.toFun ω) = u) ∧
      (∀ y₁ y₂ : E.K_top.Carrier, ∀ ω₁ ω₂ : E.Form.Carrier,
        E.K_hat.add (s.toFun y₁) (E.a.toFun ω₁) = E.K_hat.add (s.toFun y₂) (E.a.toFun ω₂) ↔
        y₁ = y₂ ∧ ∃ x : E.K_prev.Carrier, E.ch.toFun x = E.Form.add ω₁ (E.Form.neg ω₂))) := by
  constructor
  · intro hch
    have ha0 : ∀ ω : E.Form.Carrier, E.a.toFun ω = E.K_hat.zero :=
      fun ω => (E.exact_at_Form ω).2 (hch ω)
    refine ⟨ha0, ?_, E.I_surj⟩
    intro u v huv
    have hker : E.I.toFun (E.K_hat.add u (E.K_hat.neg v)) = E.K_top.zero := by
      rw [E.I.map_add, E.I.map_neg, huv, E.K_top.add_neg_cancel]
    rcases (E.exact_at_Khat _).1 hker with ⟨ω, hω⟩
    rw [ha0 ω] at hω
    exact (sub_eq_zero_iff_G E.K_hat u v).1 hω.symm
  · intro s hs
    exact ⟨decomp_exists E s hs, decomp_eq_iff E s hs⟩

end OMA.S_mo_21923_Proof

theorem OMA.solution : type_of% @OMA.S_mo_21923.main :=
  ⟨OMA.S_mo_21923_Proof.part1,
   OMA.S_mo_21923_Proof.part2,
   OMA.S_mo_21923_Proof.part3,
   OMA.S_mo_21923_Proof.part4⟩

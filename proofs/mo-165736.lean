import OMAStatements.S_mo_165736

open OMA.S_mo_165736

private def stdVec (i : Fin 3) : Vec := fun j => if j = i then 1 else 0

private lemma stdVec_mem_cut_id (i : Fin 3) (d : Fin 4) (h : i.val < d.val) :
    stdVec i ∈ cut (LinearEquiv.refl ℂ Vec) d := by
  refine ⟨stdVec i, ?_, rfl⟩
  intro j hj
  have hne : j ≠ i := fun heq => by subst heq; omega
  simp [stdVec, hne]

private lemma pairing_stdVec_cut_id (i : Fin 3) (d : Fin 4) (h : d.val ≤ i.val)
    (x : Vec) (hx : x ∈ cut (LinearEquiv.refl ℂ Vec) d) :
    pairing (stdVec i) x = 0 := by
  obtain ⟨v, hv, rfl⟩ := hx
  unfold pairing
  rw [Finset.sum_eq_single i]
  · simp [stdVec, hv i h]
  · intro j _ hji
    simp [stdVec, hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma pairing_stdVec_self (i : Fin 3) : pairing (stdVec i) (stdVec i) = 1 := by
  unfold pairing
  rw [Finset.sum_eq_single i]
  · simp [stdVec]
  · intro j _ hji
    simp [stdVec, hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private def shear01 (c : ℂ) : Vec ≃ₗ[ℂ] Vec where
  toFun v := ![v 0, c * v 0 + v 1, v 2]
  invFun v := ![v 0, -c * v 0 + v 1, v 2]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by ext i; fin_cases i <;> simp <;> ring
  right_inv v := by ext i; fin_cases i <;> simp <;> ring

private def shear12 (c : ℂ) : Vec ≃ₗ[ℂ] Vec where
  toFun v := ![v 0, v 1, c * v 1 + v 2]
  invFun v := ![v 0, v 1, -c * v 1 + v 2]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by ext i; fin_cases i <;> simp <;> ring
  right_inv v := by ext i; fin_cases i <;> simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_165736.main := by
  intro D _ _ p q honto hsmall
  -- Step 1: Show p.val ≠ 0
  have hp0 : p.val.val ≠ 0 := by
    intro h0
    have hpair : pairing (0 : Vec) (stdVec 0) = 0 := by simp [pairing]
    obtain ⟨⟨F, ⟨g, hg⟩, ha, _⟩⟩ := (honto (stdVec 0) 0).mpr hpair
    rw [hg p] at ha
    obtain ⟨v, hv, hgv⟩ := ha
    have hv0 : v = 0 := by
      ext i
      exact hv i (by omega)
    rw [hv0, map_zero] at hgv
    have h1 := congrFun hgv 0
    simp [stdVec] at h1
  -- Step 2: Show q.val ≠ 3
  have hq3 : q.val.val ≠ 3 := by
    intro h3
    have hpair : pairing (stdVec 0) (0 : Vec) = 0 := by simp [pairing]
    obtain ⟨⟨F, ⟨g, hg⟩, _, hb⟩⟩ := (honto 0 (stdVec 0)).mpr hpair
    rw [hg q] at hb
    have hmem : stdVec 0 ∈ cut g q.val := by
      refine ⟨g.symm (stdVec 0), ?_, g.apply_symm_apply _⟩
      intro i hi
      omega
    have h0 := hb (stdVec 0) hmem
    rw [pairing_stdVec_self] at h0
    exact one_ne_zero h0
  -- Step 3: Show p.val ≤ q.val
  have hpq : p.val.val ≤ q.val.val := by
    by_contra hlt
    push Not at hlt
    have hq_lt3 : q.val.val < 3 := by omega
    let idx : Fin 3 := ⟨q.val.val, hq_lt3⟩
    have hfib : Nonempty (Fiber D p q (stdVec idx) (stdVec idx)) := by
      refine ⟨⟨fun k => cut (LinearEquiv.refl ℂ Vec) k.val,
        ⟨LinearEquiv.refl ℂ Vec, fun _ => rfl⟩,
        stdVec_mem_cut_id idx p.val hlt,
        pairing_stdVec_cut_id idx q.val le_rfl⟩⟩
    have h0 := (honto (stdVec idx) (stdVec idx)).mp hfib
    rw [pairing_stdVec_self] at h0
    exact one_ne_zero h0
  -- Step 4: Now 1 ≤ p.val ≤ q.val ≤ 2, so p.val = 1 or p.val = 2
  have hp_cases : p.val.val = 1 ∨ p.val.val = 2 := by omega
  rcases hp_cases with hp1 | hp2
  · -- Case p.val = 1 (and q.val ∈ {1, 2}): take a = 0, b = stdVec 2
    have hpair : pairing (stdVec 2) (0 : Vec) = 0 := by simp [pairing]
    have hcodim : orbitCodim (0 : Vec) (stdVec 2) ≤ 2 := by
      have hne : stdVec 2 ≠ (0 : Vec) := fun h => by
        have := congrFun h 2; simp [stdVec] at this
      simp [orbitCodim, hne]
    have hfin : Finite (Fiber D p q 0 (stdVec 2)) := hsmall 0 (stdVec 2) hpair hcodim
    let mkFib (c : ℂ) : Fiber D p q 0 (stdVec 2) :=
      ⟨fun k => cut (shear01 c) k.val, ⟨shear01 c, fun _ => rfl⟩,
        ⟨0, fun _ _ => rfl, map_zero _⟩,
        by
          rintro x ⟨v, hv, rfl⟩
          have hv2 : v 2 = 0 := hv 2 (by omega)
          unfold pairing
          rw [Finset.sum_eq_single 2]
          · simp [stdVec, shear01, hv2]
          · intro j _ hj; simp [stdVec, hj]
          · intro h; exact (h (Finset.mem_univ 2)).elim⟩
    have hinj : Function.Injective mkFib := by
      intro c₁ c₂ heq
      have hset : cut (shear01 c₁) p.val = cut (shear01 c₂) p.val :=
        congrFun (congrArg Subtype.val heq) p
      have hmem : shear01 c₁ (stdVec 0) ∈ cut (shear01 c₁) p.val :=
        ⟨stdVec 0, fun i hi => by fin_cases i <;> simp [stdVec] at hi ⊢ <;> omega, rfl⟩
      rw [hset] at hmem
      obtain ⟨v, hv, hgv⟩ := hmem
      have hv1 : v 1 = 0 := hv 1 (by omega)
      have h0 := congrFun hgv 0
      have h1 := congrFun hgv 1
      simp [shear01, stdVec, hv1] at h0 h1
      rw [h0, mul_one] at h1
      exact h1.symm
    have : Finite ℂ := Finite.of_injective mkFib hinj
    exact not_finite ℂ
  · -- Case p.val = 2 (and q.val = 2): take a = stdVec 0, b = 0
    have hpair : pairing (0 : Vec) (stdVec 0) = 0 := by simp [pairing]
    have hcodim : orbitCodim (stdVec 0) (0 : Vec) ≤ 2 := by
      have hne : stdVec 0 ≠ (0 : Vec) := fun h => by
        have := congrFun h 0; simp [stdVec] at this
      simp [orbitCodim, hne]
    have hfin : Finite (Fiber D p q (stdVec 0) 0) := hsmall (stdVec 0) 0 hpair hcodim
    let mkFib (c : ℂ) : Fiber D p q (stdVec 0) 0 :=
      ⟨fun k => cut (shear12 c) k.val, ⟨shear12 c, fun _ => rfl⟩,
        ⟨stdVec 0, fun i hi => by fin_cases i <;> simp [stdVec] at hi ⊢ <;> omega,
          by ext i; fin_cases i <;> simp [shear12, stdVec]⟩,
        fun _ _ => by simp [pairing]⟩
    have hinj : Function.Injective mkFib := by
      intro c₁ c₂ heq
      have hset : cut (shear12 c₁) p.val = cut (shear12 c₂) p.val :=
        congrFun (congrArg Subtype.val heq) p
      have hmem : shear12 c₁ (stdVec 1) ∈ cut (shear12 c₁) p.val :=
        ⟨stdVec 1, fun i hi => by fin_cases i <;> simp [stdVec] at hi ⊢ <;> omega, rfl⟩
      rw [hset] at hmem
      obtain ⟨v, hv, hgv⟩ := hmem
      have hv2 : v 2 = 0 := hv 2 (by omega)
      have h1 := congrFun hgv 1
      have h2 := congrFun hgv 2
      simp [shear12, stdVec, hv2] at h1 h2
      rw [h1, mul_one] at h2
      exact h2.symm
    have : Finite ℂ := Finite.of_injective mkFib hinj
    exact not_finite ℂ

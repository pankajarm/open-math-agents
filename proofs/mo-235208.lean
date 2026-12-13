import OMAStatements.S_mo_235208
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_235208

namespace OMA.P235208

variable {K V : Type} {R : CommRingData K}

theorem m_add_zero (M : ModData R V) (x : V) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem m_idem (M : ModData R V) (x : V) (h : M.add x x = x) : x = M.zero := by
  have h2 : M.add (M.add x x) (M.neg x) = M.add x (M.neg x) := by rw [h]
  rw [M.add_assoc, M.add_neg, m_add_zero] at h2
  exact h2

theorem m_neg_unique (M : ModData R V) (y z : V) (h : M.add y z = M.zero) :
    z = M.neg y := by
  calc z = M.add z M.zero := (m_add_zero M z).symm
    _ = M.add z (M.add y (M.neg y)) := by rw [M.add_neg]
    _ = M.add (M.add y z) (M.neg y) := by
        rw [← M.add_assoc, M.add_comm z y]
    _ = M.neg y := by rw [h, M.zero_add]

theorem m_neg_neg (M : ModData R V) (x : V) : M.neg (M.neg x) = x := by
  symm
  apply m_neg_unique
  rw [M.add_comm]
  exact M.add_neg x

theorem m_smul_zero (M : ModData R V) (a : K) : M.smul a M.zero = M.zero := by
  apply m_idem
  rw [← M.smul_add, M.zero_add]

theorem r_add_zero (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem m_zero_smul (M : ModData R V) (x : V) : M.smul R.zero x = M.zero := by
  apply m_idem
  rw [← M.add_smul, R.zero_add]

theorem m_neg_smul (M : ModData R V) (a : K) (x : V) :
    M.smul (R.neg a) x = M.neg (M.smul a x) := by
  apply m_neg_unique
  rw [← M.add_smul, R.add_neg, m_zero_smul]

theorem r_neg_neg (a : K) : R.neg (R.neg a) = a := by
  have h : ∀ y z : K, R.add y z = R.zero → z = R.neg y := by
    intro y z h
    calc z = R.add z R.zero := (r_add_zero z).symm
      _ = R.add z (R.add y (R.neg y)) := by rw [R.add_neg]
      _ = R.add (R.add y z) (R.neg y) := by
          rw [← R.add_assoc, R.add_comm z y]
      _ = R.neg y := by rw [h, R.zero_add]
  symm
  apply h
  rw [R.add_comm]
  exact R.add_neg a

theorem op_zero {M : ModData R V} (D : LinOp M) : D.apply M.zero = M.zero := by
  apply m_idem
  rw [← D.map_add, M.zero_add]

theorem add_map_zero {W : Type} (M : ModData R V) (N : ModData R W) (f : V → W)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) : f M.zero = N.zero := by
  apply m_idem
  rw [← hf, M.zero_add]

theorem gauge_eig {W : Type} {M : ModData R V} {N : ModData R W}
    (D₁ : LinOp M) (D₂ : LinOp N) (U : GaugeEquiv D₁ D₂) (lam : K) (v : V) :
    Eigenspace D₁ lam v ↔ Eigenspace D₂ lam (U.toFun v) := by
  unfold Eigenspace
  constructor
  · intro h
    rw [← U.intertwine, h, U.map_smul]
  · intro h
    rw [← U.intertwine, ← U.map_smul] at h
    have := congrArg U.invFun h
    rw [U.left_inv, U.left_inv] at this
    exact this

theorem gauge_spec {W : Type} {M : ModData R V} {N : ModData R W}
    (D₁ : LinOp M) (D₂ : LinOp N) (U : GaugeEquiv D₁ D₂) (lam : K) :
    IsEigenvalue D₁ lam ↔ IsEigenvalue D₂ lam := by
  have h0 : U.toFun M.zero = N.zero := add_map_zero M N U.toFun U.map_add
  constructor
  · rintro ⟨v, hv, he⟩
    refine ⟨U.toFun v, ?_, (gauge_eig D₁ D₂ U lam v).1 he⟩
    intro h
    apply hv
    have := congrArg U.invFun (h.trans h0.symm)
    rwa [U.left_inv, U.left_inv] at this
  · rintro ⟨w, hw, he⟩
    refine ⟨U.invFun w, ?_, ?_⟩
    · intro h
      apply hw
      rw [← U.right_inv w, h, h0]
    · rw [gauge_eig D₁ D₂ U lam, U.right_inv]
      exact he

theorem chir_eig {M : ModData R V} (D : LinOp M) (Γ : ChiralityOp D) (lam : K) (v : V)
    (h : Eigenspace D lam v) : Eigenspace D (R.neg lam) (Γ.toFun v) := by
  unfold Eigenspace at *
  have h1 := Γ.anticomm v
  rw [h, Γ.map_smul] at h1
  rw [m_neg_smul, h1, m_neg_neg]

theorem chir_spec {M : ModData R V} (D : LinOp M) (Γ : ChiralityOp D) (lam : K) :
    IsEigenvalue D lam → IsEigenvalue D (R.neg lam) := by
  rintro ⟨v, hv, he⟩
  have h0 : Γ.toFun M.zero = M.zero := add_map_zero M M Γ.toFun Γ.map_add
  refine ⟨Γ.toFun v, ?_, chir_eig D Γ lam v he⟩
  intro h
  apply hv
  have := congrArg Γ.invFun (h.trans h0.symm)
  rwa [Γ.left_inv, Γ.left_inv] at this

theorem twist_spec {M : ModData R V} (r : Nat) (hr : 0 < r) (D : LinOp M) (lam : K) :
    IsEigenvalue (trivialTwistOp r D) lam ↔ IsEigenvalue D lam := by
  constructor
  · rintro ⟨f, hf, he⟩
    by_contra hne
    apply hf
    funext i
    by_contra hi
    apply hne
    refine ⟨f i, hi, ?_⟩
    exact congrFun he i
  · rintro ⟨v, hv, he⟩
    refine ⟨coordEmbed (M := M) ⟨0, hr⟩ v, ?_, ?_⟩
    · intro h
      apply hv
      have := congrFun h ⟨0, hr⟩
      simpa [coordEmbed, finPowMod] using this
    · funext j
      show D.apply (coordEmbed (M := M) ⟨0, hr⟩ v j) = M.smul lam (coordEmbed (M := M) ⟨0, hr⟩ v j)
      unfold coordEmbed
      split_ifs
      · exact he
      · rw [op_zero, m_smul_zero]

theorem circ_spec (s lam : Int) :
    IsEigenvalue (circleDirac s) lam ↔ ∃ n : Int, lam = 2 * n + s := by
  constructor
  · rintro ⟨f, hf, he⟩
    have : ∃ n, f n ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf (funext hc)
    obtain ⟨n, hn⟩ := this
    have h := congrFun he n
    change (2 * n + s) * f n = lam * f n at h
    exact ⟨n, (mul_right_cancel₀ hn h).symm⟩
  · rintro ⟨n, rfl⟩
    refine ⟨fun m => if m = n then 1 else 0, ?_, ?_⟩
    · intro h
      have := congrFun h n
      simp only at this
      exact absurd this one_ne_zero
    · funext m
      change (2 * m + s) * (if m = n then 1 else 0) = (2 * n + s) * (if m = n then 1 else 0)
      split_ifs with hm
      · rw [hm]
      · simp

theorem dsum_spec {V₁ V₂ : Type} {M₁ : ModData R V₁} {M₂ : ModData R V₂}
    (D₁ : LinOp M₁) (D₂ : LinOp M₂) (lam : K) :
    IsEigenvalue (dirSumOp D₁ D₂) lam ↔ IsEigenvalue D₁ lam ∨ IsEigenvalue D₂ lam := by
  constructor
  · rintro ⟨⟨v1, v2⟩, hv, he⟩
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    by_cases h1 : v1 = M₁.zero
    · right
      refine ⟨v2, ?_, e2⟩
      intro h2
      apply hv
      rw [h1, h2]
      rfl
    · left
      exact ⟨v1, h1, e1⟩
  · rintro (⟨v, hv, he⟩ | ⟨v, hv, he⟩)
    · refine ⟨(v, M₂.zero), ?_, ?_⟩
      · intro h
        exact hv (congrArg Prod.fst h)
      · exact Prod.ext he (by
          show D₂.apply M₂.zero = M₂.smul lam M₂.zero
          rw [op_zero, m_smul_zero])
    · refine ⟨(M₁.zero, v), ?_, ?_⟩
      · intro h
        exact hv (congrArg Prod.snd h)
      · exact Prod.ext (by
          show D₁.apply M₁.zero = M₁.smul lam M₁.zero
          rw [op_zero, m_smul_zero]) he

end OMA.P235208

open OMA.P235208 in
theorem OMA.solution : type_of% @OMA.S_mo_235208.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K V W R M N D₁ D₂ U lam
    exact ⟨gauge_eig D₁ D₂ U lam, gauge_spec D₁ D₂ U lam⟩
  · intro K V R M D J lam
    refine ⟨?_, ?_⟩
    · intro v h
      unfold Eigenspace at *
      rw [← J.comm, h, J.map_smul]
    · rintro hσ ⟨v, hv, he⟩
      have h0 : J.toFun M.zero = M.zero := add_map_zero M M J.toFun J.map_add
      refine ⟨v, hv, ?_⟩
      have : Eigenspace D (J.σ lam) (J.toFun v) := by
        unfold Eigenspace at *
        rw [← J.comm, he, J.map_smul]
      rwa [hσ] at this
  · intro K V R M D Γ lam
    constructor
    · exact chir_spec D Γ lam
    · intro h
      have := chir_spec D Γ _ h
      rwa [r_neg_neg] at this
  · intro K V R M D c mu
    constructor
    · rintro ⟨v, hv, he⟩
      refine ⟨v, hv, ?_⟩
      unfold Eigenspace at *
      change M.add (D.apply v) (M.smul c v) = M.smul mu v at he
      rw [M.add_smul, m_neg_smul, ← he, M.add_assoc, M.add_neg, m_add_zero]
    · rintro ⟨v, hv, he⟩
      refine ⟨v, hv, ?_⟩
      unfold Eigenspace at *
      change M.add (D.apply v) (M.smul c v) = M.smul mu v
      rw [he, M.add_smul, m_neg_smul, M.add_assoc, M.add_comm (M.neg _), M.add_neg,
        m_add_zero]
  · intro K V₁ V₂ R M₁ M₂ D₁ D₂ lam
    exact dsum_spec D₁ D₂ lam
  · intro K V R M r hr D lam
    refine ⟨twist_spec r hr D lam, ?_⟩
    intro v hv he
    refine ⟨?_, ?_⟩
    · intro k
      refine ⟨?_, ?_⟩
      · intro h
        apply hv
        have := congrFun h k
        simpa [coordEmbed, finPowMod] using this
      · funext j
        show D.apply (coordEmbed (M := M) k v j) = M.smul lam (coordEmbed (M := M) k v j)
        unfold coordEmbed
        split_ifs
        · exact he
        · rw [op_zero, m_smul_zero]
    · intro k₁ k₂ hk h
      apply hv
      have := congrFun h k₁
      simpa [coordEmbed, hk, finPowMod] using this
  · intro K V R M D B lam mu v hD hB
    unfold Eigenspace at *
    change M.add (D.apply v) (B.apply v) = _
    rw [hD, hB, M.add_smul]
  · exact circ_spec
  · refine ⟨(circ_spec 0 0).2 ⟨0, rfl⟩, ?_, ?_⟩
    · intro h
      obtain ⟨n, hn⟩ := (circ_spec 1 0).1 h
      omega
    · rintro lam ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := (circ_spec 0 lam).1 h1
      obtain ⟨m, hm⟩ := (circ_spec 1 lam).1 h2
      omega
  · intro s k lam
    refine ⟨gauge_spec _ _ (circleLargeGauge s k) lam,
      gauge_eig _ _ (circleLargeGauge s k) lam, ?_⟩
    rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := (circ_spec s lam).1 h1
    obtain ⟨m, hm⟩ := (circ_spec (s + 1) lam).1 h2
    omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro lam
      rw [dsum_spec, circ_spec, circ_spec]
      rcases Int.emod_two_eq_zero_or_one lam with h | h
      · left
        exact ⟨lam / 2, by omega⟩
      · right
        exact ⟨lam / 2, by omega⟩
    · intro h
      rw [twist_spec 2 (by norm_num), circ_spec] at h
      obtain ⟨n, hn⟩ := h
      omega
    · rw [twist_spec 2 (by norm_num), circ_spec]
      exact ⟨0, rfl⟩
    · intro lam
      refine ⟨?_, ?_⟩
      · rw [circ_spec, circ_spec]
        constructor
        · rintro ⟨n, hn⟩
          exact ⟨-n, by omega⟩
        · rintro ⟨n, hn⟩
          exact ⟨-n, by omega⟩
      · intro v hv
        exact chir_eig (circleDirac 0) circleChirality lam v hv

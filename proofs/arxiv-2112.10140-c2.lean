import OMAStatements.S_arxiv_2112_10140_c2
import Mathlib

namespace SenProof
open OMA.S_arxiv_2112_10140_c2

lemma prod_desc {F : Type*} [Field F] (m n : ℕ) :
    ∏ k ∈ Finset.range n, ((k : F) - m) = (-1) ^ n * (n.factorial : F) * (m.choose n : F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    have h : ((m.choose (n + 1) : F)) * (n + 1) = (m.choose n : F) * ((m : F) - n) := by
      rcases le_or_gt n m with h | h
      · have := Nat.choose_succ_right_eq m n
        rw [← Nat.cast_sub h]
        exact_mod_cast congrArg (Nat.cast : ℕ → F) this
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    push_cast
    linear_combination (-1) ^ (n) * (n.factorial : F) * h

lemma prod_asc {F : Type*} [Field F] (m n : ℕ) :
    ∏ k ∈ Finset.range n, ((k : F) + (m + 1)) = (n.factorial : F) * ((n + m).choose m : F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    have h : (n + 1 + m).choose m * (n + 1) = (n + m).choose m * (n + m + 1) := by
      have h1 := Nat.add_choose_mul_factorial_mul_factorial n m
      have h2 := Nat.add_choose_mul_factorial_mul_factorial (n + 1) m
      rw [show n + 1 + m = (n + m) + 1 by ring, Nat.factorial_succ (n + m), ← h1, Nat.factorial_succ] at h2
      have hp : 0 < n.factorial * m.factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hp
      rw [show n + 1 + m = (n + m) + 1 by ring]
      linarith
    have h' : ((n + 1 + m).choose m : F) * (n + 1) = (n + m).choose m * (n + m + 1) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → F) h
    push_cast
    linear_combination -(n.factorial : F) * h'

lemma hasSum_binom {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] (x : F) (hx : ‖x‖ < 1) (r : ℤ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : F) * ∏ k ∈ Finset.range n, ((k : F) - r)) ((1 - x) ^ r) := by
  have hf : ∀ n : ℕ, (n.factorial : F) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  rcases lt_or_ge r 0 with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = -((m : ℤ) + 1) := ⟨(-r - 1).toNat, by omega⟩
    have := hasSum_choose_mul_geometric_of_norm_lt_one m hx
    convert this using 1
    · funext n
      have h1 := prod_asc (F := F) m n
      have : ∏ k ∈ Finset.range n, ((k : F) - ((-((m : ℤ) + 1) : ℤ) : F)) =
          ∏ k ∈ Finset.range n, ((k : F) + (m + 1)) := by
        apply Finset.prod_congr rfl; intros; push_cast; ring
      rw [this, h1]
      field_simp [hf n]
    · rw [zpow_neg, one_div]; norm_cast
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have e : ∀ n : ℕ, x ^ n / (n.factorial : F) * ∏ k ∈ Finset.range n, ((k : F) - ((m : ℤ) : F)) =
        (-x) ^ n * (m.choose n : F) := by
      intro n
      have h1 := prod_desc (F := F) m n
      rw [Int.cast_natCast, h1, neg_pow x n]
      field_simp [hf n]
    simp_rw [e]
    have h2 : (1 - x) ^ (m : ℤ) = ∑ n ∈ Finset.range (m + 1), (-x) ^ n * (m.choose n : F) := by
      rw [zpow_natCast, show 1 - x = -x + 1 by ring, add_pow]
      simp
    rw [h2]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [Nat.choose_eq_zero_of_lt (by simpa using hn)]; simp

lemma rising_eig {K : Type*} [Field K] {l : ℕ} (e : K) (φ : Matrix (Fin l) (Fin l) K) (r : ℤ) (v : Fin l → K)
    (h : φ.mulVec v = (-((r : K) * e)) • v) (n : ℕ) :
    (risingProd e φ n).mulVec v = (e ^ n * ∏ k ∈ Finset.range n, ((k : K) - r)) • v := by
  induction n with
  | zero => simp [risingProd]
  | succ n ih =>
    rw [risingProd, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.add_mulVec, h, Matrix.smul_mulVec,
      Matrix.one_mulVec, ← add_smul, smul_smul, Finset.prod_range_succ]
    congr 1; ring

lemma map_mulVec' {K F : Type*} [Field K] [Field F] [Algebra K F] {l : ℕ} (A : Matrix (Fin l) (Fin l) K)
    (v : Fin l → K) : (A.map (algebraMap K F)).mulVec (fun i => algebraMap K F (v i)) =
      fun i => algebraMap K F (A.mulVec v i) := by
  funext i
  simp [Matrix.mulVec, dotProduct, map_sum]

lemma map_smul_fix {p : ℕ} [Fact p.Prime] {K F G : Type} [Field K] [NormedField F] [NormedAlgebra ℚ_[p] F]
    [Algebra K F] [Group G] [MulSemiringAction G F] (S : Setting p K F G) (g : G) (a : K) :
    g • algebraMap K F a = algebraMap K F a := S.smul_K g a

theorem aux (p : ℕ) [Fact p.Prime] (K F G : Type) [Field K] [NormedField F] [NormedAlgebra ℚ_[p] F]
    [CompleteSpace F] [Algebra K F] [Group G] [MulSemiringAction G F] (S : Setting p K F G)
    (l : ℕ) (φ : Matrix (Fin l) (Fin l) K) (r : Fin l → ℤ) (b₀ : Module.Basis (Fin l) K (Fin l → K))
    (hφ : ∀ i, φ.mulVec (b₀ i) = (-((r i : K) * S.e)) • b₀ i) :
    (∀ g, Summable (cocycleTerm S φ g)) ∧
    ((∀ v, act S φ 1 v = v) ∧ ∀ g h v, act S φ (g * h) v = act S φ g (act S φ h v)) ∧
    ∃ b : Module.Basis (Fin l) F (Fin l → F), ∀ i,
      ((-(S.e)⁻¹ • φ).map (algebraMap K F)).mulVec (b i) = (r i : F) • b i ∧
      ∀ g, act S φ g (b i) = (algebraMap ℚ_[p] F ((S.χ g : ℤ_[p]) : ℚ_[p])) ^ r i • b i := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  set w : F := S.lam * (1 - S.ζ) with hw
  set X : G → F := fun g => algebraMap ℚ_[p] F (S.c g : ℚ_[p]) * S.lam * (1 - S.ζ) * algebraMap K F S.ϖ *
    algebraMap K F S.e with hX
  set χ' : G → F := fun g => algebraMap ℚ_[p] F ((S.χ g : ℤ_[p]) : ℚ_[p]) with hχ'
  have hζ : S.ζ ≠ 1 := S.prim.ne_one (Fact.out : p.Prime).one_lt
  have hlam : S.lam ≠ 0 := by
    intro h; have := S.norm_lam; rw [h] at this; simp at this
  have hw0 : w ≠ 0 := mul_ne_zero hlam (sub_ne_zero.2 hζ.symm)
  have hχ0 : ∀ g, χ' g ≠ 0 := by
    intro g
    simp only [hχ']
    rw [Ne, map_eq_zero]
    have := (S.χ g).ne_zero
    exact PadicInt.coe_ne_zero.2 this
  have hX1 : ∀ g, ‖X g‖ < 1 := by
    intro g
    have h1 : ‖algebraMap ℚ_[p] F (S.c g : ℚ_[p])‖ ≤ 1 := by
      rw [norm_algebraMap']; exact PadicInt.norm_le_one _
    simp only [hX, norm_mul, S.norm_lam, mul_one]
    have h2 := S.norm_ζ
    have h3 := S.norm_ϖ
    have h4 := S.norm_e
    have a1 : ‖algebraMap ℚ_[p] F (S.c g : ℚ_[p])‖ * ‖1 - S.ζ‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) h2
    have a2 : ‖algebraMap ℚ_[p] F (S.c g : ℚ_[p])‖ * ‖1 - S.ζ‖ * ‖algebraMap K F S.ϖ‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) a1.le) h3
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) h4) a2
  have hX0 : ∀ g, 1 - X g ≠ 0 := by
    intro g h
    have := hX1 g
    rw [← sub_eq_zero.1 h] at this
    simp at this
  have hgw : ∀ g : G, (g • w) * (1 - X g) = χ' g * w := by
    intro g
    have hz : g • S.ζ - 1 ≠ 0 := by
      intro h
      apply hζ
      apply MulAction.injective g
      simpa [sub_eq_zero] using h
    have : g • w = (g • S.lam) * (1 - g • S.ζ) := by
      rw [hw, smul_mul', smul_sub, smul_one]
    rw [this, S.smul_lam g]
    change χ' g * ((S.ζ - 1) / (g • S.ζ - 1)) * S.lam * (1 - X g)⁻¹ * (1 - g • S.ζ) * (1 - X g) = _
    have h1 := hX0 g
    rw [hw]
    field_simp
    ring
  have hgw0 : ∀ g : G, g • w ≠ 0 := fun g => (smul_ne_zero_iff_ne g).2 hw0
  have hpow : ∀ (g : G) (k : ℤ), (g • w) ^ k * (1 - X g) ^ k = χ' g ^ k * w ^ k := by
    intro g k
    rw [← mul_zpow, hgw, mul_zpow]
  have hsz : ∀ (g : G) (a : F) (k : ℤ), g • (a ^ k) = (g • a) ^ k := by
    intro g a k
    exact map_zpow₀ (MulSemiringAction.toRingHom G F g) a k
  have hχfix : ∀ (g h : G) (k : ℤ), g • (χ' h ^ k) = χ' h ^ k := by
    intro g h k
    rw [hsz]; simp only [hχ']; rw [S.smul_Qp]
  -- the matrix of the eigenbasis
  let M : Matrix (Fin l) (Fin l) K := Matrix.of fun j i => b₀ i j
  have hM : IsUnit M := by
    have h1 : (Pi.basisFun K (Fin l)).toMatrix b₀ = M := by
      ext j i; simp [Module.Basis.toMatrix_apply, M]
    have h2 := Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun K (Fin l)) b₀
    have h3 := Module.Basis.toMatrix_mul_toMatrix_flip b₀ (Pi.basisFun K (Fin l))
    rw [h1] at h2 h3
    exact ⟨⟨M, _, h2, h3⟩, rfl⟩
  let N : Matrix (Fin l) (Fin l) F := M.map (algebraMap K F)
  have hN : IsUnit N := hM.map (algebraMap K F).mapMatrix
  have hNd : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det _).1 hN
  let u : Fin l → Fin l → F := fun i j => algebraMap K F (b₀ i j)
  have hu : LinearIndependent F u := Matrix.linearIndependent_cols_of_isUnit hN
  have hsum : ∀ g, HasSum (cocycleTerm S φ g) (N * Matrix.diagonal (fun i => (1 - X g) ^ r i) * N⁻¹) := by
    intro g
    have hd : HasSum (fun n : ℕ => Matrix.diagonal (fun i => X g ^ n / (n.factorial : F) *
        ∏ k ∈ Finset.range n, ((k : F) - (r i : F)))) (Matrix.diagonal (fun i => (1 - X g) ^ r i)) := by
      apply HasSum.matrix_diagonal
      rw [Pi.hasSum]
      intro i
      exact hasSum_binom (X g) (hX1 g) (r i)
    have := (hd.mul_left N).mul_right N⁻¹
    suffices hfun : cocycleTerm S φ g = fun n : ℕ => N * Matrix.diagonal (fun i => X g ^ n / (n.factorial : F) *
        ∏ k ∈ Finset.range n, ((k : F) - (r i : F))) * N⁻¹ by
      rw [hfun]; exact this
    funext n
    have key : cocycleTerm S φ g n * N = N * Matrix.diagonal (fun i => X g ^ n / (n.factorial : F) *
        ∏ k ∈ Finset.range n, ((k : F) - (r i : F))) := by
      ext j i
      rw [Matrix.mul_diagonal]
      have e1 := map_mulVec' (F := F) (risingProd S.e φ n) (b₀ i)
      have e2 := congrFun e1 j
      rw [rising_eig S.e φ (r i) (b₀ i) (hφ i) n] at e2
      have e3 : (cocycleTerm S φ g n * N) j i = (cocycleTerm S φ g n).mulVec (fun t => algebraMap K F (b₀ i t)) j := rfl
      rw [e3, cocycleTerm, Matrix.smul_mulVec, Pi.smul_apply, e2]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_prod, map_sub, map_natCast, map_intCast, hX, N, M,
        Matrix.map_apply, Matrix.of_apply]
      generalize 1 - S.ζ = z
      ring
    rw [← key, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hNd, Matrix.mul_one]
  have hU : ∀ g i, (cocycle S φ g).mulVec (u i) = (1 - X g) ^ r i • u i := by
    intro g i
    have h1 : cocycle S φ g * N = N * Matrix.diagonal (fun i => (1 - X g) ^ r i) := by
      rw [cocycle, (hsum g).tsum_eq, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hNd, Matrix.mul_one]
    funext j
    have h2 := congrFun (congrFun h1 j) i
    rw [Matrix.mul_diagonal] at h2
    change (cocycle S φ g * N) j i = _
    rw [h2, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  let bu : Module.Basis (Fin l) F (Fin l → F) := basisOfPiSpaceOfLinearIndependent hu
  have hbu : ∀ i, bu i = u i := fun i => by simp [bu]
  let b : Module.Basis (Fin l) F (Fin l → F) :=
    Module.Basis.isUnitSMul bu (w := fun i => w ^ r i) (fun i => (zpow_ne_zero _ hw0).isUnit)
  have hb : ∀ i, b i = w ^ r i • u i := fun i => by simp [b, hbu, Module.Basis.isUnitSMul_apply]
  have hsemi : ∀ (g : G) (a : F) (v : Fin l → F), act S φ g (a • v) = (g • a) • act S φ g v := by
    intro g a v
    rw [act, act, ← Matrix.mulVec_smul]
    congr 1; funext j
    simp [smul_mul']
  have hadd : ∀ (g : G) (s : Finset (Fin l)) (v : Fin l → Fin l → F),
      act S φ g (∑ i ∈ s, v i) = ∑ i ∈ s, act S φ g (v i) := by
    intro g s v
    simp only [act]
    rw [← Matrix.mulVec_sum]
    congr 1; funext j
    simp [Finset.sum_apply, Finset.smul_sum]
  have hact : ∀ g i, act S φ g (b i) = χ' g ^ r i • b i := by
    intro g i
    have h0 : act S φ g (u i) = (1 - X g) ^ r i • u i := by
      rw [← hU, act]
      congr 1; funext j
      exact S.smul_K g _
    rw [hb, hsemi, h0, hsz, smul_smul, smul_smul, hpow]
  have hactv : ∀ g v, act S φ g v = ∑ i, ((g • b.repr v i) * χ' g ^ r i) • b i := by
    intro g v
    conv_lhs => rw [← b.sum_repr v]
    rw [hadd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsemi, hact, smul_smul]
  refine ⟨fun g => (hsum g).summable, ⟨fun v => ?_, fun g h v => ?_⟩, b, fun i => ⟨?_, fun g => hact g i⟩⟩
  · rw [hactv]
    conv_rhs => rw [← b.sum_repr v]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hχ']
  · rw [hactv (g * h), hactv h, hadd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsemi, hact, smul_smul, smul_mul', hχfix]
    have : χ' (g * h) = χ' g * χ' h := by simp [hχ']
    rw [this, mul_zpow, mul_smul g h]; congr 1; ring
  · rw [hb, Matrix.mulVec_smul, smul_comm]
    congr 1
    have e1 := map_mulVec' (F := F) (-(S.e)⁻¹ • φ) (b₀ i)
    change Matrix.mulVec _ (fun j => algebraMap K F (b₀ i j)) = _
    rw [e1]
    funext j
    rw [Matrix.smul_mulVec, hφ]
    have he := S.e_ne
    have : (-(S.e)⁻¹ • (-((r i : K) * S.e)) • b₀ i) j = (r i : K) * b₀ i j := by
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [this]
    simp [u]

end SenProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140_c2.main := by
  intro p _ K F G _ _ _ _ _ _ _ S l φ r b₀ h
  exact SenProof.aux p K F G S l φ r b₀ h


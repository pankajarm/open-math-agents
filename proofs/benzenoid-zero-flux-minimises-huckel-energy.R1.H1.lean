import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1

/-!
Exact proof of `benzenoid-zero-flux-minimises-huckel-energy.R1.H1` (single hexagon / benzene `C₆`).
Using gauge invariance (`traceAbs_gauge`), shift the phases around the 6-cycle to the uniform
symmetric gauge `ψ = (∑ θ(vₖ, vₖ₊₁)) / 6`. The resulting `6 × 6` circulant Hamiltonian is
diagonalized by the DFT matrix `F j k = exp(i * j * k * π / 3)` with eigenvalues
`2 cos(ψ + k π / 3)` (`k = 0..5`). By `π / 3`-periodicity and evenness, reduce `ψ` to `[0, π / 6]`,
where `∑ |2 cos(ψ + k π / 3)| = 8 cos ψ ≤ 8 = ∑ |2 cos(k π / 3)|`.
-/

namespace OMA.Proof_benzenoid_zero_flux_minimises_huckel_energy_R1_H1

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open scoped BigOperators Matrix ComplexConjugate

private def hexVert (a b : ℤ) : Fin 6 → ℤ × ℤ × Bool
  | 0 => (a, b, true)
  | 1 => (a, b - 1, false)
  | 2 => (a, b - 1, true)
  | 3 => (a - 1, b - 1, false)
  | 4 => (a - 1, b, true)
  | 5 => (a - 1, b, false)

private lemma hexVert_injective (a b : ℤ) : Function.Injective (hexVert a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [hexVert] at h <;> omega

private lemma hexVert_mem_verts (a b : ℤ) (i : Fin 6) :
    hexVert a b i ∈ verts {(a, b)} := by
  fin_cases i <;> simp [verts, corners, hexVert]

private lemma hexVert_surj (a b : ℤ) {u : ℤ × ℤ × Bool} (hu : u ∈ verts {(a, b)}) :
    ∃ i : Fin 6, hexVert a b i = u := by
  simp only [verts, Finset.singleton_biUnion, corners, Finset.mem_insert,
    Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨1, rfl⟩

private noncomputable def hexEquiv (a b : ℤ) : Fin 6 ≃ verts {(a, b)} :=
  Equiv.ofBijective (fun i => ⟨hexVert a b i, hexVert_mem_verts a b i⟩)
    ⟨fun _ _ h => hexVert_injective a b (congrArg Subtype.val h),
     fun u => let ⟨i, hi⟩ := hexVert_surj a b u.2; ⟨i, Subtype.ext hi⟩⟩

private def shiftCell (a b : ℤ) (c : ℤ × ℤ) : ℤ × ℤ :=
  (c.1 + a, c.2 + b)

private lemma shiftCell_injective (a b : ℤ) : Function.Injective (shiftCell a b) := by
  rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h
  simp only [shiftCell, Prod.mk.injEq] at h
  ext <;> omega

private lemma cellsOf_hexVert_eq_image (a b : ℤ) (i : Fin 6) :
    cellsOf (hexVert a b i) = (cellsOf (hexVert 0 0 i)).image (shiftCell a b) := by
  fin_cases i <;>
    (ext ⟨x, y⟩; simp [hexVert, cellsOf, shiftCell]; constructor <;> intro h <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  all_goals first
    | (left; constructor <;> omega)
    | (right; left; constructor <;> omega)
    | (right; right; constructor <;> omega)

private lemma isEdge_hexVert_shift (a b : ℤ) (i j : Fin 6) :
    IsEdge {(a, b)} (hexVert a b i) (hexVert a b j) ↔
    IsEdge {(0, 0)} (hexVert 0 0 i) (hexVert 0 0 j) := by
  unfold IsEdge
  have hne : hexVert a b i ≠ hexVert a b j ↔ hexVert 0 0 i ≠ hexVert 0 0 j := by
    simp only [ne_eq, (hexVert_injective a b).eq_iff, (hexVert_injective 0 0).eq_iff]
  have hinter : cellsOf (hexVert a b i) ∩ cellsOf (hexVert a b j) =
      (cellsOf (hexVert 0 0 i) ∩ cellsOf (hexVert 0 0 j)).image (shiftCell a b) := by
    rw [cellsOf_hexVert_eq_image a b i, cellsOf_hexVert_eq_image a b j]
    ext c
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
      have := shiftCell_injective a b hxy
      subst this
      exact ⟨y, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ⟨x, hy, rfl⟩⟩
  have hcard : (cellsOf (hexVert a b i) ∩ cellsOf (hexVert a b j)).card =
      (cellsOf (hexVert 0 0 i) ∩ cellsOf (hexVert 0 0 j)).card := by
    rw [hinter, Finset.card_image_of_injective _ (shiftCell_injective a b)]
  have hex : (∃ c ∈ cellsOf (hexVert a b i) ∩ cellsOf (hexVert a b j), c ∈ ({(a, b)} : Finset (ℤ × ℤ))) ↔
      (∃ c ∈ cellsOf (hexVert 0 0 i) ∩ cellsOf (hexVert 0 0 j), c ∈ ({(0, 0)} : Finset (ℤ × ℤ))) := by
    rw [hinter]
    simp only [Finset.mem_singleton, exists_eq_right, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, hce⟩
      have : c = (0, 0) := by
        apply shiftCell_injective a b
        rw [hce]; simp [shiftCell]
      subst this; exact hc
    · intro hc
      exact ⟨(0, 0), hc, by simp [shiftCell]⟩
  rw [hne, hcard, hex]

private lemma isEdge_hexVert_zero (i j : Fin 6) :
    IsEdge {(0, 0)} (hexVert 0 0 i) (hexVert 0 0 j) ↔ j = i + 1 ∨ i = j + 1 := by
  classical
  fin_cases i <;> fin_cases j <;> simp [IsEdge, hexVert, cellsOf]

private lemma isEdge_hexVert (a b : ℤ) (i j : Fin 6) :
    IsEdge {(a, b)} (hexVert a b i) (hexVert a b j) ↔ j = i + 1 ∨ i = j + 1 := by
  rw [isEdge_hexVert_shift a b i j, isEdge_hexVert_zero i j]

private noncomputable def circ6 (ψ : ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  fun i j =>
    if j = i + 1 then Complex.exp (Complex.I * ψ)
    else if i = j + 1 then Complex.exp (-(Complex.I * ψ))
    else 0

private lemma fin6_add_one_ne_sub_one (i : Fin 6) : i + 1 ≠ i - 1 := by
  fin_cases i <;> decide

private lemma fin6_succ_cases (i j : Fin 6) : ¬(j = i + 1 ∧ i = j + 1) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma traceAbs_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix κ κ ℂ) :
    traceAbs (A.reindex e.symm e.symm) = traceAbs A := by
  unfold traceAbs
  rw [Matrix.charpoly_reindex]

private lemma exists_gauge_circ6 (a b : ℤ)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    ∃ ψ : ℝ, traceAbs (hamiltonian {(a, b)} θ) = traceAbs (circ6 ψ) := by
  let v := hexVert a b
  let ψ : ℝ := (θ (v 0) (v 1) + θ (v 1) (v 2) + θ (v 2) (v 3) +
    θ (v 3) (v 4) + θ (v 4) (v 5) + θ (v 5) (v 0)) / 6
  let p : Fin 6 → ℝ
    | 0 => 0
    | 1 => θ (v 0) (v 1) - ψ
    | 2 => θ (v 0) (v 1) + θ (v 1) (v 2) - 2 * ψ
    | 3 => θ (v 0) (v 1) + θ (v 1) (v 2) + θ (v 2) (v 3) - 3 * ψ
    | 4 => θ (v 0) (v 1) + θ (v 1) (v 2) + θ (v 2) (v 3) + θ (v 3) (v 4) - 4 * ψ
    | 5 => θ (v 0) (v 1) + θ (v 1) (v 2) + θ (v 2) (v 3) + θ (v 3) (v 4) + θ (v 4) (v 5) - 5 * ψ
  let φ : ℤ × ℤ × Bool → ℝ := fun u =>
    if hu : u ∈ verts {(a, b)} then p ((hexEquiv a b).symm ⟨u, hu⟩) else 0
  have hφv : ∀ i : Fin 6, φ (v i) = p i := by
    intro i
    have hm : v i ∈ verts {(a, b)} := hexVert_mem_verts a b i
    dsimp only [φ]
    rw [dif_pos hm]
    congr 1
    exact (hexEquiv a b).symm_apply_apply i
  have hstep : ∀ i : Fin 6, θ (v i) (v (i + 1)) + φ (v i) - φ (v (i + 1)) = ψ := by
    intro i
    rw [hφv i, hφv (i + 1)]
    fin_cases i
    · change θ (v 0) (v 1) + p 0 - p 1 = ψ; dsimp only [p, ψ]; ring
    · change θ (v 1) (v 2) + p 1 - p 2 = ψ; dsimp only [p, ψ]; ring
    · change θ (v 2) (v 3) + p 2 - p 3 = ψ; dsimp only [p, ψ]; ring
    · change θ (v 3) (v 4) + p 3 - p 4 = ψ; dsimp only [p, ψ]; ring
    · change θ (v 4) (v 5) + p 4 - p 5 = ψ; dsimp only [p, ψ]; ring
    · change θ (v 5) (v 0) + p 5 - p 0 = ψ; dsimp only [p, ψ]; ring
  classical
  refine ⟨ψ, ?_⟩
  rw [← traceAbs_gauge {(a, b)} θ φ]
  let e := hexEquiv a b
  rw [← traceAbs_reindex e]
  have hmat : (hamiltonian {(a, b)} fun u w => θ u w + φ u - φ w).reindex e.symm e.symm = circ6 ψ := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      hamiltonian, circ6]
    change (if IsEdge {(a, b)} (v i) (v j) then
        Complex.exp (Complex.I * ((θ (v i) (v j) + φ (v i) - φ (v j) : ℝ) : ℂ)) else 0) =
      if j = i + 1 then Complex.exp (Complex.I * ψ)
      else if i = j + 1 then Complex.exp (-(Complex.I * ψ))
      else 0
    rw [isEdge_hexVert a b i j]
    by_cases h1 : j = i + 1
    · subst h1
      simp only [true_or, if_true]
      congr 1
      have := hstep i
      push_cast [← this]; ring
    · by_cases h2 : i = j + 1
      · subst h2
        simp only [h1, false_or, if_true, if_false]
        congr 1
        have hs := hstep j
        have hk := hskew (v j) (v (j + 1))
        have hval : θ (v (j + 1)) (v j) + φ (v (j + 1)) - φ (v j) = -ψ := by linarith
        rw [hval]; push_cast; ring
      · simp [h1, h2]
  rw [hmat]

private lemma traceAbs_hamiltonian_zero_eq_circ6 (a b : ℤ) :
    traceAbs (hamiltonian {(a, b)} fun _ _ => 0) = traceAbs (circ6 0) := by
  classical
  let e := hexEquiv a b
  rw [← traceAbs_reindex e]
  have hmat : (hamiltonian {(a, b)} fun _ _ => (0 : ℝ)).reindex e.symm e.symm = circ6 0 := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      hamiltonian, circ6]
    change (if IsEdge {(a, b)} (hexVert a b i) (hexVert a b j) then Complex.exp (Complex.I * (0 : ℝ)) else 0) =
      if j = i + 1 then Complex.exp (Complex.I * (0 : ℝ))
      else if i = j + 1 then Complex.exp (-(Complex.I * (0 : ℝ)))
      else 0
    rw [isEdge_hexVert a b i j]
    by_cases h1 : j = i + 1
    · simp [h1]
    · by_cases h2 : i = j + 1
      · simp [h2]
      · simp [h1, h2]
  rw [hmat]

private noncomputable def ω6 : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ))

private lemma ω6_pow_six : ω6 ^ 6 = 1 := by
  dsimp only [ω6]
  rw [← Complex.exp_nat_mul]
  have h : ((6 : ℕ) : ℂ) * (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma ω6_pow_ne_one {d : ℕ} (hd1 : 1 ≤ d) (hd5 : d ≤ 5) : ω6 ^ d ≠ 1 := by
  intro h
  dsimp only [ω6] at h
  rw [← Complex.exp_nat_mul] at h
  have hre := congrArg Complex.re h
  have harg : (d : ℂ) * (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) =
      (((d : ℝ) * (Real.pi / 3) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  have hpi := Real.pi_pos
  have hpos : 0 < (d : ℝ) * (Real.pi / 3) := by positivity
  have hlt : (d : ℝ) * (Real.pi / 3) < 2 * Real.pi := by
    have : (d : ℝ) ≤ 5 := by exact_mod_cast hd5
    nlinarith
  have hcos_lt : Real.cos ((d : ℝ) * (Real.pi / 3)) < 1 := by
    by_cases hle : (d : ℝ) * (Real.pi / 3) ≤ Real.pi
    · have : Real.cos ((d : ℝ) * (Real.pi / 3)) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨hpos.le, hle⟩ hpos
      simpa using this
    · have hgt : Real.pi < (d : ℝ) * (Real.pi / 3) := not_le.mp hle
      have hsym : Real.cos ((d : ℝ) * (Real.pi / 3)) =
          Real.cos (2 * Real.pi - (d : ℝ) * (Real.pi / 3)) := by
        rw [Real.cos_two_pi_sub]
      rw [hsym]
      have : Real.cos (2 * Real.pi - (d : ℝ) * (Real.pi / 3)) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
      simpa using this
  linarith

private lemma ω6_geom_sum {d : ℕ} (hd1 : 1 ≤ d) (hd5 : d ≤ 5) :
    ∑ k : Fin 6, (ω6 ^ d) ^ k.val = 0 := by
  let z := ω6 ^ d
  have hz6 : z ^ 6 = 1 := by
    dsimp only [z]
    rw [← pow_mul, mul_comm, pow_mul, ω6_pow_six, one_pow]
  have hz1 : z ≠ 1 := ω6_pow_ne_one hd1 hd5
  have hmul : (1 - z) * ∑ k : Fin 6, z ^ k.val = 1 - z ^ 6 := by
    rw [Fin.sum_univ_six]
    change (1 - z) * (z ^ 0 + z ^ 1 + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5) = 1 - z ^ 6
    ring
  rw [hz6, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hz1.symm)

private lemma ω6_star : star ω6 = ω6⁻¹ := by
  dsimp only [ω6]
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_I, map_ofNat]

private noncomputable def dft6 : Matrix (Fin 6) (Fin 6) ℂ :=
  fun j k => ω6 ^ (j.val * k.val)

private lemma dft6_mul_conjTranspose :
    dft6 * dft6ᴴ = (6 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  ext j m
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dft6,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_boole]
  by_cases hjm : j = m
  · subst hjm
    simp only [if_true]
    have hω_ne : ω6 ≠ 0 := Complex.exp_ne_zero _
    have hterm : ∀ k : Fin 6, ω6 ^ (j.val * k.val) * (starRingEnd ℂ) ω6 ^ (j.val * k.val) = 1 := by
      intro k
      rw [← Complex.star_def, ω6_star, ← mul_pow, mul_inv_cancel₀ hω_ne, one_pow]
    simp [hterm]
  · simp only [hjm, if_false]
    have hsum_eq : ∀ d : ℕ, (∀ k : Fin 6, ω6 ^ (j.val * k.val) * (starRingEnd ℂ) ω6 ^ (m.val * k.val) = (ω6 ^ d) ^ k.val) →
        1 ≤ d → d ≤ 5 → ∑ k : Fin 6, ω6 ^ (j.val * k.val) * (starRingEnd ℂ) ω6 ^ (m.val * k.val) = 0 := by
      intro d hd h1 h5
      simp_rw [hd]
      exact ω6_geom_sum h1 h5
    let d := (j.val + 6 - m.val) % 6
    have hd1 : 1 ≤ d := by
      have : j.val ≠ m.val := fun h => hjm (Fin.ext h)
      have := j.isLt; have := m.isLt
      dsimp only [d]; omega
    have hd5 : d ≤ 5 := by dsimp only [d]; omega
    simp_rw [Complex.star_def, map_pow]
    apply hsum_eq d _ hd1 hd5
    intro k
    rw [← Complex.star_def, ω6_star, ← pow_mul]
    have hmul : ω6 ^ (j.val * k.val) * (ω6⁻¹) ^ (m.val * k.val) = ω6 ^ (d * k.val) := by
      have h1 : ω6 ^ (d * k.val) * ω6 ^ (m.val * k.val) = ω6 ^ (j.val * k.val) := by
        rw [← pow_add]
        have hmod : (d * k.val + m.val * k.val) = (j.val * k.val) + 6 * (((d + m.val) / 6) * k.val) := by
          have : d + m.val = j.val + 6 * ((d + m.val) / 6) := by
            have := j.isLt; have := m.isLt
            dsimp only [d]; omega
          nlinarith
        rw [hmod, pow_add, pow_mul ω6 6, ω6_pow_six, one_pow, mul_one]
      rw [← h1, mul_assoc, ← mul_pow, show ω6 * ω6⁻¹ = 1 from mul_inv_cancel₀ (Complex.exp_ne_zero _),
        one_pow, mul_one]
    exact hmul

private lemma ω6_pow_fin6_add_one (j : Fin 6) (k : Fin 6) :
    ω6 ^ ((j + 1).val * k.val) = ω6 ^ (j.val * k.val) * ω6 ^ k.val := by
  rw [← pow_add]
  have hmod : (j + 1).val * k.val = j.val * k.val + k.val ∨
      j.val * k.val + k.val = (j + 1).val * k.val + 6 * k.val := by
    fin_cases j
    · left; change 1 * k.val = 0 * k.val + k.val; ring
    · left; change 2 * k.val = 1 * k.val + k.val; ring
    · left; change 3 * k.val = 2 * k.val + k.val; ring
    · left; change 4 * k.val = 3 * k.val + k.val; ring
    · left; change 5 * k.val = 4 * k.val + k.val; ring
    · right; change 5 * k.val + k.val = 0 * k.val + 6 * k.val; ring
  rcases hmod with h | h
  · rw [h]
  · rw [h, pow_add, pow_mul ω6 6 k.val, ω6_pow_six, one_pow, mul_one]

private lemma ω6_pow_fin6_sub_one (j : Fin 6) (k : Fin 6) :
    ω6 ^ ((j - 1).val * k.val) = ω6 ^ (j.val * k.val) * (ω6⁻¹) ^ k.val := by
  have h := ω6_pow_fin6_add_one (j - 1) k
  simp only [sub_add_cancel] at h
  rw [h, mul_assoc, ← mul_pow, show ω6 * ω6⁻¹ = 1 from mul_inv_cancel₀ (Complex.exp_ne_zero _),
    one_pow, mul_one]

private lemma circ6_mul_dft6 (ψ : ℝ) :
    circ6 ψ * dft6 =
      dft6 * Matrix.diagonal (fun k : Fin 6 =>
        ((2 * Real.cos (ψ + (k.val : ℝ) * (Real.pi / 3)) : ℝ) : ℂ)) := by
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  have hsum : ∑ l : Fin 6, circ6 ψ j l * dft6 l k =
      Complex.exp (Complex.I * ψ) * dft6 (j + 1) k +
      Complex.exp (-(Complex.I * ψ)) * dft6 (j - 1) k := by
    have hneq : j + 1 ≠ j - 1 := fin6_add_one_ne_sub_one j
    have hrewrite : ∀ l : Fin 6, circ6 ψ j l * dft6 l k =
        (if l = j + 1 then Complex.exp (Complex.I * ψ) * dft6 (j + 1) k else 0) +
        (if l = j - 1 then Complex.exp (-(Complex.I * ψ)) * dft6 (j - 1) k else 0) := by
      intro l
      dsimp only [circ6]
      by_cases h1 : l = j + 1
      · subst h1
        have h2 : ¬(j + 1 = j - 1) := hneq
        simp [h2]
      · by_cases h2 : l = j - 1
        · subst h2
          rw [if_neg h1, if_pos (by simp : j = j - 1 + 1), if_neg h1, if_pos rfl, zero_add]
        · have h3 : ¬(j = l + 1) := fun h => h2 (by rw [h]; simp)
          simp [h1, h2, h3]
    simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hsum]
  dsimp only [dft6]
  rw [ω6_pow_fin6_add_one j k, ω6_pow_fin6_sub_one j k]
  have hωk : ω6 ^ k.val = Complex.exp (Complex.I * (((k.val : ℝ) * (Real.pi / 3) : ℝ) : ℂ)) := by
    dsimp only [ω6]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hωki : (ω6⁻¹) ^ k.val = Complex.exp (-(Complex.I * (((k.val : ℝ) * (Real.pi / 3) : ℝ) : ℂ))) := by
    rw [inv_pow, hωk, ← Complex.exp_neg]
  rw [hωk, hωki]
  have hcos : Complex.exp (Complex.I * ((ψ + (k.val : ℝ) * (Real.pi / 3) : ℝ) : ℂ)) +
      Complex.exp (-(Complex.I * ((ψ + (k.val : ℝ) * (Real.pi / 3) : ℝ) : ℂ))) =
      ((2 * Real.cos (ψ + (k.val : ℝ) * (Real.pi / 3)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    have h1 : Complex.I * ((ψ + (k.val : ℝ) * (Real.pi / 3) : ℝ) : ℂ) =
        ((ψ + (k.val : ℝ) * (Real.pi / 3) : ℝ) : ℂ) * Complex.I := by ring
    rw [h1]; ring
  have he1 : Complex.exp (Complex.I * ψ) *
      Complex.exp (Complex.I * (((k.val : ℝ) * (Real.pi / 3) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((ψ + (k.val : ℝ) * (Real.pi / 3) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he2 : Complex.exp (-(Complex.I * ψ)) *
      Complex.exp (-(Complex.I * (((k.val : ℝ) * (Real.pi / 3) : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ((ψ + (k.val : ℝ) * (Real.pi / 3) : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc Complex.exp (Complex.I * ψ) * (ω6 ^ (j.val * k.val) * Complex.exp (Complex.I * (((k.val : ℝ) * (Real.pi / 3) : ℝ) : ℂ))) +
        Complex.exp (-(Complex.I * ψ)) * (ω6 ^ (j.val * k.val) * Complex.exp (-(Complex.I * (((k.val : ℝ) * (Real.pi / 3) : ℝ) : ℂ))))
      = ω6 ^ (j.val * k.val) * (Complex.exp (Complex.I * ψ) * Complex.exp (Complex.I * (((k.val : ℝ) * (Real.pi / 3) : ℝ) : ℂ)) +
          Complex.exp (-(Complex.I * ψ)) * Complex.exp (-(Complex.I * (((k.val : ℝ) * (Real.pi / 3) : ℝ) : ℂ)))) := by ring
    _ = ω6 ^ (j.val * k.val) * ((2 * Real.cos (ψ + (k.val : ℝ) * (Real.pi / 3)) : ℝ) : ℂ) := by
        rw [he1, he2, hcos]

private lemma traceAbs_circ6 (ψ : ℝ) :
    traceAbs (circ6 ψ) = ∑ k : Fin 6, |2 * Real.cos (ψ + (k.val : ℝ) * (Real.pi / 3))| := by
  let lam : Fin 6 → ℂ := fun k => ((2 * Real.cos (ψ + (k.val : ℝ) * (Real.pi / 3)) : ℝ) : ℂ)
  have hmul1 : dft6 * ((6 : ℂ)⁻¹ • dft6ᴴ) = 1 := by
    rw [Matrix.mul_smul, dft6_mul_conjTranspose, smul_smul]
    norm_num
  have hsym1 : dft6ᵀ = dft6 := by ext i j; simp [dft6, mul_comm]
  have hsym2 : dft6ᴴᵀ = dft6ᴴ := by ext i j; simp [Matrix.conjTranspose_apply, dft6, mul_comm]
  have hmul2 : ((6 : ℂ)⁻¹ • dft6ᴴ) * dft6 = 1 := by
    have ht := congrArg Matrix.transpose hmul1
    simpa only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one, hsym1, hsym2] using ht
  let Uinv : Matrix (Fin 6) (Fin 6) ℂ := (6 : ℂ)⁻¹ • dft6ᴴ
  have hconj : dft6 * Matrix.diagonal lam * Uinv = circ6 ψ := by
    calc dft6 * Matrix.diagonal lam * Uinv
        = circ6 ψ * dft6 * Uinv := by rw [← circ6_mul_dft6 ψ]
      _ = circ6 ψ * (dft6 * Uinv) := by rw [mul_assoc]
      _ = circ6 ψ := by rw [hmul1, mul_one]
  have hcp : (circ6 ψ).charpoly = ∏ k : Fin 6, (Polynomial.X - Polynomial.C (lam k)) := by
    rw [← hconj, Matrix.charpoly_mul_comm, ← mul_assoc, hmul2, one_mul,
      Matrix.charpoly_diagonal]
  unfold traceAbs
  rw [hcp]
  have hne : (∏ k : Fin 6, (Polynomial.X - Polynomial.C (lam k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Polynomial.X_sub_C_ne_zero (lam k)
  rw [Polynomial.roots_prod _ _ hne]
  have hroots : ∀ k : Fin 6, (Polynomial.X - Polynomial.C (lam k)).roots = {lam k} :=
    fun k => Polynomial.roots_X_sub_C (lam k)
  simp only [hroots, Multiset.bind_singleton, Multiset.map_map, Function.comp_def]
  change (Finset.univ.val.map fun k : Fin 6 => ‖lam k‖).sum = _
  rw [← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [lam]
  exact Complex.norm_real _

private noncomputable def energyFn (ψ : ℝ) : ℝ :=
  ∑ k : Fin 6, |2 * Real.cos (ψ + (k.val : ℝ) * (Real.pi / 3))|

private lemma energyFn_add_pi_div_three (ψ : ℝ) :
    energyFn (ψ + Real.pi / 3) = energyFn ψ := by
  unfold energyFn
  let e : Fin 6 ≃ Fin 6 := Equiv.addRight 1
  refine Fintype.sum_equiv e _ _ fun k => ?_
  change |2 * Real.cos (ψ + Real.pi / 3 + (k.val : ℝ) * (Real.pi / 3))| =
    |2 * Real.cos (ψ + ((k + 1).val : ℝ) * (Real.pi / 3))|
  fin_cases k
  · dsimp only
    rw [show (⟨0, by omega⟩ : Fin 6) + 1 = 1 by decide]
    simp only [Fin.val_one, Nat.cast_zero, Nat.cast_one]
    congr 3; ring
  · dsimp only
    rw [show (⟨1, by omega⟩ : Fin 6) + 1 = 2 by decide]
    change |2 * Real.cos (ψ + Real.pi / 3 + ((1 : ℕ) : ℝ) * (Real.pi / 3))| =
      |2 * Real.cos (ψ + ((2 : ℕ) : ℝ) * (Real.pi / 3))|
    congr 3; push_cast; ring
  · dsimp only
    rw [show (⟨2, by omega⟩ : Fin 6) + 1 = 3 by decide]
    change |2 * Real.cos (ψ + Real.pi / 3 + ((2 : ℕ) : ℝ) * (Real.pi / 3))| =
      |2 * Real.cos (ψ + ((3 : ℕ) : ℝ) * (Real.pi / 3))|
    congr 3; push_cast; ring
  · dsimp only
    rw [show (⟨3, by omega⟩ : Fin 6) + 1 = 4 by decide]
    change |2 * Real.cos (ψ + Real.pi / 3 + ((3 : ℕ) : ℝ) * (Real.pi / 3))| =
      |2 * Real.cos (ψ + ((4 : ℕ) : ℝ) * (Real.pi / 3))|
    congr 3; push_cast; ring
  · dsimp only
    rw [show (⟨4, by omega⟩ : Fin 6) + 1 = 5 by decide]
    change |2 * Real.cos (ψ + Real.pi / 3 + ((4 : ℕ) : ℝ) * (Real.pi / 3))| =
      |2 * Real.cos (ψ + ((5 : ℕ) : ℝ) * (Real.pi / 3))|
    congr 3; push_cast; ring
  · dsimp only
    rw [show (⟨5, by omega⟩ : Fin 6) + 1 = 0 by decide]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [show ψ + Real.pi / 3 + ((5 : ℕ) : ℝ) * (Real.pi / 3) = ψ + 2 * Real.pi by push_cast; ring,
      Real.cos_add_two_pi]

private lemma energyFn_add_int_pi_div_three (ψ : ℝ) (n : ℤ) :
    energyFn (ψ + (n : ℝ) * (Real.pi / 3)) = energyFn ψ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have heq : ψ + (((k : ℤ) + 1 : ℤ) : ℝ) * (Real.pi / 3) =
        (ψ + ((k : ℤ) : ℝ) * (Real.pi / 3)) + Real.pi / 3 := by push_cast; ring
    rw [heq, energyFn_add_pi_div_three, ih]
  | pred k ih =>
    have h := energyFn_add_pi_div_three (ψ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 3))
    have heq : ψ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 3) + Real.pi / 3 =
        ψ + ((-(k : ℤ) : ℤ) : ℝ) * (Real.pi / 3) := by push_cast; ring
    rw [heq] at h
    exact h.symm.trans ih

private lemma energyFn_neg (ψ : ℝ) : energyFn (-ψ) = energyFn ψ := by
  unfold energyFn
  let e : Fin 6 ≃ Fin 6 := Equiv.neg (Fin 6)
  refine Fintype.sum_equiv e _ _ fun k => ?_
  change |2 * Real.cos (-ψ + (k.val : ℝ) * (Real.pi / 3))| =
    |2 * Real.cos (ψ + ((-k).val : ℝ) * (Real.pi / 3))|
  rw [← Real.cos_neg]
  fin_cases k
  · dsimp only; norm_num
  · dsimp only
    rw [show -((⟨1, by omega⟩ : Fin 6)) = 5 by decide, ← Real.cos_add_two_pi]
    change |2 * Real.cos (-(-ψ + ((1 : ℕ) : ℝ) * (Real.pi / 3)) + 2 * Real.pi)| =
      |2 * Real.cos (ψ + ((5 : ℕ) : ℝ) * (Real.pi / 3))|
    congr 3; push_cast; ring
  · dsimp only
    rw [show -((⟨2, by omega⟩ : Fin 6)) = 4 by decide, ← Real.cos_add_two_pi]
    change |2 * Real.cos (-(-ψ + ((2 : ℕ) : ℝ) * (Real.pi / 3)) + 2 * Real.pi)| =
      |2 * Real.cos (ψ + ((4 : ℕ) : ℝ) * (Real.pi / 3))|
    congr 3; push_cast; ring
  · dsimp only
    rw [show -((⟨3, by omega⟩ : Fin 6)) = 3 by decide, ← Real.cos_add_two_pi]
    change |2 * Real.cos (-(-ψ + ((3 : ℕ) : ℝ) * (Real.pi / 3)) + 2 * Real.pi)| =
      |2 * Real.cos (ψ + ((3 : ℕ) : ℝ) * (Real.pi / 3))|
    congr 3; push_cast; ring
  · dsimp only
    rw [show -((⟨4, by omega⟩ : Fin 6)) = 2 by decide, ← Real.cos_add_two_pi]
    change |2 * Real.cos (-(-ψ + ((4 : ℕ) : ℝ) * (Real.pi / 3)) + 2 * Real.pi)| =
      |2 * Real.cos (ψ + ((2 : ℕ) : ℝ) * (Real.pi / 3))|
    congr 3; push_cast; ring
  · dsimp only
    rw [show -((⟨5, by omega⟩ : Fin 6)) = 1 by decide, ← Real.cos_add_two_pi]
    change |2 * Real.cos (-(-ψ + ((5 : ℕ) : ℝ) * (Real.pi / 3)) + 2 * Real.pi)| =
      |2 * Real.cos (ψ + ((1 : ℕ) : ℝ) * (Real.pi / 3))|
    congr 3; push_cast; ring

private lemma energyFn_on_Icc (ψ : ℝ) (h0 : 0 ≤ ψ) (h1 : ψ ≤ Real.pi / 6) :
    energyFn ψ = 8 * Real.cos ψ := by
  unfold energyFn
  rw [Fin.sum_univ_six]
  have hpi := Real.pi_pos
  have hc0 : 0 ≤ Real.cos ψ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc1 : 0 ≤ Real.cos (ψ + Real.pi / 3) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc2 : Real.cos (ψ + 2 * Real.pi / 3) ≤ 0 := by
    have : Real.cos (ψ + 2 * Real.pi / 3) = -Real.cos (ψ - Real.pi / 3) := by
      rw [show ψ + 2 * Real.pi / 3 = (ψ - Real.pi / 3) + Real.pi by ring, Real.cos_add_pi]
    rw [this]
    linarith [Real.cos_nonneg_of_mem_Icc (x := ψ - Real.pi / 3) ⟨by linarith, by linarith⟩]
  have hc3 : Real.cos (ψ + Real.pi) ≤ 0 := by
    rw [Real.cos_add_pi]; linarith
  have hc4 : Real.cos (ψ + 4 * Real.pi / 3) ≤ 0 := by
    have : Real.cos (ψ + 4 * Real.pi / 3) = -Real.cos (ψ + Real.pi / 3) := by
      rw [show ψ + 4 * Real.pi / 3 = (ψ + Real.pi / 3) + Real.pi by ring, Real.cos_add_pi]
    rw [this]; linarith
  have hc5 : 0 ≤ Real.cos (ψ + 5 * Real.pi / 3) := by
    have : Real.cos (ψ + 5 * Real.pi / 3) = Real.cos (ψ - Real.pi / 3) := by
      rw [show ψ + 5 * Real.pi / 3 = (ψ - Real.pi / 3) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    rw [this]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have ht0 : |2 * Real.cos (ψ + ((0 : Fin 6).val : ℝ) * (Real.pi / 3))| = 2 * Real.cos ψ := by
    simp [abs_of_nonneg (by linarith : 0 ≤ 2 * Real.cos ψ)]
  have ht1 : |2 * Real.cos (ψ + ((1 : Fin 6).val : ℝ) * (Real.pi / 3))| = 2 * Real.cos (ψ + Real.pi / 3) := by
    rw [show ψ + ((1 : Fin 6).val : ℝ) * (Real.pi / 3) = ψ + Real.pi / 3 by simp]
    exact abs_of_nonneg (by linarith)
  have ht2 : |2 * Real.cos (ψ + ((2 : Fin 6).val : ℝ) * (Real.pi / 3))| = -2 * Real.cos (ψ + 2 * Real.pi / 3) := by
    rw [show ψ + ((2 : Fin 6).val : ℝ) * (Real.pi / 3) = ψ + 2 * Real.pi / 3 by simp; ring]
    rw [abs_of_nonpos (by linarith)]; ring
  have ht3 : |2 * Real.cos (ψ + ((3 : Fin 6).val : ℝ) * (Real.pi / 3))| = -2 * Real.cos (ψ + Real.pi) := by
    rw [show ψ + ((3 : Fin 6).val : ℝ) * (Real.pi / 3) = ψ + Real.pi by simp; ring]
    rw [abs_of_nonpos (by linarith)]; ring
  have ht4 : |2 * Real.cos (ψ + ((4 : Fin 6).val : ℝ) * (Real.pi / 3))| = -2 * Real.cos (ψ + 4 * Real.pi / 3) := by
    rw [show ψ + ((4 : Fin 6).val : ℝ) * (Real.pi / 3) = ψ + 4 * Real.pi / 3 by simp; ring]
    rw [abs_of_nonpos (by linarith)]; ring
  have ht5 : |2 * Real.cos (ψ + ((5 : Fin 6).val : ℝ) * (Real.pi / 3))| = 2 * Real.cos (ψ + 5 * Real.pi / 3) := by
    rw [show ψ + ((5 : Fin 6).val : ℝ) * (Real.pi / 3) = ψ + 5 * Real.pi / 3 by simp; ring]
    exact abs_of_nonneg (by linarith)
  rw [ht0, ht1, ht2, ht3, ht4, ht5]
  rw [show ψ + 2 * Real.pi / 3 = (ψ - Real.pi / 3) + Real.pi by ring, Real.cos_add_pi,
    Real.cos_add_pi,
    show ψ + 4 * Real.pi / 3 = (ψ + Real.pi / 3) + Real.pi by ring, Real.cos_add_pi,
    show ψ + 5 * Real.pi / 3 = (ψ - Real.pi / 3) + 2 * Real.pi by ring, Real.cos_add_two_pi,
    Real.cos_add, Real.cos_sub, Real.cos_pi_div_three]
  ring

private lemma energyFn_le_zero (ψ : ℝ) : energyFn ψ ≤ energyFn 0 := by
  have hpi := Real.pi_pos
  let s : ℝ := Real.pi / 3
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let n : ℤ := ⌊ψ / s + 1 / 2⌋
  let ψ' : ℝ := ψ + ((-n : ℤ) : ℝ) * s
  have hshift : energyFn ψ = energyFn ψ' := (energyFn_add_int_pi_div_three ψ (-n)).symm
  have hlo : (n : ℝ) ≤ ψ / s + 1 / 2 := Int.floor_le _
  have hhi : ψ / s + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hm1 := mul_le_mul_of_nonneg_right hlo hs_pos.le
  have hm2 := mul_lt_mul_of_pos_right hhi hs_pos
  rw [add_mul, div_mul_cancel₀ _ hs_ne] at hm1 hm2
  have hψ'_lo : -Real.pi / 6 ≤ ψ' := by dsimp only [ψ', s] at hm1 hm2 ⊢; push_cast; linarith
  have hψ'_hi : ψ' ≤ Real.pi / 6 := by dsimp only [ψ', s] at hm1 hm2 ⊢; push_cast; linarith
  have habs_eq : energyFn ψ' = energyFn |ψ'| := by
    by_cases h : 0 ≤ ψ'
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h), energyFn_neg]
  rw [hshift, habs_eq, energyFn_on_Icc |ψ'| (abs_nonneg ψ') (abs_le.mpr ⟨by linarith, hψ'_hi⟩),
    energyFn_on_Icc 0 le_rfl (by linarith), Real.cos_zero, mul_one]
  linarith [Real.cos_le_one |ψ'|]

theorem main_H1 : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.H1 := by
  intro H _ hcard θ hskew _
  obtain ⟨⟨a, b⟩, rfl⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨ψ, hψ⟩ := exists_gauge_circ6 a b θ hskew
  rw [hψ, traceAbs_hamiltonian_zero_eq_circ6 a b, traceAbs_circ6 ψ, traceAbs_circ6 0]
  exact energyFn_le_zero ψ

end OMA.Proof_benzenoid_zero_flux_minimises_huckel_energy_R1_H1

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.H1 :=
  OMA.Proof_benzenoid_zero_flux_minimises_huckel_energy_R1_H1.main_H1

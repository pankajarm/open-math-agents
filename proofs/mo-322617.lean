import OMAStatements.S_mo_322617

namespace OMA.S_mo_322617_Proof

open OMA.S_mo_322617 Matrix

section Part1

private noncomputable def diagUnit0 {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R] (u : Rˣ) :
    GL (Fin n) R where
  val := Matrix.diagonal (fun i : Fin n => if i.1 = 0 then (u : R) else 1)
  inv := Matrix.diagonal (fun i : Fin n => if i.1 = 0 then ((u⁻¹ : Rˣ) : R) else 1)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    by_cases hi : i.1 = 0 <;> simp [hi]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    by_cases hi : i.1 = 0 <;> simp [hi]

private lemma det_diagUnit0 {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (diagUnit0 hn u) = u := by
  apply Units.ext
  change (Matrix.diagonal (fun i : Fin n => if i.1 = 0 then (u : R) else 1)).det = (u : R)
  rw [Matrix.det_diagonal]
  have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.prod_eq_single ⟨0, hn⟩]
  · simp
  · intro i _ hi
    have : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    simp [this]
  · intro h; exact absurd h0 h

private lemma part1 (R : Type) [CommRing R] (n : ℕ) (hn : 0 < n) :
    (slSubgroup n R).Normal ∧
    Nonempty ((GL (Fin n) R ⧸ slSubgroup n R) ≃* Rˣ) ∧
    ∀ g : GL (Fin n) R,
      (g ∈ slSubgroup n R ∧ ∃ c : Rˣ, g.1 = (c : R) • 1) ↔
      ∃ c : Rˣ, c ^ n = 1 ∧ g.1 = (c : R) • 1 := by
  refine ⟨MonoidHom.normal_ker _, ?_, ?_⟩
  · have hsurj : Function.Surjective (Matrix.GeneralLinearGroup.det : GL (Fin n) R →* Rˣ) :=
      fun u => ⟨diagUnit0 hn u, det_diagUnit0 hn u⟩
    exact ⟨QuotientGroup.quotientKerEquivOfSurjective _ hsurj⟩
  · intro g
    constructor
    · rintro ⟨hg, c, hgc⟩
      refine ⟨c, ?_, hgc⟩
      apply Units.ext
      have hdet : g.1.det = 1 := congrArg Units.val hg
      rw [hgc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
      simpa using hdet
    · rintro ⟨c, hcn, hgc⟩
      refine ⟨?_, c, hgc⟩
      change Matrix.GeneralLinearGroup.det g = 1
      apply Units.ext
      change g.1.det = 1
      rw [hgc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      exact congrArg Units.val hcn

end Part1

section Part2

private lemma spSubgroup_one (R : Type) [CommRing R] :
    spSubgroup 1 R = (Matrix.GeneralLinearGroup.det : GL (Fin 1 ⊕ Fin 1) R →* Rˣ).ker := by
  ext g
  constructor
  · intro hg
    change Matrix.GeneralLinearGroup.det g = 1
    apply Units.ext
    change g.1.det = 1
    have hmul : g.1 * Matrix.J (Fin 1) R * g.1ᵀ = Matrix.J (Fin 1) R := hg
    have hent := congrFun (congrFun hmul (Sum.inl 0)) (Sum.inr 0)
    have hdet : g.1.det =
        g.1 (Sum.inl 0) (Sum.inl 0) * g.1 (Sum.inr 0) (Sum.inr 0) -
        g.1 (Sum.inl 0) (Sum.inr 0) * g.1 (Sum.inr 0) (Sum.inl 0) := by
      let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
        { toFun := fun i => if i = 0 then Sum.inl 0 else Sum.inr 0
          invFun := fun s => match s with | Sum.inl _ => 0 | Sum.inr _ => 1
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
      rw [← Matrix.det_reindex_self e.symm g.1, Matrix.det_fin_two]
      simp [Matrix.reindex_apply, e]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
      Matrix.zero_apply, Matrix.one_apply_eq, Matrix.neg_apply] at hent
    rw [hdet]
    apply neg_injective
    calc
      -(g.1 (Sum.inl 0) (Sum.inl 0) * g.1 (Sum.inr 0) (Sum.inr 0) -
          g.1 (Sum.inl 0) (Sum.inr 0) * g.1 (Sum.inr 0) (Sum.inl 0))
          = (g.1 (Sum.inl 0) (Sum.inl 0) * 0 + g.1 (Sum.inl 0) (Sum.inr 0) * 1) *
              g.1 (Sum.inr 0) (Sum.inl 0) +
            (g.1 (Sum.inl 0) (Sum.inl 0) * -1 + g.1 (Sum.inl 0) (Sum.inr 0) * 0) *
              g.1 (Sum.inr 0) (Sum.inr 0) := by ring
      _ = -1 := hent
  · intro hg
    have hdet : g.1.det = 1 := congrArg Units.val hg
    have hdet_eq : g.1.det =
        g.1 (Sum.inl 0) (Sum.inl 0) * g.1 (Sum.inr 0) (Sum.inr 0) -
        g.1 (Sum.inl 0) (Sum.inr 0) * g.1 (Sum.inr 0) (Sum.inl 0) := by
      let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
        { toFun := fun i => if i = 0 then Sum.inl 0 else Sum.inr 0
          invFun := fun s => match s with | Sum.inl _ => 0 | Sum.inr _ => 1
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
      rw [← Matrix.det_reindex_self e.symm g.1, Matrix.det_fin_two]
      simp [Matrix.reindex_apply, e]
    change g.1 * Matrix.J (Fin 1) R * g.1ᵀ = Matrix.J (Fin 1) R
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
        Matrix.zero_apply, Matrix.one_apply_eq, Matrix.neg_apply]
    · ring
    · have h1 : g.1 (Sum.inl 0) (Sum.inl 0) * g.1 (Sum.inr 0) (Sum.inr 0) -
          g.1 (Sum.inl 0) (Sum.inr 0) * g.1 (Sum.inr 0) (Sum.inl 0) = 1 := hdet_eq.symm.trans hdet
      calc
        (g.1 (Sum.inl 0) (Sum.inl 0) * 0 + g.1 (Sum.inl 0) (Sum.inr 0) * 1) *
            g.1 (Sum.inr 0) (Sum.inl 0) +
          (g.1 (Sum.inl 0) (Sum.inl 0) * -1 + g.1 (Sum.inl 0) (Sum.inr 0) * 0) *
            g.1 (Sum.inr 0) (Sum.inr 0)
            = -(g.1 (Sum.inl 0) (Sum.inl 0) * g.1 (Sum.inr 0) (Sum.inr 0) -
                g.1 (Sum.inl 0) (Sum.inr 0) * g.1 (Sum.inr 0) (Sum.inl 0)) := by ring
        _ = -1 := by rw [h1]
    · have h1 : g.1 (Sum.inl 0) (Sum.inl 0) * g.1 (Sum.inr 0) (Sum.inr 0) -
          g.1 (Sum.inl 0) (Sum.inr 0) * g.1 (Sum.inr 0) (Sum.inl 0) = 1 := hdet_eq.symm.trans hdet
      calc
        (g.1 (Sum.inr 0) (Sum.inl 0) * 0 + g.1 (Sum.inr 0) (Sum.inr 0) * 1) *
            g.1 (Sum.inl 0) (Sum.inl 0) +
          (g.1 (Sum.inr 0) (Sum.inl 0) * -1 + g.1 (Sum.inr 0) (Sum.inr 0) * 0) *
            g.1 (Sum.inl 0) (Sum.inr 0)
            = g.1 (Sum.inl 0) (Sum.inl 0) * g.1 (Sum.inr 0) (Sum.inr 0) -
                g.1 (Sum.inl 0) (Sum.inr 0) * g.1 (Sum.inr 0) (Sum.inl 0) := by ring
        _ = 1 := h1
    · ring

private lemma not_normal_spSubgroup (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) (hn : 2 ≤ n) :
    ¬ (spSubgroup n R).Normal := by
  intro hnorm
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let E00 : Matrix (Fin n) (Fin n) R := Matrix.single i0 i0 1
  let E10 : Matrix (Fin n) (Fin n) R := Matrix.single i1 i0 1
  have hE00T : E00ᵀ = E00 := by
    ext a b; simp [E00, Matrix.single]
    by_cases ha : i0 = a <;> by_cases hb : i0 = b <;> simp [ha, hb]
  have hE10sq : E10 * E10 = 0 := by
    ext a b
    simp only [E10, Matrix.mul_apply, Matrix.single, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : i1 = a ∧ i0 = k
    · rcases h1 with ⟨rfl, rfl⟩
      simp [h01.symm]
    · simp [h1]
  let g : GL (Fin n ⊕ Fin n) R :=
    { val := Matrix.fromBlocks 1 E00 0 1
      inv := Matrix.fromBlocks 1 (-E00) 0 1
      val_inv := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      inv_val := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one] }
  let h : GL (Fin n ⊕ Fin n) R :=
    { val := Matrix.fromBlocks (1 + E10) 0 0 1
      inv := Matrix.fromBlocks (1 - E10) 0 0 1
      val_inv := by
        rw [Matrix.fromBlocks_multiply]
        have hmul : (1 + E10) * (1 - E10) = 1 := by
          rw [mul_sub, add_mul, add_mul, mul_one, mul_one, one_mul, hE10sq]; abel
        simp [hmul, Matrix.fromBlocks_one]
      inv_val := by
        rw [Matrix.fromBlocks_multiply]
        have hmul : (1 - E10) * (1 + E10) = 1 := by
          rw [mul_add, sub_mul, sub_mul, mul_one, mul_one, one_mul, hE10sq]; abel
        simp [hmul, Matrix.fromBlocks_one] }
  have hg : g ∈ spSubgroup n R := by
    change g.1 * Matrix.J (Fin n) R * g.1ᵀ = Matrix.J (Fin n) R
    dsimp only [g, Matrix.J]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hE00T]
  have hconj : h * g * h⁻¹ ∈ spSubgroup n R := hnorm.conj_mem g hg h
  have hconj_eq : (h * g * h⁻¹).1 = Matrix.fromBlocks 1 ((1 + E10) * E00) 0 1 := by
    change Matrix.fromBlocks (1 + E10) 0 0 1 * Matrix.fromBlocks 1 E00 0 1 *
      Matrix.fromBlocks (1 - E10) 0 0 1 = _
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have hmul : (1 + E10) * (1 - E10) = 1 := by
      rw [mul_sub, add_mul, add_mul, mul_one, mul_one, one_mul, hE10sq]; abel
    simp [hmul]
  have hJ : (h * g * h⁻¹).1 * Matrix.J (Fin n) R * (h * g * h⁻¹).1ᵀ = Matrix.J (Fin n) R := hconj
  rw [hconj_eq] at hJ
  have hcalc : Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) ((1 + E10) * E00) 0 1 *
      Matrix.J (Fin n) R * (Matrix.fromBlocks 1 ((1 + E10) * E00) 0 1)ᵀ =
      Matrix.fromBlocks ((1 + E10) * E00 - ((1 + E10) * E00)ᵀ) (-1) 1 0 := by
    dsimp only [Matrix.J]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [sub_eq_add_neg]
  rw [hcalc] at hJ
  have hent := congrFun (congrFun hJ (Sum.inl i1)) (Sum.inl i0)
  have hB10 : ((1 + E10) * E00) i1 i0 = 1 := by
    rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
    have h1 : E00 i1 i0 = 0 := by simp [E00, Matrix.single, h01]
    have h2 : ∑ k : Fin n, E10 i1 k * E00 k i0 = 1 := by
      rw [Finset.sum_eq_single i0]
      · simp [E10, E00, Matrix.single]
      · intro k _ hk; simp [E10, Matrix.single, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [h1, h2, zero_add]
  have hB01 : ((1 + E10) * E00) i0 i1 = 0 := by
    rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
    have h1 : E00 i0 i1 = 0 := by simp [E00, Matrix.single, h01]
    have h2 : ∑ k : Fin n, E10 i0 k * E00 k i1 = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [E10, Matrix.single, h01.symm]
    rw [h1, h2, zero_add]
  simp only [Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.zero_apply, hB10, hB01, sub_zero] at hent
  exact one_ne_zero hent

private lemma gsp_similitude_unique {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    {g : GL (Fin n ⊕ Fin n) R} {μ₁ μ₂ : Rˣ}
    (h₁ : g.1 * Matrix.J (Fin n) R * g.1ᵀ = (μ₁ : R) • Matrix.J (Fin n) R)
    (h₂ : g.1 * Matrix.J (Fin n) R * g.1ᵀ = (μ₂ : R) • Matrix.J (Fin n) R) :
    μ₁ = μ₂ := by
  apply Units.ext
  have heq : (μ₁ : R) • Matrix.J (Fin n) R = (μ₂ : R) • Matrix.J (Fin n) R := h₁.symm.trans h₂
  have hent := congrFun (congrFun heq (Sum.inl ⟨0, hn⟩)) (Sum.inr ⟨0, hn⟩)
  simpa [Matrix.J] using hent

private lemma gsp_part (R : Type) [CommRing R] (n : ℕ) (hn : 0 < n) :
    ∃ μ : gspSubgroup n R →* Rˣ,
      (∀ g : gspSubgroup n R,
        g.1.1 * Matrix.J (Fin n) R * g.1.1ᵀ = (μ g : R) • Matrix.J (Fin n) R) ∧
      (∀ g : gspSubgroup n R, g ∈ μ.ker ↔ g.1 ∈ spSubgroup n R) ∧
      Nonempty ((gspSubgroup n R ⧸ μ.ker) ≃* Rˣ) := by
  let μFun : gspSubgroup n R → Rˣ := fun g => g.2.choose
  have hμSpec : ∀ g : gspSubgroup n R,
      g.1.1 * Matrix.J (Fin n) R * g.1.1ᵀ = (μFun g : R) • Matrix.J (Fin n) R :=
    fun g => g.2.choose_spec
  let μ : gspSubgroup n R →* Rˣ :=
    { toFun := μFun
      map_one' := gsp_similitude_unique hn (hμSpec 1) (by simp)
      map_mul' := fun a b => by
        refine gsp_similitude_unique hn (hμSpec (a * b)) ?_
        calc
          (a * b).1.1 * Matrix.J (Fin n) R * (a * b).1.1ᵀ
              = a.1.1 * (b.1.1 * Matrix.J (Fin n) R * b.1.1ᵀ) * a.1.1ᵀ := by
                simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = a.1.1 * ((μFun b : R) • Matrix.J (Fin n) R) * a.1.1ᵀ := by rw [hμSpec b]
          _ = (μFun b : R) • (a.1.1 * Matrix.J (Fin n) R * a.1.1ᵀ) := by simp
          _ = (μFun b : R) • ((μFun a : R) • Matrix.J (Fin n) R) := by rw [hμSpec a]
          _ = ((μFun a * μFun b : Rˣ) : R) • Matrix.J (Fin n) R := by
                rw [smul_smul, Units.val_mul, mul_comm] }
  have hker : ∀ g : gspSubgroup n R, g ∈ μ.ker ↔ g.1 ∈ spSubgroup n R := fun g => by
    constructor
    · intro hg
      have h1 : μFun g = 1 := hg
      have hspec := hμSpec g
      rw [h1, Units.val_one, one_smul] at hspec
      exact hspec
    · intro hg
      change g.1.1 * Matrix.J (Fin n) R * g.1.1ᵀ = Matrix.J (Fin n) R at hg
      exact gsp_similitude_unique hn (hμSpec g) (by simpa using hg)
  have hsurj : Function.Surjective μ := fun u => by
    let g : GL (Fin n ⊕ Fin n) R :=
      { val := Matrix.fromBlocks ((u : R) • 1) 0 0 1
        inv := Matrix.fromBlocks (((u⁻¹ : Rˣ) : R) • 1) 0 0 1
        val_inv := by
          rw [Matrix.fromBlocks_multiply]
          simp [Matrix.fromBlocks_one, smul_smul]
        inv_val := by
          rw [Matrix.fromBlocks_multiply]
          simp [Matrix.fromBlocks_one, smul_smul] }
    have hg : g.1 * Matrix.J (Fin n) R * g.1ᵀ = (u : R) • Matrix.J (Fin n) R := by
      dsimp only [g, Matrix.J]
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp
    refine ⟨⟨g, ⟨u, hg⟩⟩, gsp_similitude_unique hn (hμSpec ⟨g, ⟨u, hg⟩⟩) hg⟩
  exact ⟨μ, hμSpec, hker, ⟨QuotientGroup.quotientKerEquivOfSurjective μ hsurj⟩⟩

end Part2

section Part3

private lemma not_normal_orthSubgroup (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) (hn : 2 ≤ n) :
    ¬ (orthSubgroup n R).Normal := by
  intro hnorm
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let σ : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  let P : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => if σ i = j then 1 else 0
  have hPT : Pᵀ = P := by
    ext i j
    simp only [P, Matrix.transpose_apply, Matrix.of_apply]
    have : σ j = i ↔ σ i = j := by
      constructor <;> intro h <;> rw [← h, Equiv.swap_apply_self]
    simp [this]
  have hPsq : P * P = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp [σ, Equiv.swap_apply_self]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ (σ i)) h
  let E01 : Matrix (Fin n) (Fin n) R := Matrix.single i0 i1 1
  have hE01sq : E01 * E01 = 0 := by
    ext a b
    simp only [E01, Matrix.mul_apply, Matrix.single, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : i0 = a ∧ i1 = k
    · rcases h1 with ⟨rfl, rfl⟩
      simp [h01]
    · simp [h1]
  let g : GL (Fin n) R :=
    { val := P
      inv := P
      val_inv := hPsq
      inv_val := hPsq }
  let h : GL (Fin n) R :=
    { val := 1 + E01
      inv := 1 - E01
      val_inv := by rw [mul_sub, add_mul, add_mul, mul_one, mul_one, one_mul, hE01sq]; abel
      inv_val := by rw [mul_add, sub_mul, sub_mul, mul_one, mul_one, one_mul, hE01sq]; abel }
  have hg : g ∈ orthSubgroup n R := by
    change P * Pᵀ = 1
    rw [hPT, hPsq]
  have hconj : h * g * h⁻¹ ∈ orthSubgroup n R := hnorm.conj_mem g hg h
  have hmul : (h * g * h⁻¹).1 * (h * g * h⁻¹).1ᵀ = 1 := hconj
  have hk : ∀ j : Fin n, (h * g * h⁻¹).1 i0 j = if j = i0 then 1 else 0 := by
    intro j
    change ((1 + E01) * P * (1 - E01)) i0 j = _
    rw [add_mul, one_mul, mul_sub, mul_one, add_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply]
    have hP0 : ∀ k, P i0 k = if k = i1 then 1 else 0 := fun k => by
      simp [P, σ, eq_comm]
    have hE01P : ∀ k, (E01 * P) i0 k = if k = i0 then 1 else 0 := fun k => by
      rw [Matrix.mul_apply, Finset.sum_eq_single i1]
      · simp [E01, Matrix.single, P, σ, eq_comm]
      · intro m _ hm; simp [E01, Matrix.single, Ne.symm hm]
      · intro hm; exact absurd (Finset.mem_univ i1) hm
    have hPE : (P * E01) i0 j = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = i0
      · subst hk; simp [hP0, h01]
      · simp [E01, Matrix.single, Ne.symm hk]
    have hEPE : (E01 * P * E01) i0 j = if j = i1 then 1 else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i0]
      · rw [hE01P i0]; simp [E01, Matrix.single, eq_comm]
      · intro k _ hk; simp [E01, Matrix.single, Ne.symm hk]
      · intro hk; exact absurd (Finset.mem_univ i0) hk
    rw [hP0, hE01P, hPE, hEPE]
    by_cases hj0 : j = i0 <;> by_cases hj1 : j = i1 <;> simp [hj0, hj1]
  have hk10 : (h * g * h⁻¹).1 i1 i0 = 1 := by
    change ((1 + E01) * P * (1 - E01)) i1 i0 = 1
    rw [add_mul, one_mul, mul_sub, mul_one, add_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply]
    have hP10 : P i1 i0 = 1 := by simp [P, σ]
    have hE1 : ∀ M : Matrix (Fin n) (Fin n) R, (E01 * M) i1 i0 = 0 := fun M => by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by simp [E01, Matrix.single, h01]
    have hPE : (P * E01) i1 i0 = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by simp [E01, Matrix.single, h01.symm]
    rw [hP10, hE1, hPE, Matrix.mul_assoc, hE1]
    ring
  have hent := congrFun (congrFun hmul i0) i1
  rw [Matrix.mul_apply, Finset.sum_eq_single i0] at hent
  · simp only [Matrix.transpose_apply, hk i0, ↓reduceIte, hk10, one_mul,
      Matrix.one_apply, h01, ↓reduceIte] at hent
    exact one_ne_zero hent
  · intro j _ hj; simp [hk j, hj]
  · intro hi; exact absurd (Finset.mem_univ i0) hi

private lemma orth_part (R : Type) [CommRing R] (n : ℕ) (hn : 0 < n) :
    (∃ d : orthSubgroup n R →* mu2Subgroup R,
      (∀ g : orthSubgroup n R, (d g : Rˣ) = Matrix.GeneralLinearGroup.det g.1) ∧
      (∀ g : orthSubgroup n R, g ∈ d.ker ↔ g.1 ∈ slSubgroup n R) ∧
      Nonempty ((orthSubgroup n R ⧸ d.ker) ≃* mu2Subgroup R)) ∧
    (∀ g : GL (Fin n) R,
      (g ∈ orthSubgroup n R ∧ ∃ c : Rˣ, g.1 = (c : R) • 1) ↔
      ∃ c : Rˣ, c ∈ mu2Subgroup R ∧ g.1 = (c : R) • 1) := by
  constructor
  · have hdet_mu2 : ∀ g : orthSubgroup n R, Matrix.GeneralLinearGroup.det g.1 ∈ mu2Subgroup R := by
      intro g
      change (Matrix.GeneralLinearGroup.det g.1) ^ 2 = 1
      apply Units.ext
      change g.1.1.det ^ 2 = 1
      have h1 : g.1.1 * g.1.1ᵀ = 1 := g.2
      calc
        g.1.1.det ^ 2 = g.1.1.det * g.1.1.det := sq _
        _ = g.1.1.det * g.1.1ᵀ.det := by rw [Matrix.det_transpose]
        _ = (g.1.1 * g.1.1ᵀ).det := by rw [← Matrix.det_mul]
        _ = (1 : Matrix (Fin n) (Fin n) R).det := by rw [h1]
        _ = 1 := Matrix.det_one
    let d : orthSubgroup n R →* mu2Subgroup R :=
      { toFun := fun g => ⟨Matrix.GeneralLinearGroup.det g.1, hdet_mu2 g⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
    have hsurj : Function.Surjective d := fun ⟨u, hu⟩ => by
      have hg : diagUnit0 hn u ∈ orthSubgroup n R := by
        change (diagUnit0 hn u).1 * (diagUnit0 hn u).1ᵀ = 1
        dsimp only [diagUnit0]
        rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        ext i
        by_cases hi : i.1 = 0
        · simp only [hi, ↓reduceIte]
          have hsq : (u : R) * (u : R) = 1 := by
            have := congrArg Units.val hu
            simpa [sq] using this
          exact hsq
        · simp [hi]
      refine ⟨⟨diagUnit0 hn u, hg⟩, Subtype.ext (det_diagUnit0 hn u)⟩
    refine ⟨d, fun _ => rfl, fun g => ?_, ⟨QuotientGroup.quotientKerEquivOfSurjective d hsurj⟩⟩
    change d g = 1 ↔ Matrix.GeneralLinearGroup.det g.1 = 1
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · intro g
    constructor
    · rintro ⟨hg, c, hgc⟩
      refine ⟨c, ?_, hgc⟩
      change c ^ 2 = 1
      apply Units.ext
      have h1 : g.1 * g.1ᵀ = 1 := hg
      rw [hgc, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, smul_smul] at h1
      have hent := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
      simpa [sq] using hent
    · rintro ⟨c, hc, hgc⟩
      refine ⟨?_, c, hgc⟩
      change g.1 * g.1ᵀ = 1
      rw [hgc, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, smul_smul]
      have hsq : (c : R) * (c : R) = 1 := by
        have := congrArg Units.val hc
        simpa [sq] using this
      rw [hsq, one_smul]

end Part3

section Part4

private lemma split_similitude_unique {m : ℕ} (hm : 0 < m) {R : Type*} [CommRing R]
    {g : GL (Fin m ⊕ Fin m) R} {μ₁ μ₂ : Rˣ}
    (h₁ : g.1 * splitForm m R * g.1ᵀ = (μ₁ : R) • splitForm m R)
    (h₂ : g.1 * splitForm m R * g.1ᵀ = (μ₂ : R) • splitForm m R) :
    μ₁ = μ₂ := by
  apply Units.ext
  have heq : (μ₁ : R) • splitForm m R = (μ₂ : R) • splitForm m R := h₁.symm.trans h₂
  have hent := congrFun (congrFun heq (Sum.inl ⟨0, hm⟩)) (Sum.inr ⟨0, hm⟩)
  simpa [splitForm] using hent

private lemma part4 (R : Type) [CommRing R] (m : ℕ) (hm : 0 < m) :
    ∃ μ : splitOrthSimSubgroup m R →* Rˣ,
      (∀ g : splitOrthSimSubgroup m R,
        g.1.1 * splitForm m R * g.1.1ᵀ = (μ g : R) • splitForm m R) ∧
      (∀ g : splitOrthSimSubgroup m R, g ∈ μ.ker ↔ g.1 ∈ splitOrthSubgroup m R) ∧
      Nonempty ((splitOrthSimSubgroup m R ⧸ μ.ker) ≃* Rˣ) := by
  let μFun : splitOrthSimSubgroup m R → Rˣ := fun g => g.2.choose
  have hμSpec : ∀ g : splitOrthSimSubgroup m R,
      g.1.1 * splitForm m R * g.1.1ᵀ = (μFun g : R) • splitForm m R :=
    fun g => g.2.choose_spec
  let μ : splitOrthSimSubgroup m R →* Rˣ :=
    { toFun := μFun
      map_one' := split_similitude_unique hm (hμSpec 1) (by simp)
      map_mul' := fun a b => by
        refine split_similitude_unique hm (hμSpec (a * b)) ?_
        calc
          (a * b).1.1 * splitForm m R * (a * b).1.1ᵀ
              = a.1.1 * (b.1.1 * splitForm m R * b.1.1ᵀ) * a.1.1ᵀ := by
                simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = a.1.1 * ((μFun b : R) • splitForm m R) * a.1.1ᵀ := by rw [hμSpec b]
          _ = (μFun b : R) • (a.1.1 * splitForm m R * a.1.1ᵀ) := by simp
          _ = (μFun b : R) • ((μFun a : R) • splitForm m R) := by rw [hμSpec a]
          _ = ((μFun a * μFun b : Rˣ) : R) • splitForm m R := by
                rw [smul_smul, Units.val_mul, mul_comm] }
  have hker : ∀ g : splitOrthSimSubgroup m R, g ∈ μ.ker ↔ g.1 ∈ splitOrthSubgroup m R := fun g => by
    constructor
    · intro hg
      have h1 : μFun g = 1 := hg
      have hspec := hμSpec g
      rw [h1, Units.val_one, one_smul] at hspec
      exact hspec
    · intro hg
      change g.1.1 * splitForm m R * g.1.1ᵀ = splitForm m R at hg
      exact split_similitude_unique hm (hμSpec g) (by simpa using hg)
  have hsurj : Function.Surjective μ := fun u => by
    let g : GL (Fin m ⊕ Fin m) R :=
      { val := Matrix.fromBlocks ((u : R) • 1) 0 0 1
        inv := Matrix.fromBlocks (((u⁻¹ : Rˣ) : R) • 1) 0 0 1
        val_inv := by
          rw [Matrix.fromBlocks_multiply]
          simp [Matrix.fromBlocks_one, smul_smul]
        inv_val := by
          rw [Matrix.fromBlocks_multiply]
          simp [Matrix.fromBlocks_one, smul_smul] }
    have hg : g.1 * splitForm m R * g.1ᵀ = (u : R) • splitForm m R := by
      dsimp only [g, splitForm]
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp
    refine ⟨⟨g, ⟨u, hg⟩⟩, split_similitude_unique hm (hμSpec ⟨g, ⟨u, hg⟩⟩) hg⟩
  exact ⟨μ, hμSpec, hker, ⟨QuotientGroup.quotientKerEquivOfSurjective μ hsurj⟩⟩

end Part4

theorem main_proof : type_of% @OMA.S_mo_322617.main :=
  ⟨fun R _ n hn => part1 R n hn,
   ⟨fun R _ => spSubgroup_one R,
    fun R _ _ n hn => not_normal_spSubgroup R n hn,
    fun R _ n hn => gsp_part R n hn⟩,
   ⟨fun R _ _ n hn => not_normal_orthSubgroup R n hn,
    fun R _ n hn => orth_part R n hn⟩,
   fun R _ m hm => part4 R m hm⟩

end OMA.S_mo_322617_Proof

theorem OMA.solution : type_of% @OMA.S_mo_322617.main :=
  OMA.S_mo_322617_Proof.main_proof

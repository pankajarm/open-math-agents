import OMAStatements.S_mo_510784
import Mathlib

namespace OMA.W227

open Matrix

theorem facts {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) (hd : ∀ j, 0 < d j)
    (G H : Matrix (Fin n) (Fin m) ℝ)
    (hG : OMA.S_mo_510784.IsPenrose (B * Matrix.diagonal d) G)
    (hH : OMA.S_mo_510784.IsPenrose B H) (hBH : B * H = 1) (b : Fin m → ℝ) :
    (∑ j, (G *ᵥ b) j * ((G *ᵥ b) j - (H *ᵥ b) j / d j) = 0) ∧
    (∑ j, d j ^ 2 * ((H *ᵥ b) j / d j) * ((G *ᵥ b) j - (H *ᵥ b) j / d j) = 0) := by
  set A := B * Matrix.diagonal d with hA
  set x := G *ᵥ b with hx
  set z := H *ᵥ b with hz
  set y : Fin n → ℝ := fun j => z j / d j with hy
  obtain ⟨hG1, hG2, hG3, hG4⟩ := hG
  obtain ⟨hH1, hH2, hH3, hH4⟩ := hH
  have hDy : Matrix.diagonal d *ᵥ y = z := by
    ext j
    simp only [mulVec_diagonal, hy]
    field_simp [(hd j).ne']
  have hAy : A *ᵥ y = b := by
    rw [hA, ← mulVec_mulVec, hDy, hz, mulVec_mulVec, hBH, one_mulVec]
  have hAx : A *ᵥ x = b := by
    rw [hx, ← hAy, mulVec_mulVec, mulVec_mulVec, hG1]
  have hAu : A *ᵥ (x - y) = 0 := by rw [mulVec_sub, hAx, hAy, sub_self]
  have hxx : x = (G * A) *ᵥ x := by
    rw [hx, mulVec_mulVec, hG2]
  have key1 : x ⬝ᵥ (x - y) = 0 := by
    have : x ⬝ᵥ (x - y) = ((G * A) *ᵥ x) ⬝ᵥ (x - y) := by rw [← hxx]
    rw [this, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hG4, ← mulVec_mulVec, hAu,
      mulVec_zero, zero_dotProduct]
  have hzz : z = (Bᵀ * Hᵀ) *ᵥ z := by
    rw [← transpose_mul, hH4, hz, mulVec_mulVec, hH2]
  have key2 : (Matrix.diagonal d *ᵥ z) ⬝ᵥ (x - y) = 0 := by
    have hAT : Aᵀ = Matrix.diagonal d * Bᵀ := by
      rw [hA, transpose_mul, diagonal_transpose]
    rw [hzz, ← mulVec_mulVec, mulVec_mulVec, ← hAT, dotProduct_comm, dotProduct_mulVec,
      vecMul_transpose, hAu, zero_dotProduct]
  refine ⟨key1, ?_⟩
  rw [← key2]
  simp only [dotProduct, mulVec_diagonal, hy]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  field_simp [(hd j).ne']

theorem amgm (a b α β : ℝ) (hα : 0 < α) (h : 4 * α * β = 1) :
    |a| * |b| ≤ α * a ^ 2 + β * b ^ 2 := by
  have h1 : 0 ≤ α * (2 * α * |a| - |b|) ^ 2 := by positivity
  have ha : |a| ^ 2 = a ^ 2 := sq_abs a
  have hb : |b| ^ 2 = b ^ 2 := sq_abs b
  have : 4 * α * (α * a ^ 2 + β * b ^ 2 - |a| * |b|) = (2 * α * |a| - |b|) ^ 2 := by
    rw [← ha, ← hb]; linear_combination (|b| ^ 2) * h
  nlinarith [sq_nonneg (2 * α * |a| - |b|)]

theorem core (n : ℕ) (hn : 2 ≤ n) (y u : Fin n → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hy : ∀ j, |y j| ≤ M) (hN : ∑ j, u j ^ 2 = -∑ j, y j * u j) (k : Fin n)
    (hk : 0 ≤ y k * u k) :
    (∑ j, u j ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2) ∧
    ∀ i, |y i + u i| ≤ (1 + Real.sqrt n) / 2 * M ∧
      |u i| ≤ (1 + Real.sqrt ((n - 1 : ℕ) : ℝ)) / 2 * M := by
  set N := ∑ j, u j ^ 2 with hNdef
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  -- step A
  have hA : N ≤ M * ∑ j ∈ Finset.univ.erase k, |u j| := by
    rw [hN, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have : ∑ j ∈ Finset.univ.erase k, -(y j * u j) ≤ ∑ j ∈ Finset.univ.erase k, M * |u j| := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := hy j
      have h2 : -(y j * u j) ≤ |y j| * |u j| := by
        rw [← abs_mul]; exact neg_le_abs _
      nlinarith [abs_nonneg (u j)]
    linarith
  have hCS : (∑ j ∈ Finset.univ.erase k, |u j|) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * N := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase k) (f := fun j => |u j|)
    have hc : ((Finset.univ.erase k).card : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k)]; simp
    have h2 : ∑ j ∈ Finset.univ.erase k, |u j| ^ 2 ≤ N := by
      simp only [sq_abs, hNdef]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun j _ _ => sq_nonneg _
    rw [hc] at h1
    have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by positivity
    calc _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 this
  have hS0 : 0 ≤ ∑ j ∈ Finset.univ.erase k, |u j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hEuc : N ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := by
    rcases hN0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : N * N ≤ M ^ 2 * (((n - 1 : ℕ) : ℝ) * N) := by
        calc N * N ≤ (M * ∑ j ∈ Finset.univ.erase k, |u j|) ^ 2 := by
              nlinarith
          _ = M ^ 2 * (∑ j ∈ Finset.univ.erase k, |u j|) ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hCS (sq_nonneg M)
      nlinarith
  refine ⟨hEuc, fun i => ⟨?_, ?_⟩⟩
  · -- coordinate bound for x
    set q := Real.sqrt n with hq
    have hq2 : q ^ 2 = n := Real.sq_sqrt (by positivity)
    have hq1 : 1 < q := by
      rw [hq, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    set c := (1 + q) / 2 with hc
    have hn1 : (0 : ℝ) < n - 1 := by linarith
    set α := c / (n - 1) with hα
    set β := c - 1 with hβ
    have hαpos : 0 < α := by positivity
    have h4 : 4 * α * β = 1 := by
      rw [hα, hβ, hc]; field_simp; nlinarith
    have hnα : ((n : ℝ) - 1) * α = c := by rw [hα]; field_simp
    have hmain : |y i + u i| * N ≤ c * M * N := by
      have e : (y i + u i) * N = ∑ j, (y i * u j ^ 2 - u i * (y j * u j)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hNdef]
        rw [hN] at *; ring
      have hb : ∀ j, |y i * u j ^ 2 - u i * (y j * u j)| ≤
          M * (c * u j ^ 2 + α * u i ^ 2) - (if j = i then M * ((c + α) * u i ^ 2) else 0) := by
        intro j
        by_cases hji : j = i
        · subst hji; simp; ring_nf; simp
        · simp only [hji, if_false, sub_zero]
          have t1 : |y i * u j ^ 2 - u i * (y j * u j)| ≤ M * u j ^ 2 + M * (|u i| * |u j|) := by
            calc _ ≤ |y i * u j ^ 2| + |u i * (y j * u j)| := abs_sub _ _
              _ = |y i| * u j ^ 2 + |y j| * (|u i| * |u j|) := by
                rw [abs_mul, abs_mul, abs_mul, abs_pow, sq_abs]; ring
              _ ≤ _ := by
                gcongr
                · exact hy i
                · exact hy j
          have t2 := amgm (u i) (u j) α β hαpos h4
          have : M * (|u i| * |u j|) ≤ M * (α * u i ^ 2 + β * u j ^ 2) :=
            mul_le_mul_of_nonneg_left t2 hM
          have : c = 1 + β := by rw [hβ]; ring
          rw [this]; nlinarith
      calc |y i + u i| * N = |(y i + u i) * N| := by rw [abs_mul, abs_of_nonneg hN0]
        _ = |∑ j, (y i * u j ^ 2 - u i * (y j * u j))| := by rw [e]
        _ ≤ ∑ j, |y i * u j ^ 2 - u i * (y j * u j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, (M * (c * u j ^ 2 + α * u i ^ 2) - (if j = i then M * ((c + α) * u i ^ 2) else 0)) :=
            Finset.sum_le_sum fun j _ => hb j
        _ = c * M * N := by
            rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
              ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← hNdef,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have : (n : ℝ) * (α * u i ^ 2) - (c + α) * u i ^ 2 = 0 := by
              linear_combination (u i ^ 2) * hnα
            linear_combination M * this
    rcases hN0.eq_or_lt with h0 | h0
    · have hu : ∀ j, u j = 0 := by
        intro j
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).mp h0.symm j
          (Finset.mem_univ _)
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      rw [hu i, add_zero]
      have : 1 ≤ c := by rw [hc]; linarith
      nlinarith [hy i]
    · exact le_of_mul_le_mul_right hmain h0
  · -- coordinate bound for u
    set r := Real.sqrt ((n - 1 : ℕ) : ℝ) with hr
    have hr2 : r ^ 2 = ((n - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    rw [hcast] at hr2
    have hr1 : 1 ≤ r := by
      rw [hr, show (1 : ℝ) = Real.sqrt 1 by simp, hcast]
      exact Real.sqrt_le_sqrt (by linarith)
    set c := (1 + r) / 2 with hc
    set α := 1 / (2 * (r + 1)) with hα
    have hαpos : 0 < α := by positivity
    have h4 : 4 * α * c = 1 := by rw [hα, hc]; field_simp; ring
    have hα1 : α ≤ 1 / 2 := by
      rw [hα]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hmain : |u i| * N ≤ c * M * N := by
      have s1 : |u i| * N ≤ M * ∑ j ∈ Finset.univ.erase k, |u i| * |u j| := by
        rw [← Finset.mul_sum]
        calc |u i| * N ≤ |u i| * (M * ∑ j ∈ Finset.univ.erase k, |u j|) :=
              mul_le_mul_of_nonneg_left hA (abs_nonneg _)
          _ = _ := by ring
      have s2 : ∑ j ∈ Finset.univ.erase k, |u i| * |u j| =
          ∑ j, (if j = k then 0 else |u i| * |u j|) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos rfl, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_neg (Finset.ne_of_mem_erase hj)]
      have s3 : ∀ j, (if j = k then 0 else |u i| * |u j|) ≤
          α * u i ^ 2 + c * u j ^ 2 - (if j = i then (α + c - 1) * u i ^ 2 else 0)
            - (if j = k then α * u i ^ 2 else 0) := by
        intro j
        by_cases hjk : j = k
        · by_cases hji : j = i
          · subst hjk; subst hji; simp
            nlinarith [sq_nonneg (u j)]
          · rw [if_pos hjk, if_neg hji, if_pos hjk]
            have : 0 ≤ c := by rw [hc]; linarith
            nlinarith [sq_nonneg (u j)]
        · by_cases hji : j = i
          · rw [if_neg hjk, if_pos hji, if_neg hjk]
            subst hji
            have : |u j| * |u j| = u j ^ 2 := by rw [← sq, sq_abs]
            linarith
          · simp [hjk, hji]
            exact amgm (u i) (u j) α c hαpos h4
      have s4 : ∑ j, (α * u i ^ 2 + c * u j ^ 2 - (if j = i then (α + c - 1) * u i ^ 2 else 0)
            - (if j = k then α * u i ^ 2 else 0)) = c * N := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _),
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← hNdef]
        have : (n : ℝ) * α - (α + c - 1) - α = 0 := by
          rw [hα, hc]
          have : (n : ℝ) = r ^ 2 + 1 := by linarith
          rw [this]; field_simp; ring
        linear_combination (u i ^ 2) * this
      have : ∑ j ∈ Finset.univ.erase k, |u i| * |u j| ≤ c * N := by
        rw [s2, ← s4]; exact Finset.sum_le_sum fun j _ => s3 j
      calc |u i| * N ≤ M * ∑ j ∈ Finset.univ.erase k, |u i| * |u j| := s1
        _ ≤ M * (c * N) := mul_le_mul_of_nonneg_left this hM
        _ = c * M * N := by ring
    rcases hN0.eq_or_lt with h0 | h0
    · have hu : ∀ j, u j = 0 := by
        intro j
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).mp h0.symm j
          (Finset.mem_univ _)
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      rw [hu i, abs_zero]
      have : 0 ≤ c := by rw [hc]; linarith
      positivity
    · exact le_of_mul_le_mul_right hmain h0

theorem penrose_row {n : ℕ} (v : Fin n → ℝ) (hS : ∑ j, v j ^ 2 ≠ 0) :
    OMA.S_mo_510784.IsPenrose (Matrix.of fun (_ : Fin 1) j => v j)
      (Matrix.of fun j (_ : Fin 1) => v j / ∑ l, v l ^ 2) := by
  have hAG : (Matrix.of fun (_ : Fin 1) j => v j) *
      (Matrix.of fun j (_ : Fin 1) => v j / ∑ l, v l ^ 2) = 1 := by
    ext a c
    obtain rfl : a = c := Subsingleton.elim _ _
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq]
    rw [show ∑ j, v j * (v j / ∑ l, v l ^ 2) = (∑ j, v j ^ 2) / ∑ l, v l ^ 2 from by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring, div_self hS]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hAG, Matrix.mul_one]
  · rw [hAG, Matrix.transpose_one]
  · ext a c
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one]
    ring

theorem sum_ite_one {n : ℕ} (i0 : Fin n) (a b : ℝ) :
    ∑ j, (if j = i0 then a else b) = a + ((n : ℝ) - 1) * b := by
  have : ∀ j, (if j = i0 then a else b) = b + (if j = i0 then a - b else 0) := by
    intro j; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end OMA.W227

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_510784.main := by
  intro n hn
  constructor
  · intro m hm hmn B d hd G H hG hH hBH b M hM x y hy
    have h1 : ∑ j, x j * (x j - y j) = 0 := (OMA.W227.facts B d hd G H hG hH hBH b).1
    have h2 : ∑ j, d j ^ 2 * y j * (x j - y j) = 0 := (OMA.W227.facts B d hd G H hG hH hBH b).2
    have hN : ∑ j, (x j - y j) ^ 2 = -∑ j, y j * (x j - y j) := by
      rw [← Finset.sum_neg_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h1]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hk : ∃ k, 0 ≤ y k * (x k - y k) := by
      by_contra hcon
      push Not at hcon
      have : ∑ j, d j ^ 2 * y j * (x j - y j) < 0 := by
        have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        apply Finset.sum_neg _ hne
        intro j _
        have := hcon j
        have hdj : 0 < d j ^ 2 := by have := hd j; positivity
        rw [mul_assoc]
        exact mul_neg_of_pos_of_neg hdj this
      linarith
    obtain ⟨k, hk⟩ := hk
    obtain ⟨c1, c2⟩ := OMA.W227.core n hn y (fun j => x j - y j) M hM hy hN k hk
    refine ⟨?_, c1, fun i => ⟨?_, (c2 i).2⟩⟩
    · have : ∑ j, x j ^ 2 = ∑ j, y j ^ 2 + 2 * ∑ j, y j * (x j - y j) + ∑ j, (x j - y j) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    · have := (c2 i).1
      simpa using this
  · intro K hK
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    set q := Real.sqrt n with hq
    have hq2 : q ^ 2 = n := Real.sq_sqrt (by positivity)
    have hq1 : 1 < q := by
      rw [hq, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    set s := 1 / (q + 1) with hs
    have hs0 : 0 < s := by positivity
    set σ := Real.sqrt s with hσ
    have hσ2 : σ ^ 2 = s := Real.sq_sqrt hs0.le
    have hσ0 : 0 < σ := Real.sqrt_pos.mpr hs0
    set i0 : Fin n := ⟨0, by omega⟩
    set d : Fin n → ℝ := fun j => if j = i0 then 1 else σ with hd
    have hdpos : ∀ j, 0 < d j := by
      intro j; simp only [hd]; split_ifs <;> positivity
    have hd2 : ∀ j, d j ^ 2 = if j = i0 then 1 else s := by
      intro j; simp only [hd]; split_ifs <;> simp [hσ2]
    have hd4 : ∀ j, (d j * d j) ^ 2 = if j = i0 then 1 else s ^ 2 := by
      intro j; simp only [hd]; split_ifs
      · simp
      · rw [← hσ2]; ring
    have hSB : ∑ j, d j ^ 2 = q := by
      simp only [hd2, OMA.W227.sum_ite_one]
      rw [← hq2, hs]; field_simp; ring
    have hSA : ∑ j, (d j * d j) ^ 2 = 2 * q / (q + 1) := by
      simp only [hd4, OMA.W227.sum_ite_one]
      rw [← hq2, hs]; field_simp; ring
    have hq0 : 0 < q := by linarith
    set B : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j => d j with hB
    have hA : B * Matrix.diagonal d = Matrix.of fun _ j => d j * d j := by
      ext a j; simp [hB, Matrix.mul_diagonal]
    have hGp := OMA.W227.penrose_row (fun j => d j * d j) (by rw [hSA]; positivity)
    have hHp := OMA.W227.penrose_row d (by rw [hSB]; positivity)
    rw [← hA] at hGp
    have hBH : B * (Matrix.of fun j (_ : Fin 1) => d j / ∑ l, d l ^ 2) = 1 := by
      ext a c
      obtain rfl : a = c := Subsingleton.elim _ _
      simp only [Matrix.mul_apply, Matrix.of_apply, hB, Matrix.one_apply_eq]
      rw [show ∑ j, d j * (d j / ∑ l, d l ^ 2) = (∑ j, d j ^ 2) / ∑ l, d l ^ 2 from by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring, hSB,
        div_self hq0.ne']
    have := hK 1 (by norm_num) (by omega) B d hdpos _ _ hGp hHp hBH (fun _ => 1) (1 / q)
      (by positivity)
    simp only at this
    have hyv : ∀ j, ((Matrix.of fun j (_ : Fin 1) => d j / ∑ l, d l ^ 2) *ᵥ fun _ => (1 : ℝ)) j
        / d j = 1 / q := by
      intro j
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one, mul_one, hSB]
      field_simp [(hdpos j).ne']
    have hxv : ((Matrix.of fun j (_ : Fin 1) => d j * d j / ∑ l, (d l * d l) ^ 2) *ᵥ
        fun _ => (1 : ℝ)) i0 = (q + 1) / (2 * q) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one, mul_one, hSA]
      simp only [hd, if_true]
      field_simp
    obtain ⟨-, -, h3⟩ := this (fun j => by rw [hyv j, abs_of_pos (by positivity)])
    have h4 := (h3 i0).1
    rw [hxv, abs_of_pos (by positivity)] at h4
    rw [div_le_iff₀ (by positivity)] at h4
    have : K * (1 / q) * (2 * q) = 2 * K := by field_simp
    nlinarith


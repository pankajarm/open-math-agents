import OMAStatements.S_mo_283624

open OMA.S_mo_283624
open scoped BigOperators
open Matrix

namespace OMA.P_mo_283624

/-! ### Part 1: Center-action vanishing via simplicial prism homotopy -/

private def prism {G : Type*} [Mul G] (z : G) {q : ℕ} (j : Fin (q + 1))
    (x : Fin (q + 1) → G) : Fin (q + 2) → G :=
  fun i => if h : i.val ≤ j.val then x ⟨i.val, by omega⟩ else z * x ⟨i.val - 1, by omega⟩

private lemma prism_mul {G : Type*} [Group G] {z : G} (hz : ∀ g : G, z * g = g * z)
    {q : ℕ} (j : Fin (q + 1)) (g : G) (x : Fin (q + 1) → G) :
    prism z j (fun k => g * x k) = fun i => g * prism z j x i := by
  ext i
  dsimp [prism]
  split_ifs
  · rfl
  · rw [← mul_assoc, hz g, mul_assoc]

private def mid {G : Type*} [Mul G] (z : G) {q : ℕ} (x : Fin (q + 2) → G)
    (r : Fin (q + 3)) (m : Fin (q + 2)) : G :=
  if m.val < r.val then x m else z * x m

private lemma prism_succAbove_castSucc {G : Type*} [Mul G] (z : G) {q : ℕ}
    (x : Fin (q + 2) → G) (j : Fin (q + 2)) :
    (prism z j x) ∘ (j.castSucc.succAbove) = mid z x j.castSucc := by
  ext m
  by_cases hlt : m.val < j.val
  · have h1 : m.castSucc < j.castSucc := hlt
    simp [prism, mid, Fin.succAbove, h1, hlt, le_of_lt hlt]
  · have h1 : ¬ (m.castSucc < j.castSucc) := hlt
    simp [prism, mid, Fin.succAbove, h1, hlt]

private lemma prism_succAbove_succ {G : Type*} [Mul G] (z : G) {q : ℕ}
    (x : Fin (q + 2) → G) (j : Fin (q + 2)) :
    (prism z j x) ∘ (j.succ.succAbove) = mid z x j.succ := by
  ext m
  by_cases hle : m.val ≤ j.val
  · have h1 : m.castSucc < j.succ := Nat.lt_succ_of_le hle
    have h3 : m.val < j.val + 1 := Nat.lt_succ_of_le hle
    simp [prism, mid, Fin.succAbove, h1, h3, hle]
  · have h1 : ¬ (m.castSucc < j.succ) := fun h => hle (Nat.lt_succ_iff.mp h)
    have h3 : ¬ (m.val < j.val + 1) := by omega
    have h4 : ¬ (m < j) := fun h => hle (le_of_lt h)
    simp [prism, mid, Fin.succAbove, h1, h3, h4]

private lemma prism_off_lt {G : Type*} [Mul G] (z : G) {q : ℕ}
    (x : Fin (q + 2) → G) (i : Fin (q + 2)) (j : Fin (q + 1)) (hij : i.val ≤ j.val) :
    (prism z j.succ x) ∘ (i.castSucc.succAbove) = prism z j (x ∘ i.succAbove) := by
  ext m
  by_cases hmi : m.val < i.val
  · have h1 : m.castSucc < i.castSucc := hmi
    have h2 : m.val ≤ j.val + 1 := by omega
    have h3 : m.val ≤ j.val := by omega
    have h4 : m < i := hmi
    simp [prism, Fin.succAbove, h1, h2, h3, h4]
  · have h1 : ¬ (m.castSucc < i.castSucc) := hmi
    by_cases hmj : m.val ≤ j.val
    · have h4 : ¬ (m < i) := hmi
      simp [prism, Fin.succAbove, h1, hmj, h4]
    · have h2 : ¬ (m.succ.val ≤ j.succ.val) := by simp; omega
      have h4 : ¬ ((⟨m.val - 1, by omega⟩ : Fin (q + 1)).castSucc < i) := by
        change ¬ (m.val - 1 < i.val); omega
      simp only [Function.comp_apply, prism, Fin.succAbove, h1, h2, hmj, h4, ↓reduceIte, ↓reduceDIte]
      apply congrArg (z * ·); apply congrArg x; ext; simp; omega

private lemma prism_off_gt {G : Type*} [Mul G] (z : G) {q : ℕ}
    (x : Fin (q + 2) → G) (i : Fin (q + 2)) (j : Fin (q + 1)) (hji : j.val < i.val) :
    (prism z j.castSucc x) ∘ (i.succ.succAbove) = prism z j (x ∘ i.succAbove) := by
  ext m
  by_cases hmi : m.val ≤ i.val
  · have h1 : m.castSucc < i.succ := Nat.lt_succ_of_le hmi
    by_cases hmj : m.val ≤ j.val
    · have h4 : m < i := by change m.val < i.val; omega
      simp [prism, Fin.succAbove, h1, hmj, h4]
    · have h4 : (⟨m.val - 1, by omega⟩ : Fin (q + 2)) < i := by
        change m.val - 1 < i.val; omega
      simp [prism, Fin.succAbove, h1, hmj, h4]
  · have h1 : ¬ (m.castSucc < i.succ) := fun h => hmi (Nat.lt_succ_iff.mp h)
    have h2 : ¬ (m.succ.val ≤ j.castSucc.val) := by simp; omega
    have hmj : ¬ (m.val ≤ j.val) := by omega
    have h4 : ¬ ((⟨m.val - 1, by omega⟩ : Fin (q + 1)).castSucc < i) := by
      change ¬ (m.val - 1 < i.val); omega
    simp only [Function.comp_apply, prism, Fin.succAbove, h1, h2, hmj, h4, ↓reduceIte, ↓reduceDIte]
    apply congrArg (z * ·); apply congrArg x; ext; simp; omega

/-- Standard contracting homotopy for `z ∈ Z(G)` acting by `lam ≠ 1`. -/
private lemma part1 {G : Type*} [Group G] {k : Type*} [Field k]
    {M : Type*} [AddCommGroup M] [Module k M]
    (ρ : G →* (M →ₗ[k] M)) (z : G) (lam : k)
    (hz : ∀ g : G, z * g = g * z)
    (hlam : ∀ m : M, ρ z m = lam • m)
    (hlam1 : lam ≠ 1) :
    ∀ q : ℕ, VanishingCohomology ρ q := by
  intro q
  cases q with
  | zero =>
    intro f heq hdiff
    have h0 : barDiff (k := k) f ![1, z] = 0 := by rw [hdiff]; rfl
    simp only [barDiff] at h0
    rw [Fin.sum_univ_two] at h0
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h0
    have hsucc0 : (![1, z] ∘ Fin.succAbove (0 : Fin 2)) = fun _ : Fin 1 => z := by
      ext i; fin_cases i; rfl
    have hsucc1 : (![1, z] ∘ Fin.succAbove (1 : Fin 2)) = fun _ : Fin 1 => (1 : G) := by
      ext i; fin_cases i; rfl
    rw [hsucc0, hsucc1] at h0
    have hfz : f (fun _ => z) = lam • f (fun _ => 1) := by
      have := heq z (fun _ => 1)
      simpa [hlam] using this
    rw [hfz] at h0
    have hsub : (lam - 1) • f (fun _ => 1) = 0 := by
      rw [sub_smul, one_smul, sub_eq_add_neg]; exact h0
    have hf1 : f (fun _ => 1) = 0 := by
      rcases smul_eq_zero.mp hsub with h | h
      · exact absurd (sub_eq_zero.mp h) hlam1
      · exact h
    ext x
    have hx : x = fun _ : Fin 1 => x 0 * 1 := by ext i; fin_cases i; simp
    rw [hx, heq (x 0) (fun _ => 1), hf1, map_zero]
    rfl
  | succ q =>
    intro f heq hdiff
    let h : (Fin (q + 1) → G) → M :=
      fun x => ∑ j : Fin (q + 1), ((-1 : k) ^ (j : ℕ)) • f (prism z j x)
    have hh_eq : IsEquivariantCochain ρ h := by
      intro g x
      dsimp [h]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, prism_mul hz, heq]
    have hfz : ∀ y : Fin (q + 2) → G, f (fun i => z * y i) = lam • f y := fun y => by
      rw [heq z y, hlam]
    have hbar_h : ∀ x : Fin (q + 2) → G, barDiff (k := k) h x = (lam - 1) • f x := by
      intro x
      -- Compute `barDiff h x + ∑ j, (-1)^j • barDiff f (prism z j x) = (lam - 1) • f x`
      have hzero : ∑ j : Fin (q + 2), ((-1 : k) ^ (j : ℕ)) • barDiff (k := k) f (prism z j x) = 0 := by
        simp [hdiff]
      -- Expand `barDiff h x`:
      -- `barDiff h x = ∑ i : Fin (q+2), ∑ j : Fin (q+1), (-1)^(i+j) • f (prism z j (x ∘ i.succAbove))`
      -- Expand `∑ j : Fin (q+2), (-1)^j • barDiff f (prism z j x)`:
      -- `= ∑ j : Fin (q+2), ∑ i : Fin (q+3), (-1)^(i+j) • f ((prism z j x) ∘ i.succAbove)`
      -- Split the inner `i : Fin (q+3)` into:
      --   (a) `i.val < j.val`: `(prism z j x) ∘ i.succAbove = prism z (j-1) (x ∘ i.succAbove)` (cancels with `barDiff h`!)
      --   (b) `i.val = j.val`: `(prism z j x) ∘ j.succAbove` = `x_0, ..., x_{j-1}, z*x_j, ..., z*x_{q+1}`
      --   (c) `i.val = j.val + 1`: `(prism z j x) ∘ (j+1).succAbove` = `x_0, ..., x_j, z*x_{j+1}, ..., z*x_{q+1}`
      --   (d) `i.val > j.val + 1`: `(prism z j x) ∘ i.succAbove = prism z j (x ∘ (i-1).succAbove)` (cancels with `barDiff h`!)
      -- The diagonal terms (b) and (c) telescope across `j = 0, ..., q+1`:
      --   j=0, (b): `(-1)^(0+0) • f(z*x) = lam • f x`
      --   j=q+1, (c): `(-1)^(q+1 + q+2) • f(x) = - f x`
      --   For `0 ≤ j < q+1`: (c) at `j` has sign `(-1)^(2j+1) = -1` and (b) at `j+1` has sign `(-1)^(2j+2) = +1`, same tuple!
      let mid_x : Fin (q + 3) → (Fin (q + 2) → G) := mid z x
      have hmid0 : mid_x 0 = fun m => z * x m := by
        ext m; simp [mid_x, mid]
      have hmid_last : mid_x (Fin.last (q + 2)) = x := by
        ext m; simp [mid_x, mid, m.isLt]
      have h_eq_b : ∀ j : Fin (q + 2),
          (prism z j x) ∘ (j.castSucc.succAbove) = mid_x j.castSucc :=
        prism_succAbove_castSucc z x
      have h_eq_c : ∀ j : Fin (q + 2),
          (prism z j x) ∘ (j.succ.succAbove) = mid_x j.succ :=
        prism_succAbove_succ z x
      have h_off_lt : ∀ (i : Fin (q + 2)) (j : Fin (q + 1)), i.val ≤ j.val →
          (prism z j.succ x) ∘ (i.castSucc.succAbove) = prism z j (x ∘ i.succAbove) :=
        prism_off_lt z x
      have h_off_gt : ∀ (i : Fin (q + 2)) (j : Fin (q + 1)), j.val < i.val →
          (prism z j.castSucc x) ∘ (i.succ.succAbove) = prism z j (x ∘ i.succAbove) :=
        prism_off_gt z x
      -- Now evaluate `∑ j : Fin (q + 2), (-1)^j • barDiff f (prism z j x)`
      -- by splitting `barDiff h x` and `hzero`.
      have hsum_split :
          ∑ j : Fin (q + 2), ((-1 : k) ^ (j : ℕ)) • barDiff (k := k) f (prism z j x) =
            (f (mid_x 0) - f (mid_x (Fin.last (q + 2)))) - barDiff (k := k) h x := by
        -- Expand LHS
        have hLHS :
            ∑ j : Fin (q + 2), ((-1 : k) ^ (j : ℕ)) • barDiff (k := k) f (prism z j x) =
              ∑ j : Fin (q + 2), ∑ i : Fin (q + 3),
                ((-1 : k) ^ ((j : ℕ) + (i : ℕ))) • f ((prism z j x) ∘ i.succAbove) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [barDiff, Finset.smul_sum, smul_smul, pow_add]
        rw [hLHS]
        -- For each `j`, split the inner sum over `i : Fin (q+3)` into `i = j.castSucc`, `i = j.succ`, `i < j.castSucc`, `i > j.succ`.
        have hinner : ∀ j : Fin (q + 2),
            ∑ i : Fin (q + 3), ((-1 : k) ^ ((j : ℕ) + (i : ℕ))) • f ((prism z j x) ∘ i.succAbove) =
              (f (mid_x j.castSucc) - f (mid_x j.succ)) +
              (∑ i ∈ Finset.univ.filter (fun i : Fin (q + 3) => i.val < j.val),
                ((-1 : k) ^ ((j : ℕ) + (i : ℕ))) • f ((prism z j x) ∘ i.succAbove)) +
              (∑ i ∈ Finset.univ.filter (fun i : Fin (q + 3) => j.val + 1 < i.val),
                ((-1 : k) ^ ((j : ℕ) + (i : ℕ))) • f ((prism z j x) ∘ i.succAbove)) := by
          intro j
          have h1 : ((-1 : k) ^ ((j : ℕ) + (j.castSucc : ℕ))) • f ((prism z j x) ∘ j.castSucc.succAbove) =
              f (mid_x j.castSucc) := by
            rw [h_eq_b, Fin.val_castSucc, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
          have h2 : ((-1 : k) ^ ((j : ℕ) + (j.succ : ℕ))) • f ((prism z j x) ∘ j.succ.succAbove) =
              - f (mid_x j.succ) := by
            rw [h_eq_c, Fin.val_succ, ← add_assoc, ← two_mul, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_smul]
          -- Partition `Finset.univ : Finset (Fin (q + 3))`
          let s1 := Finset.univ.filter (fun i : Fin (q + 3) => i.val < j.val)
          let s2 := Finset.univ.filter (fun i : Fin (q + 3) => j.val + 1 < i.val)
          let s0 : Finset (Fin (q + 3)) := {j.castSucc, j.succ}
          have hne : j.castSucc ≠ j.succ := fun h => by
            have := congr_arg Fin.val h; simp at this
          have hdisj12 : Disjoint s1 s2 := Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
          have hdisj01 : Disjoint s0 s1 := Finset.disjoint_left.mpr fun i hi1 hi2 => by
            simp only [s0, Finset.mem_insert, Finset.mem_singleton] at hi1
            simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
            rcases hi1 with rfl | rfl <;> simp at hi2
          have hdisj02 : Disjoint s0 s2 := Finset.disjoint_left.mpr fun i hi1 hi2 => by
            simp only [s0, Finset.mem_insert, Finset.mem_singleton] at hi1
            simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
            rcases hi1 with rfl | rfl <;> simp at hi2
          have huniv : (Finset.univ : Finset (Fin (q + 3))) = s0 ∪ (s1 ∪ s2) := by
            ext i; simp only [Finset.mem_univ, Finset.mem_union, s0, s1, s2,
              Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
            by_cases hlt : i.val < j.val
            · exact Or.inr (Or.inl hlt)
            · by_cases hgt : j.val + 1 < i.val
              · exact Or.inr (Or.inr hgt)
              · by_cases heq1 : i.val = j.val
                · exact Or.inl (Or.inl (Fin.ext heq1))
                · exact Or.inl (Or.inr (Fin.ext (by simp; omega)))
          conv_lhs => rw [huniv]
          rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩),
              Finset.sum_union hdisj12, Finset.sum_pair hne, h1, h2, ← sub_eq_add_neg, ← add_assoc]
        simp_rw [hinner, Finset.sum_add_distrib]
        -- Telescoping sum of `f (mid j.castSucc) - f (mid j.succ)`
        have htele : ∑ j : Fin (q + 2), (f (mid_x j.castSucc) - f (mid_x j.succ)) =
            f (mid_x 0) - f (mid_x (Fin.last (q + 2))) := by
          have hgen : ∀ (n : ℕ) (g : Fin (n + 1) → M),
              ∑ j : Fin n, (g j.castSucc - g j.succ) = g 0 - g (Fin.last n) := by
            intro n
            induction n with
            | zero => intro g; simp
            | succ n ih =>
              intro g
              rw [Fin.sum_univ_castSucc]
              simp_rw [Fin.succ_castSucc]
              rw [ih (fun r => g r.castSucc)]
              simp [Fin.succ_last]
          exact hgen (q + 2) (fun r => f (mid_x r))
        -- Now match the two off-diagonal double sums with `- barDiff h x`!
        have hoff1 :
            ∑ j : Fin (q + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 3) => i.val < j.val),
              ((-1 : k) ^ ((j : ℕ) + (i : ℕ))) • f ((prism z j x) ∘ i.succAbove) =
            - ∑ i : Fin (q + 2), ∑ j : Fin (q + 1),
                if i.val ≤ j.val then ((-1 : k) ^ ((i : ℕ) + (j : ℕ))) • f (prism z j (x ∘ i.succAbove)) else 0 := by
          rw [Fin.sum_univ_succ]
          have h0_empty : Finset.univ.filter (fun i : Fin (q + 3) => i.val < (0 : Fin (q + 2)).val) = ∅ := by
            ext i; simp
          rw [h0_empty, Finset.sum_empty, zero_add]
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_filter, Fin.sum_univ_castSucc]
          have hlast_zero :
              (if (Fin.last (q + 2) : Fin (q + 3)).val < j.succ.val then
                ((-1 : k) ^ ((j.succ : ℕ) + (Fin.last (q + 2) : Fin (q + 3)).val)) •
                  f ((prism z j.succ x) ∘ (Fin.last (q + 2) : Fin (q + 3)).succAbove)
              else 0) = 0 := by
            rw [if_neg]; simp; omega
          rw [hlast_zero, add_zero, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hij : i.val ≤ j.val
          · have hij' : i.castSucc.val < j.succ.val := by simp; omega
            rw [if_pos hij', if_pos hij, h_off_lt i j hij]
            rw [Fin.val_succ, Fin.val_castSucc]
            have hexp : j.val + 1 + i.val = (i.val + j.val) + 1 := by omega
            rw [hexp, pow_succ, mul_neg_one, neg_smul]
          · have hij' : ¬ (i.castSucc.val < j.succ.val) := by simp; omega
            rw [if_neg hij', if_neg hij, neg_zero]
        have hoff2 :
            ∑ j : Fin (q + 2), ∑ i ∈ Finset.univ.filter (fun i : Fin (q + 3) => j.val + 1 < i.val),
              ((-1 : k) ^ ((j : ℕ) + (i : ℕ))) • f ((prism z j x) ∘ i.succAbove) =
            - ∑ i : Fin (q + 2), ∑ j : Fin (q + 1),
                if j.val < i.val then ((-1 : k) ^ ((i : ℕ) + (j : ℕ))) • f (prism z j (x ∘ i.succAbove)) else 0 := by
          rw [Fin.sum_univ_castSucc]
          have hlast_empty : Finset.univ.filter (fun i : Fin (q + 3) => (Fin.last (q + 1) : Fin (q + 2)).val + 1 < i.val) = ∅ := by
            ext i; simp; omega
          rw [hlast_empty, Finset.sum_empty, add_zero]
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_filter, Fin.sum_univ_succ]
          have h0_zero :
              (if j.castSucc.val + 1 < (0 : Fin (q + 3)).val then
                ((-1 : k) ^ ((j.castSucc : ℕ) + (0 : Fin (q + 3)).val)) •
                  f ((prism z j.castSucc x) ∘ (0 : Fin (q + 3)).succAbove)
              else 0) = 0 := by
            rw [if_neg]; simp
          rw [h0_zero, zero_add, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hji : j.val < i.val
          · have hji' : j.castSucc.val + 1 < i.succ.val := by simp; omega
            rw [if_pos hji', if_pos hji, h_off_gt i j hji]
            rw [Fin.val_castSucc, Fin.val_succ]
            have hexp : j.val + (i.val + 1) = (i.val + j.val) + 1 := by omega
            rw [hexp, pow_succ, mul_neg_one, neg_smul]
          · have hji' : ¬ (j.castSucc.val + 1 < i.succ.val) := by simp; omega
            rw [if_neg hji', if_neg hji, neg_zero]
        rw [htele, hoff1, hoff2]
        have hcomb :
            (- ∑ i : Fin (q + 2), ∑ j : Fin (q + 1),
                if i.val ≤ j.val then ((-1 : k) ^ ((i : ℕ) + (j : ℕ))) • f (prism z j (x ∘ i.succAbove)) else 0) +
            (- ∑ i : Fin (q + 2), ∑ j : Fin (q + 1),
                if j.val < i.val then ((-1 : k) ^ ((i : ℕ) + (j : ℕ))) • f (prism z j (x ∘ i.succAbove)) else 0) =
            - barDiff (k := k) h x := by
          rw [← neg_add, ← Finset.sum_add_distrib]
          congr 1
          simp only [barDiff, h, Finset.smul_sum, smul_smul, ← pow_add]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i.val ≤ j.val
          · have hnot : ¬ (j.val < i.val) := by omega
            rw [if_pos hij, if_neg hnot, add_zero]
          · have hlt : j.val < i.val := by omega
            rw [if_neg hij, if_pos hlt, zero_add]
        rw [add_assoc, hcomb, ← sub_eq_add_neg]
      rw [hsum_split] at hzero
      have heq1 : barDiff (k := k) h x = f (mid_x 0) - f (mid_x (Fin.last (q + 2))) := by
        exact (sub_eq_zero.mp hzero).symm
      rw [heq1, hmid0, hmid_last, hfz, sub_smul, one_smul]
    refine ⟨(lam - 1)⁻¹ • h, ?_, ?_⟩
    · intro g x
      simp only [Pi.smul_apply, map_smul, hh_eq g x]
    · ext x
      have hbar_smul : barDiff (k := k) ((lam - 1)⁻¹ • h) x = (lam - 1)⁻¹ • barDiff (k := k) h x := by
        simp only [barDiff, Pi.smul_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_comm]
      rw [hbar_smul, hbar_h x, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hlam1), one_smul]

/-! ### Part 2: Tautological direct sum `V = (k^n)^⊕m` over an infinite field -/

private lemma exists_unit_pow_ne_one {k : Type*} [Field k] [Infinite k] {d : ℕ} (hd : 0 < d) :
    ∃ t : kˣ, (t : k) ^ d ≠ 1 := by
  classical
  let p : Polynomial k := Polynomial.X ^ d - 1
  have hp : p ≠ 0 := by
    intro h0
    have hcoeff := congr_arg (fun q : Polynomial k => q.coeff d) h0
    simp [p, Polynomial.coeff_one, hd.ne'] at hcoeff
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (insert (0 : k) p.roots.toFinset)
  have hx0 : x ≠ 0 := fun h => hx (by simp [h])
  have hxp : Polynomial.eval x p ≠ 0 := by
    intro hroot
    have hmem : x ∈ p.roots := (Polynomial.mem_roots hp).mpr hroot
    exact hx (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr hmem))
  refine ⟨Units.mk0 x hx0, ?_⟩
  simpa [p, sub_eq_zero] using hxp

private lemma part2 {k : Type*} [Field k] [Infinite k] (n m : ℕ) :
    (∀ (g : GL (Fin n) k) (c : k),
      tautPolyAction (n := n) (m := m) g (MvPolynomial.C c) = MvPolynomial.C c) ∧
    (∀ (d : ℕ), 0 < d → ∀ q : ℕ, VanishingCohomology (tautHomRep (k := k) n m d) q) := by
  refine ⟨fun g c => by simp [tautPolyAction], fun d hd q => ?_⟩
  rcases exists_unit_pow_ne_one (k := k) hd with ⟨t, ht⟩
  refine part1 (tautHomRep (k := k) n m d) (scalarGL n t) ((t : k) ^ d) ?_ ?_ ht q
  · intro g
    ext i j
    simp [scalarGL, Matrix.mul_apply, Matrix.one_apply, mul_comm]
  · rintro ⟨p, hp⟩
    apply Subtype.ext
    change tautPolyAction (scalarGL n t) p = (t : k) ^ d • p
    have hact : ∀ s : Fin m × Fin n,
        tautPolyAction (n := n) (m := m) (scalarGL n t) (MvPolynomial.X s) =
          (t : k) • MvPolynomial.X s := by
      intro s
      simp [tautPolyAction, scalarGL, Matrix.one_apply]
    rw [p.as_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hdeg : s.degree = d := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hs) (hp.coeff_eq_zero hne)
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    have hC : tautPolyAction (n := n) (m := m) (scalarGL n t) (MvPolynomial.C (p.coeff s)) =
        MvPolynomial.C (p.coeff s) := by simp [tautPolyAction]
    rw [hC]
    have hprod : ∏ i ∈ s.support, tautPolyAction (n := n) (m := m) (scalarGL n t) ((MvPolynomial.X i) ^ s i) =
        (t : k) ^ (∑ i ∈ s.support, s i) • ∏ i ∈ s.support, (MvPolynomial.X i : MvPolynomial (Fin m × Fin n) k) ^ s i := by
      clear hdeg hp hs p hC
      induction s.support using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
            map_pow, hact, smul_pow, ih, pow_add, smul_mul_smul_comm]
    have hsum_deg : ∑ i ∈ s.support, s i = d := hdeg
    rw [hprod, hsum_deg, mul_smul_comm]

/-! ### Part 3: Characteristic-2 non-vanishing `H¹(GL₂(k), V₂) ≠ 0` -/

private lemma part3 {k : Type*} [Field k] [CharP k 2] (ht : ∃ t : k, t ≠ 0 ∧ t ≠ 1) :
    (∀ t : kˣ, frobTwistRep k (scalarGL 2 t) = LinearMap.id) ∧
    ¬ VanishingCohomology (frobTwistRep k) 1 := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have hneg : ∀ x : k, -x = x := fun x => by
    have : x + x = 0 := by rw [← two_mul, h2, zero_mul]
    exact (eq_neg_of_add_eq_zero_left this).symm
  constructor
  · intro t
    apply LinearMap.ext
    rintro ⟨a, b⟩
    have hdet : (Matrix.GeneralLinearGroup.det (scalarGL 2 t) : k) = (t : k) ^ 2 := by
      simp [Matrix.GeneralLinearGroup.det, scalarGL, Matrix.det_fin_two, sq]
    have hinv : (((Matrix.GeneralLinearGroup.det (scalarGL 2 t))⁻¹ : kˣ) : k) = ((t : k) ^ 2)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, hdet]
    apply Prod.ext
    · simp only [frobTwistRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_coe, id_eq, scalarGL]
      simp [pow_ne_zero 2 t.ne_zero]
    · simp only [frobTwistRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_coe, id_eq, scalarGL]
      simp [pow_ne_zero 2 t.ne_zero]
  · intro hvan
    let c : GL (Fin 2) k → k × k := fun g =>
      ((((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
          ((g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 0 1),
       (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
          ((g : Matrix (Fin 2) (Fin 2) k) 1 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 1))
    have hc_mul : ∀ g h : GL (Fin 2) k, c (g * h) = c g + frobTwistRep k g (c h) := by
      intro g h
      have hdet_h : (Matrix.GeneralLinearGroup.det h : k) =
          (h : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 1 1 +
          (h : Matrix (Fin 2) (Fin 2) k) 0 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 0 := by
        simp [Matrix.GeneralLinearGroup.det, Matrix.det_fin_two, sub_eq_add_neg, hneg]
      have hdh_mul : (((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
          ((h : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 1 1 +
           (h : Matrix (Fin 2) (Fin 2) k) 0 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 0) = 1 := by
        rw [← hdet_h, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Matrix.GeneralLinearGroup.det h).ne_zero]
      apply Prod.ext
      · simp only [c, frobTwistRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.fst_add, map_mul, mul_inv, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
        calc (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
                (((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
                (((g : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 0 0 +
                  (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 0) *
                 ((g : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 0 1 +
                  (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 1))
            = (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
                ((g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 0 1) *
                ((((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
                  ((h : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 1 1 +
                   (h : Matrix (Fin 2) (Fin 2) k) 0 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 0)) +
              (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
                (((g : Matrix (Fin 2) (Fin 2) k) 0 0) ^ 2 *
                    ((((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
                      ((h : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 0 1)) +
                  ((g : Matrix (Fin 2) (Fin 2) k) 0 1) ^ 2 *
                    ((((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
                      ((h : Matrix (Fin 2) (Fin 2) k) 1 0 * (h : Matrix (Fin 2) (Fin 2) k) 1 1))) := by ring
          _ = _ := by rw [hdh_mul, mul_one]
      · simp only [c, frobTwistRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.snd_add, map_mul, mul_inv, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
        calc (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
                (((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
                (((g : Matrix (Fin 2) (Fin 2) k) 1 0 * (h : Matrix (Fin 2) (Fin 2) k) 0 0 +
                  (g : Matrix (Fin 2) (Fin 2) k) 1 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 0) *
                 ((g : Matrix (Fin 2) (Fin 2) k) 1 0 * (h : Matrix (Fin 2) (Fin 2) k) 0 1 +
                  (g : Matrix (Fin 2) (Fin 2) k) 1 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 1))
            = (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
                ((g : Matrix (Fin 2) (Fin 2) k) 1 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 1) *
                ((((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
                  ((h : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 1 1 +
                   (h : Matrix (Fin 2) (Fin 2) k) 0 1 * (h : Matrix (Fin 2) (Fin 2) k) 1 0)) +
              (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
                (((g : Matrix (Fin 2) (Fin 2) k) 1 0) ^ 2 *
                    ((((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
                      ((h : Matrix (Fin 2) (Fin 2) k) 0 0 * (h : Matrix (Fin 2) (Fin 2) k) 0 1)) +
                  ((g : Matrix (Fin 2) (Fin 2) k) 1 1) ^ 2 *
                    ((((Matrix.GeneralLinearGroup.det h)⁻¹ : kˣ) : k) *
                      ((h : Matrix (Fin 2) (Fin 2) k) 1 0 * (h : Matrix (Fin 2) (Fin 2) k) 1 1))) := by ring
          _ = _ := by rw [hdh_mul, mul_one]
    let f : (Fin 2 → GL (Fin 2) k) → k × k := fun x => frobTwistRep k (x 0) (c ((x 0)⁻¹ * x 1))
    have hf_eq : IsEquivariantCochain (frobTwistRep k) f := by
      intro g x
      dsimp [f]
      rw [_root_.mul_inv_rev, mul_assoc, ← mul_assoc (g⁻¹), inv_mul_cancel, one_mul, map_mul, Module.End.mul_apply]
    have hf_diff : barDiff (k := k) f = 0 := by
      funext x
      simp only [barDiff, Pi.zero_apply]
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two, neg_one_sq]
      have h0 : (x ∘ Fin.succAbove (0 : Fin 3)) = ![x 1, x 2] := by ext i; fin_cases i <;> rfl
      have h1 : (x ∘ Fin.succAbove (1 : Fin 3)) = ![x 0, x 2] := by ext i; fin_cases i <;> rfl
      have h2 : (x ∘ Fin.succAbove (2 : Fin 3)) = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
      rw [h0, h1, h2]
      dsimp [f]
      have hmul : (x 0)⁻¹ * x 2 = ((x 0)⁻¹ * x 1) * ((x 1)⁻¹ * x 2) := by group
      rw [hmul, hc_mul ((x 0)⁻¹ * x 1) ((x 1)⁻¹ * x 2), map_add, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
      abel
    rcases hvan f hf_eq hf_diff with ⟨b, hb_eq, hb_diff⟩
    let v : k × k := b (fun _ => 1)
    have hcb : ∀ g : GL (Fin 2) k, c g = frobTwistRep k g v - v := by
      intro g
      have h1 : barDiff (k := k) b ![1, g] = f ![1, g] := congr_fun hb_diff ![1, g]
      simp only [barDiff] at h1
      rw [Fin.sum_univ_two] at h1
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h1
      have hs0 : (![1, g] ∘ Fin.succAbove (0 : Fin 2)) = fun _ : Fin 1 => g := by ext i; fin_cases i; rfl
      have hs1 : (![1, g] ∘ Fin.succAbove (1 : Fin 2)) = fun _ : Fin 1 => (1 : GL (Fin 2) k) := by ext i; fin_cases i; rfl
      rw [hs0, hs1] at h1
      have hbg : b (fun _ => g) = frobTwistRep k g v := by
        have := hb_eq g (fun _ => 1); simpa [v] using this
      have hfg : f ![1, g] = c g := by simp [f]
      rw [hbg, hfg, ← sub_eq_add_neg] at h1
      exact h1.symm
    rcases ht with ⟨t, ht0, ht1⟩
    let gdiag : GL (Fin 2) k :=
      { val := Matrix.of ![![t, 0], ![0, 1]]
        inv := Matrix.of ![![t⁻¹, 0], ![0, 1]]
        val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ht0]
        inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ht0] }
    have hdet_diag : (Matrix.GeneralLinearGroup.det gdiag : k) = t := by
      simp [Matrix.GeneralLinearGroup.det, gdiag, Matrix.det_fin_two]
    have hcdiag := hcb gdiag
    have hv0 : v = 0 := by
      have h1 := congr_arg Prod.fst hcdiag
      have h2 := congr_arg Prod.snd hcdiag
      simp [c, frobTwistRep, Units.val_inv_eq_inv_val, hdet_diag, gdiag] at h1 h2
      have hv1 : v.1 = 0 := by
        have ht2 : t⁻¹ * (t ^ 2 * v.1) = t * v.1 := by field_simp [ht0]
        rw [ht2] at h1
        have : (t - 1) * v.1 = 0 := by
          calc (t - 1) * v.1 = t * v.1 - v.1 := by ring
            _ = 0 := h1.symm
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (sub_eq_zero.mp h) ht1
        · exact h
      have hv2 : v.2 = 0 := by
        have : (t⁻¹ - 1) * v.2 = 0 := by
          calc (t⁻¹ - 1) * v.2 = t⁻¹ * v.2 - v.2 := by ring
            _ = 0 := h2.symm
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (inv_eq_one.mp (sub_eq_zero.mp h)) ht1
        · exact h
      exact Prod.ext hv1 hv2
    have h11 : (1 : k) + 1 = 0 := by rw [← two_mul, h2, zero_mul]
    let gunip : GL (Fin 2) k :=
      { val := Matrix.of ![![1, 1], ![0, 1]]
        inv := Matrix.of ![![1, 1], ![0, 1]]
        val_inv := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h11]
        inv_val := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h11] }
    have hdet_unip : (Matrix.GeneralLinearGroup.det gunip : k) = 1 := by
      simp [Matrix.GeneralLinearGroup.det, gunip, Matrix.det_fin_two]
    have hcunip := hcb gunip
    rw [hv0, map_zero, sub_self] at hcunip
    have h1 := congr_arg Prod.fst hcunip
    simp [c, Units.val_inv_eq_inv_val, hdet_unip, gunip] at h1

end OMA.P_mo_283624

theorem OMA.solution : type_of% @OMA.S_mo_283624.main :=
  ⟨fun ρ z lam hz hlam hlam1 q => OMA.P_mo_283624.part1 ρ z lam hz hlam hlam1 q,
   fun n m => OMA.P_mo_283624.part2 n m,
   fun ht => OMA.P_mo_283624.part3 ht⟩

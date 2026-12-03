import OMAStatements.S_mo_300511
import Mathlib

namespace OMA.W257S

open OMA.S_mo_300511 Finset

noncomputable def g (d : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range (d + 1), x ^ (2 * (i : ℤ) - (d : ℤ))

theorem ts_one (y : Fin 1 → ℝ) (q : Fin 1 → ℕ) : tableauSchur 1 y q = y 0 ^ q 0 := by
  rw [tableauSchur]
  simp [tableauSchur]

theorem base (p : Fin 2 → ℕ) (hp : p 1 ≤ p 0) (x : ℝ) (hx : x ≠ 0) :
    tableauSchur 2 (letters x x⁻¹ 0) p = g (p 0 - p 1) x := by
  have h1 : tableauSchur 2 (letters x x⁻¹ 0) p =
      ∑ c : Fin (p 0 - p 1 + 1), x ^ (p 1 + c.val) * x⁻¹ ^ ((p 0 + p 1) - (p 1 + c.val)) := by
    rw [tableauSchur]
    exact Fintype.sum_equiv (Equiv.piUnique _) _ _
      (fun c => by simp [ts_one, child, letters, Fin.sum_univ_two])
  rw [h1, g, Fin.sum_univ_eq_sum_range
    (fun i => x ^ (p 1 + i) * x⁻¹ ^ ((p 0 + p 1) - (p 1 + i)))]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [← zpow_natCast, ← zpow_natCast, inv_zpow', ← zpow_add₀ hx]
  congr 1
  push_cast
  omega

theorem step (r : ℕ) (p : Fin (r + 3) → ℕ) (x : ℝ) :
    tableauSchur (r + 3) (letters x x⁻¹ (r + 1)) p =
      ∑ c : Extensions p, tableauSchur (r + 2) (letters x x⁻¹ r) (child p c) := by
  rw [tableauSchur]
  apply Finset.sum_congr rfl
  intro c _
  simp [letters, Fin.snoc_castSucc, Fin.snoc_last]

theorem child_anti {n : ℕ} (p : Fin (n + 2) → ℕ) (hp : Antitone p) (c : Extensions p) :
    Antitone (child p c) := by
  intro i j hij
  have hci := (c i).isLt
  have hcj := (c j).isLt
  simp only [child]
  rcases eq_or_lt_of_le hij with h | h
  · rw [h]
  · have h1 : p j.castSucc ≤ p i.succ := hp (by
      rw [Fin.le_def]
      simp only [Fin.val_castSucc, Fin.val_succ]
      exact h)
    have h2 : p j.succ ≤ p j.castSucc := hp (Fin.castSucc_le_succ j)
    omega

theorem child_zero {n : ℕ} (p : Fin (n + 2) → ℕ) (hp : Antitone p) (c : Extensions p) :
    child p c 0 ≤ p 0 := by
  have hc : (c 0).val < p 0 - p 1 + 1 := (c 0).isLt
  have h2 : p 1 ≤ p 0 := hp (Fin.zero_le _)
  show p 1 + (c 0).val ≤ p 0
  omega

theorem decomp (r : ℕ) : ∀ (p : Fin (r + 2) → ℕ), Antitone p → ∀ K : ℕ, p 0 < K →
    ∀ x : ℝ, x ≠ 0 →
    tableauSchur (r + 2) (letters x x⁻¹ r) p =
      ∑ d ∈ range K, (S_mo_300511.multiplicity d r p : ℝ) * g d x := by
  induction r with
  | zero =>
    intro p hp K hK x hx
    rw [base p (hp (Fin.zero_le 1)) x hx]
    simp only [S_mo_300511.multiplicity]
    have hmem : p 0 - p 1 ∈ range K := by
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single (p 0 - p 1)]
    · simp
    · intro d _ hd
      rw [if_neg (Ne.symm hd)]
      simp
    · intro h
      exact absurd hmem h
  | succ r ih =>
    intro p hp K hK x hx
    rw [step r p x]
    simp only [S_mo_300511.multiplicity]
    push_cast
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    exact ih (child p c) (child_anti p hp c) K (lt_of_le_of_lt (child_zero p hp c) hK) x hx

theorem key {ι : Type*} (s : Finset ι) (a : ι → ℝ) (e : ι → ℤ) :
    euler (euler (fun x => ∑ i ∈ s, a i * x ^ e i)) 1 = ∑ i ∈ s, a i * ((e i : ℝ)) ^ 2 := by
  have hd : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x => ∑ i ∈ s, a i * x ^ e i)
      (∑ i ∈ s, a i * ((e i : ℝ) * x ^ (e i - 1))) x := by
    intro x hx
    apply HasDerivAt.fun_sum
    intro i _
    exact (hasDerivAt_zpow (e i) x (Or.inl hx)).const_mul (a i)
  have h1 : (fun x => x * deriv (fun x => ∑ i ∈ s, a i * x ^ e i) x) =ᶠ[nhds 1]
      (fun x => ∑ i ∈ s, a i * (e i : ℝ) * x ^ e i) := by
    filter_upwards [eventually_ne_nhds one_ne_zero] with x hx
    rw [(hd x hx).deriv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [zpow_sub_one₀ hx]
    field_simp
  have hd2 : HasDerivAt (fun x : ℝ => ∑ i ∈ s, a i * (e i : ℝ) * x ^ e i)
      (∑ i ∈ s, a i * (e i : ℝ) * ((e i : ℝ) * (1 : ℝ) ^ (e i - 1))) 1 := by
    apply HasDerivAt.fun_sum
    intro i _
    exact (hasDerivAt_zpow (e i) 1 (Or.inl one_ne_zero)).const_mul _
  unfold euler
  rw [h1.deriv_eq, hd2.deriv]
  simp only [one_zpow, mul_one, one_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sq_sum (d : ℕ) (c : ℝ) : ∑ i ∈ range (d + 1), (2 * (i : ℝ) - c) ^ 2 =
    4 * ((d : ℝ) * (d + 1) * (2 * d + 1) / 6) - 2 * c * (d * (d + 1)) + (d + 1) * c ^ 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem choose3 (d : ℕ) : ((d + 2).choose 3 : ℝ) * 6 = d * (d + 1) * (d + 2) := by
  have h1 := Nat.add_one_mul_choose_eq (d + 1) 2
  have h2 := Nat.add_one_mul_choose_eq d 1
  rw [Nat.choose_one_right] at h2
  have h1' : ((d + 1 + 1 : ℕ) : ℝ) * ((d + 1).choose 2 : ℕ) = ((d + 1 + 1).choose 3 : ℕ) * 3 := by
    exact_mod_cast h1
  have h2' : ((d + 1 : ℕ) : ℝ) * d = ((d + 1).choose 2 : ℕ) * 2 := by
    exact_mod_cast h2
  push_cast at h1' h2'
  have h3 : d + 2 = d + 1 + 1 := rfl
  rw [h3]
  linear_combination (-2 : ℝ) * h1' + (-(d : ℝ) - 2) * h2'

end OMA.W257S

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_300511.main := by
  intro r p hp
  have hF : (fun x : ℝ => OMA.S_mo_300511.tableauSchur (r + 2)
      (OMA.S_mo_300511.letters x x⁻¹ r) p) =ᶠ[nhds 1]
      (fun x => ∑ di ∈ (range (p 0 + 1)).sigma (fun d => range (d + 1)),
        (OMA.S_mo_300511.multiplicity di.1 r p : ℝ) * x ^ (2 * (di.2 : ℤ) - (di.1 : ℤ))) := by
    filter_upwards [eventually_ne_nhds one_ne_zero] with x hx
    rw [OMA.W257S.decomp r p hp (p 0 + 1) (Nat.lt_succ_self _) x hx, Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro d _
    rw [OMA.W257S.g, Finset.mul_sum]
  have hE : OMA.S_mo_300511.euler (OMA.S_mo_300511.euler (fun x : ℝ =>
      OMA.S_mo_300511.tableauSchur (r + 2) (OMA.S_mo_300511.letters x x⁻¹ r) p)) 1 =
      OMA.S_mo_300511.euler (OMA.S_mo_300511.euler (fun x => ∑ di ∈ (range (p 0 + 1)).sigma
        (fun d => range (d + 1)),
        (OMA.S_mo_300511.multiplicity di.1 r p : ℝ) * x ^ (2 * (di.2 : ℤ) - (di.1 : ℤ)))) 1 := by
    unfold OMA.S_mo_300511.euler
    have h2 := hF.deriv
    have h3 : (fun x => x * deriv (fun x : ℝ => OMA.S_mo_300511.tableauSchur (r + 2)
        (OMA.S_mo_300511.letters x x⁻¹ r) p) x) =ᶠ[nhds 1] (fun x => x * deriv (fun x =>
        ∑ di ∈ (range (p 0 + 1)).sigma (fun d => range (d + 1)),
        (OMA.S_mo_300511.multiplicity di.1 r p : ℝ) * x ^ (2 * (di.2 : ℤ) - (di.1 : ℤ))) x) := by
      filter_upwards [h2] with x hx
      rw [hx]
    rw [h3.deriv_eq]
  rw [hE, OMA.W257S.key, Finset.sum_sigma]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.mul_sum]
  have hs := OMA.W257S.sq_sum d d
  have hc := OMA.W257S.choose3 d
  rw [hs, div_eq_iff two_ne_zero]
  linear_combination (-(OMA.S_mo_300511.multiplicity d r p : ℝ) / 3) * hc

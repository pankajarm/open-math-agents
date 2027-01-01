import OMAStatements.S_arxiv_2410_07261_c2
import Mathlib

namespace MeanRes
open OMA.S_arxiv_2410_07261_c2 Filter Topology

/-! Coding of expressions by words, for finiteness and the growth bound. -/

def code : Expr → List (Fin 3)
  | .unit => [0]
  | .ser a b => 1 :: (code a ++ code b)
  | .par a b => 2 :: (code a ++ code b)

lemma code_inj : ∀ (a b : Expr) (l l' : List (Fin 3)), code a ++ l = code b ++ l' → a = b ∧ l = l' := by
  intro a
  induction a with
  | unit => intro b l l' h; cases b <;> simp_all [code]
  | ser a₁ a₂ h₁ h₂ =>
    intro b l l' h
    cases b with
    | unit => simp [code] at h
    | par _ _ => simp [code] at h
    | ser b₁ b₂ =>
      simp only [code, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h'⟩ := h₁ _ _ _ h
      obtain ⟨rfl, h''⟩ := h₂ _ _ _ h'
      exact ⟨rfl, h''⟩
  | par a₁ a₂ h₁ h₂ =>
    intro b l l' h
    cases b with
    | unit => simp [code] at h
    | ser _ _ => simp [code] at h
    | par b₁ b₂ =>
      simp only [code, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h'⟩ := h₁ _ _ _ h
      obtain ⟨rfl, h''⟩ := h₂ _ _ _ h'
      exact ⟨rfl, h''⟩

lemma size_pos (a : Expr) : 1 ≤ a.size := by
  induction a <;> simp only [Expr.size] <;> omega

lemma code_len (a : Expr) : (code a).length + 1 = 2 * a.size := by
  induction a <;> simp only [code, Expr.size, List.length_cons, List.length_append, List.length_nil] <;> omega

noncomputable def enc (n : ℕ) (c : {c : Circuit // c.size = n}) : List.Vector (Fin 3) (2 * n - 1) :=
  ⟨code (Quotient.out c.1), by
    have h : (Quotient.out c.1).size = n := by
      have := c.2
      rw [← Quotient.out_eq c.1] at this
      exact this
    have := code_len (Quotient.out c.1)
    omega⟩

lemma enc_inj (n : ℕ) : Function.Injective (enc n) := by
  intro c d h
  have h' : code (Quotient.out c.1) = code (Quotient.out d.1) := congrArg Subtype.val h
  have := (code_inj _ _ [] [] (by simpa using h')).1
  exact Subtype.ext (Quotient.out_injective this)

instance fin (n : ℕ) : Finite {c : Circuit // c.size = n} := Finite.of_injective _ (enc_inj n)

lemma Q_le (n : ℕ) : Q n ≤ 9 ^ n := by
  have h := Nat.card_le_card_of_injective _ (enc_inj n)
  rw [Nat.card_eq_fintype_card (α := List.Vector (Fin 3) (2 * n - 1)), card_vector, Fintype.card_fin] at h
  calc Q n ≤ 3 ^ (2 * n - 1) := h
    _ ≤ 3 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 9 ^ n := by rw [pow_mul]; norm_num

/-! Duality. -/

def dualE : Expr → Expr
  | .unit => .unit
  | .ser a b => .par (dualE a) (dualE b)
  | .par a b => .ser (dualE a) (dualE b)

lemma dualE_same {a b : Expr} (h : Same a b) : Same (dualE a) (dualE b) := by
  induction h with
  | refl a => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | ser_comm a b => exact .par_comm _ _
  | par_comm a b => exact .ser_comm _ _
  | ser_assoc a b c => exact .par_assoc _ _ _
  | par_assoc a b c => exact .ser_assoc _ _ _
  | ser_congr _ _ h1 h2 => exact .par_congr h1 h2
  | par_congr _ _ h1 h2 => exact .ser_congr h1 h2

def dual : Circuit → Circuit := Quotient.map dualE (fun _ _ h => dualE_same h)

lemma dualE_dualE (a : Expr) : dualE (dualE a) = a := by
  induction a <;> simp_all [dualE]

lemma dual_dual (c : Circuit) : dual (dual c) = c := by
  induction c using Quotient.inductionOn with
  | h a => exact congrArg (Quotient.mk _) (dualE_dualE a)

lemma dual_size (c : Circuit) : (dual c).size = c.size := by
  induction c using Quotient.inductionOn with
  | h a =>
    change (dualE a).size = a.size
    induction a <;> simp_all [dualE, Expr.size]

lemma resE_pos (a : Expr) : 0 < a.res := by
  induction a <;> simp only [Expr.res] <;> positivity

lemma res_pos (c : Circuit) : 0 < c.res := by
  induction c using Quotient.inductionOn with
  | h a => exact resE_pos a

lemma dual_res (c : Circuit) : (dual c).res = c.res⁻¹ := by
  induction c using Quotient.inductionOn with
  | h a =>
    change (dualE a).res = a.res⁻¹
    induction a <;> simp_all [dualE, Expr.res]

/-! Cancellation of a unit resistor in series. -/

instance : Mul Circuit := ⟨Quotient.map₂ Expr.ser (fun _ _ h _ _ h' => Same.ser_congr h h')⟩

instance : CommSemigroup Circuit where
  mul_assoc a b c := by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    induction c using Quotient.inductionOn
    exact Quotient.sound (Same.ser_assoc _ _ _)
  mul_comm a b := by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound (Same.ser_comm _ _)

/-- Type of the outermost connection. -/
def head : Expr → Fin 3
  | .unit => 0
  | .ser _ _ => 1
  | .par _ _ => 2

lemma head_same {a b : Expr} (h : Same a b) : head a = head b := by
  induction h <;> simp_all [head]

def cl (a : Expr) : Circuit := Quotient.mk _ a

lemma cl_eq {a b : Expr} (h : Same a b) : cl a = cl b := Quotient.sound h

def comps : Expr → Multiset Circuit
  | .ser a b => comps a + comps b
  | .unit => {cl .unit}
  | .par a b => {cl (.par a b)}

lemma comps_same {a b : Expr} (h : Same a b) : comps a = comps b := by
  induction h with
  | refl a => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2
  | ser_comm a b => exact add_comm _ _
  | par_comm a b => exact congrArg ({·} : Circuit → Multiset Circuit) (cl_eq (Same.par_comm _ _))
  | ser_assoc a b c => exact add_assoc _ _ _
  | par_assoc a b c => exact congrArg ({·} : Circuit → Multiset Circuit) (cl_eq (Same.par_assoc _ _ _))
  | ser_congr _ _ h1 h2 => simp only [comps, h1, h2]
  | par_congr h h' _ _ => exact congrArg ({·} : Circuit → Multiset Circuit) (cl_eq (Same.par_congr h h'))

lemma comps_prod (a : Expr) :
    ((comps a).map (fun c : Circuit => (c : WithOne Circuit))).prod =
      ((cl a : Circuit) : WithOne Circuit) := by
  induction a with
  | unit => simp [comps]
  | par a b _ _ => simp [comps]
  | ser a b h1 h2 =>
    simp only [comps, Multiset.map_add, Multiset.prod_add, h1, h2]
    rfl

def one' : Circuit := Quotient.mk _ .unit

lemma ser_unit_inj {c d : Circuit} (h : c * one' = d * one') : c = d := by
  induction c using Quotient.inductionOn with
  | h a =>
  induction d using Quotient.inductionOn with
  | h b =>
    have h1 : Same (.ser a .unit) (.ser b .unit) := Quotient.exact h
    have h2 : comps a = comps b := by
      have := comps_same h1
      simpa [comps] using this
    have h3 := comps_prod a
    rw [h2, comps_prod b] at h3
    exact (WithOne.coe_injective h3).symm

lemma ser_ne_dual (c d : Circuit) : c * one' ≠ dual (d * one') := by
  induction c using Quotient.inductionOn with
  | h a =>
  induction d using Quotient.inductionOn with
  | h b =>
    intro h
    have h1 : Same (.ser a .unit) (.par (dualE b) .unit) := Quotient.exact h
    have := head_same h1
    simp [head] at this

lemma ser_size (c : Circuit) : (c * one').size = c.size + 1 := by
  induction c using Quotient.inductionOn with
  | h a => rfl

lemma ser_res (c : Circuit) : (c * one').res = c.res + 1 := by
  induction c using Quotient.inductionOn with
  | h a => rfl

/-! The recursive inequality. -/

abbrev Γ (n : ℕ) := {c : Circuit // c.size = n}

noncomputable instance (n : ℕ) : Fintype (Γ n) := Fintype.ofFinite _

noncomputable def R (n : ℕ) : ℝ := ∑ c : Γ n, c.1.res

def dualΓ (n : ℕ) : Γ n ≃ Γ n where
  toFun c := ⟨dual c.1, by rw [dual_size, c.2]⟩
  invFun c := ⟨dual c.1, by rw [dual_size, c.2]⟩
  left_inv c := Subtype.ext (dual_dual _)
  right_inv c := Subtype.ext (dual_dual _)

/-- Summing over circuits is the same as summing over duals. -/
lemma sum_dual (n : ℕ) (g : ℝ → ℝ) : ∑ c : Γ n, g c.1.res = ∑ c : Γ n, g c.1.res⁻¹ := by
  rw [← Equiv.sum_comp (dualΓ n)]
  exact Finset.sum_congr rfl fun c _ => congrArg g (dual_res c.1)

def up (n : ℕ) : Γ n ⊕ Γ n → Γ (n + 1)
  | .inl c => ⟨c.1 * one', by rw [ser_size, c.2]⟩
  | .inr c => ⟨dual (c.1 * one'), by rw [dual_size, ser_size, c.2]⟩

lemma up_inj (n : ℕ) : Function.Injective (up n) := by
  rintro (c | c) (d | d) h
  · exact congrArg _ (Subtype.ext (ser_unit_inj (congrArg Subtype.val h)))
  · exact absurd (congrArg Subtype.val h) (ser_ne_dual _ _)
  · exact absurd (congrArg Subtype.val h).symm (ser_ne_dual _ _)
  · have := congrArg dual (congrArg Subtype.val h)
    simp only [up, dual_dual] at this
    exact congrArg _ (Subtype.ext (ser_unit_inj this))

noncomputable def g (x : ℝ) : ℝ := (x + x⁻¹ - 2) / 2

lemma g_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ g x := by
  have : x + x⁻¹ - 2 = (x - 1) ^ 2 / x := by field_simp; ring
  rw [g, this]; positivity

lemma g_inv (x : ℝ) : g x⁻¹ = g x := by simp [g, add_comm]

lemma sum_g (n : ℕ) : ∑ c : Γ n, g c.1.res = R n - Q n := by
  have h := sum_dual n id
  simp only [id] at h
  have hQ : (∑ _c : Γ n, (1 : ℝ)) = Q n := by simp [Q, Nat.card_eq_fintype_card]
  have : ∑ c : Γ n, g c.1.res = (∑ c : Γ n, c.1.res + ∑ c : Γ n, c.1.res⁻¹) / 2 - ∑ _c : Γ n, (1 : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [g]; ring
  rw [this, ← h, hQ, R]; ring

lemma two_g {x : ℝ} (hx : 0 < x) : g (x + 1) + g (x⁻¹ + 1) = g x + 1 / 2 := by
  simp only [g]
  field_simp
  ring

lemma step (n : ℕ) : (R n - Q n) + (Q n : ℝ) / 2 ≤ R (n + 1) - Q (n + 1) := by
  rw [← sum_g (n + 1)]
  have h1 : ∑ s : Γ n ⊕ Γ n, g (up n s).1.res ≤ ∑ c : Γ (n + 1), g c.1.res := by
    have := Finset.sum_map Finset.univ ⟨up n, up_inj n⟩ (fun c : Γ (n + 1) => g c.1.res)
    simp only [Function.Embedding.coeFn_mk] at this
    rw [← this]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun c _ _ => g_nonneg (res_pos _)
  refine le_trans (le_of_eq ?_) h1
  rw [Fintype.sum_sum_type]
  have e1 : ∀ c : Γ n, g (up n (.inl c)).1.res = g (c.1.res + 1) := fun c => congrArg g (ser_res _)
  have e2 : ∀ c : Γ n, g (up n (.inr c)).1.res = g (c.1.res + 1) := fun c => by
    change g (dual (c.1 * one')).res = _
    rw [dual_res, g_inv, ser_res]
  simp only [e1, e2]
  nth_rw 2 [sum_dual n (fun x => g (x + 1))]
  rw [← Finset.sum_add_distrib, ← sum_g n]
  simp only [two_g (res_pos _)]
  rw [Finset.sum_add_distrib]
  simp [Q, Nat.card_eq_fintype_card]
  ring

lemma Q_pos (n : ℕ) : 0 < Q (n + 1) := by
  have : Nonempty (Γ (n + 1)) := by
    induction n with
    | zero => exact ⟨⟨one', rfl⟩⟩
    | succ n ih => exact ih.map fun c => up (n + 1) (.inl c)
  exact Nat.card_pos

lemma M_eq (n : ℕ) : M n = R n / Q n := by
  rw [M, R, finsum_eq_sum_of_fintype]

lemma rec_ineq (n : ℕ) (hn : 1 ≤ n) :
    1 + (Q n / Q (n + 1) : ℝ) * (M n - 1 / 2) ≤ M (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : (0 : ℝ) < Q (m + 1) := by exact_mod_cast Q_pos m
  have h2 : (0 : ℝ) < Q (m + 1 + 1) := by exact_mod_cast Q_pos (m + 1)
  have h := step (m + 1)
  have e : 1 + (Q (m + 1) / Q (m + 1 + 1) : ℝ) * (M (m + 1) - 1 / 2) =
      (Q (m + 1 + 1) + (R (m + 1) - Q (m + 1) / 2)) / Q (m + 1 + 1) := by
    rw [M_eq]; field_simp
  rw [e, M_eq]
  gcongr
  linarith

lemma one_le_M (n : ℕ) : 1 ≤ M (n + 1) := by
  have h : 0 ≤ R (n + 1) - Q (n + 1) := by
    rw [← sum_g]; exact Finset.sum_nonneg fun c _ => g_nonneg (res_pos _)
  have h1 : (0 : ℝ) < Q (n + 1) := by exact_mod_cast Q_pos n
  rw [M_eq, le_div_iff₀ h1]; linarith

lemma limit_bound (L : ℝ) (hL : Tendsto M atTop (𝓝 L)) : 17 / 16 ≤ L := by
  by_contra hlt
  push Not at hlt
  have hL1 : 1 ≤ L := ge_of_tendsto hL (eventually_atTop.2 ⟨1, fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact one_le_M m⟩)
  have hq : Tendsto (fun n => (M (n + 1) - 1) / (M n - 1 / 2)) atTop (𝓝 ((L - 1) / (L - 1 / 2))) :=
    ((hL.comp (tendsto_add_atTop_nat 1)).sub_const 1).div (hL.sub_const _) (by linarith)
  have hlim : (L - 1) / (L - 1 / 2) < 1 / 9 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  obtain ⟨c, hc1, hc2⟩ := exists_between hlim
  have hc0 : 0 < c := lt_of_le_of_lt (div_nonneg (by linarith) (by linarith)) hc1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hq.eventually_lt_const hc1)
  have hstep : ∀ k, (Q (N + k + 1) : ℝ) ≤ c * Q (N + k + 1 + 1) := fun k => by
    have h1 := hN (N + k + 1) (by omega)
    have h2 := rec_ineq (N + k + 1) (by omega)
    have h3 := one_le_M (N + k)
    have h4 : (0 : ℝ) < Q (N + k + 1 + 1) := by exact_mod_cast Q_pos _
    rw [div_lt_iff₀ (by linarith)] at h1
    have h5 : (Q (N + k + 1) / Q (N + k + 1 + 1) : ℝ) * (M (N + k + 1) - 1 / 2) ≤
        c * (M (N + k + 1) - 1 / 2) := by linarith
    have h6 := le_of_mul_le_mul_right h5 (by linarith)
    rwa [div_le_iff₀ h4] at h6
  have hgrow : ∀ k, (Q (N + 1) : ℝ) ≤ c ^ k * Q (N + k + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      calc (Q (N + 1) : ℝ) ≤ c ^ k * Q (N + k + 1) := ih
        _ ≤ c ^ k * (c * Q (N + k + 1 + 1)) := by gcongr; exact hstep k
        _ = c ^ (k + 1) * Q (N + (k + 1) + 1) := by rw [pow_succ]; ring_nf
  have hsmall : ∀ k, (Q (N + 1) : ℝ) ≤ (9 * c) ^ k * 9 ^ (N + 1) := fun k => by
    have h9 : (Q (N + k + 1) : ℝ) ≤ 9 ^ (N + k + 1) := by exact_mod_cast Q_le _
    calc (Q (N + 1) : ℝ) ≤ c ^ k * Q (N + k + 1) := hgrow k
      _ ≤ c ^ k * 9 ^ (N + k + 1) := by gcongr
      _ = (9 * c) ^ k * 9 ^ (N + 1) := by rw [mul_pow]; ring
  have ht : Tendsto (fun k => (9 * c) ^ k * (9 : ℝ) ^ (N + 1)) atTop (𝓝 (0 * 9 ^ (N + 1))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith)).mul_const _
  have h0 := ge_of_tendsto' ht hsmall
  have : (0 : ℝ) < Q (N + 1) := by exact_mod_cast Q_pos N
  rw [zero_mul] at h0
  linarith

end MeanRes

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_07261_c2.main := by
  refine ⟨MeanRes.fin, MeanRes.rec_ineq, MeanRes.limit_bound, fun L ρ hL hρ => ?_⟩
  have h1 := (hρ.mul (hL.sub_const (1 / 2))).const_add 1
  have h2 := hL.comp (Filter.tendsto_add_atTop_nat 1)
  have := le_of_tendsto_of_tendsto h1 h2 (Filter.eventually_atTop.2 ⟨1, MeanRes.rec_ineq⟩)
  linarith

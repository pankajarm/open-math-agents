import OMAStatements.S_oeis_a071286_c2
import Mathlib

/-!
Proof of the A071286 edition.
(i) is the merged parent proof (credited on lefttosolve.com to @senamakel, PR #7848 of
lefttosolve2/open-math-agents), copied verbatim except for its namespace: its lemmas `a`, `b`, `c` are placed in the edition's
namespace `OMA.S_oeis_a071286_c2` (so that `peirce` resolves to the copied definition, not to
Mathlib's root `peirce`), and
its final theorem renamed `OMA.A071286Proof.parent_main`, stating the parent `main` written out
instead of `type_of% @OMA.S_oeis_a071286.main`.
(ii)-(iii) are this edition's own argument, in `A071286c2Claim`, and use no parent lemma; (iv)
combines (iii) with (i).
-/

open OMA.S_oeis_a071286_c2

-- Parent proof (Formalization: @senamakel), copied below (namespace renamed).
namespace OMA.S_oeis_a071286_c2

-- Moving forward n+1 insertion blocks shifts the input by one old period.
-- That shift is even, so it also preserves the separator rule.
theorem a {n : ℕ} (h : 0 < n) (old : ℕ → Symbol)
    (j : ∀ i, old (i + n * (n + 1)) = old i) (i : ℕ) :
    expandStream n old (i + (n + 1) * (n + 2)) = expandStream n old i := by
  have d (q r : ℕ) : (q + (n + 1)) * n + r = q * n + r + n * (n + 1) := by ring
  have e (q : ℕ) : (q + (n + 1) + 1) * n = (q + 1) * n + n * (n + 1) := by ring
  have f (q : ℕ) : (q + 1) * n + n * (n + 1) - 1 =
      ((q + 1) * n - 1) + n * (n + 1) := by
    have : 0 < (q + 1) * n := by positivity
    omega
  have g (j : ℕ) : (j + n * (n + 1)) % 2 = j % 2 := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
    omega
  simp only [expandStream, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (by omega : 0 < n + 2), d, e, f, g, j]

theorem b : ∀ n i, peirce n (i + n * (n + 1)) = peirce n i
  | 0, _ => rfl
  | 1, i => by simp [peirce]
  | n + 2, i => a (by omega) _ (b (n + 1)) i

theorem c (n i : ℕ) :
    denominatorAt n (i + n * (n + 1) / 2) = denominatorAt n i := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  unfold denominatorAt
  rw [show 2 * (i + n * (n + 1) / 2) = 2 * i + n * (n + 1) by omega, b]

end OMA.S_oeis_a071286_c2


theorem OMA.A071286Proof.parent_main :
    ∀ i : ℕ, denominatorAt 5 i = ([2, 4, 5, 3, 1, 5, 4, 3, 5, 4, 2, 5, 3, 4, 5] : List ℕ)[i % 15]! := by
  intro i
  rw [← (show Function.Periodic (denominatorAt 5) 15 from c 5).map_mod_nat i]
  exact (by decide : ∀ r : Fin 15, denominatorAt 5 r =
      ([2, 4, 5, 3, 1, 5, 4, 3, 5, 4, 2, 5, 3, 4, 5] : List ℕ)[r.val]!) ⟨i % 15, Nat.mod_lt _ (by decide)⟩


namespace A071286c2Claim

instance : DecidableRel Before := fun x y => by unfold Before TieBefore; infer_instance
instance : DecidablePred InS := fun x => by unfold InS; infer_instance

def box (y : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (5 * y.1 + 1) ×ˢ Finset.Icc 1 5).filter (fun x => Before x y)

lemma pos_eq (y : ℕ × ℕ) (hy : InS y) : pos y = (box y).card := by
  rw [pos, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, box, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc, InS]
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨⟨?_, hb⟩, h⟩
    obtain ⟨hy1, hy2⟩ := hy
    have : a * y.2 ≤ y.1 * b := by rcases h with h | h <;> [exact h.le; exact h.1.le]
    nlinarith
  · rintro ⟨⟨_, hb⟩, h⟩; exact ⟨hb, h⟩

def sh (x : ℕ × ℕ) : ℕ × ℕ := (x.1 + x.2, x.2)

lemma sh_inj : Function.Injective sh := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [sh, Prod.mk.injEq] at h
  ext <;> simp <;> omega

lemma before_sh (x y : ℕ × ℕ) : Before (sh x) (sh y) ↔ Before x y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [Before, sh, Nat.gcd_add_self_left]
  have e1 : (a + b) * d = a * d + b * d := by ring
  have e2 : (c + d) * b = c * b + b * d := by ring
  rw [e1, e2]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · left; omega
    · right; exact ⟨by omega, h'⟩
  · rintro (h | ⟨h, h'⟩)
    · left; omega
    · right; exact ⟨by omega, h'⟩

def A : Set (ℕ × ℕ) := {x | InS x ∧ x.1 < x.2}

lemma A_card : A.ncard = 15 := by
  have : A = ((Finset.range 5 ×ˢ Finset.Icc 1 5).filter (fun x => x.1 < x.2) : Finset (ℕ × ℕ)) := by
    ext ⟨a, b⟩
    simp only [A, InS, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h1, h2⟩, h3⟩
    · rintro ⟨⟨_, h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
  rw [this, Set.ncard_coe_finset]
  decide

lemma fin_set (y : ℕ × ℕ) (hy : InS y) : {x : ℕ × ℕ | InS x ∧ Before x y}.Finite := by
  apply (box y).finite_toSet.subset
  rintro ⟨a, b⟩ ⟨hb, h⟩
  simp only [box, Finset.coe_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
    Set.mem_ofPred_eq]
  refine ⟨⟨?_, hb⟩, h⟩
  obtain ⟨hy1, hy2⟩ := hy
  have : a * y.2 ≤ y.1 * b := by rcases h with h | h <;> [exact h.le; exact h.1.le]
  have := hb.2
  nlinarith

lemma decomp (y : ℕ × ℕ) (hy : InS y) :
    {x : ℕ × ℕ | InS x ∧ Before x (sh y)} = A ∪ sh '' {x | InS x ∧ Before x y} := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_union, A, Set.mem_image]
  constructor
  · rintro ⟨hb, h⟩
    by_cases hab : a < b
    · exact Or.inl ⟨hb, hab⟩
    · right
      refine ⟨(a - b, b), ⟨hb, ?_⟩, ?_⟩
      · rw [← before_sh]
        have : sh (a - b, b) = (a, b) := by simp [sh]; omega
        rw [this]; exact h
      · simp [sh]; omega
  · rintro (⟨hb, hab⟩ | ⟨⟨c, d⟩, ⟨hd, h⟩, he⟩)
    · refine ⟨hb, Or.inl ?_⟩
      obtain ⟨hy1, hy2⟩ := hy
      simp only [sh]
      nlinarith
    · rw [← he]
      exact ⟨hd, (before_sh _ _).2 h⟩

lemma A_fin : A.Finite := by
  have : A ⊆ ((Finset.range 5 ×ˢ Finset.Icc 1 5 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ ⟨⟨h1, h2⟩, h3⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
      Finset.mem_Icc]
    omega
  exact (Finset.finite_toSet _).subset this

lemma pos_sh (y : ℕ × ℕ) (hy : InS y) : pos (sh y) = pos y + 15 := by
  unfold pos
  have hA := A_fin
  have hB := (fin_set y hy).image sh
  rw [decomp y hy, Set.ncard_union_eq _ hA hB, A_card, Set.ncard_image_of_injective _ sh_inj]
  · omega
  · rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨_, hab⟩ ⟨⟨c, d⟩, _, he⟩
    simp only [sh, Prod.mk.injEq] at he
    omega


/-- base: the 15 fractions in [0,1). -/
lemma base : ∀ b : Fin 6, ∀ a : Fin 5, 1 ≤ (b : ℕ) → (a : ℕ) < b →
    (box ((a : ℕ), (b : ℕ))).card < 15 ∧ ([2, 4, 5, 3, 1, 5, 4, 3, 5, 4, 2, 5, 3, 4, 5] : List ℕ)[(box ((a : ℕ), (b : ℕ))).card]! = b := by
  decide


lemma pos_iter (a b : ℕ) (hb : InS (a, b)) : ∀ k : ℕ, pos (a + k * b, b) = pos (a, b) + 15 * k
  | 0 => by simp
  | k + 1 => by
    have h := pos_sh (a + k * b, b) hb
    have e : sh (a + k * b, b) = (a + (k + 1) * b, b) := by simp [sh]; ring
    rw [e] at h
    rw [h, pos_iter a b hb k]; ring

lemma pos_red (x : ℕ × ℕ) (hx : InS x) :
    pos x = (box (x.1 % x.2, x.2)).card + 15 * (x.1 / x.2) := by
  obtain ⟨p, q⟩ := x
  have hq : InS (p % q, q) := hx
  have h := pos_iter (p % q) q hq (p / q)
  rw [Nat.mod_add_div' p q] at h
  rw [h, pos_eq _ hq]

lemma base_data (x : ℕ × ℕ) (hx : InS x) :
    (box (x.1 % x.2, x.2)).card < 15 ∧ ([2, 4, 5, 3, 1, 5, 4, 3, 5, 4, 2, 5, 3, 4, 5] : List ℕ)[(box (x.1 % x.2, x.2)).card]! = x.2 := by
  obtain ⟨p, q⟩ := x
  obtain ⟨h1, h2⟩ := hx
  have hm : p % q < q := Nat.mod_lt _ (by omega)
  exact base ⟨q, by simp only at h2 ⊢; omega⟩ ⟨p % q, by simp only at h1 h2 hm ⊢; omega⟩ h1 hm

lemma base_inj : ∀ b : Fin 6, ∀ a : Fin 5, ∀ d : Fin 6, ∀ c : Fin 5, 1 ≤ (b : ℕ) → (a : ℕ) < b →
    1 ≤ (d : ℕ) → (c : ℕ) < d →
    (box ((a : ℕ), (b : ℕ))).card = (box ((c : ℕ), (d : ℕ))).card → a = c ∧ b = d := by
  decide

lemma base_surj : ∀ r : Fin 15, ∃ b : Fin 6, ∃ a : Fin 5, 1 ≤ (b : ℕ) ∧ (a : ℕ) < b ∧
    (box ((a : ℕ), (b : ℕ))).card = r := by
  decide

theorem site_den (x : ℕ × ℕ) (hx : InS x) : x.2 = ([2, 4, 5, 3, 1, 5, 4, 3, 5, 4, 2, 5, 3, 4, 5] : List ℕ)[pos x % 15]! := by
  have ⟨h1, h2⟩ := base_data x hx
  rw [pos_red x hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, h2]

theorem site_bij : ∀ n : ℕ, ∃! x : ℕ × ℕ, InS x ∧ pos x = n := by
  intro n
  obtain ⟨b, a, hb, hab, hr⟩ := base_surj ⟨n % 15, Nat.mod_lt _ (by decide)⟩
  have hb6 := b.isLt
  have hr' : (box ((a : ℕ), (b : ℕ))).card = n % 15 := hr
  have hbase : InS ((a : ℕ), (b : ℕ)) := ⟨hb, by omega⟩
  have hx : InS ((a : ℕ) + (n / 15) * b, (b : ℕ)) := hbase
  refine ⟨((a : ℕ) + (n / 15) * b, (b : ℕ)), ⟨hx, ?_⟩, ?_⟩
  · rw [pos_iter _ _ hbase, pos_eq _ hbase, hr']
    omega
  · rintro ⟨p, q⟩ ⟨hy, hpos⟩
    have e1 := pos_red _ hy
    have ⟨h1, _⟩ := base_data _ hy
    simp only at e1 h1
    obtain ⟨hq1, hq2⟩ := hy
    simp only at hq1 hq2
    have hm : p % q < q := Nat.mod_lt _ (by omega)
    have hk : p / q = n / 15 := by omega
    have hc : (box (p % q, q)).card = (box ((a : ℕ), (b : ℕ))).card := by omega
    obtain ⟨ha', hb'⟩ := base_inj ⟨q, by omega⟩ ⟨p % q, by omega⟩ b a hq1 hm hb hab hc
    have ha'' : p % q = a := by simpa using congrArg Fin.val ha'
    have hb'' : q = b := by simpa using congrArg Fin.val hb'
    have := Nat.mod_add_div p q
    simp only [Prod.mk.injEq]
    constructor
    · rw [← hk, ← ha'', ← hb'']; linarith
    · exact hb''

end A071286c2Claim

open OMA.S_oeis_a071286_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a071286_c2.main := by
  refine ⟨OMA.A071286Proof.parent_main, ⟨A071286c2Claim.fin_set, A071286c2Claim.site_bij⟩, A071286c2Claim.site_den, ?_⟩
  intro x hx
  rw [OMA.A071286Proof.parent_main, ← A071286c2Claim.site_den x hx]

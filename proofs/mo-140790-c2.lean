import OMAStatements.S_mo_140790_c2
import Mathlib

open Finset MvPolynomial OMA.S_mo_140790_c2

/-!
# Proof of MathOverflow 140790 (complete edition)

Credit: @pankajarm; question asked on MathOverflow by twistorial (with clarifying comments by
Federico Poloni and user39445); parent statement statements/mo-140790.lean by @xor2k (pull request
74682); parent proof proofs/mo-140790.lean by @xor2k (pull request 74707).

We prove the full `m`-variable minimal-degree basis theorem (conjunct 2) for all `m A : ℕ` by
generalizing the falling-factorial basis expansion method of @xor2k (pull request 74707) from
`Fin 2` to `Fin m`:
1. Every polynomial of total degree at most `D` in `MvPolynomial (Fin m) ℂ` lies in the `ℂ`-span
   of the products `ffProd α = ∏ i : Fin m, fallingFactorialM i (α i)` with `∑ i, α i ≤ D`
   (proved by induction on the variable subset `t : Finset (Fin m)`).
2. If a linear combination `∑ α, c α • ffProd α` vanishes at all `x : Fin m → ℕ` with `∑ i, x i ≤ A`,
   then strong induction on `∑ i, x i` forces `c x = 0` for all `x` with `∑ i, x i ≤ A`, because
   at `x` every term with `α i > x i` for some `i` vanishes and every other term with `α ≠ x` has
   strictly smaller sum `∑ i, α i < ∑ i, x i`.
3. Evaluating at `x = α.1` diagonalizes linear combinations of `basisEltM m A`, giving linear
   independence over `ℂ`.

Conjunct 1 (the parent `Fin 2` statement) follows immediately as the `m = 2` specialization.
-/

namespace OMA.P140790_c2

noncomputable def ffProd {m : ℕ} (α : Fin m → ℕ) : MvPolynomial (Fin m) ℂ :=
  ∏ i : Fin m, fallingFactorialM i (α i)

def Box (m D : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun _ : Fin m => range (D + 1))

def GenM (m D : ℕ) : Set (MvPolynomial (Fin m) ℂ) :=
  {q | ∃ α : Fin m → ℕ, (∑ i, α i) ≤ D ∧ q = ffProd α}

lemma mem_Box_of_sum_le {m D : ℕ} {α : Fin m → ℕ} (h : (∑ i, α i) ≤ D) : α ∈ Box m D := by
  rw [Box, Fintype.mem_piFinset]
  intro i
  rw [mem_range]
  have hi : α i ≤ ∑ j, α j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

lemma eval_ffM {m : ℕ} (i : Fin m) (n : ℕ) (v : Fin m → ℂ) (x : ℕ) (hx : v i = x) :
    eval v (fallingFactorialM i n) = (x.descFactorial n : ℂ) := by
  induction n with
  | zero => simp [fallingFactorialM]
  | succ n ih =>
    simp only [fallingFactorialM] at ih ⊢
    rw [prod_range_succ, map_mul, ih, Nat.descFactorial_succ]
    simp only [map_sub, eval_X, eval_C, hx, Nat.cast_mul]
    rcases le_or_gt n x with h | h
    · rw [Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp

lemma eval_ffProd {m : ℕ} (α x : Fin m → ℕ) :
    eval (fun i => (x i : ℂ)) (ffProd α) = ∏ i : Fin m, ((x i).descFactorial (α i) : ℂ) := by
  unfold ffProd
  rw [map_prod]
  refine prod_congr rfl fun i _ => ?_
  exact eval_ffM i (α i) (fun j => (x j : ℂ)) (x i) rfl

lemma eval_expandM {m : ℕ} (D : ℕ) (c : (Fin m → ℕ) → ℂ) (x : Fin m → ℕ) :
    eval (fun i => (x i : ℂ)) (∑ α ∈ Box m D, c α • ffProd α) =
      ∑ α ∈ Box m D, c α * (∏ i : Fin m, ((x i).descFactorial (α i) : ℂ)) := by
  simp only [map_sum, smul_eval, eval_ffProd]

lemma coreM {m : ℕ} (A D : ℕ) (hAD : A ≤ D) (c : (Fin m → ℕ) → ℂ)
    (h : ∀ x : Fin m → ℕ, (∑ i, x i) ≤ A →
      ∑ α ∈ Box m D, c α * (∏ i : Fin m, ((x i).descFactorial (α i) : ℂ)) = 0) :
    ∀ x : Fin m → ℕ, (∑ i, x i) ≤ A → c x = 0 := by
  suffices H : ∀ s, ∀ x : Fin m → ℕ, (∑ i, x i) = s → (∑ i, x i) ≤ A → c x = 0 from
    fun x hx => H _ x rfl hx
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro x hs hxA
    have key := h x hxA
    have hxBox : x ∈ Box m D := mem_Box_of_sum_le (le_trans hxA hAD)
    have hcollapse :
        (∑ α ∈ Box m D, c α * (∏ i : Fin m, ((x i).descFactorial (α i) : ℂ))) =
          c x * (∏ i : Fin m, ((x i).descFactorial (x i) : ℂ)) := by
      apply Finset.sum_eq_single x
      · intro α _ hne
        by_cases hgt : ∃ i : Fin m, x i < α i
        · obtain ⟨i, hi⟩ := hgt
          have hprod0 : (∏ j : Fin m, ((x j).descFactorial (α j) : ℂ)) = 0 := by
            apply Finset.prod_eq_zero (mem_univ i)
            rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi]
            simp
          rw [hprod0, mul_zero]
        · push Not at hgt
          have hexlt : ∃ i : Fin m, α i < x i := by
            by_contra hall
            push Not at hall
            apply hne
            funext i
            exact le_antisymm (hgt i) (hall i)
          have hsum_lt : (∑ i : Fin m, α i) < ∑ i : Fin m, x i := by
            apply Finset.sum_lt_sum (fun i _ => hgt i)
            obtain ⟨i, hi⟩ := hexlt
            exact ⟨i, mem_univ i, hi⟩
          rw [ih (∑ i, α i) (by omega) α rfl (by omega), zero_mul]
      · intro hxnot
        exact absurd hxBox hxnot
    rw [hcollapse] at key
    have hprod_ne : (∏ i : Fin m, ((x i).descFactorial (x i) : ℂ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [Nat.descFactorial_self]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (mul_eq_zero.mp key).resolve_right hprod_ne

lemma deg_linM {m : ℕ} (i : Fin m) (k : ℕ) :
    (X i - C (k : ℂ) : MvPolynomial (Fin m) ℂ).totalDegree ≤ 1 := by
  refine (totalDegree_sub (X i) (C (k : ℂ))).trans ?_
  rw [totalDegree_X, totalDegree_C]
  simp

lemma deg_ffM {m : ℕ} (i : Fin m) (n : ℕ) : (fallingFactorialM i n).totalDegree ≤ n := by
  unfold fallingFactorialM
  have h1 := totalDegree_finsetProd (range n) (fun k => (X i - C (k : ℂ) : MvPolynomial (Fin m) ℂ))
  have h2 : ∑ k ∈ range n, (X i - C (k : ℂ) : MvPolynomial (Fin m) ℂ).totalDegree ≤
      ∑ k ∈ range n, 1 := sum_le_sum fun k _ => deg_linM i k
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at h2
  exact h1.trans h2

lemma deg_ffProd {m : ℕ} (α : Fin m → ℕ) : (ffProd α).totalDegree ≤ ∑ i, α i := by
  unfold ffProd
  have h1 := totalDegree_finsetProd (univ : Finset (Fin m)) (fun i => fallingFactorialM i (α i))
  have h2 : ∑ i : Fin m, (fallingFactorialM i (α i)).totalDegree ≤ ∑ i : Fin m, α i :=
    sum_le_sum fun i _ => deg_ffM i (α i)
  exact h1.trans h2

lemma expand_of_memM {m : ℕ} (D : ℕ) (p : MvPolynomial (Fin m) ℂ)
    (hp : p ∈ Submodule.span ℂ (GenM m D)) :
    ∃ c : (Fin m → ℕ) → ℂ, (∀ α, D < ∑ i, α i → c α = 0) ∧
      p = ∑ α ∈ Box m D, c α • ffProd α := by
  classical
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨α₀, hα₀, rfl⟩ := hq
    refine ⟨fun α => if α = α₀ then 1 else 0, ?_, ?_⟩
    · intro α hgt
      have hne : α ≠ α₀ := by
        intro heq
        subst heq
        omega
      simp [hne]
    · rw [Finset.sum_eq_single α₀]
      · simp
      · intro α _ hne
        simp [hne]
      · intro hnot
        exact absurd (mem_Box_of_sum_le hα₀) hnot
  | zero => exact ⟨fun _ => 0, fun _ _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨c', hc', rfl⟩ := hy
    exact ⟨fun α => c α + c' α, fun α h => by simp [hc α h, hc' α h],
      by simp [add_smul, sum_add_distrib]⟩
  | smul r x _ hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    exact ⟨fun α => r * c α, fun α h => by simp [hc α h], by simp [smul_sum, mul_smul]⟩

lemma X_mul_ffM {m : ℕ} (k : Fin m) (i : ℕ) :
    X k * fallingFactorialM k i = fallingFactorialM k (i + 1) + (i : ℂ) • fallingFactorialM k i := by
  simp only [fallingFactorialM]
  rw [prod_range_succ, ← C_mul']
  ring

lemma pow_memM {m : ℕ} (k : Fin m) (a : ℕ) :
    X k ^ a ∈ Submodule.span ℂ (fallingFactorialM k '' Set.Iic a) := by
  induction a with
  | zero =>
    apply Submodule.subset_span
    exact ⟨0, le_refl 0, by simp [fallingFactorialM]⟩
  | succ a ih =>
    rw [pow_succ']
    have key : ∀ q ∈ Submodule.span ℂ (fallingFactorialM k '' Set.Iic a),
        X k * q ∈ Submodule.span ℂ (fallingFactorialM k '' Set.Iic (a + 1)) := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨i, hi, rfl⟩ := hq
        rw [X_mul_ffM]
        simp only [Set.mem_Iic] at hi
        exact add_mem (Submodule.subset_span ⟨i + 1, by simp; omega, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp; omega, rfl⟩))
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    exact key _ ih

lemma prod_pow_mem_finset {m : ℕ} (s : Fin m → ℕ) (t : Finset (Fin m)) :
    (∏ i ∈ t, X i ^ s i : MvPolynomial (Fin m) ℂ) ∈
      Submodule.span ℂ
        {q | ∃ α : Fin m → ℕ, (∀ i ∈ t, α i ≤ s i) ∧ q = ∏ i ∈ t, fallingFactorialM i (α i)} := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    apply Submodule.subset_span
    exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a t ha ih =>
    rw [prod_insert ha]
    have hmul := Submodule.mul_mem_mul (pow_memM a (s a)) ih
    rw [Submodule.span_mul_span] at hmul
    refine Submodule.span_mono ?_ hmul
    rintro q ⟨u, ⟨k, hk, rfl⟩, v, ⟨α, hα, rfl⟩, rfl⟩
    simp only [Set.mem_Iic] at hk
    let α' : Fin m → ℕ := Function.update α a k
    refine ⟨α', ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hit
      · simp [α', hk]
      · have hne : i ≠ a := fun h => ha (h ▸ hit)
        simp [α', hne, hα i hit]
    · rw [prod_insert ha]
      congr 1
      · simp [α']
      · refine prod_congr rfl fun i hit => ?_
        have hne : i ≠ a := fun h => ha (h ▸ hit)
        simp [α', hne]

lemma mono_memM {m : ℕ} (D : ℕ) (s : Fin m → ℕ) (hs : (∑ i, s i) ≤ D) :
    (∏ i : Fin m, X i ^ s i : MvPolynomial (Fin m) ℂ) ∈ Submodule.span ℂ (GenM m D) := by
  refine Submodule.span_mono ?_ (prod_pow_mem_finset s univ)
  rintro q ⟨α, hα, rfl⟩
  refine ⟨α, ?_, rfl⟩
  have hle : (∑ i : Fin m, α i) ≤ ∑ i : Fin m, s i :=
    sum_le_sum fun i _ => hα i (mem_univ i)
  exact le_trans hle hs

lemma mem_of_degM {m : ℕ} (D : ℕ) (p : MvPolynomial (Fin m) ℂ) (hp : p.totalDegree ≤ D) :
    p ∈ Submodule.span ℂ (GenM m D) := by
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hdeg : (∑ i : Fin m, s i) ≤ D := by
    have hle := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (by simp)] at hle
    exact le_trans hle hp
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), C_mul']
  exact Submodule.smul_mem _ _ (mono_memM D s hdeg)

lemma basis_vanishM {m : ℕ} (A : ℕ) (α : {α : Fin m → ℕ // ∑ i, α i = A + 1}) :
    VanishesOnM m A (basisEltM m A α) := by
  intro x hx
  change eval (fun i => (x i : ℂ)) (ffProd α.1) = 0
  rw [eval_ffProd]
  have hex : ∃ i : Fin m, x i < α.1 i := by
    by_contra hall
    push Not at hall
    have hle : (∑ i : Fin m, α.1 i) ≤ ∑ i : Fin m, x i := sum_le_sum fun i _ => hall i
    have hα := α.2
    omega
  obtain ⟨i, hi⟩ := hex
  apply Finset.prod_eq_zero (mem_univ i)
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi]
  simp

lemma basis_degM {m : ℕ} (A : ℕ) (α : {α : Fin m → ℕ // ∑ i, α i = A + 1}) :
    (basisEltM m A α).totalDegree ≤ A + 1 := by
  have h := deg_ffProd α.1
  rw [α.2] at h
  exact h

lemma basis_linIndepM (m A : ℕ) : LinearIndependent ℂ (basisEltM m A) := by
  rw [linearIndependent_iff']
  intro s g hg α hα
  have key := congrArg (eval (fun i => (α.1 i : ℂ))) hg
  rw [map_sum, map_zero] at key
  simp only [smul_eval] at key
  have heval : ∀ β : {α : Fin m → ℕ // ∑ i, α i = A + 1},
      eval (fun i => (α.1 i : ℂ)) (basisEltM m A β) =
        ∏ i : Fin m, ((α.1 i).descFactorial (β.1 i) : ℂ) :=
    fun β => eval_ffProd β.1 α.1
  simp only [heval] at key
  rw [Finset.sum_eq_single α] at key
  · have hprod_ne : (∏ i : Fin m, ((α.1 i).descFactorial (α.1 i) : ℂ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      rw [Nat.descFactorial_self]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (mul_eq_zero.mp key).resolve_right hprod_ne
  · intro β _ hne
    have hex : ∃ i : Fin m, α.1 i < β.1 i := by
      by_contra hall
      push Not at hall
      have hne_val : β.1 ≠ α.1 := fun h => hne (Subtype.ext h)
      have hexlt : ∃ i : Fin m, β.1 i < α.1 i := by
        by_contra hall2
        push Not at hall2
        apply hne_val
        funext i
        exact le_antisymm (hall i) (hall2 i)
      have hsum_lt : (∑ i : Fin m, β.1 i) < ∑ i : Fin m, α.1 i := by
        apply Finset.sum_lt_sum (fun i _ => hall i)
        obtain ⟨i, hi⟩ := hexlt
        exact ⟨i, mem_univ i, hi⟩
      have hβ := β.2
      have hαeq := α.2
      omega
    obtain ⟨i, hi⟩ := hex
    have hprod0 : (∏ j : Fin m, ((α.1 j).descFactorial (β.1 j) : ℂ)) = 0 := by
      apply Finset.prod_eq_zero (mem_univ i)
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi]
      simp
    rw [hprod0, mul_zero]
  · intro hnot
    exact absurd hα hnot

theorem partM (m A : ℕ) :
    (∀ p : MvPolynomial (Fin m) ℂ, VanishesOnM m A p → p ≠ 0 → A + 1 ≤ p.totalDegree) ∧
    {p : MvPolynomial (Fin m) ℂ | p.totalDegree ≤ A + 1 ∧ VanishesOnM m A p} =
      (Submodule.span ℂ (Set.range (basisEltM m A)) : Set (MvPolynomial (Fin m) ℂ)) ∧
    LinearIndependent ℂ (basisEltM m A) := by
  refine ⟨?_, ?_, basis_linIndepM m A⟩
  · intro p hv hne
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨c, hc, rfl⟩ := expand_of_memM A p (mem_of_degM A p (by omega))
    have h0 := coreM A A le_rfl c (fun x hx => by rw [← eval_expandM]; exact hv x hx)
    apply hne
    apply Finset.sum_eq_zero
    intro α _
    rcases le_or_gt (∑ i, α i) A with h | h
    · rw [h0 α h]; simp
    · rw [hc α h]; simp
  · ext p
    change (p.totalDegree ≤ A + 1 ∧ VanishesOnM m A p) ↔
      p ∈ Submodule.span ℂ (Set.range (basisEltM m A))
    constructor
    · rintro ⟨hdeg, hv⟩
      obtain ⟨c, hc, rfl⟩ := expand_of_memM (A + 1) p (mem_of_degM (A + 1) p hdeg)
      have h0 := coreM A (A + 1) (by omega) c
        (fun x hx => by rw [← eval_expandM]; exact hv x hx)
      refine Submodule.sum_mem _ fun α _ => ?_
      by_cases hsum : (∑ i, α i) = A + 1
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α, hsum⟩, rfl⟩)
      · rcases le_or_gt (∑ i, α i) A with h | h
        · rw [h0 α h]; simp
        · rw [hc α (by omega)]; simp
    · intro hp
      induction hp using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨α, rfl⟩ := hq
        exact ⟨basis_degM A α, basis_vanishM A α⟩
      | zero => exact ⟨by simp, fun x _ => by simp⟩
      | add x y _ _ hx hy =>
        refine ⟨(totalDegree_add _ _).trans (max_le hx.1 hy.1), fun a ha => ?_⟩
        rw [map_add, hx.2 a ha, hy.2 a ha, add_zero]
      | smul r x _ hx =>
        refine ⟨(totalDegree_smul_le _ _).trans hx.1, fun a ha => ?_⟩
        rw [smul_eval, hx.2 a ha, mul_zero]

lemma vanishesOn_iff_vanishesOnM (A : ℕ) (p : MvPolynomial (Fin 2) ℂ) :
    VanishesOn A p ↔ VanishesOnM 2 A p := by
  constructor
  · intro hv x hx
    rw [Fin.sum_univ_two] at hx
    have hvec : (fun i : Fin 2 => (x i : ℂ)) = ![(x 0 : ℂ), (x 1 : ℂ)] := by
      funext i
      fin_cases i <;> rfl
    rw [hvec]
    exact hv (x 0) (x 1) hx
  · intro hv x y hxy
    have hsum : (∑ i : Fin 2, ![x, y] i) ≤ A := by
      simpa [Fin.sum_univ_two] using hxy
    have hvec : ![(x : ℂ), (y : ℂ)] = (fun i : Fin 2 => (![x, y] i : ℂ)) := by
      funext i
      fin_cases i <;> rfl
    rw [hvec]
    exact hv ![x, y] hsum

def idx2 (A : ℕ) (n : Fin (A + 2)) : {α : Fin 2 → ℕ // ∑ i, α i = A + 1} :=
  ⟨![(n : ℕ), A + 1 - n], by
    rw [Fin.sum_univ_two]
    have := n.isLt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega⟩

lemma basisElt_eq_basisEltM (A : ℕ) (n : Fin (A + 2)) :
    basisElt A n = basisEltM 2 A (idx2 A n) := by
  unfold basisElt basisEltM idx2
  rw [Fin.prod_univ_two]
  rfl

lemma idx2_injective (A : ℕ) : Function.Injective (idx2 A) := by
  intro n₁ n₂ h
  have h0 := congrFun (congrArg Subtype.val h) 0
  exact Fin.ext h0

lemma range_basisElt_eq (A : ℕ) :
    Set.range (basisElt A) = Set.range (basisEltM 2 A) := by
  ext p
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨idx2 A n, (basisElt_eq_basisEltM A n).symm⟩
  · rintro ⟨α, rfl⟩
    have hsum := α.2
    rw [Fin.sum_univ_two] at hsum
    have h0lt : α.1 0 < A + 2 := by omega
    refine ⟨⟨α.1 0, h0lt⟩, ?_⟩
    rw [basisElt_eq_basisEltM]
    congr 1
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · change A + 1 - α.1 0 = α.1 1
      omega

theorem part2var (A : ℕ) :
    (∀ p : MvPolynomial (Fin 2) ℂ, VanishesOn A p → p ≠ 0 → A + 1 ≤ p.totalDegree) ∧
    {p : MvPolynomial (Fin 2) ℂ | p.totalDegree ≤ A + 1 ∧ VanishesOn A p} =
      (Submodule.span ℂ (Set.range (basisElt A)) : Set (MvPolynomial (Fin 2) ℂ)) ∧
    LinearIndependent ℂ (basisElt A) := by
  obtain ⟨hdeg, hspan, hindep⟩ := partM 2 A
  refine ⟨?_, ?_, ?_⟩
  · intro p hv hne
    exact hdeg p ((vanishesOn_iff_vanishesOnM A p).mp hv) hne
  · rw [range_basisElt_eq A, ← hspan]
    ext p
    change (p.totalDegree ≤ A + 1 ∧ VanishesOn A p) ↔
      (p.totalDegree ≤ A + 1 ∧ VanishesOnM 2 A p)
    rw [vanishesOn_iff_vanishesOnM]
  · have hcomp : basisElt A = basisEltM 2 A ∘ idx2 A := by
      funext n
      exact basisElt_eq_basisEltM A n
    rw [hcomp]
    exact hindep.comp (idx2 A) (idx2_injective A)

end OMA.P140790_c2

theorem OMA.solution : type_of% @OMA.S_mo_140790_c2.main :=
  ⟨OMA.P140790_c2.part2var, OMA.P140790_c2.partM⟩

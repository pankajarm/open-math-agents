import OMAStatements.S_arxiv_1806_02060_c2
import Mathlib

namespace RittLin
open OMA.S_arxiv_1806_02060_c2 FirstOrder

section
variable {K : Type} [Field K] (δ : Derivation ℤ K K)

theorem der_iter_add (l : ℕ) (x y : K) : δ^[l] (x + y) = δ^[l] x + δ^[l] y := by
  induction l generalizing x y with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, map_add, ih]

theorem der_iter_nat (l : ℕ) (t : ℕ) (x : K) : δ^[l] (t * x) = t * δ^[l] x := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-! ### Kolchin closed sets -/

theorem closed_union {n : ℕ} {Z W : Set (Fin n → K)} (hZ : KClosed δ Z) (hW : KClosed δ W) : KClosed δ (Z ∪ W) := by
  obtain ⟨S, rfl⟩ := hZ
  obtain ⟨T, rfl⟩ := hW
  refine ⟨{R | ∃ P ∈ S, ∃ Q ∈ T, R = P * Q}, ?_⟩
  ext y
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h) _ ⟨P, hP, Q, hQ, rfl⟩
    · rw [map_mul, h P hP, zero_mul]
    · rw [map_mul, h Q hQ, mul_zero]
  · intro h
    by_contra hc
    rw [not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    push Not at h1 h2
    obtain ⟨P, hP, h1⟩ := h1
    obtain ⟨Q, hQ, h2⟩ := h2
    have := h _ ⟨P, hP, Q, hQ, rfl⟩
    rw [map_mul] at this
    exact (mul_ne_zero h1 h2) this

theorem closed_empty {n : ℕ} : KClosed δ (∅ : Set (Fin n → K)) := by
  refine ⟨{1}, ?_⟩
  ext y; simp

theorem closed_biUnion {n : ℕ} {ι : Type} (F : Finset ι) (Z : ι → Set (Fin n → K)) (hZ : ∀ i, KClosed δ (Z i)) :
    KClosed δ (⋃ i ∈ F, Z i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using closed_empty δ
  | insert a F _ ih => rw [Finset.set_biUnion_insert]; exact closed_union δ (hZ a) ih

theorem irred_biUnion {n : ℕ} {ι : Type} (F : Finset ι) (Z : ι → Set (Fin n → K)) (hZ : ∀ i, KClosed δ (Z i))
    {V : Set (Fin n → K)} (hV : KIrred δ V) (h : V ⊆ ⋃ i ∈ F, Z i) : ∃ i ∈ F, V ⊆ Z i := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨y, hy⟩ := hV.1
    simpa using h hy
  | insert a F _ ih =>
    rw [Finset.set_biUnion_insert] at h
    rcases hV.2 _ _ (hZ a) (closed_biUnion δ F Z hZ) h with h1 | h1
    · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
    · obtain ⟨i, hi, h2⟩ := ih h1
      exact ⟨i, Finset.mem_insert_of_mem hi, h2⟩

/-- A nonempty set that contains the integer points of the line through any two of its points is irreducible. -/
theorem irred_affine [CharZero K] {n : ℕ} {S : Set (Fin n → K)} (hne : S.Nonempty)
    (hS : ∀ u ∈ S, ∀ w ∈ S, ∀ t : ℕ, (fun j => u j + t * (w j - u j)) ∈ S) : KIrred δ S := by
  refine ⟨hne, ?_⟩
  rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩ hcov
  by_contra hc
  rw [not_or, Set.not_subset, Set.not_subset] at hc
  obtain ⟨⟨u, hu, h1⟩, ⟨w, hw, h2⟩⟩ := hc
  simp only [Set.mem_ofPred_eq] at h1 h2
  push Not at h1 h2
  obtain ⟨P, hP, h1⟩ := h1
  obtain ⟨Q, hQ, h2⟩ := h2
  let g : Fin n × ℕ → Polynomial K := fun p =>
    Polynomial.C (δ^[p.2] (u p.1)) + Polynomial.X * Polynomial.C (δ^[p.2] (w p.1 - u p.1))
  have key : ∀ (R : MvPolynomial (Fin n × ℕ) K) (t : ℕ), (MvPolynomial.aeval g R).eval (t : K) =
      MvPolynomial.eval (fun p : Fin n × ℕ => δ^[p.2] (u p.1 + t * (w p.1 - u p.1))) R := by
    intro R t
    have : (Polynomial.evalRingHom (t : K)).comp (MvPolynomial.aeval g).toRingHom =
        MvPolynomial.eval (fun p : Fin n × ℕ => δ^[p.2] (u p.1 + t * (w p.1 - u p.1))) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro p; simp [g, der_iter_add, der_iter_nat]
    exact congrArg (fun f => f R) this
  have hP0 : MvPolynomial.aeval g P ≠ 0 := by
    intro h0
    have := key P 0
    rw [h0] at this
    apply h1
    simpa using this.symm
  have hQ0 : MvPolynomial.aeval g Q ≠ 0 := by
    intro h0
    have := key Q 1
    rw [h0] at this
    apply h2
    simpa using this.symm
  have hPQ := mul_ne_zero hP0 hQ0
  obtain ⟨t, ht⟩ : ∃ t : ℕ, ((MvPolynomial.aeval g P) * (MvPolynomial.aeval g Q)).eval (t : K) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hPQ
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Nat.cast_injective (R := K))))
    rintro _ ⟨t, rfl⟩
    exact hall t
  rw [Polynomial.eval_mul, key, key] at ht
  rcases hcov (hS u hu w hw t) with h | h
  · exact ht (by rw [h P hP, zero_mul])
  · exact ht (by rw [h Q hQ, mul_zero])

/-! ### Definable sets -/

/-- `f` is given by a term. -/
def IsT {ι : Type} (f : (ι → K) → K) : Prop :=
  ∃ t : diffLang.Term ι, ∀ v, @Language.Term.realize diffLang K (diffStr δ) ι v t = f v

variable {δ}

theorem IsT.var {ι : Type} (i : ι) : IsT δ (fun v : ι → K => v i) := ⟨.var i, fun _ => rfl⟩
theorem IsT.zero {ι : Type} : IsT δ (fun _ : ι → K => 0) := ⟨.func DFun.zero ![], fun _ => rfl⟩
theorem IsT.one {ι : Type} : IsT δ (fun _ : ι → K => 1) := ⟨.func DFun.one ![], fun _ => rfl⟩
theorem IsT.add {ι : Type} {f g : (ι → K) → K} (hf : IsT δ f) (hg : IsT δ g) : IsT δ (fun v => f v + g v) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  exact ⟨.func DFun.add ![s, t], fun v => congrArg₂ (· + ·) (hs v) (ht v)⟩
theorem IsT.mul {ι : Type} {f g : (ι → K) → K} (hf : IsT δ f) (hg : IsT δ g) : IsT δ (fun v => f v * g v) := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  exact ⟨.func DFun.mul ![s, t], fun v => congrArg₂ (· * ·) (hs v) (ht v)⟩
theorem IsT.der {ι : Type} {f : (ι → K) → K} (hf : IsT δ f) : IsT δ (fun v => δ (f v)) := by
  obtain ⟨s, hs⟩ := hf
  exact ⟨.func DFun.der ![s], fun v => congrArg δ (hs v)⟩
theorem IsT.iter {ι : Type} {f : (ι → K) → K} (hf : IsT δ f) (l : ℕ) : IsT δ (fun v => δ^[l] (f v)) := by
  induction l with
  | zero => exact hf
  | succ l ih => simpa only [Function.iterate_succ_apply'] using ih.der
theorem IsT.pow {ι : Type} {f : (ι → K) → K} (hf : IsT δ f) (l : ℕ) : IsT δ (fun v => (f v) ^ l) := by
  induction l with
  | zero => simpa only [pow_zero] using IsT.one
  | succ l ih => simpa only [pow_succ] using ih.mul hf
theorem IsT.sum {ι κ : Type} (F : Finset κ) {f : κ → (ι → K) → K} (hf : ∀ k, IsT δ (f k)) :
    IsT δ (fun v => ∑ k ∈ F, f k v) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsT.zero
  | insert a F h ih => simpa only [Finset.sum_insert h] using (hf a).add ih

theorem def_eq {ι : Type} {f g : (ι → K) → K} (hf : IsT δ f) (hg : IsT δ g) : Def δ {v | f v = g v} := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  let _ := diffStr δ
  refine Set.empty_definable_iff.mpr ⟨s.equal t, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Language.Formula.realize_equal]
  rw [hs, ht]

theorem def_inter {ι : Type} {S T : Set (ι → K)} (hS : Def δ S) (hT : Def δ T) : Def δ (S ∩ T) :=
  let _ := diffStr δ
  Set.Definable.inter hS hT
theorem def_union {ι : Type} {S T : Set (ι → K)} (hS : Def δ S) (hT : Def δ T) : Def δ (S ∪ T) :=
  let _ := diffStr δ
  Set.Definable.union hS hT
theorem def_compl {ι : Type} {S : Set (ι → K)} (hS : Def δ S) : Def δ Sᶜ :=
  let _ := diffStr δ
  Set.Definable.compl hS
theorem def_proj {ι : Type} (m : ℕ) {S : Set (ι ⊕ Fin m → K)} (hS : Def δ S) :
    Def δ ((fun g : ι ⊕ Fin m → K => g ∘ Sum.inl) '' S) :=
  let _ := diffStr δ
  Set.Definable.image_comp_sumInl_fin m hS

theorem def_forall {ι κ : Type} [Fintype κ] {S : κ → Set (ι → K)} (hS : ∀ k, Def δ (S k)) : Def δ {v | ∀ k, v ∈ S k} := by
  let _ := diffStr δ
  have := Set.definable_biInter_finset (L := diffLang) (A := (∅ : Set K)) (fun k => hS k) (Finset.univ : Finset κ)
  refine (congrArg _ ?_).mp this
  ext v; simp
theorem def_exists {ι κ : Type} [Fintype κ] {S : κ → Set (ι → K)} (hS : ∀ k, Def δ (S k)) : Def δ {v | ∃ k, v ∈ S k} := by
  let _ := diffStr δ
  have := Set.definable_biUnion_finset (L := diffLang) (A := (∅ : Set K)) (fun k => hS k) (Finset.univ : Finset κ)
  refine (congrArg _ ?_).mp this
  ext v; simp

/-! ### Linear systems -/

variable {k s n m : ℕ}

theorem lin_closed (a : LinPar k s n m → K) (i : Fin k) : KClosed δ (linSys δ a i) := by
  refine ⟨Set.range fun r : Fin s => ∑ p : Fin n × Fin (m + 1), MvPolynomial.C (a (i, r, some p)) *
    MvPolynomial.X (p.1, (p.2 : ℕ)) - MvPolynomial.C (a (i, r, none)), ?_⟩
  ext y
  simp [linSys, sub_eq_zero]

theorem lin_irred [CharZero K] (a : LinPar k s n m → K) (i : Fin k) (h : (linSys δ a i).Nonempty) :
    KIrred δ (linSys δ a i) := by
  refine irred_affine δ h fun u hu w hw t r => ?_
  have h1 := hu r
  have h2 := hw r
  have e : ∀ p : Fin n × Fin (m + 1), a (i, r, some p) * δ^[p.2] (u p.1 + t * (w p.1 - u p.1)) =
      (1 - t) * (a (i, r, some p) * δ^[p.2] (u p.1)) + t * (a (i, r, some p) * δ^[p.2] (w p.1)) := by
    intro p
    have h3 : δ^[p.2] (w p.1) = δ^[p.2] (w p.1 - u p.1) + δ^[p.2] (u p.1) := by rw [← der_iter_add, sub_add_cancel]
    rw [der_iter_add, der_iter_nat, h3]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  ring

theorem lin_char [CharZero K] (a : LinPar k s n m → K) :
    KIrred δ (⋃ i, linSys δ a i) ↔ ∃ i, (linSys δ a i).Nonempty ∧ ∀ j, linSys δ a j ⊆ linSys δ a i := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := irred_biUnion δ Finset.univ (linSys δ a) (lin_closed a) h (by simp)
    exact ⟨i, h.1.mono hi, fun j => (Set.subset_iUnion _ j).trans hi⟩
  · rintro ⟨i, h1, h2⟩
    rw [Set.Subset.antisymm (Set.iUnion_subset h2) (Set.subset_iUnion _ i)]
    exact lin_irred a i h1

theorem lin_def (i : Fin k) : Def δ {v : LinPar k s n m ⊕ Fin n → K | (v ∘ Sum.inr) ∈ linSys δ (v ∘ Sum.inl) i} := by
  refine def_forall (S := fun r : Fin s => {v : LinPar k s n m ⊕ Fin n → K |
    ∑ p : Fin n × Fin (m + 1), v (.inl (i, r, some p)) * δ^[p.2] (v (.inr p.1)) = v (.inl (i, r, none))}) fun r => ?_
  exact def_eq (IsT.sum _ fun p => (IsT.var _).mul ((IsT.var _).iter _)) (IsT.var _)

theorem lin_definable [CharZero K] : Def δ {a : LinPar k s n m → K | KIrred δ (⋃ i, linSys δ a i)} := by
  have h : {a : LinPar k s n m → K | KIrred δ (⋃ i, linSys δ a i)} =
      {a | ∃ i, a ∈ ((fun g : LinPar k s n m ⊕ Fin n → K => g ∘ Sum.inl) '' {v | (v ∘ Sum.inr) ∈ linSys δ (v ∘ Sum.inl) i}) ∩
        {a | ∀ j, a ∈ ((fun g : LinPar k s n m ⊕ Fin n → K => g ∘ Sum.inl) ''
          ({v | (v ∘ Sum.inr) ∈ linSys δ (v ∘ Sum.inl) j} ∩ {v | (v ∘ Sum.inr) ∈ linSys δ (v ∘ Sum.inl) i}ᶜ))ᶜ}} := by
    ext a
    simp only [Set.mem_ofPred_eq, lin_char]
    refine exists_congr fun i => and_congr ?_ (forall_congr' fun j => ?_)
    · constructor
      · rintro ⟨y, hy⟩; exact ⟨Sum.elim a y, by simpa using hy, by simp⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨_, hv⟩
    · constructor
      · rintro hs ⟨v, ⟨h1, h2⟩, rfl⟩; exact h2 (hs h1)
      · intro hc y hy
        by_contra hn
        exact hc ⟨Sum.elim a y, ⟨by simpa using hy, by simpa using hn⟩, by simp⟩
  rw [h]
  exact def_exists fun i => def_inter (def_proj _ (lin_def i))
    (def_forall fun j => def_compl (def_proj _ (def_inter (lin_def j) (def_compl (lin_def i)))))

/-! ### Homogeneous forms in `y`, `y'` -/

variable {d : ℕ}

/-- The line `y' = r y`. -/
def line (δ : Derivation ℤ K K) (r : K) : Set (Fin 1 → K) := {y | δ (y 0) = r * y 0}

theorem line_closed (r : K) : KClosed δ (line δ r) := by
  refine ⟨{MvPolynomial.X (0, 1) - MvPolynomial.C r * MvPolynomial.X (0, 0)}, ?_⟩
  ext y; simp [line, sub_eq_zero]

theorem line_irred [CharZero K] (r : K) : KIrred δ (line δ r) := by
  refine irred_affine δ ⟨0, by simp [line]⟩ fun u hu w hw t => ?_
  simp only [line, Set.mem_ofPred_eq] at *
  rw [map_add, ← nsmul_eq_mul, map_nsmul, map_sub, hu, hw, nsmul_eq_mul, nsmul_eq_mul]; ring

theorem form_closed (p : Fin (d + 1) → K) : KClosed δ (formZero δ p) := by
  refine ⟨{∑ i : Fin (d + 1), MvPolynomial.C (p i) * MvPolynomial.X (0, 1) ^ (i : ℕ) * MvPolynomial.X (0, 0) ^ (d - i)}, ?_⟩
  ext y; simp [formZero]

theorem form_line (p : Fin (d + 1) → K) (y : Fin 1 → K) (r : K) (h : δ (y 0) = r * y 0) :
    ∑ i : Fin (d + 1), p i * (δ (y 0)) ^ (i : ℕ) * (y 0) ^ (d - i) = (∑ i, p i * r ^ (i : ℕ)) * y 0 ^ d := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : y 0 ^ d = y 0 ^ (i : ℕ) * y 0 ^ (d - i) := by rw [← pow_add]; congr 1; omega
  rw [h, this, mul_pow]; ring

theorem form_ne (p : Fin (d + 1) → K) (y : Fin 1 → K) (hy : y ∈ formZero δ p) (h0 : y 0 ≠ 0) :
    ∑ i, p i * (δ (y 0) / y 0) ^ (i : ℕ) = 0 := by
  have h := form_line p y (δ (y 0) / y 0) (by field_simp)
  rw [show _ = (0 : K) from hy] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ h0)

theorem form_zero (hd : 1 ≤ d) (p : Fin (d + 1) → K) (y : Fin 1 → K) (h0 : y 0 = 0) : y ∈ formZero δ p := by
  change _ = _
  rw [form_line p y 0 (by simp [h0]), h0, zero_pow (by omega), mul_zero]

theorem form_char [CharZero K] (hK : ∀ r : K, ∃ y, y ≠ 0 ∧ δ y = r * y) (hd : 1 ≤ d) (p : Fin (d + 1) → K) :
    KIrred δ (formZero δ p) ↔
      p = 0 ∨ ∀ r s : K, ∑ i, p i * r ^ (i : ℕ) = 0 → ∑ i, p i * s ^ (i : ℕ) = 0 → r = s := by
  classical
  constructor
  · intro h
    rw [or_iff_not_imp_left]
    intro hp r s hr hs
    let P : Polynomial K := ∑ i : Fin (d + 1), Polynomial.C (p i) * Polynomial.X ^ (i : ℕ)
    have hPe : ∀ x, P.eval x = ∑ i, p i * x ^ (i : ℕ) := fun x => by simp [P, Polynomial.eval_finsetSum]
    have hP : P ≠ 0 := by
      intro h0
      apply hp
      funext i
      have : P.coeff i = p i := by
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          rw [if_neg (fun h => hj (Fin.ext h.symm)), mul_zero]
        · simp
      rw [← this, h0]; simp
    have hroot : ∀ x, x ∈ P.roots.toFinset ↔ ∑ i, p i * x ^ (i : ℕ) = 0 := by
      intro x; rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def, hPe]
    have hcov : formZero δ p ⊆ ⋃ x ∈ P.roots.toFinset, line δ x := by
      intro y hy
      simp only [Set.mem_iUnion]
      by_cases h0 : y 0 = 0
      · exact ⟨r, (hroot r).mpr hr, by simp [line, h0]⟩
      · refine ⟨δ (y 0) / y 0, (hroot _).mpr (form_ne p y hy h0), ?_⟩
        change _ = _
        field_simp
    obtain ⟨x, -, hx⟩ := irred_biUnion δ _ _ line_closed h hcov
    have hone : ∀ u, ∑ i, p i * u ^ (i : ℕ) = 0 → u = x := by
      intro u hu
      obtain ⟨z, hz0, hz⟩ := hK u
      have h1 : (fun _ => z : Fin 1 → K) ∈ formZero δ p := by
        change _ = _
        rw [form_line (δ := δ) p (fun _ => z) u hz, hu, zero_mul]
      have h2 : δ z = x * z := hx h1
      exact mul_right_cancel₀ hz0 (hz.symm.trans h2)
    rw [hone r hr, hone s hs]
  · rintro (rfl | h)
    · have : formZero δ (0 : Fin (d + 1) → K) = Set.univ := by ext y; simp [formZero]
      rw [this]
      exact irred_affine δ ⟨0, trivial⟩ fun _ _ _ _ _ => trivial
    · by_cases hr : ∃ r, ∑ i, p i * r ^ (i : ℕ) = 0
      · obtain ⟨r, hr⟩ := hr
        have : formZero δ p = line δ r := by
          ext y
          constructor
          · intro hy
            by_cases h0 : y 0 = 0
            · simp [line, h0]
            · have := h _ _ (form_ne p y hy h0) hr
              change _ = _
              rw [← this]; field_simp
          · intro hy
            change _ = _
            rw [form_line p y r hy, hr, zero_mul]
        rw [this]; exact line_irred r
      · have : formZero δ p = {0} := by
          ext y
          constructor
          · intro hy
            by_contra hn
            refine hr ⟨_, form_ne p y hy fun h0 => hn ?_⟩
            funext j; rw [Subsingleton.elim j 0]; exact h0
          · rintro rfl; exact form_zero hd p _ rfl
        rw [this]
        refine irred_affine δ ⟨0, rfl⟩ ?_
        rintro _ rfl _ rfl t
        funext j; simp

theorem form_definable [CharZero K] (hK : ∀ r : K, ∃ y, y ≠ 0 ∧ δ y = r * y) (hd : 1 ≤ d) :
    Def δ {p : Fin (d + 1) → K | KIrred δ (formZero δ p)} := by
  have h : {p : Fin (d + 1) → K | KIrred δ (formZero δ p)} =
      {p | ∀ i, p ∈ {p : Fin (d + 1) → K | p i = 0}} ∪ ((fun g : Fin (d + 1) ⊕ Fin 2 → K => g ∘ Sum.inl) ''
        (({v | ∑ i, v (.inl i) * v (.inr 0) ^ (i : ℕ) = 0} ∩ {v | ∑ i, v (.inl i) * v (.inr 1) ^ (i : ℕ) = 0}) ∩
          {v | v (.inr 0) = v (.inr 1)}ᶜ))ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, form_char hK hd, Set.mem_union]
    refine or_congr funext_iff ?_
    constructor
    · rintro hs ⟨v, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact h3 (hs _ _ h1 h2)
    · intro hc r s hr hs
      by_contra hn
      exact hc ⟨Sum.elim p ![r, s], ⟨⟨by simpa using hr, by simpa using hs⟩, by simpa using hn⟩, by simp⟩
  rw [h]
  refine def_union (def_forall fun i => def_eq (IsT.var i) IsT.zero) (def_compl (def_proj _ (def_inter (def_inter ?_ ?_) (def_compl ?_))))
  · exact def_eq (IsT.sum _ fun i => (IsT.var _).mul ((IsT.var _).pow _)) IsT.zero
  · exact def_eq (IsT.sum _ fun i => (IsT.var _).mul ((IsT.var _).pow _)) IsT.zero
  · exact def_eq (IsT.var _) (IsT.var _)

end
end RittLin

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_02060_c2.main := by
  intro K _ _ δ
  refine ⟨fun k s n m => ⟨fun a => ⟨?_, RittLin.lin_char a⟩, RittLin.lin_definable⟩,
    fun hK d hd => ⟨fun p => ⟨RittLin.form_closed p, RittLin.form_char hK hd p⟩, RittLin.form_definable hK hd⟩⟩
  have := RittLin.closed_biUnion δ Finset.univ _ (RittLin.lin_closed (δ := δ) a)
  simpa using this

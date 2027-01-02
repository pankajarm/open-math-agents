import OMAStatements.S_mo_371030_c2
import Mathlib

namespace Mo371030Proof

open FirstOrder FirstOrder.Language OMA.S_mo_371030_c2

/-- The structure `ℕ ∪ {∞}`. -/
noncomputable instance str : LA.Structure ℕ∞ where
  funMap {n} f := match n, f with
    | _, ArithFunc.zero => fun _ => 0
    | _, ArithFunc.succ => fun v => v 0 + 1
    | _, ArithFunc.add => fun v => v 0 + v 1
    | _, ArithFunc.mul => fun v => v 0 * v 1
  RelMap r := r.elim

@[simp] theorem real_zero {α : Type} (v : α → ℕ∞) : (zeroT : LA.Term α).realize v = 0 := rfl

@[simp] theorem real_succ {α : Type} (v : α → ℕ∞) (t : LA.Term α) :
    (succT t).realize v = t.realize v + 1 := rfl

@[simp] theorem real_add {α : Type} (v : α → ℕ∞) (s t : LA.Term α) :
    (addT s t).realize v = s.realize v + t.realize v := rfl

@[simp] theorem real_mul {α : Type} (v : α → ℕ∞) (s t : LA.Term α) :
    (mulT s t).realize v = s.realize v * t.realize v := rfl

instance model : ℕ∞ ⊨ Q := by
  rw [Theory.model_iff]
  intro σ hσ
  simp only [Q, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change ∀ x : ℕ∞, ¬ (x + 1 = 0)
    intro x
    simp
  · change ∀ x y : ℕ∞, x + 1 = y + 1 → x = y
    intro x y h
    simpa using h
  · simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
      real_succ, real_zero]
    intro x
    change x = 0 ∨ ∃ y : ℕ∞, y + 1 = x
    induction x using ENat.recTopCoe with
    | top => exact Or.inr ⟨⊤, by simp⟩
    | coe k =>
      cases k with
      | zero => exact Or.inl (by simp)
      | succ k => exact Or.inr ⟨(k : ℕ∞), by push_cast; rfl⟩
  · change ∀ x : ℕ∞, x + 0 = x
    exact add_zero
  · change ∀ x y : ℕ∞, x + (y + 1) = x + y + 1
    exact fun x y => (add_assoc x y 1).symm
  · change ∀ x : ℕ∞, x * 0 = 0
    exact mul_zero
  · change ∀ x y : ℕ∞, x * (y + 1) = x * y + x
    intro x y
    rw [mul_add, mul_one]

/-- Meaning of the totality sentence, in any structure. -/
theorem total_iff {M : Type*} [LA.Structure M] {n : ℕ} (φ : LA.Formula (Fin n ⊕ Unit)) :
    M ⊨ totalS φ ↔ ∀ x : Fin n → M, ∃! y : Unit → M, φ.Realize (Sum.elim x y) := by
  simp only [totalS, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
    Formula.realize_iExsUnique]
  rfl

theorem real_lt {α : Type} {k : ℕ} (s t : LA.Term (α ⊕ Fin k)) (v : α → ℕ∞) (xs : Fin k → ℕ∞) :
    (ltF s t).Realize v xs ↔
      ∃ w : ℕ∞, w + 1 + s.realize (Sum.elim v xs) = t.realize (Sum.elim v xs) := by
  have h : ∀ w : ℕ∞, (Sum.elim v (Fin.snoc xs w : Fin (k + 1) → ℕ∞)) ∘
      (Sum.map id Fin.castSucc) = Sum.elim v xs := by
    intro w
    funext i
    rcases i with i | i <;> simp
  simp [ltF, lift, h]

/-- The displayed sentence fails in `ℕ ∪ {∞}` once the term takes the value of `φ` at `∞`. -/
theorem fails {n m : ℕ} (φ : LA.Formula (Fin n ⊕ Unit)) (t : LA.Term (Fin n ⊕ Fin m))
    (z : Fin m → ℕ∞)
    (hb : φ.Realize (Sum.elim (fun _ => ⊤) (fun _ => t.realize (Sum.elim (fun _ => ⊤) z)))) :
    ¬ Q ⊨ᵇ evDiffS φ t := by
  intro h
  have h1 := h.realize_sentence ℕ∞
  simp only [evDiffS, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs] at h1
  obtain ⟨a, ha⟩ := h1 z
  have h2 := ha (fun _ => ⊤)
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_iInf, BoundedFormula.realize_subst, real_lt] at h2
  refine h2 (fun i => ⟨⊤, by simp⟩) ?_
  rw [Formula.Realize] at hb
  convert hb using 1
  funext i
  rcases i with i | i
  · rfl
  · simp only [Sum.elim_inr, Term.realize_relabel]
    congr 1
    funext j
    rcases j with j | j <;> rfl

theorem value {n : ℕ} (φ : LA.Formula (Fin n ⊕ Unit)) (h : Q ⊨ᵇ totalS φ) :
    ∃ b : ℕ∞, φ.Realize (Sum.elim (fun _ => ⊤) (fun _ => b)) := by
  obtain ⟨y, hy, -⟩ := (total_iff φ).1 (h.realize_sentence ℕ∞) (fun _ => ⊤)
  exact ⟨y (), hy⟩

theorem unprovable {n : ℕ} (φ : LA.Formula (Fin n ⊕ Unit)) (h : Q ⊨ᵇ totalS φ) :
    ¬ Q ⊨ᵇ evDiffS φ (Term.var (Sum.inr 0) : LA.Term (Fin n ⊕ Fin 1)) := by
  obtain ⟨b, hb⟩ := value φ h
  exact fails φ _ (fun _ => b) hb

/-- The numeral of `k`. -/
def numeral {α : Type} : ℕ → LA.Term α
  | 0 => zeroT
  | k + 1 => succT (numeral k)

theorem real_numeral {α : Type} (v : α → ℕ∞) (k : ℕ) : (numeral k).realize v = (k : ℕ∞) := by
  induction k with
  | zero => simp [numeral]
  | succ k ih => simp [numeral, ih]

theorem closed {n : ℕ} (φ : LA.Formula (Fin n ⊕ Unit)) (hn : 1 ≤ n) (h : Q ⊨ᵇ totalS φ) :
    ∃ t : LA.Term (Fin n ⊕ Fin 0), ¬ Q ⊨ᵇ evDiffS φ t := by
  obtain ⟨b, hb⟩ := value φ h
  induction b using ENat.recTopCoe with
  | top => exact ⟨Term.var (Sum.inl ⟨0, hn⟩), fails φ _ Fin.elim0 hb⟩
  | coe k =>
    refine ⟨numeral k, fails φ _ Fin.elim0 ?_⟩
    rw [real_numeral]
    exact hb

theorem terms {n : ℕ} (t : LA.Term (Fin n)) :
    IsProvablyRecursive (Term.equal (t.relabel Sum.inl) (Term.var (Sum.inr ()))) := by
  refine ⟨IsSigma1.delta0 (IsDelta0.equal _ _), ?_⟩
  rw [Theory.models_sentence_iff]
  intro M
  rw [total_iff]
  intro x
  refine ⟨fun _ => t.realize x, ?_, ?_⟩
  · simp [Formula.realize_equal, Term.realize_relabel]
  · intro y hy
    funext u
    have : t.realize x = y () := by
      simpa [Formula.realize_equal, Term.realize_relabel] using hy
    exact this.symm

end Mo371030Proof

theorem OMA.solution : type_of% @OMA.S_mo_371030_c2.main := by
  refine ⟨?_, fun n φ h => Mo371030Proof.unprovable φ h,
    fun n φ hn h => Mo371030Proof.closed φ hn h, fun n t => Mo371030Proof.terms t⟩
  rintro ⟨n, φ, hφ, h⟩
  exact Mo371030Proof.unprovable φ hφ.2 (h 1 _ (OMA.S_mo_371030_c2.IsPlusTimes.var _))

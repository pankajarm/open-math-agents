import OMAStatements.S_mo_164347_c2
import Mathlib

namespace GentzenReflect

open FirstOrder FirstOrder.Language OMA.S_mo_164347_c2

variable {L : FirstOrder.Language.{0, 0}}

/-- truth of `φ(v̄)` in any structure, the free variables being the values of the numerals -/
lemma inst_iff (num : ℕ → L.Term Empty) {n : ℕ} (φ : L.BoundedFormula Empty n) (v : Fin n → ℕ)
    (M : Type) [L.Structure M] :
    M ⊨ inst num φ v ↔ φ.Realize (Empty.elim : Empty → M) (fun i => (num (v i)).realize Empty.elim) := by
  unfold inst Sentence.Realize Formula.Realize
  rw [BoundedFormula.realize_subst]
  have := BoundedFormula.realize_toFormula φ (M := M)
    (Sum.elim Empty.elim fun i => (num (v i)).realize Empty.elim)
  unfold Formula.Realize at this
  convert this using 2
  · funext a
    rcases a with a | i
    · exact a.elim
    · simp only [Sum.elim_inr]; congr 1; funext x; exact x.elim
  · rfl

lemma snoc_num (num : ℕ → L.Term Empty) {n : ℕ} (v : Fin n → ℕ) (m : ℕ) (M : Type) [L.Structure M] :
    (fun i => (num ((Fin.snoc v m : Fin (n + 1) → ℕ) i)).realize (Empty.elim : Empty → M))
      = Fin.snoc (fun i => (num (v i)).realize Empty.elim) ((num m).realize Empty.elim) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

lemma proves_iff (T : L.Theory) (φ : L.Sentence) :
    T ⊨ᵇ φ ↔ ∀ M : Theory.ModelType.{0, 0, 0} T, M ⊨ φ := Theory.models_sentence_iff

lemma proves_all (num : ℕ → L.Term Empty) {T : L.Theory} {n : ℕ} {φ : L.BoundedFormula Empty (n + 1)}
    {v : Fin n → ℕ} (h : T ⊨ᵇ inst num φ.all v) (m : ℕ) : T ⊨ᵇ inst num φ (Fin.snoc v m : Fin (n + 1) → ℕ) := by
  rw [proves_iff] at h ⊢
  intro M
  have := (inst_iff num _ v M).1 (h M)
  rw [BoundedFormula.realize_all] at this
  rw [inst_iff, snoc_num]
  exact this _

lemma not_iff (num : ℕ → L.Term Empty) {n : ℕ} (φ : L.BoundedFormula Empty n) (v : Fin n → ℕ)
    (M : Type) [L.Structure M] : M ⊨ inst num φ.not v ↔ ¬ M ⊨ inst num φ v := by
  rw [inst_iff, inst_iff, BoundedFormula.realize_not]

section
variable [L.Structure ℕ] {num : ℕ → L.Term Empty} {T : L.Theory}

lemma nat_iff (hnum : ∀ n : ℕ, (num n).realize (Empty.elim : Empty → ℕ) = n) {n : ℕ}
    (φ : L.BoundedFormula Empty n) (v : Fin n → ℕ) : ℕ ⊨ inst num φ v ↔ φ.Realize (Empty.elim : Empty → ℕ) v := by
  rw [inst_iff]; simp_rw [hnum]

lemma sound_step (hnum : ∀ n : ℕ, (num n).realize (Empty.elim : Empty → ℕ) = n) :
    ∀ k : ℕ, Sound num T false k → Sound num T true (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro h n φ v hφ hT
    cases hφ with
    | up h' => cases h' with | qf h' => exact h n φ v (.qf h') hT
    | all h' =>
      rw [nat_iff hnum, BoundedFormula.realize_all]
      exact fun m => (nat_iff hnum _ _).1 (h _ _ _ h' (proves_all num hT m))
  | succ k ih =>
    intro h n φ v hφ hT
    cases hφ with
    | @up b _ _ _ _ h' =>
      cases b
      · exact h n φ v h' hT
      · exact ih (fun n φ v hφ hT => h n φ v (.up hφ) hT) n φ v h' hT
    | all h' =>
      rw [nat_iff hnum, BoundedFormula.realize_all]
      exact fun m => (nat_iff hnum _ _).1 (h _ _ _ h' (proves_all num hT m))

lemma sound_qf (hq : QFComplete num T) (hT : T.IsSatisfiable) {n : ℕ} {φ : L.BoundedFormula Empty n}
    {v : Fin n → ℕ} (hφ : φ.IsQF) (h : T ⊨ᵇ inst num φ v) : ℕ ⊨ inst num φ v := by
  by_contra hn
  have h2 := hq n φ.not v hφ.not ((not_iff num φ v ℕ).2 hn)
  obtain ⟨M⟩ := hT
  exact (not_iff num φ v M).1 ((proves_iff _ _).1 h2 M) ((proves_iff _ _).1 h M)

omit [L.Structure ℕ] in
lemma unsat_proves (hT : ¬ T.IsSatisfiable) (φ : L.Sentence) : T ⊨ᵇ φ :=
  (proves_iff _ _).2 fun M => absurd ⟨M⟩ hT

lemma con_iff (hnum : ∀ n : ℕ, (num n).realize (Empty.elim : Empty → ℕ) = n) (hq : QFComplete num T) :
    T.IsSatisfiable ↔ Sound num T true 1 := by
  constructor
  · intro hT
    refine sound_step hnum 0 fun n φ v hφ h => ?_
    cases hφ with | qf h' => exact sound_qf hq hT h' h
  · intro h
    by_contra hT
    have := h 0 ⊥ Fin.elim0 (.up (b := true) (.qf BoundedFormula.isQF_bot)) (unsat_proves hT _)
    rw [nat_iff hnum] at this
    exact this

lemma omega_sound (hnum : ∀ n : ℕ, (num n).realize (Empty.elim : Empty → ℕ) = n) (hq : QFComplete num T)
    (ho : OmegaConsistent num T) : Sound num T false 1 := by
  have hT : T.IsSatisfiable := by
    by_contra hT
    exact ho ⟨0, ⊥, Fin.elim0, unsat_proves hT _, fun m => unsat_proves hT _⟩
  intro n φ v hφ h
  cases hφ with
  | up h' => cases h' with | qf h' => exact sound_qf hq hT h' h
  | @ex _ _ ψ h' =>
    cases h' with
    | qf h' =>
      by_contra hn
      refine ho ⟨n, ψ, v, h, fun m => hq _ _ _ h'.not ((not_iff num _ _ ℕ).2 fun hm => hn ?_)⟩
      rw [nat_iff hnum] at hm ⊢
      exact BoundedFormula.realize_ex.2 ⟨m, hm⟩

end

lemma numeral_val (R : Type) [Semiring R] (n : ℕ) : (numeral n).realize (Empty.elim : Empty → R) = n := by
  induction n with
  | zero => simp only [numeral, Term.realize, Nat.cast_zero]; rfl
  | succ n ih =>
    have : (numeral (n + 1)).realize (Empty.elim : Empty → R) = (numeral n).realize (Empty.elim : Empty → R) + 1 := rfl
    rw [this, ih]; push_cast; rfl

lemma Z_iff (φ : arith.Sentence) : arith.completeTheory ℤ ⊨ᵇ φ ↔ ℤ ⊨ φ := by
  constructor
  · intro h; exact h.realize_sentence ℤ
  · intro h
    rw [proves_iff]
    intro M
    exact (realize_iff_of_model_completeTheory ℤ M φ).2 h

lemma term_cast {n : ℕ} (v : Fin n → ℕ) (t : arith.Term (Empty ⊕ Fin n)) :
    t.realize (Sum.elim (Empty.elim : Empty → ℤ) fun i => (v i : ℤ))
      = ((t.realize (Sum.elim (Empty.elim : Empty → ℕ) v) : ℕ) : ℤ) := by
  induction t with
  | var a => rcases a with a | i
             · exact a.elim
             · rfl
  | func f ts ih =>
    cases f with
    | zero => exact (Nat.cast_zero (R := ℤ)).symm
    | one => exact (Nat.cast_one (R := ℤ)).symm
    | add => exact (congrArg₂ (· + ·) (ih 0) (ih 1)).trans (Nat.cast_add _ _).symm
    | mul => exact (congrArg₂ (· * ·) (ih 0) (ih 1)).trans (Nat.cast_mul _ _).symm

lemma qf_cast {n : ℕ} (v : Fin n → ℕ) {φ : arith.BoundedFormula Empty n} (h : φ.IsQF) :
    φ.Realize (Empty.elim : Empty → ℤ) (fun i => (v i : ℤ)) ↔ φ.Realize (Empty.elim : Empty → ℕ) v := by
  induction h with
  | falsum => exact Iff.rfl
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      rw [BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual, term_cast, term_cast]
      exact Nat.cast_inj
    | rel R ts => exact nomatch R
  | imp _ _ h1 h2 => rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, h1, h2]

/-- `x + 1 = 0` -/
def succZero : arith.BoundedFormula Empty 1 :=
  Term.bdEqual (Term.func (L := arith) ArithFunc.add ![Term.var (Sum.inr 0), Term.func (L := arith) ArithFunc.one ![] ])
    (Term.func (L := arith) ArithFunc.zero ![])

lemma succZero_iff (R : Type) [Semiring R] (w : Fin 1 → R) :
    succZero.Realize (Empty.elim : Empty → R) w ↔ w 0 + 1 = 0 := by
  unfold succZero; rw [BoundedFormula.realize_bdEqual]; exact Iff.rfl

lemma succZero_qf : succZero.IsQF := .of_isAtomic (.equal _ _)

lemma Z_sigma : ¬ Sound numeral (arith.completeTheory ℤ) false 1 := by
  intro h
  have := h 0 succZero.ex Fin.elim0 (.ex (.qf succZero_qf)) ((Z_iff _).2 ?_)
  · rw [nat_iff (numeral_val ℕ), BoundedFormula.realize_ex] at this
    obtain ⟨a, ha⟩ := this
    rw [succZero_iff] at ha
    exact Nat.succ_ne_zero _ ha
  · rw [inst_iff, BoundedFormula.realize_ex]
    refine ⟨-1, ?_⟩
    rw [succZero_iff]; rfl

lemma Z_qf : QFComplete numeral (arith.completeTheory ℤ) := by
  intro n φ v hφ h
  rw [nat_iff (numeral_val ℕ)] at h
  rw [Z_iff, inst_iff]
  simp_rw [numeral_val ℤ]
  exact (qf_cast v hφ).2 h

end GentzenReflect

open GentzenReflect in
theorem OMA.solution : type_of% @OMA.S_mo_164347_c2.main := by
  have hs := Z_sigma
  refine ⟨fun L _ num T hnum => ⟨fun k => ⟨sound_step hnum k, fun h n φ v hφ hT => h n φ v (.up hφ) hT⟩,
    fun hq => ⟨con_iff hnum hq, fun ho => ?_⟩⟩, numeral_val ℕ,
    FirstOrder.Language.completeTheory.isSatisfiable _ _, Z_qf, hs, ?_, ?_⟩
  · have := omega_sound hnum hq ho
    exact ⟨this, sound_step hnum 1 this⟩
  · exact fun h => hs fun n φ v hφ hT => h n φ v (.up hφ) hT
  · exact fun h => hs (omega_sound (numeral_val ℕ) Z_qf h)

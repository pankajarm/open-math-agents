import OMAStatements.S_mo_223844
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_223844

variable {k : Type} [Field k]

theorem fr_inj_aux (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (a b : k) : a ^ p = b ^ p ↔ a = b := by
  constructor
  · intro h
    have := frobenius_inj k p
    exact this h
  · rintro rfl; rfl

theorem pow_eq_zero_aux (p : ℕ) [hp : Fact p.Prime]
    (a : k) : a ^ p = 0 ↔ a = 0 := by
  constructor
  · intro h; exact pow_eq_zero_iff (hp.out.ne_zero) |>.mp h
  · rintro rfl; exact zero_pow hp.out.ne_zero

def fmap (p n : ℕ) (z : k × k) : k × k := (z.1, z.2 ^ p - z.1 ^ n)
def gmap (p n : ℕ) (z : k × k) : k × k := (z.1 ^ p, z.1 ^ n + z.2)

theorem adm_f (p n : ℕ) [Fact p.Prime] [CharP k p] :
    admissible (k := k) p n true false (fmap p n) := by
  refine ⟨Poly.fst, Poly.sub (Poly.pow Poly.snd p) (Poly.pow Poly.fst n), ?_⟩
  intro z
  simp only [locus, fmap, if_true]
  simp [sub_eq_zero]

theorem adm_g (p n : ℕ) [Fact p.Prime] [CharP k p] :
    admissible (k := k) p n false true (gmap p n) := by
  refine ⟨Poly.pow Poly.fst p, Poly.add (Poly.pow Poly.fst n) Poly.snd, ?_⟩
  intro z
  simp only [locus, gmap]
  simp only [Bool.false_eq_true, if_true, if_false]
  rw [add_pow_char, ← pow_mul, ← pow_mul, mul_comm p n]
  constructor
  · intro h
    have : z.2 ^ p = 0 := by
      have h2 := h
      rw [add_eq_left] at h2
      exact h2
    exact (pow_eq_zero_aux p z.2).mp this
  · intro h; rw [h, zero_pow (Fact.out : p.Prime).ne_zero, add_zero]

theorem gf (p n : ℕ) [Fact p.Prime] [CharP k p] :
    gmap (k := k) p n ∘ fmap p n = fr p := by
  funext z; simp [gmap, fmap, fr]

theorem fg (p n : ℕ) [Fact p.Prime] [CharP k p] :
    fmap (k := k) p n ∘ gmap p n = fr p := by
  funext z
  simp only [Function.comp, gmap, fmap, fr]
  rw [add_pow_char, ← pow_mul, ← pow_mul, mul_comm n p]
  ring_nf

theorem adm_fr (p n : ℕ) [Fact p.Prime] [CharP k p] (i : Bool) :
    admissible (k := k) p n i i (fr p) := by
  refine ⟨Poly.pow Poly.fst p, Poly.pow Poly.snd p, ?_⟩
  intro z
  cases i
  · simp only [locus, fr, Bool.false_eq_true, if_false]
    exact pow_eq_zero_aux p z.2
  · simp only [locus, fr, if_true]
    rw [← pow_mul z.1 p n, mul_comm p n, pow_mul]
    exact fr_inj_aux p _ _

theorem pull_congr {k K : Type} [Field k] [Field K] {p n : ℕ}
    {V : Bool → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (T : Theory k K p n V) {i j : Bool} {f f' : k × k → k × k} (h : f = f')
    (a : admissible p n i j f) (a' : admissible p n i j f') :
    T.pull a = T.pull a' := by
  subst h; rfl

theorem bij_aux {k K : Type} [Field k] [Field K] (p n : ℕ) [Fact p.Prime] [CharP k p]
    (V : Bool → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (T : Theory k K p n V) :
    Function.Bijective (T.pull (adm_f (k := k) p n)) := by
  have c1 : admissible (k := k) p n true true (gmap p n ∘ fmap p n) := by
    rw [gf]; exact adm_fr p n true
  have c2 : admissible (k := k) p n false false (fmap p n ∘ gmap p n) := by
    rw [fg]; exact adm_fr p n false
  have e1 : ∀ v, T.pull (adm_f p n) (T.pull (adm_g p n) v) = T.pull (adm_fr p n true) v := by
    intro v
    rw [T.comp (adm_f p n) (adm_g p n) c1 v, pull_congr T (gf p n) c1 (adm_fr p n true)]
  have e2 : ∀ v, T.pull (adm_g p n) (T.pull (adm_f p n) v) = T.pull (adm_fr p n false) v := by
    intro v
    rw [T.comp (adm_g p n) (adm_f p n) c2 v, pull_congr T (fg p n) c2 (adm_fr p n false)]
  have b1 := T.frobenius (adm_fr (k := k) p n true)
  have b2 := T.frobenius (adm_fr (k := k) p n false)
  constructor
  · intro x y hxy
    apply b2.1
    rw [← e2, ← e2, hxy]
  · intro w
    obtain ⟨v, hv⟩ := b1.2 w
    exact ⟨T.pull (adm_g p n) v, by rw [e1, hv]⟩

theorem solution' : ∀ (k K : Type) [Field k] [Field K] (p n : ℕ) [Fact p.Prime] [CharP k p]
    (A B : Bool → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)],
    Theory k K p n A → Theory k K p n B →
    Nonempty (A false ≃ₗ[K] B false) → Nonempty (A true ≃ₗ[K] B true) := by
  intro k K _ _ p n _ _ A B _ _ _ _ TA TB ⟨e⟩
  let eA := LinearEquiv.ofBijective _ (bij_aux (k := k) p n A TA)
  let eB := LinearEquiv.ofBijective _ (bij_aux (k := k) p n B TB)
  exact ⟨(eA.symm.trans e).trans eB⟩

end OMA.S_mo_223844

theorem OMA.solution : type_of% @OMA.S_mo_223844.main := OMA.S_mo_223844.solution'

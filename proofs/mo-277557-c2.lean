import OMAStatements.S_mo_277557_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open OMA.S_mo_277557_c2

private theorem low {d f} (h : form d f) (hd : d < 0) (x : Point) : f x = 0 := by
  induction h with
  | zero => rfl
  | term => omega
  | add _ _ ih jh => simp [ih hd,jh hd]

private theorem high (m : ℕ) (x : Point) (hx : x ≠ 0) :
    ∃ f, form m f ∧ f x ≠ 0 := by
  by_cases a : x 0 = 0
  · by_cases b : x 1 = 0
    · have c : x 2 ≠ 0 := by
        intro c
        apply hx
        funext i
        fin_cases i <;> assumption
      have h := form.term 0 0 m 1
      simp only [Nat.cast_zero,zero_add] at h
      exact ⟨_,h,by simpa using pow_ne_zero m c⟩
    have h := form.term 0 m 0 1
    simp only [Nat.cast_zero,zero_add,add_zero] at h
    exact ⟨_,h,by simpa using pow_ne_zero m b⟩
  have h := form.term m 0 0 1
  simp only [Nat.cast_zero,add_zero] at h
  exact ⟨_,h,by simpa using pow_ne_zero m a⟩

theorem OMA.solution : type_of% @OMA.S_mo_277557_c2.main := by
  intro B _ d X K hx flat adj
  have criterion (b : B) (m : ℕ) (hm : 0 < m) : free (X b) (K b m) ↔ 3 ≤ d b := by
    constructor
    · intro gen
      by_contra! hs
      obtain ⟨x,mem⟩ := (hx b).1
      obtain ⟨s,hs',nz⟩ := gen x mem
      obtain ⟨f,hf,e⟩ := (adj b m s).mp hs'
      exact nz ((e x mem).trans (low hf (mul_neg_of_pos_of_neg (by omega) (by omega)) x))
    intro hd x mem
    have e : 0 ≤ (m : ℤ) * (d b-3) := mul_nonneg (by omega) (by omega)
    obtain ⟨f,hf,nz⟩ := high ((m : ℤ)*(d b-3)).toNat x (by
      intro eq
      exact (hx b).2 (eq ▸ mem))
    rw [Int.toNat_of_nonneg e] at hf
    exact ⟨f,(adj b m f).mpr ⟨f,hf,fun _ _ => rfl⟩,nz⟩
  refine ⟨criterion,?_⟩
  have same (b : B) : ∃ U : Set B, b ∈ U ∧ IsOpen U ∧ ∀ c ∈ U, d c = d b := by
    obtain ⟨U,hb,hU,n,h⟩ := flat b
    refine ⟨U,hb,hU,?_⟩
    intro c hc
    unfold HP at h
    linarith [h c hc n le_rfl,h c hc (n+1) (by omega)]
  have setEq : {b | ∃ m > 0, free (X b) (K b m)} = {b | 3 ≤ d b} := by
    ext b
    exact ⟨fun ⟨m,hm,e⟩ => (criterion b m hm).mp e,
      fun e => ⟨1,by decide,(criterion b 1 (by decide)).mpr e⟩⟩
  rw [setEq]
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro b hb
    obtain ⟨U,hb',hU,h⟩ := same b
    refine ⟨U,?_,hU,hb'⟩
    intro c hc
    change ¬ 3 ≤ d c
    rw [h c hc]
    exact hb
  apply isOpen_iff_forall_mem_open.mpr
  intro b hb
  obtain ⟨U,hb',hU,h⟩ := same b
  refine ⟨U,?_,hU,hb'⟩
  intro c hc
  change 3 ≤ d c
  rw [h c hc]
  exact hb

import OMAStatements.S_mo_356622_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_356622_c2

private theorem commutant {K : Type} [Field K] (T : K × K → K × K) :
    equivariant T ↔ ∃ a b : K, T = act a b := by
  constructor
  · rintro ⟨ha,hs,ht⟩
    refine ⟨(T (1,0)).1,(T (1,0)).2,?_⟩
    funext x
    have e : x = (x.1 * 1, x.1 * 0) + (x.2 * 0, x.2 * 1) := by simp
    calc
      T x = T ((x.1 * 1, x.1 * 0) + (x.2 * 0, x.2 * 1)) := congrArg T e
      _ = _ := by
        rw [ha, hs x.1 (1,0), hs x.2 (0,1), show T (0,1) = shift (T (1,0)) from ht (1,0)]
        apply Prod.ext <;> simp [act,shift,mul_comm]
  · rintro ⟨a,b,rfl⟩
    refine ⟨?_,?_,?_⟩
    · intro x y; apply Prod.ext <;> simp [act] <;> ring
    · intro c x; apply Prod.ext <;> simp [act] <;> ring
    · intro x; apply Prod.ext <;> simp [act,shift] <;> ring

private theorem divisors (K : Type) [Field K] :
    ∃ S T : K × K → K × K, equivariant S ∧ equivariant T ∧
      S ≠ 0 ∧ T ≠ 0 ∧ S ∘ T = 0 := by
  refine ⟨act 1 1,act 1 (-1),(commutant _).mpr ⟨_,_,rfl⟩,(commutant _).mpr ⟨_,_,rfl⟩,?_,?_,?_⟩
  · intro h; have := congrArg Prod.fst (congrFun h (1,0)); simp [act] at this
  · intro h; have := congrArg Prod.fst (congrFun h (1,0)); simp [act] at this
  · funext x; apply Prod.ext <;> simp [act] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_356622_c2.main := by
  intro K _ h
  refine ⟨commutant, ⟨?_,?_⟩, ?_, ?_, divisors K, ?_⟩
  · intro x y e
    have u := congrArg Prod.fst e
    have v := congrArg Prod.snd e
    simp only [spectrumPair] at u v
    apply Prod.ext
    · apply mul_left_cancel₀ h
      calc
        2 * x.1 = (x.1+x.2)+(x.1-x.2) := by ring
        _ = 2 * y.1 := by rw [u,v]; ring
    · apply mul_left_cancel₀ h
      calc
        2 * x.2 = (x.1+x.2)-(x.1-x.2) := by ring
        _ = 2 * y.2 := by rw [u,v]; ring
  · intro v
    refine ⟨((v.1 + v.2)/2, (v.1 - v.2)/2), ?_⟩
    apply Prod.ext <;> simp only [spectrumPair]
    · rw [← add_div, div_eq_iff h]; ring
    · rw [← sub_div, div_eq_iff h]; ring
  · intro a b
    constructor <;> apply Prod.ext <;> simp [act] <;> ring
  · constructor <;> apply Prod.ext <;> simp [act] <;> ring
  · rintro ⟨φ,hi,ha,hm⟩
    obtain ⟨S,T,hS,hT,hs,ht,e⟩ := divisors K
    have hz : equivariant (0 : K × K → K × K) := by
      apply (commutant _).mpr
      exact ⟨0,0, by funext v; apply Prod.ext <;> simp [act]⟩
    have z := ha 0 0 hz hz
    rw [zero_add] at z
    have z' : φ 0 = 0 := add_left_cancel (z.symm.trans (add_zero _).symm)
    have en := hm S T hS hT
    rw [e,z'] at en
    rcases mul_eq_zero.mp en.symm with a|b
    · exact hs (hi S 0 hS hz (a.trans z'.symm))
    · exact ht (hi T 0 hT hz (b.trans z'.symm))

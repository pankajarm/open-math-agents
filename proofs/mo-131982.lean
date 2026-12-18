import OMAStatements.S_mo_131982
import Mathlib.Tactic.SplitIfs

theorem OMA.solution : type_of% @OMA.S_mo_131982.main := by
  intro K _ D hD0 hDadd hDD n a b
  have hDsub : ∀ x y, D (x - y) = D x - D y := by
    intro x y
    have h := hDadd (x - y) y
    have e : x - y + y = x := by grind
    rw [e] at h
    grind
  have htot : ∀ (c : Nat → K) (i : Nat),
      OMA.S_mo_131982.total c (i+1) = OMA.S_mo_131982.total c i + c i := fun _ _ => rfl
  have htot0 : ∀ (c : Nat → K), OMA.S_mo_131982.total c 0 = 0 := fun _ => rfl
  have hkey : ∀ i, i ≤ n → D (OMA.S_mo_131982.total b i) +
      OMA.S_mo_131982.total (OMA.S_mo_131982.dEdge D n a b) i = a i - a 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [htot0, htot0, hD0]
      grind
    | succ i ih =>
      intro hi
      have hin : i ≠ n := by omega
      have h1 := ih (by omega)
      have e2 : OMA.S_mo_131982.dEdge D n a b i = a (i+1) - a i - D (b i) := by
        simp only [OMA.S_mo_131982.dEdge, OMA.S_mo_131982.edge, if_neg hin]
      rw [htot, htot, hDadd, e2]
      grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [OMA.S_mo_131982.dEdge, OMA.S_mo_131982.edge]
    split_ifs <;> simp only [hDsub, hDD] <;> grind
  · intro c
    have hz : ∀ i, i ≤ n → OMA.S_mo_131982.total (OMA.S_mo_131982.incl n c) i = 0 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [htot, ih (by omega)]
        simp only [OMA.S_mo_131982.incl, if_neg (show i ≠ n by omega)]
        grind
    rw [htot, hz n (Nat.le_refl n)]
    simp only [OMA.S_mo_131982.incl, ↓reduceIte]
    grind
  · have h1 := hkey n (Nat.le_refl n)
    have e2 : OMA.S_mo_131982.dEdge D n a b n = a 0 - a n - D (b n) := by
      simp only [OMA.S_mo_131982.dEdge, OMA.S_mo_131982.edge, ↓reduceIte]
    rw [htot, htot, e2, hDadd]
    grind
  · intro x c i
    simp only [OMA.S_mo_131982.dEdge, OMA.S_mo_131982.edge, OMA.S_mo_131982.incl]
    split_ifs
    · grind
    · rw [hD0]
      grind
  · intro i hi
    refine ⟨hkey i hi, ?_⟩
    simp only [OMA.S_mo_131982.edge, OMA.S_mo_131982.incl]
    split_ifs with h
    · subst h
      rw [htot, htot0]
      grind
    · rw [htot]
      grind
  · intro A d f g
    simp only [Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨fun x => (h x).1, fun x => by have := (h x).2; grind⟩
    · rintro ⟨h1, h2⟩ x
      exact ⟨h1 x, by have := h2 x; grind⟩

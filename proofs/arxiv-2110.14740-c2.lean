import OMAStatements.S_arxiv_2110_14740_c2
import Mathlib

namespace OMAProof.S_arxiv_2110_14740_c2

open OMA.S_arxiv_2110_14740_c2

open MvPolynomial

theorem seed_ext {K : Type*} {S T : Seed K} (h1 : S.x = T.x) (h2 : S.B = T.B) (h3 : S.C = T.C) : S = T := by
  cases S; cases T; simp_all

def mn : Fin 6 → Fin 3 → Fin 4 := ![![2,2,1], ![0,3,0], ![2,1,2], ![3,0,0], ![1,2,2], ![0,0,3]]
def md : Fin 6 → Fin 3 → Fin 4 := ![![2,1,0], ![0,2,3], ![1,0,2], ![2,3,0], ![0,2,1], ![3,0,2]]
def mx : Fin 6 → Fin 3 → Fin 4 := ![![1,0,0], ![3,2,2], ![0,0,1], ![2,2,3], ![0,1,0], ![2,3,2]]
def jb : Fin 6 → Fin 6 := ![5,2,1,4,3,0]
def ja : Fin 6 → Fin 6 := ![1,0,3,2,5,4]

theorem states (i : Fin 6) (s : Fin 3 → Fin 4) : IsState i s ↔ s = mn i ∨ s = md i ∨ s = mx i := by
  revert i s; decide +kernel

instance (j : Fin 6) (s t : Fin 3 → Fin 4) : Decidable (Step j s t) := by
  unfold Step; infer_instance

def ht (i : Fin 6) (s : Fin 3 → Fin 4) : Fin 6 → ℕ :=
  if s = mn i then 0 else if s = md i then Pi.single (jb i) 1 else Pi.single (jb i) 1 + Pi.single (ja i) 1

theorem ht_dim (i : Fin 6) : IsDim i (ht i) := by
  constructor
  · have h1 : ∀ i, Step (jb i) (mn i) (md i) := by decide +kernel
    have h2 : ∀ i, Step (ja i) (md i) (mx i) := by decide +kernel
    refine ⟨mn i, (states i _).2 (Or.inl rfl), by simp [ht], ?_⟩
    intro s hs
    have e1 : Relation.ReflTransGen (fun a b => IsState i b ∧ ∃ j, Step j a b) (mn i) (md i) :=
      Relation.ReflTransGen.single ⟨(states i _).2 (Or.inr (Or.inl rfl)), _, h1 i⟩
    rcases (states i s).1 hs with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact e1
    · exact e1.tail ⟨hs, _, h2 i⟩
  · intro s t j hs ht'
    have key : ∀ (i j : Fin 6), ∀ s ∈ [mn i, md i, mx i], ∀ t ∈ [mn i, md i, mx i],
        Step j s t → ht i t = ht i s + Pi.single j 1 := by decide +kernel
    exact key i j s (by simpa using (states i s).1 hs) t (by simpa using (states i t).1 ht')

theorem sum_eq {K : Type*} [Field K] (i : Fin 6) (y : Fin 6 → K) :
    stateSum i (ht i) y = 1 + y (jb i) + y (jb i) * y (ja i) := by
  have hf : Finset.univ.filter (IsState i) = {mn i, md i, mx i} := by
    ext s; simp [states]
  have d1 : ∀ i, mn i ≠ md i := by decide
  have d2 : ∀ i, mn i ≠ mx i := by decide
  have d3 : ∀ i, md i ≠ mx i := by decide
  have hp : ∀ k : Fin 6, ∏ j, y j ^ (Pi.single k 1 : Fin 6 → ℕ) j = y k := by
    intro k
    rw [Finset.prod_eq_single k] <;> simp +contextual [Pi.single_apply]
  unfold stateSum
  rw [hf, Finset.sum_insert (by simp [d1, d2]), Finset.sum_insert (by simp [d3]), Finset.sum_singleton]
  simp only [ht, if_true, if_neg (d1 i).symm, if_neg (d2 i).symm, if_neg (d3 i).symm, Pi.add_apply, pow_add,
    Finset.prod_mul_distrib, hp]
  simp [add_assoc]

theorem B₀_eq : B₀ = ![![0, 0, -1, 0, 1, 0], ![0, 0, 0, 1, 0, -1], ![1, 0, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 1], ![-1, 0, 1, 0, 0, 0], ![0, 1, 0, -1, 0, 0]] := by decide +kernel

theorem C₀_eq : (fun i j : Fin 6 => if i = j then (1:ℤ) else 0) = ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]] := by decide +kernel

theorem st0 {K : Type*} [Field K] (x y : Fin 6 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (h2 : x 2 ≠ 0) (h3 : x 3 ≠ 0) (h4 : x 4 ≠ 0) (h5 : x 5 ≠ 0) (h6 : x 2 * y 0 + x 4 ≠ 0) (h7 : x 1 * y 3 + x 5 ≠ 0) :
    mutate y ⟨![x 0, x 1, x 2, x 3, x 4, x 5], ![![0, 0, -1, 0, 1, 0], ![0, 0, 0, 1, 0, -1], ![1, 0, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 1], ![-1, 0, 1, 0, 0, 0], ![0, 1, 0, -1, 0, 0]], ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]⟩ 0 =
    ⟨![((x 2*y 0 + x 4)/x 0), x 1, x 2, x 3, x 4, x 5], ![![0, 0, 1, 0, -1, 0], ![0, 0, 0, 1, 0, -1], ![-1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, -1, 0, 0]], ![![-1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]⟩ := by
  refine seed_ext ?_ (by simp only [mutate]; decide +kernel) (by simp only [mutate]; decide +kernel)
  funext i
  fin_cases i <;> simp [mutate, Function.update, Fin.prod_univ_six]
  all_goals (field_simp; try ring)

theorem st1 {K : Type*} [Field K] (x y : Fin 6 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (h2 : x 2 ≠ 0) (h3 : x 3 ≠ 0) (h4 : x 4 ≠ 0) (h5 : x 5 ≠ 0) (h6 : x 2 * y 0 + x 4 ≠ 0) (h7 : x 1 * y 3 + x 5 ≠ 0) :
    mutate y ⟨![((x 2*y 0 + x 4)/x 0), x 1, x 2, x 3, x 4, x 5], ![![0, 0, 1, 0, -1, 0], ![0, 0, 0, 1, 0, -1], ![-1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0], ![0, 1, 0, -1, 0, 0]], ![![-1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]⟩ 4 =
    ⟨![((x 2*y 0 + x 4)/x 0), x 1, x 2, x 3, ((x 0*y 0*y 4 + x 2*y 0 + x 4)/(x 0*x 4)), x 5], ![![0, 0, 1, 0, 1, 0], ![0, 0, 0, 1, 0, -1], ![-1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![-1, 0, 0, 0, 0, 0], ![0, 1, 0, -1, 0, 0]], ![![0, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1]]⟩ := by
  refine seed_ext ?_ (by simp only [mutate]; decide +kernel) (by simp only [mutate]; decide +kernel)
  funext i
  fin_cases i <;> simp [mutate, Function.update, Fin.prod_univ_six]
  all_goals (field_simp; try ring)

theorem st2 {K : Type*} [Field K] (x y : Fin 6 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (h2 : x 2 ≠ 0) (h3 : x 3 ≠ 0) (h4 : x 4 ≠ 0) (h5 : x 5 ≠ 0) (h6 : x 2 * y 0 + x 4 ≠ 0) (h7 : x 1 * y 3 + x 5 ≠ 0) :
    mutate y ⟨![((x 2*y 0 + x 4)/x 0), x 1, x 2, x 3, ((x 0*y 0*y 4 + x 2*y 0 + x 4)/(x 0*x 4)), x 5], ![![0, 0, 1, 0, 1, 0], ![0, 0, 0, 1, 0, -1], ![-1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![-1, 0, 0, 0, 0, 0], ![0, 1, 0, -1, 0, 0]], ![![0, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1]]⟩ 2 =
    ⟨![((x 2*y 0 + x 4)/x 0), x 1, ((x 0 + x 2*y 0*y 2 + x 4*y 2)/(x 0*x 2)), x 3, ((x 0*y 0*y 4 + x 2*y 0 + x 4)/(x 0*x 4)), x 5], ![![0, 0, -1, 0, 1, 0], ![0, 0, 0, 1, 0, -1], ![1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![-1, 0, 0, 0, 0, 0], ![0, 1, 0, -1, 0, 0]], ![![0, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1]]⟩ := by
  refine seed_ext ?_ (by simp only [mutate]; decide +kernel) (by simp only [mutate]; decide +kernel)
  funext i
  fin_cases i <;> simp [mutate, Function.update, Fin.prod_univ_six]
  all_goals (field_simp; try ring)

theorem st3 {K : Type*} [Field K] (x y : Fin 6 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (h2 : x 2 ≠ 0) (h3 : x 3 ≠ 0) (h4 : x 4 ≠ 0) (h5 : x 5 ≠ 0) (h6 : x 2 * y 0 + x 4 ≠ 0) (h7 : x 1 * y 3 + x 5 ≠ 0) :
    mutate y ⟨![((x 2*y 0 + x 4)/x 0), x 1, ((x 0 + x 2*y 0*y 2 + x 4*y 2)/(x 0*x 2)), x 3, ((x 0*y 0*y 4 + x 2*y 0 + x 4)/(x 0*x 4)), x 5], ![![0, 0, -1, 0, 1, 0], ![0, 0, 0, 1, 0, -1], ![1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 1], ![-1, 0, 0, 0, 0, 0], ![0, 1, 0, -1, 0, 0]], ![![0, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1]]⟩ 0 =
    ⟨![((x 0*y 4 + x 2 + x 4*y 2*y 4)/(x 2*x 4)), x 1, ((x 0 + x 2*y 0*y 2 + x 4*y 2)/(x 0*x 2)), x 3, ((x 0*y 0*y 4 + x 2*y 0 + x 4)/(x 0*x 4)), x 5], ![![0, 0, 1, 0, -1, 0], ![0, 0, 0, 1, 0, -1], ![-1, 0, 0, 0, 1, 0], ![0, -1, 0, 0, 0, 1], ![1, 0, -1, 0, 0, 0], ![0, 1, 0, -1, 0, 0]], ![![0, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1]]⟩ := by
  refine seed_ext ?_ (by simp only [mutate]; decide +kernel) (by simp only [mutate]; decide +kernel)
  funext i
  fin_cases i <;> simp [mutate, Function.update, Fin.prod_univ_six]
  all_goals (field_simp; try ring)

theorem st4 {K : Type*} [Field K] (x y : Fin 6 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (h2 : x 2 ≠ 0) (h3 : x 3 ≠ 0) (h4 : x 4 ≠ 0) (h5 : x 5 ≠ 0) (h6 : x 2 * y 0 + x 4 ≠ 0) (h7 : x 1 * y 3 + x 5 ≠ 0) :
    mutate y ⟨![((x 0*y 4 + x 2 + x 4*y 2*y 4)/(x 2*x 4)), x 1, ((x 0 + x 2*y 0*y 2 + x 4*y 2)/(x 0*x 2)), x 3, ((x 0*y 0*y 4 + x 2*y 0 + x 4)/(x 0*x 4)), x 5], ![![0, 0, 1, 0, -1, 0], ![0, 0, 0, 1, 0, -1], ![-1, 0, 0, 0, 1, 0], ![0, -1, 0, 0, 0, 1], ![1, 0, -1, 0, 0, 0], ![0, 1, 0, -1, 0, 0]], ![![0, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1]]⟩ 3 =
    ⟨![((x 0*y 4 + x 2 + x 4*y 2*y 4)/(x 2*x 4)), x 1, ((x 0 + x 2*y 0*y 2 + x 4*y 2)/(x 0*x 2)), ((x 1*y 3 + x 5)/x 3), ((x 0*y 0*y 4 + x 2*y 0 + x 4)/(x 0*x 4)), x 5], ![![0, 0, 1, 0, -1, 0], ![0, 0, 0, -1, 0, 0], ![-1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, -1], ![1, 0, -1, 0, 0, 0], ![0, 0, 0, 1, 0, 0]], ![![0, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 0, 0, -1, 0, 1], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1]]⟩ := by
  refine seed_ext ?_ (by simp only [mutate]; decide +kernel) (by simp only [mutate]; decide +kernel)
  funext i
  fin_cases i <;> simp [mutate, Function.update, Fin.prod_univ_six]
  all_goals (field_simp; try ring)

theorem st5 {K : Type*} [Field K] (x y : Fin 6 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (h2 : x 2 ≠ 0) (h3 : x 3 ≠ 0) (h4 : x 4 ≠ 0) (h5 : x 5 ≠ 0) (h6 : x 2 * y 0 + x 4 ≠ 0) (h7 : x 1 * y 3 + x 5 ≠ 0) :
    mutate y ⟨![((x 0*y 4 + x 2 + x 4*y 2*y 4)/(x 2*x 4)), x 1, ((x 0 + x 2*y 0*y 2 + x 4*y 2)/(x 0*x 2)), ((x 1*y 3 + x 5)/x 3), ((x 0*y 0*y 4 + x 2*y 0 + x 4)/(x 0*x 4)), x 5], ![![0, 0, 1, 0, -1, 0], ![0, 0, 0, -1, 0, 0], ![-1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, -1], ![1, 0, -1, 0, 0, 0], ![0, 0, 0, 1, 0, 0]], ![![0, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 0, 0, -1, 0, 1], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1]]⟩ 5 =
    ⟨![((x 0*y 4 + x 2 + x 4*y 2*y 4)/(x 2*x 4)), x 1, ((x 0 + x 2*y 0*y 2 + x 4*y 2)/(x 0*x 2)), ((x 1*y 3 + x 5)/x 3), ((x 0*y 0*y 4 + x 2*y 0 + x 4)/(x 0*x 4)), ((x 1*y 3 + x 3*y 3*y 5 + x 5)/(x 3*x 5))], ![![0, 0, 1, 0, -1, 0], ![0, 0, 0, -1, 0, 0], ![-1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1], ![1, 0, -1, 0, 0, 0], ![0, 0, 0, -1, 0, 0]], ![![0, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, -1]]⟩ := by
  refine seed_ext ?_ (by simp only [mutate]; decide +kernel) (by simp only [mutate]; decide +kernel)
  funext i
  fin_cases i <;> simp [mutate, Function.update, Fin.prod_univ_six]
  all_goals (field_simp; try ring)

theorem st6 {K : Type*} [Field K] (x y : Fin 6 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (h2 : x 2 ≠ 0) (h3 : x 3 ≠ 0) (h4 : x 4 ≠ 0) (h5 : x 5 ≠ 0) (h6 : x 2 * y 0 + x 4 ≠ 0) (h7 : x 1 * y 3 + x 5 ≠ 0) :
    mutate y ⟨![((x 0*y 4 + x 2 + x 4*y 2*y 4)/(x 2*x 4)), x 1, ((x 0 + x 2*y 0*y 2 + x 4*y 2)/(x 0*x 2)), ((x 1*y 3 + x 5)/x 3), ((x 0*y 0*y 4 + x 2*y 0 + x 4)/(x 0*x 4)), ((x 1*y 3 + x 3*y 3*y 5 + x 5)/(x 3*x 5))], ![![0, 0, 1, 0, -1, 0], ![0, 0, 0, -1, 0, 0], ![-1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1], ![1, 0, -1, 0, 0, 0], ![0, 0, 0, -1, 0, 0]], ![![0, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, -1]]⟩ 1 =
    ⟨![((x 0*y 4 + x 2 + x 4*y 2*y 4)/(x 2*x 4)), ((x 1*y 1*y 3 + x 3 + x 5*y 1)/(x 1*x 3)), ((x 0 + x 2*y 0*y 2 + x 4*y 2)/(x 0*x 2)), ((x 1*y 3 + x 5)/x 3), ((x 0*y 0*y 4 + x 2*y 0 + x 4)/(x 0*x 4)), ((x 1*y 3 + x 3*y 3*y 5 + x 5)/(x 3*x 5))], ![![0, 0, 1, 0, -1, 0], ![0, 0, 0, 1, 0, 0], ![-1, 0, 0, 0, 1, 0], ![0, -1, 0, 0, 0, 1], ![1, 0, -1, 0, 0, 0], ![0, 0, 0, -1, 0, 0]], ![![0, 0, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, -1]]⟩ := by
  refine seed_ext ?_ (by simp only [mutate]; decide +kernel) (by simp only [mutate]; decide +kernel)
  funext i
  fin_cases i <;> simp [mutate, Function.update, Fin.prod_univ_six]
  all_goals (field_simp; try ring)

theorem st7 {K : Type*} [Field K] (x y : Fin 6 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (h2 : x 2 ≠ 0) (h3 : x 3 ≠ 0) (h4 : x 4 ≠ 0) (h5 : x 5 ≠ 0) (h6 : x 2 * y 0 + x 4 ≠ 0) (h7 : x 1 * y 3 + x 5 ≠ 0) :
    mutate y ⟨![((x 0*y 4 + x 2 + x 4*y 2*y 4)/(x 2*x 4)), ((x 1*y 1*y 3 + x 3 + x 5*y 1)/(x 1*x 3)), ((x 0 + x 2*y 0*y 2 + x 4*y 2)/(x 0*x 2)), ((x 1*y 3 + x 5)/x 3), ((x 0*y 0*y 4 + x 2*y 0 + x 4)/(x 0*x 4)), ((x 1*y 3 + x 3*y 3*y 5 + x 5)/(x 3*x 5))], ![![0, 0, 1, 0, -1, 0], ![0, 0, 0, 1, 0, 0], ![-1, 0, 0, 0, 1, 0], ![0, -1, 0, 0, 0, 1], ![1, 0, -1, 0, 0, 0], ![0, 0, 0, -1, 0, 0]], ![![0, 0, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, -1]]⟩ 3 =
    ⟨![((x 0*y 4 + x 2 + x 4*y 2*y 4)/(x 2*x 4)), ((x 1*y 1*y 3 + x 3 + x 5*y 1)/(x 1*x 3)), ((x 0 + x 2*y 0*y 2 + x 4*y 2)/(x 0*x 2)), ((x 1 + x 3*y 5 + x 5*y 1*y 5)/(x 1*x 5)), ((x 0*y 0*y 4 + x 2*y 0 + x 4)/(x 0*x 4)), ((x 1*y 3 + x 3*y 3*y 5 + x 5)/(x 3*x 5))], ![![0, 0, 1, 0, -1, 0], ![0, 0, 0, -1, 0, 1], ![-1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, -1], ![1, 0, -1, 0, 0, 0], ![0, -1, 0, 1, 0, 0]], ![![0, 0, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0]]⟩ := by
  refine seed_ext ?_ (by simp only [mutate]; decide +kernel) (by simp only [mutate]; decide +kernel)
  funext i
  fin_cases i <;> simp [mutate, Function.update, Fin.prod_univ_six]
  all_goals (field_simp; try ring)

theorem run {K : Type*} [Field K] (x y : Fin 6 → K) (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (h2 : x 2 ≠ 0) (h3 : x 3 ≠ 0) (h4 : x 4 ≠ 0) (h5 : x 5 ≠ 0) (h6 : x 2 * y 0 + x 4 ≠ 0) (h7 : x 1 * y 3 + x 5 ≠ 0) :
    [0, 4, 2, 0, 3, 5, 1, 3].foldl (mutate y) (init x) =
    ⟨![((x 0*y 4 + x 2 + x 4*y 2*y 4)/(x 2*x 4)), ((x 1*y 1*y 3 + x 3 + x 5*y 1)/(x 1*x 3)), ((x 0 + x 2*y 0*y 2 + x 4*y 2)/(x 0*x 2)), ((x 1 + x 3*y 5 + x 5*y 1*y 5)/(x 1*x 5)), ((x 0*y 0*y 4 + x 2*y 0 + x 4)/(x 0*x 4)), ((x 1*y 3 + x 3*y 3*y 5 + x 5)/(x 3*x 5))], ![![0, 0, 1, 0, -1, 0], ![0, 0, 0, -1, 0, 1], ![-1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, -1], ![1, 0, -1, 0, 0, 0], ![0, -1, 0, 1, 0, 0]], ![![0, 0, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0]]⟩ := by
  have e : init x = ⟨![x 0, x 1, x 2, x 3, x 4, x 5], ![![0, 0, -1, 0, 1, 0], ![0, 0, 0, 1, 0, -1], ![1, 0, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 1], ![-1, 0, 1, 0, 0, 0], ![0, 1, 0, -1, 0, 0]], ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]⟩ := by
    unfold init; rw [C₀_eq, B₀_eq]; congr 1; funext i; fin_cases i <;> rfl
  rw [e]
  simp only [List.foldl]
  rw [st0 x y h0 h1 h2 h3 h4 h5 h6 h7, st1 x y h0 h1 h2 h3 h4 h5 h6 h7, st2 x y h0 h1 h2 h3 h4 h5 h6 h7, st3 x y h0 h1 h2 h3 h4 h5 h6 h7, st4 x y h0 h1 h2 h3 h4 h5 h6 h7, st5 x y h0 h1 h2 h3 h4 h5 h6 h7, st6 x y h0 h1 h2 h3 h4 h5 h6 h7, st7 x y h0 h1 h2 h3 h4 h5 h6 h7]

theorem st_ne (i : Fin 6) (j : Fin 6) (s : Fin 3 → Fin 4) : ¬ Step j s (mn i) := by
  revert i j s; decide +kernel

theorem dim_unique (i : Fin 6) (h : (Fin 3 → Fin 4) → Fin 6 → ℕ) (hh : IsDim i h) (s : Fin 3 → Fin 4)
    (hs : IsState i s) : h s = ht i s := by
  obtain ⟨⟨s₀, h0, hz, hr⟩, hst⟩ := hh
  have m0 : IsState i (mn i) := (states i _).2 (Or.inl rfl)
  have m1 : IsState i (md i) := (states i _).2 (Or.inr (Or.inl rfl))
  have m2 : IsState i (mx i) := (states i _).2 (Or.inr (Or.inr rfl))
  have e : s₀ = mn i := by
    rcases Relation.ReflTransGen.cases_tail (hr _ m0) with h1 | ⟨b, _, _, j, hj⟩
    · exact h1.symm
    · exact absurd hj (st_ne i j b)
  subst e
  have h1 : ∀ i, Step (jb i) (mn i) (md i) := by decide +kernel
  have h2 : ∀ i, Step (ja i) (md i) (mx i) := by decide +kernel
  have d1 : ∀ i, mn i ≠ md i := by decide
  have d2 : ∀ i, mn i ≠ mx i := by decide
  have d3 : ∀ i, md i ≠ mx i := by decide
  have a1 := hst _ _ _ m0 m1 (h1 i)
  have a2 := hst _ _ _ m1 m2 (h2 i)
  rcases (states i s).1 hs with rfl | rfl | rfl
  · simp [ht, hz]
  · simp [ht, a1, hz, (d1 i).symm]
  · simp [ht, a2, a1, hz, (d2 i).symm, (d3 i).symm]

theorem sum_eq' {K : Type*} [Field K] (i : Fin 6) (h : (Fin 3 → Fin 4) → Fin 6 → ℕ) (hh : IsDim i h)
    (y : Fin 6 → K) : stateSum i h y = 1 + y (jb i) + y (jb i) * y (ja i) := by
  rw [← sum_eq]
  unfold stateSum
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [dim_unique i h hh s (Finset.mem_filter.1 hs).2]

theorem ne_of_eval (p : MvPolynomial (Fin 6) ℚ) (h : MvPolynomial.eval (fun _ => 1) p ≠ 0) :
    algebraMap (MvPolynomial (Fin 6) ℚ) RF p ≠ 0 := by
  intro e
  have : p = 0 := (IsFractionRing.injective (MvPolynomial (Fin 6) ℚ) RF) (by rw [e, map_zero])
  exact h (by rw [this, map_zero])

theorem v_ne (i : Fin 6) : v i ≠ 0 := ne_of_eval _ (by simp)
theorem v2_ne (i j : Fin 6) : v i + v j ≠ 0 := by
  have := ne_of_eval (X i + X j) (by simp)
  rwa [map_add] at this
theorem v3_ne (i j k : Fin 6) : v i + v j + v k ≠ 0 := by
  have := ne_of_eval (X i + X j + X k) (by simp; norm_num)
  rwa [map_add, map_add] at this
theorem v1_ne (i : Fin 6) : v i + 1 ≠ 0 := by
  have := ne_of_eval (X i + 1) (by simp)
  rwa [map_add, map_one] at this

/-- the new cluster -/
noncomputable def w : Fin 6 → RF := ![(v 0 + v 2 + v 4) / (v 2 * v 4), (v 1 + v 3 + v 5) / (v 1 * v 3),
  (v 0 + v 2 + v 4) / (v 0 * v 2), (v 1 + v 3 + v 5) / (v 1 * v 5), (v 0 + v 2 + v 4) / (v 0 * v 4),
  (v 1 + v 3 + v 5) / (v 3 * v 5)]

/-- the formula for the inverse substitution, which is the same one -/
theorem back {L : Type*} [Field L] (a b c : L) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a + b + c ≠ 0) :
    ((a + b + c) / (b * c) + (a + b + c) / (a * b) + (a + b + c) / (a * c)) /
      ((a + b + c) / (a * b) * ((a + b + c) / (a * c))) = a := by
  field_simp
  ring

theorem w_back : ![(w 0 + w 2 + w 4) / (w 2 * w 4), (w 1 + w 3 + w 5) / (w 1 * w 3),
  (w 0 + w 2 + w 4) / (w 0 * w 2), (w 1 + w 3 + w 5) / (w 1 * w 5), (w 0 + w 2 + w 4) / (w 0 * w 4),
  (w 1 + w 3 + w 5) / (w 3 * w 5)] = v := by
  have h0 := v_ne 0
  have h1 := v_ne 1
  have h2 := v_ne 2
  have h3 := v_ne 3
  have h4 := v_ne 4
  have h5 := v_ne 5
  have e := v3_ne 0 2 4
  have o := v3_ne 1 3 5
  funext i
  fin_cases i <;> simp [w] <;> field_simp <;> ring

theorem w_mem (i : Fin 6) : v i ∈ IntermediateField.adjoin ℚ (Set.range w) := by
  have hw : ∀ j, w j ∈ IntermediateField.adjoin ℚ (Set.range w) :=
    fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have key : ∀ a b c d e, (w a + w b + w c) / (w d * w e) ∈ IntermediateField.adjoin ℚ (Set.range w) :=
    fun a b c d e => div_mem (add_mem (add_mem (hw a) (hw b)) (hw c)) (mul_mem (hw d) (hw e))
  rw [← w_back]
  fin_cases i <;> exact key _ _ _ _ _

theorem adj_top : IntermediateField.adjoin ℚ (Set.range w) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 6) ℚ) a
  have hp : ∀ p : MvPolynomial (Fin 6) ℚ,
      algebraMap _ RF p ∈ IntermediateField.adjoin ℚ (Set.range w) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : algebraMap (MvPolynomial (Fin 6) ℚ) RF (C c) = algebraMap ℚ RF c := by
        rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 6) ℚ) RF]; rfl
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (w_mem i)
  exact div_mem (hp p) (hp q)

open scoped IntermediateField.algebraAdjoinAdjoin

theorem w_indep : AlgebraicIndependent ℚ w := by
  have alg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range w)) RF := by
    constructor
    intro a
    have ha : a ∈ IntermediateField.adjoin ℚ (Set.range w) := by rw [adj_top]; trivial
    obtain ⟨p, q, hq, e⟩ := IsFractionRing.div_surjective (A := Algebra.adjoin ℚ (Set.range w))
      (⟨a, ha⟩ : IntermediateField.adjoin ℚ (Set.range w))
    have e' : (p : RF) / (q : RF) = a := congrArg Subtype.val e
    rw [← e', div_eq_mul_inv]
    exact (isAlgebraic_algebraMap p).mul (isAlgebraic_algebraMap q).inv
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ w ?_).1
  have hv : AlgebraicIndependent ℚ v := by
    have : Function.Injective (MvPolynomial.aeval (R := ℚ) v) := by
      have e : (MvPolynomial.aeval (R := ℚ) v) = Algebra.algHom ℚ (MvPolynomial (Fin 6) ℚ) RF := by
        apply MvPolynomial.algHom_ext; intro i; simp [v]; rfl
      rw [e]; exact IsFractionRing.injective (MvPolynomial (Fin 6) ℚ) RF
    exact this
  exact hv.cardinalMk_le_trdeg

theorem w_inj : Function.Injective (MvPolynomial.aeval (R := ℚ) w) := w_indep

noncomputable def φ₀ : RF →ₐ[ℚ] RF :=
  IsFractionRing.liftAlgHom (A := MvPolynomial (Fin 6) ℚ) (K := RF) (g := MvPolynomial.aeval w) w_inj

theorem φ₀_v (i : Fin 6) : φ₀ (v i) = w i := by
  have h := IsFractionRing.lift_algebraMap (K := RF) w_inj (X i)
  refine Eq.trans h ?_
  simp

theorem φ₀_φ₀ (a : RF) : φ₀ (φ₀ a) = a := by
  have hv : ∀ i, φ₀ (φ₀ (v i)) = v i := by
    intro i
    rw [φ₀_v]
    conv_rhs => rw [← w_back]
    fin_cases i <;> simp [w, φ₀_v]
  have hp : ∀ p : MvPolynomial (Fin 6) ℚ, φ₀ (φ₀ (algebraMap _ RF p)) = algebraMap _ RF p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : algebraMap (MvPolynomial (Fin 6) ℚ) RF (C c) = algebraMap ℚ RF c := by
        rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial (Fin 6) ℚ) RF]; rfl
      rw [this, AlgHom.commutes, AlgHom.commutes]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; congr 1; exact hv i
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 6) ℚ) a
  rw [map_div₀, map_div₀, hp, hp]

theorem final :
    (σ ∘ σ = id ∧ σ ≠ id) ∧ (∀ i, ∃ h, IsDim i h) ∧
    ∃ l : List (Fin 6),
      (∀ h : Fin 6 → (Fin 3 → Fin 4) → Fin 6 → ℕ, (∀ i, IsDim i (h i)) →
        ∀ i, (l.foldl (mutate v) (init fun _ => 1)).x i = stateSum (σ i) (h (σ i)) v) ∧
      (∀ i j, (l.foldl (mutate fun _ => 1) (init v)).B i j = -B₀ i j) ∧
      ∃ φ : RF ≃ₐ[ℚ] RF, (∀ i, φ (v i) = (l.foldl (mutate fun _ => 1) (init v)).x i) ∧
        (∀ a, φ (φ a) = a) ∧ ∃ a, φ a ≠ a := by
  refine ⟨⟨by decide, by decide⟩, fun i => ⟨_, ht_dim i⟩, [0, 4, 2, 0, 3, 5, 1, 3], ?_, ?_, ?_⟩
  · intro h hh i
    rw [run (fun _ => 1) v one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero one_ne_zero
      (by simpa using v1_ne 0) (by simpa using v1_ne 3), sum_eq' _ _ (hh _)]
    fin_cases i <;> simp [σ, jb, ja] <;> ring
  · intro i j
    rw [run v (fun _ => 1) (v_ne 0) (v_ne 1) (v_ne 2) (v_ne 3) (v_ne 4) (v_ne 5)
      (by simpa using v2_ne 2 4) (by simpa using v2_ne 1 5), B₀_eq]
    revert i j; decide +kernel
  · rw [run v (fun _ => 1) (v_ne 0) (v_ne 1) (v_ne 2) (v_ne 3) (v_ne 4) (v_ne 5)
      (by simpa using v2_ne 2 4) (by simpa using v2_ne 1 5)]
    have hi : ∀ i, φ₀ (v i) = (![(v 0 + v 2 + v 4) / (v 2 * v 4), (v 1 + v 3 + v 5) / (v 1 * v 3),
  (v 0 + v 2 + v 4) / (v 0 * v 2), (v 1 + v 3 + v 5) / (v 1 * v 5), (v 0 + v 2 + v 4) / (v 0 * v 4),
  (v 1 + v 3 + v 5) / (v 3 * v 5)] : Fin 6 → RF) i := φ₀_v
    refine ⟨AlgEquiv.ofAlgHom φ₀ φ₀ (AlgHom.ext φ₀_φ₀) (AlgHom.ext φ₀_φ₀), ?_, φ₀_φ₀, v 0, ?_⟩
    · intro i
      refine (hi i).trans ?_
      fin_cases i <;> simp
    · intro hc
      have h1 : w 0 = v 0 := (φ₀_v 0).symm.trans hc
      have h2 : v 0 + v 2 + v 4 = v 0 * (v 2 * v 4) := by
        have h3 : (v 0 + v 2 + v 4) / (v 2 * v 4) = v 0 := h1
        rwa [div_eq_iff (mul_ne_zero (v_ne 2) (v_ne 4))] at h3
      have h4 := ne_of_eval (X 0 + X 2 + X 4 - X 0 * (X 2 * X 4)) (by simp)
      rw [map_sub, map_add, map_add, map_mul, map_mul] at h4
      exact h4 (sub_eq_zero.2 h2)

end OMAProof.S_arxiv_2110_14740_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14740_c2.main := @OMAProof.S_arxiv_2110_14740_c2.final

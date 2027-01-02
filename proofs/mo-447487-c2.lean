import OMAStatements.S_mo_447487_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open OMA.S_mo_447487_c2 SimpleGraph

variable {r t : ℕ}

private lemma row (x : Vertex r t → ℝ) (u : Vertex r t) :
    ((completeEquipartiteGraph r t).adjMatrix ℝ).mulVec x u =
      (∑ v, x v) - ∑ b : Fin t, x (u.1,b) := by
  rw [Matrix.mulVec, dotProduct]
  have h (v : Vertex r t) :
      (completeEquipartiteGraph r t).adjMatrix ℝ u v * x v =
        x v - (if u.1 = v.1 then x v else 0) := by
    rw [adjMatrix_apply]
    by_cases e : u.1 = v.1 <;> simp [completeEquipartiteGraph_adj, e]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp

private lemma regular (hr : 3 ≤ r) (t : ℕ) :
    (completeEquipartiteGraph r t).IsRegularOfDegree ((r-1)*t) := by
  intro v
  have h := row (Function.const _ 1) v
  rw [adjMatrix_mulVec_const_apply] at h
  simp only [Function.const_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Vertex] at h
  apply Nat.cast_injective (R := ℝ)
  rw [h, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)]
  push_cast
  ring

private lemma geo (hr : 3 ≤ r) (ht : 1 ≤ t) :
    let G := completeEquipartiteGraph r t
    G.Connected ∧ ¬G.Colorable 2 ∧ G.girth = 3 := by
  let a : Fin r := ⟨0, by omega⟩
  let b : Fin r := ⟨1, by omega⟩
  let c : Fin t := ⟨0, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  let G := completeEquipartiteGraph r t
  let e : (⊤ : SimpleGraph (Fin r)) ↪g G :=
    { toFun := fun i => (i,c)
      inj' := fun _ _ h => congrArg Prod.fst h
      map_rel_iff' := by intro x y; rfl }
  haveI : Nonempty (Fin r × Fin t) := ⟨(a,c)⟩
  refine ⟨⟨?_⟩,?_,?_⟩
  · intro u v
    by_cases huv : u.1 = v.1
    · obtain ⟨p,hp⟩ : ∃ p : Fin r, u.1 ≠ p := by
        by_cases h : u.1 = a
        · exact ⟨b,by rw [h];exact hab⟩
        · exact ⟨a,h⟩
      have one : G.Adj u (p,c) := hp
      have two : G.Adj (p,c) v := by
        rw [completeEquipartiteGraph_adj]
        rw [← huv];exact hp.symm
      exact one.reachable.trans two.reachable
    · exact (show G.Adj u v from huv).reachable
  · intro h
    have ht' := (Colorable.of_hom e.toHom h).chromaticNumber_le
    rw [chromaticNumber_top, Fintype.card_fin, Nat.cast_le] at ht'
    omega
  · have htop : (⊤ : SimpleGraph (Fin r)).egirth = 3 := egirth_top (by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      exact_mod_cast hr)
    have hg : G.egirth = 3 := le_antisymm (e.isContained.egirth_le.trans htop.le) three_le_egirth
    change G.egirth.toNat = 3
    rw [hg]
    rfl

private lemma negEig (hr : 3 ≤ r) (ht : 1 ≤ t) :
    Eigen (-(t:ℝ)) (completeEquipartiteGraph r t) := by
  let a : Fin r := ⟨0, by omega⟩
  let b : Fin r := ⟨1, by omega⟩
  let c : Fin t := ⟨0, by omega⟩
  let f : Fin r → ℝ := fun i => (if i = a then 1 else 0) - (if i = b then 1 else 0)
  let x : Vertex r t → ℝ := fun v => f v.1
  have h : ∑ i, f i = 0 := by simp [f,Finset.sum_sub_distrib]
  have mass : ∑ v, x v = 0 := by
    rw [Fintype.sum_prod_type]
    simp [x, ← Finset.mul_sum, h]
  refine ⟨x,?_,?_⟩
  · intro he
    have := congrFun he (a,c)
    simp [x,f,a,b] at this
  · funext v
    rw [row,mass]
    simp [x]

private lemma spectrum (hr : 3 ≤ r) (ht : 1 ≤ t) (μ : ℝ)
    (hm : Eigen μ (completeEquipartiteGraph r t)) :
    μ = (↑((r-1)*t : ℕ) : ℝ) ∨ μ = 0 ∨ μ = -(t:ℝ) := by
  obtain ⟨x,hx,he⟩ := hm
  by_cases hμ : μ = 0
  · exact Or.inr (Or.inl hμ)
  by_cases hs : μ = -(t:ℝ)
  · exact Or.inr (Or.inr hs)
  have eq (v : Vertex r t) : (∑ u, x u) - (∑ b : Fin t, x (v.1,b)) = μ * x v := by
    rw [← row, he]; rfl
  have block (v : Vertex r t) (b : Fin t) : x (v.1,b) = x v := by
    exact mul_left_cancel₀ hμ ((eq (v.1,b)).symm.trans (eq v))
  have all (v : Vertex r t) : (μ+t)*x v = ∑ u, x u := by
    have h := eq v
    simp only [block v, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    linear_combination -h
  have same (v u : Vertex r t) : x v = x u :=
    mul_left_cancel₀ (mt eq_neg_iff_add_eq_zero.mpr hs) ((all v).trans (all u).symm)
  obtain ⟨v,hv⟩ : ∃ v, x v ≠ 0 := Function.ne_iff.mp hx
  have h := all v
  conv_rhs at h => enter [2,u]; rw [same u v]
  simp only [Finset.sum_const, Finset.card_univ, Vertex, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul] at h
  have hh := mul_right_cancel₀ hv h
  left
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)]
  push_cast at *
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_447487_c2.main := by
  intro r t hr ht
  let G := completeEquipartiteGraph r t
  let d := (r-1)*t
  have dp : 1 ≤ d := Nat.mul_pos (by omega : 0 < r-1) ht
  have ng := negEig hr ht
  have hg := geo hr ht
  have crit : (t:ℝ) ≤ 2 * Real.sqrt ((d:ℝ)-1) ↔ t^2 ≤ 4 * (d-1) := by
    have hd : 1 ≤ (d:ℝ) := by exact_mod_cast dp
    rw [show (2:ℝ) * Real.sqrt ((d:ℝ)-1) = Real.sqrt (4 * ((d:ℝ)-1)) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]],
      Real.le_sqrt (by positivity) (by nlinarith)]
    have cast : (↑(d-1 : ℕ) : ℝ) = d-1 := by rw [Nat.cast_sub dp,Nat.cast_one]
    rw [← cast]
    exact_mod_cast Iff.rfl
  refine ⟨?_, ?_, regular hr t, hg.1,hg.2.1,hg.2.2, ng, spectrum hr ht, ?_, ?_⟩
  · unfold table
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp [Vertex, sq]
  · intro u v
    simp [table,completeEquipartiteGraph_adj]
  · constructor
    · intro h
      have he : -(t:ℝ) ≠ (d:ℝ) := by
        have : (0:ℝ) < t := by exact_mod_cast ht
        linarith [Nat.cast_nonneg (α := ℝ) d]
      have := h _ ng he
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at this
      exact crit.mp this
    · intro h μ hμ hn
      rcases spectrum hr ht μ hμ with hd|rfl|rfl
      · exact False.elim (hn hd)
      · rw [abs_zero];positivity
      · rw [abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
        exact crit.mpr h
  · intro h
    have h₁ : t*t ≤ r*t := Nat.mul_le_mul_right _ h
    have h₂ : 3*t ≤ r*t := Nat.mul_le_mul_right _ hr
    rw [sq]
    change t*t ≤ 4*(d-1)
    unfold d
    rw [Nat.sub_mul,one_mul]
    omega

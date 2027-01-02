import OMAStatements.S_mo_255281_c2
import Mathlib

namespace MO255281C2
open OMA.S_mo_255281_c2 SimpleGraph
open scoped Matrix

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

theorem altVec_append : ∀ {u v w : V} (p : G.Walk u v) (q : G.Walk v w),
    altVec (p.append q) = altVec p + (-1 : ℝ) ^ p.length • altVec q
  | _, _, _, Walk.nil, q => by simp [altVec]
  | _, _, _, Walk.cons h p, q => by
    rw [Walk.cons_append]
    simp only [altVec, altVec_append p q, Walk.length_cons, pow_succ]
    ext e; simp; ring

theorem altVec_single {u v : V} (h : G.Adj u v) :
    altVec (Walk.cons h Walk.nil) = Pi.single s(u, v) 1 := by
  simp [altVec]

theorem altVec_reverse : ∀ {u v : V} (p : G.Walk u v),
    altVec p.reverse = -((-1 : ℝ) ^ p.length • altVec p)
  | _, _, Walk.nil => by simp [altVec]
  | _, _, Walk.cons h p => by
    rw [Walk.reverse_cons, altVec_append, altVec_reverse p, Walk.length_reverse, altVec_single]
    simp only [altVec, Walk.length_cons, pow_succ]
    ext e
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Sym2.eq_swap]
    ring

theorem altVec_support : ∀ {u v : V} (p : G.Walk u v) (e : Sym2 V), e ∉ G.edgeSet →
    altVec p e = 0
  | _, _, Walk.nil, e, _ => by simp [altVec]
  | _, _, Walk.cons h p, e, he => by
    simp only [altVec, Pi.sub_apply, altVec_support p e he, sub_zero]
    rw [Pi.single_apply, if_neg]
    rintro rfl; exact he h

theorem inc_single [Fintype V] [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    G.incMatrix ℝ *ᵥ Pi.single s(u, v) 1 = Pi.single u 1 + Pi.single v 1 := by
  rw [Matrix.mulVec_single_one]
  ext z
  simp only [Matrix.col_apply, SimpleGraph.incMatrix_apply', Pi.add_apply, Pi.single_apply,
    SimpleGraph.incidenceSet, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff]
  have hne : u ≠ v := h.ne
  by_cases hz : z = u
  · subst hz; simp [h, hne]
  · by_cases hz' : z = v
    · subst hz'; simp [h, hz]
    · simp [hz, hz']

theorem inc_altVec [Fintype V] [DecidableRel G.Adj] : ∀ {u v : V} (p : G.Walk u v),
    G.incMatrix ℝ *ᵥ altVec p = Pi.single u 1 - (-1 : ℝ) ^ p.length • Pi.single v 1
  | _, _, Walk.nil => by simp [altVec]
  | _, _, Walk.cons h p => by
    simp only [altVec, Matrix.mulVec_sub, inc_single h, inc_altVec p, Walk.length_cons, pow_succ]
    ext e; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem F_append_rev (f : Module.Dual ℝ (Sym2 V → ℝ)) {u v : V} (p q : G.Walk u v) :
    f (altVec (p.append q.reverse)) = f (altVec p) - (-1 : ℝ) ^ (p.length + q.length) * f (altVec q) := by
  rw [altVec_append, altVec_reverse, map_add, smul_neg, map_neg, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, pow_add]
  ring

theorem F_concat (f : Module.Dual ℝ (Sym2 V → ℝ)) {u v x : V} (p : G.Walk u v) (h : G.Adj v x) :
    f (altVec (p.append (Walk.cons h Walk.nil))) =
      f (altVec p) + (-1 : ℝ) ^ p.length * f (Pi.single s(v, x) 1) := by
  rw [altVec_append, altVec_single, map_add, map_smul, smul_eq_mul]

theorem vecMul_edge [Fintype V] [DecidableRel G.Adj] (p : V → ℝ) {i j : V} (h : G.Adj i j) :
    (p ᵥ* G.incMatrix ℝ) s(i, j) = p i + p j := by
  have := Matrix.dotProduct_mulVec p (G.incMatrix ℝ) (Pi.single s(i, j) 1)
  rw [dotProduct_single_one, inc_single h] at this
  rw [← this]
  simp [dotProduct_add]

theorem hard [Fintype V] [DecidableRel G.Adj] (hc : G.Connected) (a : Sym2 V → ℝ)
    (hs : ∀ e ∉ G.edgeSet, a e = 0) (hk : G.incMatrix ℝ *ᵥ a = 0) : a ∈ evenWalkSpan G := by
  classical
  by_contra ha
  obtain ⟨f, hfa, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
  have hf0 : ∀ x ∈ evenWalkSpan G, f x = 0 := by
    intro x hx
    have : f x ∈ (evenWalkSpan G).map f := Submodule.mem_map_of_mem hx
    rw [hmap] at this
    simpa using this
  have hev : ∀ (u : V) (w : G.Walk u u), Even w.length → f (altVec w) = 0 := fun u w hw =>
    hf0 _ (Submodule.subset_span ⟨u, w, hw, rfl⟩)
  let r : V := hc.nonempty.some
  let W : ∀ v : V, G.Walk r v := fun v => (hc.preconnected r v).some
  let F : ∀ {v : V}, G.Walk r v → ℝ := fun w => f (altVec w)
  have same : ∀ {v : V} (w w' : G.Walk r v), Even (w.length + w'.length) → F w = F w' := by
    intro v w w' he
    have h1 := F_append_rev f w w'
    rw [hev r _ (by rw [Walk.length_append, Walk.length_reverse]; exact he), he.neg_one_pow] at h1
    simp only [F]; linarith
  have oddeq : ∀ (w w' : G.Walk r r), Odd w.length → Odd w'.length → F w = F w' := by
    intro w w' h1 h2
    exact same w w' (h1.add_odd h2)
  let κ : ℝ := if h : ∃ w : G.Walk r r, Odd w.length then F h.choose / 2 else 0
  let ℓ : V → ℕ := fun v => (W v).length
  let p : V → ℝ := fun v => -(-1 : ℝ) ^ ℓ v * F (W v) + (-1 : ℝ) ^ ℓ v * κ
  have hsq : ∀ n : ℕ, ((-1 : ℝ) ^ n) ^ 2 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have edge : ∀ v x : V, ∀ h : G.Adj v x, f (Pi.single s(v, x) 1) = p v + p x := by
    intro v x h
    set P : G.Walk r x := (W v).append (Walk.cons h Walk.nil) with hP
    have hPl : P.length = ℓ v + 1 := by simp [hP, ℓ]
    have hFP : F P = F (W v) + (-1 : ℝ) ^ ℓ v * f (Pi.single s(v, x) 1) := F_concat f (W v) h
    have hs1 := hsq (ℓ v)
    rcases Nat.even_or_odd (ℓ x + ℓ v + 1) with he | ho
    · have hx : F (W x) = F P := same _ _ (by rw [hPl]; convert he using 1; ring)
      have ht : (-1 : ℝ) ^ ℓ x * (-1 : ℝ) ^ ℓ v = -1 := by
        have := he.neg_one_pow (α := ℝ)
        rw [pow_succ, pow_add] at this; linarith
      have ht' : (-1 : ℝ) ^ ℓ x = -(-1 : ℝ) ^ ℓ v := by linear_combination (-1 : ℝ) ^ ℓ v * ht - (-1 : ℝ) ^ ℓ x * hs1
      simp only [p, ht', hx, hFP]
      linear_combination (-f (Pi.single s(v, x) 1)) * hs1
    · have hex : ∃ w : G.Walk r r, Odd w.length :=
        ⟨P.append (W x).reverse, by rw [Walk.length_append, Walk.length_reverse, hPl]; convert ho using 1; ring⟩
      have hκ : 2 * κ = F (P.append (W x).reverse) := by
        simp only [κ, dif_pos hex]
        rw [oddeq hex.choose (P.append (W x).reverse) hex.choose_spec
          (by rw [Walk.length_append, Walk.length_reverse, hPl]; convert ho using 1; ring)]
        ring
      have hQ : F (P.append (W x).reverse) = F P + F (W x) := by
        have h1 := F_append_rev f P (W x)
        have : (-1 : ℝ) ^ (P.length + (W x).length) = -1 := by
          rw [hPl]; convert ho.neg_one_pow using 2; ring
        simp only [F] at h1 ⊢; rw [h1, this]; ring
      have ht : (-1 : ℝ) ^ ℓ x * (-1 : ℝ) ^ ℓ v = 1 := by
        have := ho.neg_one_pow (α := ℝ)
        rw [pow_succ, pow_add] at this; linarith
      have ht' : (-1 : ℝ) ^ ℓ x = (-1 : ℝ) ^ ℓ v := by linear_combination (-1 : ℝ) ^ ℓ v * ht - (-1 : ℝ) ^ ℓ x * hs1
      simp only [p, ht']
      linear_combination (-(-1 : ℝ) ^ ℓ v) * hκ - ((-1 : ℝ) ^ ℓ v) * hQ - ((-1 : ℝ) ^ ℓ v) * hFP
        - f (Pi.single s(v, x) 1) * hs1
  apply hfa
  have hsum : f a = ∑ e, a e * f (Pi.single e 1) := by
    conv_lhs => rw [← Finset.univ_sum_single a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← smul_eq_mul, ← map_smul]
    congr 1; ext e'; by_cases h : e' = e <;> simp [h]
  have hterm : ∀ e, a e * f (Pi.single e 1) = (p ᵥ* G.incMatrix ℝ) e * a e := by
    intro e
    by_cases he : e ∈ G.edgeSet
    · induction e using Sym2.ind with
      | _ i j =>
        rw [vecMul_edge p he, edge i j he]; ring
    · rw [hs e he]; ring
  rw [hsum, Finset.sum_congr rfl fun e _ => hterm e]
  have := Matrix.dotProduct_mulVec p (G.incMatrix ℝ) a
  rw [hk, dotProduct_zero] at this
  rw [this]; rfl

theorem easy [Fintype V] [DecidableRel G.Adj] (a : Sym2 V → ℝ) (ha : a ∈ evenWalkSpan G) :
    (∀ e ∉ G.edgeSet, a e = 0) ∧ G.incMatrix ℝ *ᵥ a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, w, hw, rfl⟩ := hx
    refine ⟨fun e he => altVec_support w e he, ?_⟩
    rw [inc_altVec, hw.neg_one_pow, one_smul, sub_self]
  | zero => exact ⟨fun _ _ => rfl, Matrix.mulVec_zero _⟩
  | add x y _ _ hx hy =>
    refine ⟨fun e he => ?_, ?_⟩
    · simp [hx.1 e he, hy.1 e he]
    · rw [Matrix.mulVec_add, hx.2, hy.2, add_zero]
  | smul c x _ hx =>
    refine ⟨fun e he => ?_, ?_⟩
    · simp [hx.1 e he]
    · rw [Matrix.mulVec_smul, hx.2, smul_zero]

end MO255281C2

theorem OMA.solution : type_of% @OMA.S_mo_255281_c2.main := by
  intro V _ _ G _ hc a
  exact ⟨fun h => MO255281C2.hard hc a h.1 h.2, fun h => MO255281C2.easy a h⟩

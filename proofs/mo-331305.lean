import OMAStatements.S_mo_331305
import Mathlib

namespace OMA_H_S
open OMA.S_mo_331305

theorem lt_node (cs : List RTree) (i : Fin cs.length) : sizeOf (cs.get i) < sizeOf (RTree.node cs) := by
  have := List.sizeOf_lt_of_mem (List.get_mem cs i)
  simp only [RTree.node.sizeOf_spec]; omega

theorem ev (cs : List RTree) (h : ∀ t ∈ cs, edges t + 1 = verts t) :
    (cs.map verts).sum = cs.length + (cs.map edges).sum := by
  induction cs with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem ev1 : (T : RTree) → edges T + 1 = verts T
  | .node cs => by
    have := ev cs (fun t ht => ev1 t)
    simp only [edges, verts]; omega
termination_by T => sizeOf T
decreasing_by
  have := List.sizeOf_lt_of_mem ht
  simp only [RTree.node.sizeOf_spec]; omega

theorem surj (K : Type) [Field K] (r : ℕ) : (T : RTree) → (g : EIdx T → Fin r → K) →
    ∃ s : VIdx T → Fin r → K, s (rootV T) = 0 ∧ ∀ e j, s (tgtV e) j - s (srcV e) j = g e j
  | .node cs, g => by
    have H := fun i : Fin cs.length => surj K r (cs.get i) (fun e => g (.child i e))
    choose s h0 h using H
    let S : VIdx (.node cs) → Fin r → K := fun v =>
      match v with
      | .here _ => 0
      | .child i v => fun j => s i v j + g (.top i) j
    refine ⟨S, rfl, fun e j => ?_⟩
    cases e with
    | top i =>
      show (s i (rootV (cs.get i)) j + g (.top i) j) - 0 = _
      rw [h0]; simp
    | child i e =>
      show (s i (tgtV e) j + g (.top i) j) - (s i (srcV e) j + g (.top i) j) = _
      rw [← h i e j]; ring
termination_by T => sizeOf T
decreasing_by exact lt_node cs i

theorem ker (K : Type) [Field K] (r : ℕ) : (T : RTree) → (s : VIdx T → Fin r → K) →
    (∀ e j, s (tgtV e) j - s (srcV e) j = 0) → ∀ v, s v = s (rootV T)
  | .node cs, s, h => by
    intro v
    cases v with
    | here => rfl
    | child i v =>
      have a := ker K r (cs.get i) (fun v => s (.child i v)) (fun e j => h (.child i e) j) v
      rw [a]
      funext j
      exact sub_eq_zero.mp (h (.top i) j)
termination_by T => sizeOf T
decreasing_by exact lt_node cs i

theorem sl (c : ℕ) (cs : List RTree)
    (h : ∀ t ∈ cs, ∀ f : VIdx t → ℕ, sumV t (fun v => f v + c) = sumV t f + verts t * c) :
    ∀ f : (i : Fin cs.length) → VIdx (cs.get i) → ℕ,
      sumVL cs (fun i v => f i v + c) = sumVL cs f + (cs.map verts).sum * c := by
  induction cs with
  | nil => intro f; simp [sumVL]
  | cons a l ih =>
    intro f
    simp only [sumVL, List.map_cons, List.sum_cons]
    erw [h a (by simp) (f ⟨0, Nat.zero_lt_succ _⟩)]
    have := ih (fun t ht => h t (by simp [ht])) (fun i v => f i.succ v)
    erw [this]
    ring

theorem sv (c : ℕ) : (T : RTree) → (f : VIdx T → ℕ) → sumV T (fun v => f v + c) = sumV T f + verts T * c
  | .node cs, f => by
    simp only [sumV, verts]
    rw [sl c cs (fun t ht f => sv c t f) (fun i v => f (.child i v))]
    ring
termination_by T => sizeOf T
decreasing_by
  have := List.sizeOf_lt_of_mem ht
  simp only [RTree.node.sizeOf_spec]; omega

end OMA_H_S

open OMA.S_mo_331305 in
theorem OMA.solution : type_of% @OMA.S_mo_331305.main := by
  refine ⟨fun T => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := OMA_H_S.ev1 T
    omega
  · intro K _ a p
    have hs : Function.Surjective (polyEvalAt K a p) := by
      intro c
      refine ⟨⟨Polynomial.C c, ?_⟩, by simp [polyEvalAt]⟩
      rw [Polynomial.mem_degreeLT]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.succ_pos a)
    refine ⟨?_, ?_, hs, ?_⟩
    · unfold p1H0; rw [if_pos (by omega)]; omega
    · unfold p1H1; rw [if_neg (by omega)]
    · have : Module.Finite K (Polynomial.degreeLT K (a+1)) :=
        Module.Finite.equiv (Polynomial.degreeLTEquiv K (a+1)).symm
      have h := LinearMap.finrank_range_add_finrank_ker (polyEvalAt K a p)
      rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self,
        (Polynomial.degreeLTEquiv K (a+1)).finrank_eq, Module.finrank_fin_fun] at h
      omega
  · intro K _ r T
    have hk : ∀ s : VIdx T → Fin r → K, treeDelta K r T s = 0 ↔ ∀ v : VIdx T, s v = s (rootV T) := by
      intro s
      constructor
      · intro h
        exact OMA_H_S.ker K r T s (fun e j => congrFun (congrFun h e) j)
      · intro h
        funext e j
        show s (tgtV e) j - s (srcV e) j = 0
        rw [h (tgtV e), h (srcV e), sub_self]
    refine ⟨?_, hk, ?_⟩
    · intro g
      obtain ⟨s, _, h⟩ := OMA_H_S.surj K r T g
      exact ⟨s, funext fun e => funext fun j => h e j⟩
    · let E : LinearMap.ker (treeDelta K r T) ≃ₗ[K] (Fin r → K) :=
        { toFun := fun s => s.1 (rootV T)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun c => ⟨fun _ => c, LinearMap.mem_ker.mpr ((hk _).mpr (fun _ => rfl))⟩
          left_inv := fun s => Subtype.ext (funext fun v => ((hk _).mp (LinearMap.mem_ker.mp s.2) v).symm)
          right_inv := fun _ => rfl }
      rw [E.finrank_eq, Module.finrank_fin_fun]
  · intro r T deg
    have h1 : ∀ n : ℕ, p1H0 (n : ℤ) = n + 1 := by
      intro n; unfold p1H0; rw [if_pos (by omega)]; omega
    have h2 : sumV T (fun v => ∑ j : Fin r, p1H0 (deg v j)) = r + sumV T (fun v => ∑ j : Fin r, deg v j) + edges T * r := by
      simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [OMA_H_S.sv r T, ← OMA_H_S.ev1 T]
      ring
    refine ⟨h2, ?_, ?_⟩
    · rw [h2]; omega
    · intro h; omega
  · intro h0 h1 dimS dimZ a b c
    omega
  · refine ⟨by decide, by decide, fun K _ h => ?_⟩
    obtain ⟨x, hx⟩ := h 1
    exact zero_ne_one hx

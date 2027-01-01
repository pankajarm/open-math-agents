import OMAStatements.S_mo_179742_c2
import Mathlib

namespace W11Tri

open OMA.S_mo_179742_c2

lemma tri_succ (m : ℕ) : tri (m + 1) = tri m + (m + 1) := by
  unfold tri
  have : (m + 1) * (m + 1 + 1) = m * (m + 1) + (m + 1) * 2 := by ring
  rw [this, Nat.add_mul_div_right _ _ (by norm_num)]

lemma tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun m => by rw [tri_succ]; omega

lemma le_tri (m : ℕ) : m ≤ tri m := by
  induction m with
  | zero => simp
  | succ m ih => rw [tri_succ]; omega

lemma lt_of_tri (M a N : ℕ) (hN : N < tri (M + 1)) (ha : tri a ≤ N) : a < M + 1 := by
  by_contra h
  have := tri_strictMono.monotone (not_lt.1 h)
  omega

lemma single_le {k : ℕ} (f : Fin k → ℕ) (i : Fin k) : tri (f i) ≤ ∑ j, tri (f j) :=
  Finset.single_le_sum (f := fun j => tri (f j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma fin_le (k N : ℕ) : Finite {f : Fin k → ℕ // ∑ i, tri (f i) ≤ N} := by
  refine Finite.of_injective (β := Fin k → Fin (N + 1))
    (fun f i => ⟨f.1 i, Nat.lt_succ_of_le ((le_tri _).trans ((single_le f.1 i).trans f.2))⟩) ?_
  intro f g h
  apply Subtype.ext
  funext i
  have := congrFun h i
  simpa using congrArg Fin.val this

lemma part_a (k N M : ℕ) (h : k * tri M ≤ N) :
    (M + 1) ^ k ≤ Nat.card {f : Fin k → ℕ // ∑ i, tri (f i) ≤ N} := by
  haveI := fin_le k N
  have hc : Nat.card (Fin k → Fin (M + 1)) = (M + 1) ^ k := by simp
  rw [← hc]
  refine Nat.card_le_card_of_injective (fun g => ⟨fun i => (g i : ℕ), ?_⟩) ?_
  · calc ∑ i, tri ((g i : ℕ)) ≤ ∑ _i : Fin k, tri M :=
          Finset.sum_le_sum fun i _ => tri_strictMono.monotone (Nat.lt_succ_iff.1 (g i).2)
      _ = k * tri M := by simp
      _ ≤ N := h
  · intro g g' hg
    funext i
    have := congrFun (congrArg Subtype.val hg) i
    exact Fin.ext this

lemma part_b (k N M : ℕ) (hN : N < tri (M + 1)) :
    Nat.card {f : Fin k → ℕ // ∑ i, tri (f i) ≤ N} ≤ (M + 1) ^ k := by
  have hc : Nat.card (Fin k → Fin (M + 1)) = (M + 1) ^ k := by simp
  rw [← hc]
  refine Nat.card_le_card_of_injective
    (fun f i => ⟨f.1 i, lt_of_tri M _ N hN ((single_le f.1 i).trans f.2)⟩) ?_
  intro f g h
  apply Subtype.ext
  funext i
  have := congrFun h i
  simpa using congrArg Fin.val this

lemma part_c (k N M : ℕ) (hN : N < tri (M + 1)) :
    Nat.card {f : Fin (k + 1) → ℕ // ∑ i, tri (f i) = N} ≤ (M + 1) ^ k := by
  have hc : Nat.card (Fin k → Fin (M + 1)) = (M + 1) ^ k := by simp
  rw [← hc]
  refine Nat.card_le_card_of_injective
    (fun f i => ⟨f.1 i.castSucc, lt_of_tri M _ N hN ((single_le f.1 _).trans f.2.le)⟩) ?_
  intro f g h
  have hi : ∀ i : Fin k, f.1 i.castSucc = g.1 i.castSucc := by
    intro i
    have := congrFun h i
    simpa using congrArg Fin.val this
  have hf := f.2
  have hg := g.2
  rw [Fin.sum_univ_castSucc] at hf hg
  have hs : ∑ i : Fin k, tri (f.1 i.castSucc) = ∑ i : Fin k, tri (g.1 i.castSucc) := by
    simp only [hi]
  have hl : f.1 (Fin.last k) = g.1 (Fin.last k) := tri_strictMono.injective (by omega)
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hl
  · exact hi j

end W11Tri

theorem OMA.solution : type_of% @OMA.S_mo_179742_c2.main := by
  intro k N M
  exact ⟨W11Tri.part_a k N M, W11Tri.part_b k N M, W11Tri.part_c k N M⟩

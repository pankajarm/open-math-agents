import OMAStatements.S_mo_435381_c2
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Union

open OMA.S_mo_435381_c2

namespace Noise435381

private theorem liftBound (p : Noise) (e : H) (h : stronger e (project p)) :
    ∃ q, normal q ∧ refines q p ∧ project q = e := by
  let extra (n : ℕ) (s : List ℕ) :=
    if n ∈ (project p).dom then [] else List.replicate (e.val n + 1 - (p.out n s).length) 0
  let q : Noise := {
    dom := p.dom ∪ e.dom.image (fun n => (n, []))
    out := fun n s => p.out n s ++ extra n s
    pos := by
      intro n s
      rw [List.length_append]
      exact Nat.add_pos_left (p.pos n s) _
  }
  have hroot : ∀ n, (q.out n []).length = e.val n + 1 := by
    intro n
    have hpos := p.pos n []
    have hle := h.2.2 n
    change (p.out n []).length - 1 ≤ e.val n at hle
    by_cases hn : n ∈ (project p).dom
    · have hv := h.2.1 n hn
      change e.val n = (p.out n []).length - 1 at hv
      simp only [q, List.length_append, extra, if_pos hn, List.length_nil]
      omega
    · simp only [q, List.length_append, extra, if_neg hn, List.length_replicate]
      omega
  have hd : (project q).dom = e.dom := by
    apply Finset.ext
    intro n
    constructor
    · intro hn
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hn
      rcases Finset.mem_union.mp hv with hp | he
      · exact h.1 (Finset.mem_image_of_mem _ hp)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        exact hi
    · intro hn
      exact Finset.mem_image.mpr ⟨(n, []), Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨n, hn, rfl⟩)), rfl⟩
  have hv : (project q).val = e.val := by
    funext n
    change (q.out n []).length - 1 = e.val n
    rw [hroot, Nat.add_sub_cancel]
  have he : project q = e := by
    change H.mk (project q).dom (project q).val = H.mk e.dom e.val
    rw [hd, hv]
  refine ⟨q, ⟨?_, ?_⟩, ⟨Finset.subset_union_left, ?_, ?_⟩, he⟩
  · intro n hn
    rw [hd] at hn
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨n, hn, rfl⟩))
  · intro n hn s
    rw [hd] at hn
    have hn' : n ∉ (project p).dom := fun h' => hn (h.1 h')
    rw [hroot]
    simp only [q, List.length_append, extra, if_neg hn', List.length_replicate]
    omega
  · intro n s hs
    have hn : n ∈ (project p).dom := Finset.mem_image.mpr ⟨(n,s), hs, rfl⟩
    simp [q, extra, hn]
  · intro n s
    exact ⟨[], extra n s, by simp [q]⟩

private def atom (k : ℕ) : Noise :=
  ⟨{(0, [])}, fun _ _ => [k], by simp⟩

private theorem good (k : ℕ) : normal (atom k) := by
  simp [normal, atom, project]

end Noise435381

open Noise435381

theorem OMA.solution : type_of% @OMA.S_mo_435381_c2.main := by
  refine ⟨?_, ?_, liftBound, atom 0, atom 1, good 0, good 1, rfl, ?_⟩
  · intro p
    obtain ⟨q, hq, hr, _⟩ := liftBound p (project p)
      ⟨fun _ h => h, fun _ _ => rfl, fun _ => le_rfl⟩
    exact ⟨q, hq, hr⟩
  · intro p q hp h
    have he (n : ℕ) (hn : n ∈ (project p).dom) :
        (project q).val n = (project p).val n := by
      change (q.out n []).length - 1 = (p.out n []).length - 1
      rw [h.2.1 n [] (hp.1 n hn)]
    refine ⟨Finset.image_mono Prod.fst h.1, he, ?_⟩
    intro n
    by_cases hn : n ∈ (project p).dom
    · exact (he n hn).ge
    obtain ⟨a, b, hab⟩ := h.2.2 n []
    have hlen := hp.2 n hn a
    change (p.out n []).length - 1 ≤ (q.out n []).length - 1
    rw [hab, List.nil_append, List.length_append, List.length_append]
    omega
  · rintro ⟨r, h, k⟩
    have eq : ([0] : List ℕ) = [1] :=
      (h.2.1 0 [] (by simp [atom])).symm.trans (k.2.1 0 [] (by simp [atom]))
    simp at eq

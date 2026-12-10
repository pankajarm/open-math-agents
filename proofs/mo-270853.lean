import OMAStatements.S_mo_270853
import Mathlib

namespace OMA.W207b

theorem keyL (m n : ℕ) (hmn : m < n) (v b : Fin m → ℂ) (hc : ∀ i j, v i = v j → b i = b j)
    (s : Finset ℂ) (hs : ∀ z, z ∈ s ↔ ∃ i, v i = z) (i : Fin m) :
    ∑ j : Fin (n + 1), v i ^ j.val *
      (Lagrange.interpolate s id (OMA.S_mo_270853.nodeValue v b)).coeff j.val = b i := by
  set p := Lagrange.interpolate s id (OMA.S_mo_270853.nodeValue v b) with hp
  have hinj : Set.InjOn (id : ℂ → ℂ) (s : Set ℂ) := fun x _ y _ h => h
  have hdeg : p.degree < s.card := Lagrange.degree_interpolate_lt _ hinj
  have hsub : s = Finset.univ.image v := by
    ext z; rw [hs z]; simp
  have hcard : s.card ≤ m := by
    rw [hsub]; exact (Finset.card_image_le).trans (by simp)
  have hnat : p.natDegree < n + 1 := by
    have : p.degree ≤ (m : WithBot ℕ) := by
      refine (le_of_lt hdeg).trans ?_
      exact_mod_cast hcard
    have := Polynomial.natDegree_le_of_degree_le this
    omega
  have hev := Polynomial.eval_eq_sum_range' hnat (v i)
  have hmem : v i ∈ s := (hs _).2 ⟨i, rfl⟩
  have hnode : p.eval (v i) = OMA.S_mo_270853.nodeValue v b (v i) :=
    Lagrange.eval_interpolate_at_node (v := id) (OMA.S_mo_270853.nodeValue v b) hinj hmem
  have hnv : OMA.S_mo_270853.nodeValue v b (v i) = b i := by
    unfold OMA.S_mo_270853.nodeValue
    have h : ∃ k, v k = v i := ⟨i, rfl⟩
    rw [dif_pos h]
    exact hc _ _ h.choose_spec
  rw [← hnv, ← hnode, hev, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end OMA.W207b

theorem OMA.solution : type_of% @OMA.S_mo_270853.main := by
  intro m n a b hmn _ v
  constructor
  · rintro ⟨x, hx⟩
    have hc : ∀ i j, v i = v j → b i = b j := by
      intro i j h; rw [← hx i, ← hx j, h]
    exact ⟨hc, fun s hs i => OMA.W207b.keyL m n hmn v b hc s hs i⟩
  · rintro ⟨_, h2⟩
    exact ⟨fun j => (Lagrange.interpolate (Finset.univ.image v) id
      (OMA.S_mo_270853.nodeValue v b)).coeff j.val,
      h2 _ (fun z => by simp)⟩

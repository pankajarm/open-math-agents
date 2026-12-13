import OMAStatements.S_mo_328241
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_328241

theorem OMA.cofcod_val (k : ℕ) (i : Fin (k + 2)) (j : Fin (k + 1)) (x : Fin (k + 2)) :
    ((coface k i) ((codegen k j) x)).val =
      (if x.val ≤ j.val then (if x.val < i.val then x.val else x.val + 1)
        else (if x.val - 1 < i.val then x.val - 1 else x.val)) := by
  have h1 : ∀ y : Fin (k + 1), ((coface k i) y).val = if y.val < i.val then y.val else y.val + 1 := by
    intro y; by_cases h : y.val < i.val <;> simp [coface, h]
  have h2 : ((codegen k j) x).val = if x.val ≤ j.val then x.val else x.val - 1 := by
    change ((if h : x.val ≤ j.val then (⟨x.val, by omega⟩ : Fin (k + 1))
      else ⟨x.val - 1, by omega⟩) : Fin (k + 1)).val = _
    by_cases h : x.val ≤ j.val
    · rw [dif_pos h, if_pos h]
    · rw [dif_neg h, if_neg h]
  rw [h1, h2]
  split_ifs <;> omega

theorem OMA.strictMono_fin_id {m : ℕ} (f : Fin (m + 1) →o Fin (m + 1)) (hs : StrictMono f)
    (hsurj : Function.Surjective f) : f = OrderHom.id := by
  have hb : Function.Bijective f := ⟨hs.injective, hsurj⟩
  let e := Equiv.ofBijective f hb
  have hg : StrictMono e.symm := by
    intro a b hab
    by_contra h
    push Not at h
    have := hs.monotone h
    simp only [e, Equiv.ofBijective_apply_symm_apply] at this
    exact absurd hab (not_lt.2 this)
  ext x
  have h1 : x ≤ f x := hs.le_apply
  have h2 : x ≤ e.symm x := hg.le_apply
  have h3 : f (e.symm x) = x := Equiv.ofBijective_apply_symm_apply f hb x
  have h4 : f x ≤ f (e.symm x) := hs.monotone h2
  rw [h3] at h4
  simp only [OrderHom.id_coe, id_eq]
  exact congrArg Fin.val (le_antisymm h4 h1)

theorem OMA.gen_aux : ∀ N : ℕ, ∀ (m n : ℕ) (f : Fin (m + 1) →o Fin (n + 1)), m + n ≤ N →
    Generated f := by
  intro N
  induction N with
  | zero =>
    intro m n f h
    obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    have : f = OrderHom.id := by
      ext x; simp [Fin.fin_one_eq_zero x]
    rw [this]; exact Generated.id 0
  | succ N ih =>
    intro m n f hmn
    by_cases hc : ∃ j : ℕ, ∃ h : j + 1 < m + 1, f ⟨j, by omega⟩ = f ⟨j + 1, h⟩
    · obtain ⟨j, hj, hfj⟩ := hc
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      let f' := f.comp (coface k ⟨j + 1, by omega⟩)
      have hf : f = f'.comp (codegen k ⟨j, by omega⟩) := by
        ext x
        simp only [f', OrderHom.comp_coe, Function.comp_apply]
        have hv := OMA.cofcod_val k ⟨j + 1, by omega⟩ ⟨j, by omega⟩ x
        simp only at hv
        by_cases hx : x.val = j + 1
        · have e1 : (coface k ⟨j + 1, by omega⟩) ((codegen k ⟨j, by omega⟩) x) = ⟨j, by omega⟩ := by
            apply Fin.ext; rw [hv]; split_ifs <;> simp_all
          have e2 : x = ⟨j + 1, hj⟩ := Fin.ext hx
          rw [e1]; subst e2; rw [hfj]
        · have e1 : (coface k ⟨j + 1, by omega⟩) ((codegen k ⟨j, by omega⟩) x) = x := by
            apply Fin.ext; rw [hv]; split_ifs <;> omega
          rw [e1]
      rw [hf]
      exact Generated.comp (ih k n f' (by omega)) (Generated.codegen k _)
    · push Not at hc
      have hs : StrictMono f := by
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        exact lt_of_le_of_ne (f.monotone (Fin.castSucc_le_succ i)) (by
          have := hc i.val (by omega)
          exact this)
      by_cases hsurj : Function.Surjective f
      · have hcard : m + 1 = n + 1 := by
          have := Fintype.card_congr (Equiv.ofBijective f ⟨hs.injective, hsurj⟩)
          simpa using this
        obtain rfl : m = n := by omega
        rw [OMA.strictMono_fin_id f hs hsurj]
        exact Generated.id m
      · simp only [Function.Surjective, not_forall, not_exists] at hsurj
        obtain ⟨v, hv⟩ := hsurj
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
          rcases n with _ | k
          · exact absurd (Fin.fin_one_eq_zero (f 0)) (by
              intro h; exact hv 0 (by rw [h, Fin.fin_one_eq_zero v]))
          · exact ⟨k, rfl⟩
        let jj : Fin (k + 1) := ⟨min v.val k, by omega⟩
        let f' := (codegen k jj).comp f
        have hf : f = (coface k v).comp f' := by
          ext x
          simp only [f', OrderHom.comp_coe, Function.comp_apply]
          have hne : (f x).val ≠ v.val := fun h => hv x (Fin.ext h)
          have hval := OMA.cofcod_val k v jj (f x)
          simp only [jj] at hval
          rw [hval]
          split_ifs <;> omega
        rw [hf]
        exact Generated.comp (Generated.coface k v) (ih m k f' (by omega))

theorem OMA.solution : type_of% @OMA.S_mo_328241.main := by
  intro m n f
  exact OMA.gen_aux (m + n) m n f le_rfl

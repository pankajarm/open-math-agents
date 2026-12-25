import OMAStatements.S_mo_68785
import Mathlib

open OMA.S_mo_68785 in
theorem OMA.solution : type_of% @OMA.S_mo_68785.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h1D N _ hstep hD hN n hn hnN
    have key : ∀ d m, 1 ≤ m → m + d = N → h1 m = 0 := by
      intro d
      induction d with
      | zero =>
        intro m _ h
        have : m = N := by omega
        rw [this]; exact hN
      | succ d ih =>
        intro m hm h
        have a := hstep m hm
        have b := hD m hm
        have c := ih (m+1) (by omega) (by omega)
        omega
    exact key (N - n) n hn (by omega)
  · intro K H0L H0D H1LD _ _ _ _ _ _ _ _ r δ h y
    have : y ∈ LinearMap.ker δ := Subsingleton.elim _ _
    rw [← h] at this
    exact this
  · intro I R _ g s t hs hst
    refine ⟨fun i => Units.mkOfMulEqOne (s i) (t i) (hst i), fun i j => ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    ext
    simpa using (hs i j).symm
  · have h0 : p1p1Restr (1, -1) = 0 := by
      show (1:ℤ) + -1 = 0
      norm_num
    have hne : ((1 : ℤ), (-1 : ℤ)) ≠ (0, 0) := by decide
    refine ⟨?_, h0, hne, ⟨?_⟩⟩
    · intro hi
      apply hne
      exact hi (h0.trans (map_zero p1p1Restr).symm)
    · exact
        { toFun := fun x => x.1.1
          invFun := fun k => ⟨(k, -k), by
            show k + -k = 0
            ring⟩
          left_inv := by
            rintro ⟨⟨a, b⟩, h⟩
            have h' : a + b = 0 := h
            apply Subtype.ext
            exact Prod.ext rfl (show -a = b by omega)
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl }
  · decide

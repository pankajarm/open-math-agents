import OMAStatements.S_mo_35259_c2
open OMA.S_mo_35259_c2

theorem OMA.solution : type_of% @OMA.S_mo_35259_c2.main := by
  classical
  intro n k w b hw hb
  let σ := (Tuple.sort b).symm
  have sorted (i j : Fin n) (lt : b i < b j) : σ i < σ j := by
    by_contra! h
    have h' := Tuple.monotone_sort b h
    simp [σ] at h'
    exact lt.not_ge h'
  have test (S : Finset (Fin n)) : face w b ⊆ facet w S ↔
      ∀ i ∈ S, ∀ j ∉ S, b i < b j := by
    constructor
    · intro inc i hi j hj
      have cone : facet w S ⊆ {x : Fin n → ℝ | x i ≤ x j} := by
        apply convexHull_min
        · rintro _ ⟨π, rfl, hπ⟩
          exact (hw (hπ i hi j hj)).le
        · intro x hx y hy a d ha hd _
          change a * x i + d * y i ≤ a * x j + d * y j
          exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hd)
      have crit (π : Equiv.Perm (Fin n)) (hπ : ∀ u v, b u < b v → π u < π v) :
          π i < π j := by
        have h : w (π i) ≤ w (π j) := cone (inc
          (subset_convexHull ℝ _ (show w ∘ π ∈ _ from ⟨π, rfl, hπ⟩)))
        exact lt_of_le_of_ne (hw.le_iff_le.mp h)
          (fun he => hj ((π.injective he) ▸ hi))
      have s := crit σ sorted
      rcases lt_trichotomy (b i) (b j) with h|h|h
      · exact h
      · have same (u : Fin n) : b (Equiv.swap i j u) = b u := by
          simp only [Equiv.swap_apply_def]
          split
          · subst u
            exact h.symm
          · split
            · subst u
              exact h
            · rfl
        have t := crit ((Equiv.swap i j).trans σ) (by
          intro u v huv
          apply sorted
          rwa [same, same])
        simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at t
        exact (s.not_ge t.le).elim
      · exact (s.not_ge (sorted _ _ h).le).elim
    · intro cut
      apply convexHull_mono
      rintro _ ⟨π, rfl, hπ⟩
      exact ⟨π, rfl, fun i hi j hj => hπ i j (cut i hi j hj)⟩
  refine ⟨test, ?_⟩
  let C := {S : Finset (Fin n) // S.Nonempty ∧ S ≠ Finset.univ ∧ face w b ⊆ facet w S}
  let cut (t : Fin k) := Finset.univ.filter (fun i => (b i).val ≤ t.val)
  have mem (t : Fin k) (i : Fin n) : i ∈ cut t ↔ (b i).val ≤ t.val := by simp [cut]
  have valid (t : Fin k) : (cut t).Nonempty ∧ cut t ≠ Finset.univ ∧
      face w b ⊆ facet w (cut t) := by
    obtain ⟨x, hx⟩ := hb t.castSucc
    obtain ⟨y, hy⟩ := hb (Fin.last k)
    refine ⟨⟨x, (mem t x).mpr (by simp [hx])⟩, ?_, (test _).mpr ?_⟩
    · intro hc
      have h := (mem t y).mp (hc.symm ▸ Finset.mem_univ y)
      rw [hy, Fin.val_last] at h
      exact t.isLt.not_ge h
    · intro i hi j hj
      exact Nat.lt_of_le_of_lt ((mem t i).mp hi) (lt_of_not_ge (mt (mem t j).mpr hj))
  let f (t : Fin k) : C := ⟨cut t, valid t⟩
  have mono {u v : Fin k} (he : f u = f v) : u.val ≤ v.val := by
    obtain ⟨x,hx⟩ := hb u.castSucc
    have he' : cut u = cut v := congrArg Subtype.val he
    have h := (mem v x).mp (he' ▸ (mem u x).mpr (by simp [hx]))
    simpa [hx] using h
  have inj : Function.Injective f := fun _ _ e => Fin.ext (le_antisymm (mono e) (mono e.symm))
  have sur : Function.Surjective f := by
    rintro ⟨S,hne,hu,hs⟩
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image b hne
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
      by_contra! h
      exact hu (Finset.eq_univ_of_forall h)
    have bounds := (test _).mp hs i hi
    let t : Fin k := ⟨(b i).val, lt_of_lt_of_le (bounds j hj) (Nat.le_of_lt_succ (b j).isLt)⟩
    refine ⟨t, Subtype.ext ?_⟩
    change cut t = S
    ext j
    rw [mem]
    exact ⟨fun h => Classical.byContradiction fun hj => (bounds j hj).not_ge h, hmax j⟩
  have hc := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  simpa [C] using hc.symm

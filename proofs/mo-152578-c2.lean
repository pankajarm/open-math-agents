import OMAStatements.S_mo_152578_c2
import Mathlib.Data.Fintype.Sum

open OMA.S_mo_152578_c2

theorem OMA.solution : type_of% @OMA.S_mo_152578_c2.main := by
  intro V G n c d symm live onto hc hd optimal
  constructor
  · intro S T cover
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi⟩ := hs
      obtain ⟨u,hu⟩ := onto i
      obtain ⟨v,hv⟩ := live u
      let t : ↥T := ⟨d v, cover i hi (d v) ⟨u,v,hv,hu,rfl⟩⟩
      let f : V → Sum {i // i ∉ S} ↥T := fun x =>
        if h : c x ∈ S then .inr (if k : d x ∈ T then ⟨d x,k⟩ else t)
        else .inl ⟨c x,h⟩
      have good : proper G f := by
        intro x y hxy eq
        by_cases hx : c x ∈ S
        · by_cases hy : c y ∈ S
          · have tx := cover (c y) hy (d x) ⟨y,x,symm x y hxy,rfl,rfl⟩
            have ty := cover (c x) hx (d y) ⟨x,y,hxy,rfl,rfl⟩
            simp [f,hx,hy,tx,ty] at eq
            exact hd x y hxy eq
          · simp [f,hx,hy] at eq
        · by_cases hy : c y ∈ S
          · simp [f,hx,hy] at eq
          · simp [f,hx,hy] at eq
            exact hc x y hxy eq
      have bound := optimal _ f good
      rw [Fintype.card_sum, Fintype.card_subtype_compl (fun i => i ∈ S),
        Fintype.card_fin, Fintype.card_coe, Fintype.card_coe] at bound
      have size : S.card ≤ n := by simpa using (Finset.card_le_univ S)
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  · intro e i j
    constructor
    · rintro ⟨u,v,h,hu,hv⟩ he
      apply hc u v h
      apply e.injective
      exact (congrArg e hu).trans (he.trans hv.symm)
    · intro hij
      let k := e.symm j
      have hik : i ≠ k := by
        intro he
        apply hij
        rw [he]
        exact e.apply_symm_apply j
      by_cases h : edge G c (e ∘ c) i j
      · exact h
      let g : V → {x // x ≠ k} := fun x =>
        if p : c x = k then ⟨i,hik⟩ else ⟨c x,p⟩
      have good : proper G g := by
        intro x y hxy eq
        by_cases hx : c x = k
        · by_cases hy : c y = k
          · exact hc x y hxy (hx.trans hy.symm)
          · simp [g,hx,hy] at eq
            exact h ⟨y,x,symm x y hxy,eq.symm,by simp [hx,k]⟩
        · by_cases hy : c y = k
          · simp [g,hx,hy] at eq
            exact h ⟨x,y,hxy,eq,by simp [hy,k]⟩
          · simp [g,hx,hy] at eq
            exact hc x y hxy eq
      have hl := optimal _ g good
      have hu := Fintype.card_subtype_lt (p := fun x => x ≠ k) (x := k)
        (fun p => p rfl)
      rw [Fintype.card_fin] at hu
      omega

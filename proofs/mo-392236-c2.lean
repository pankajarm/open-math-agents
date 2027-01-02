import OMAStatements.S_mo_392236_c2
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Count
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Image

open OMA.S_mo_392236_c2

variable {n : ℕ}

private theorem degreeAdd (v : Fin n) (l : List (Fin n)) :
    deg (v::l) = inc v (deg l) := by
  funext w
  by_cases h : v = w
  · subst w; simp [deg,inc,List.count_cons]
  · simp [deg,inc,List.count_cons,h,Ne.symm h]

private theorem enters (es : List (Arc n)) (v : Fin n) (d : Vec n) :
    d ∈ (table es).image (inc v) ↔ d v ≠ 0 ∧ predVec v d ∈ table es := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c,hc,rfl⟩
    refine ⟨by simp [inc],?_⟩
    have eq : predVec v (inc v c) = c := by funext w; simp [inc,predVec]
    exact eq.symm ▸ hc
  · rintro ⟨h,hm⟩
    refine ⟨predVec v d,hm,?_⟩
    funext w
    by_cases e : v = w
    · subst w; simp [inc,predVec,Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
    · simp [inc,predVec,e]

private theorem reconstruct (es : List (Arc n)) (d : Vec n) (hd : d ∈ table es) :
    fits es (recover es d) ∧ deg (recover es d) = d := by
  induction es generalizing d with
  | nil =>
    simp [table] at hd
    subst d
    exact ⟨trivial, by funext w; simp [deg,recover]⟩
  | cons e es ih =>
    have step (v : Fin n) (hv : v = e.1 ∨ v = e.2)
        (h : d ∈ (table es).image (inc v)) :
        fits (e::es) (v :: recover es (predVec v d)) ∧
        deg (v :: recover es (predVec v d)) = d := by
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h
      have ep : predVec v (inc v c) = c := by funext w; simp [inc,predVec]
      rw [ep,degreeAdd,(ih c hc).2]
      exact ⟨⟨hv,(ih c hc).1⟩,rfl⟩
    rw [recover]
    split
    · next h => exact step e.1 (Or.inl rfl) ((enters _ _ _).mpr h)
    · next h =>
      have hor := Finset.mem_union.mp (show d ∈ (table es).image (inc e.1) ∪
          (table es).image (inc e.2) from hd)
      exact step e.2 (Or.inr rfl) (hor.resolve_left (fun hk => h ((enters _ _ _).mp hk)))

private theorem covers (es : List (Arc n)) (l : List (Fin n)) (h : fits es l) :
    deg l ∈ table es := by
  induction es generalizing l with
  | nil =>
    cases l with
    | nil =>
      simp [table]
      funext i
      simp [deg]
    | cons => exact False.elim h
  | cons e es ih =>
    cases l with
    | nil => exact False.elim h
    | cons v l =>
      obtain ⟨hv,hl⟩ := h
      rw [degreeAdd,table]
      apply Finset.mem_union.mpr
      rcases hv with rfl | rfl
      · exact Or.inl (Finset.mem_image_of_mem _ (ih _ hl))
      · exact Or.inr (Finset.mem_image_of_mem _ (ih _ hl))

theorem OMA.solution : type_of% @OMA.S_mo_392236_c2.main := by
  intro n es
  refine ⟨?_, reconstruct es, ?_, ?_⟩
  · intro d
    constructor
    · intro hd
      exact ⟨recover es d,reconstruct es d hd⟩
    · rintro ⟨l,h,rfl⟩
      exact covers es l h
  · intro d r
    simp only [width,Finset.sup_le_iff,Finset.mem_univ,forall_true_left]
    constructor <;> intro h i j <;> specialize h i j <;> omega
  · have h : fits es (es.map Prod.fst) := by
      induction es with
      | nil => trivial
      | cons e es ih => exact ⟨Or.inl rfl,ih⟩
    obtain ⟨d,hd,hmin⟩ := Finset.exists_min_image (table es) width
      ⟨_,covers es _ h⟩
    refine ⟨d,hd,(reconstruct es d hd).1,?_⟩
    intro l hl
    rw [(reconstruct es d hd).2]
    exact hmin _ (covers es _ hl)

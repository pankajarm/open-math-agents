import OMAStatements.S_arxiv_2112_11170_c2
import Mathlib.Data.Set.Basic

open OMA.S_arxiv_2112_11170_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11170_c2.main := by
  intro X P _ V thick zero sum closed finite real direct properties ideals
  constructor
  · intro I hi
    obtain ⟨hz,add,detect⟩ := properties I hi
    constructor
    · rintro p q ⟨x,hx,hp⟩ h
      exact ⟨x,hx,closed x _ _ hp h⟩
    · have gather (ps : List P) (hp : ∀ p ∈ ps, unionSupp V I p) :
          ∃ y, I y ∧ ∀ p ∈ ps, V y p := by
        induction ps with
        | nil => exact ⟨zero,hz,fun p h => by simp at h⟩
        | cons p ps ih =>
          obtain ⟨x,hx,vx⟩ := hp p (List.mem_cons_self)
          obtain ⟨y,hy,vy⟩ := ih (fun q h => hp q (List.mem_cons_of_mem _ h))
          refine ⟨sum x y,add x y hx hy,?_⟩
          intro q h
          apply (direct _ _ _).mpr
          rcases List.mem_cons.mp h with rfl|h
          · exact Or.inl vx
          · exact Or.inr (vy q h)
      funext x
      apply propext
      constructor
      · intro h
        obtain ⟨ps,hps⟩ := finite x
        obtain ⟨y,hy,vy⟩ := gather ps (fun p hp => h p ((hps p).mpr ⟨p,hp,le_rfl⟩))
        apply detect x y hy
        intro q hq
        obtain ⟨p,hp,le⟩ := (hps q).mp hq
        exact closed y _ _ (vy p hp) le
      · exact fun hx q hq => ⟨x,hx,hq⟩
  · intro S hs
    refine ⟨ideals _ hs,?_⟩
    funext p
    apply propext
    constructor
    · rintro ⟨x,hx,vx⟩
      exact hx p vx
    · intro hp
      obtain ⟨x,h⟩ := real p
      exact ⟨x,fun q hq => hs p q hp ((h q).mp hq),(h p).mpr le_rfl⟩

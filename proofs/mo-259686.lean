import OMAStatements.S_mo_259686
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_259686.main := by
  intro X
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hne
      rw [not_nonempty_iff] at hne
      obtain ⟨p, _⟩ := (h Empty (fun _ => Unit)).2 (fun x => isEmptyElim x)
      exact isEmptyElim p.1
    · refine ⟨fun a b => ?_⟩
      by_contra hab
      classical
      obtain ⟨p, hp⟩ := (h Bool (fun _ => Unit)).2 (fun x => ⟨decide (x = a), ()⟩)
      have ha := congrArg Sigma.fst (congrFun hp a)
      have hb := congrArg Sigma.fst (congrFun hp b)
      simp at ha hb
      rw [ha] at hb
      simp [Ne.symm hab] at hb
  · rintro ⟨⟨x₀⟩, hs⟩
    intro ι Y
    constructor
    · rintro ⟨i, f⟩ ⟨j, g⟩ hfg
      have h0 := congrFun hfg x₀
      simp only [Sigma.mk.inj_iff] at h0
      obtain ⟨rfl, h1⟩ := h0
      have : f = g := by
        funext x
        rw [Subsingleton.elim x x₀]
        exact eq_of_heq h1
      rw [this]
    · intro F
      refine ⟨⟨(F x₀).1, fun x => (Subsingleton.elim x x₀) ▸ (F x₀).2⟩, ?_⟩
      funext x
      obtain rfl := Subsingleton.elim x x₀
      rfl

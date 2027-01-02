import OMAStatements.S_mo_280326_c2
import Mathlib.Init

open OMA.S_mo_280326_c2

private theorem planar (n : Nat) : Build 0 (n+3) [] (n+1) n := by
  induction n with
  | zero => exact Build.pants
  | succ n ih => exact Build.attach ih

private theorem smooth (g b p k : Nat) (h : 3 ≤ 2*g+b)
    (hp : p+2 = 2*g+b) (hk : k+3 = 3*g+b) : Build g b [] p k := by
  induction g generalizing b k with
  | zero =>
    have hb : b = k+3 := by omega
    have he : p = k+1 := by omega
    rw [hb,he]
    exact planar k
  | succ g ih =>
    cases k with
    | zero => omega
    | succ k => exact Build.handle (ih (b+2) k (by omega) (by omega) (by omega))

theorem OMA.solution : type_of% @OMA.S_mo_280326_c2.main := by
  intro g b cs p k
  constructor
  · intro h
    induction h with
    | pants => simp
    | attach _ ih =>
      obtain ⟨h1,h2,h3,h4⟩ := ih
      exact ⟨by omega,h2,by omega,by omega⟩
    | handle _ ih =>
      obtain ⟨h1,h2,h3,h4⟩ := ih
      exact ⟨by omega,h2,by omega,by omega⟩
    | cap hm _ ih =>
      obtain ⟨h1,h2,h3,h4⟩ := ih
      rw [List.length_cons]
      exact ⟨by omega,by simp [hm]; exact h2,by omega,by omega⟩
  · rintro ⟨h,hcs,hp,hk⟩
    induction cs generalizing b with
    | nil =>
      simp only [List.length_nil,Nat.add_zero] at h hp hk
      exact smooth g b p k h hp hk
    | cons m cs ih =>
      simp only [List.length_cons] at h hp hk
      apply Build.cap (hcs m (by simp))
      exact ih (b+1) (by omega) (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
        (by omega) (by omega)

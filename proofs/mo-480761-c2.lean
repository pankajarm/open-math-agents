import OMAStatements.S_mo_480761_c2
import Mathlib.Algebra.Group.Equiv.Basic

open OMA.S_mo_480761_c2

private lemma recover {A B C D E : Type} [Group A] [Group B] [Group C] [Group D] [Group E]
    {i : A →* C} {j : B →* C} {d : B →* D} {e : A →* E}
    {r : C →* A} {u : D →* A} {s : C →* B} {v : E →* B}
    (P : Glued j d r u) (Q : Glued i e s v) (hv : Function.Surjective v)
    (ri : ∀ a, r (i a) = a) (sj : ∀ b, s (j b) = b) :
    ∀ c, i (r c) = c := by
  have fixed (c : C) : s (i (r c)) = s c := by
    have agree (a : A) : (s.comp (i.comp r)) (i a) = v (e a) := by
      change s (i (r (i a))) = _
      rw [ri, Q.1]
    obtain ⟨b,hb,he⟩ := Q.2 B (s.comp (i.comp r)) v agree
    obtain ⟨z,hz⟩ := hv (s c)
    calc
      s (i (r c)) = b (s c) := (hb c).symm
      _ = s c := by rw [← hz, he]
  let w := j.comp (s.comp (i.comp u))
  have compat (b : B) : MonoidHom.id C (j b) = w (d b) := by
    change j b = j (s (i (u (d b))))
    rw [← P.1, fixed, sj]
  obtain ⟨a,ha,_⟩ := P.2 C (MonoidHom.id C) w compat
  have h (c : C) : a (r c) = c := ha c
  intro c
  calc
    i (r c) = a (r (i (r c))) := (h _).symm
    _ = c := by rw [ri,h]

theorem OMA.solution : type_of% @OMA.S_mo_480761_c2.main := by
  intro A B C D E _ _ _ _ _ i j d e r u s v P Q hu hv ri sj m l m' l' hm hl
  have ir := recover P Q hv ri sj
  have js := recover Q P hu sj ri
  have bijI : Function.Bijective i :=
    ⟨Function.LeftInverse.injective (g := r) ri, fun c => ⟨r c, ir c⟩⟩
  have bijJ : Function.Bijective j :=
    ⟨Function.LeftInverse.injective (g := s) sj, fun c => ⟨s c, js c⟩⟩
  let f : A ≃* B := {
    toFun := fun a => s (i a)
    invFun := fun b => r (j b)
    left_inv := fun a => (congrArg r (js (i a))).trans (ri a)
    right_inv := fun b => (congrArg s (ir (j b))).trans (sj b)
    map_mul' := fun a b => by rw [map_mul, map_mul] }
  have comm (a : A) : j (f a) = i a := js _
  exact ⟨bijI,bijJ,f,comm,bijJ.1 ((comm m).trans hm),bijJ.1 ((comm l).trans hl)⟩

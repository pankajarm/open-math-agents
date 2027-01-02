import OMAStatements.S_mo_351366_c2
import Mathlib.Algebra.Group.Submonoid.Basic

open OMA.S_mo_351366_c2

open Letter
variable {M : Type} [Monoid M] {W : Submonoid M}

private abbrev C (W : Submonoid M) := conn W (fun u => u ∈ W)

private theorem cancel (w : W) :
    C W [f w.val,b w] [] ∧ C W [b w,f w.val] [] := by
  have id : (1:M) ∈ W := W.one_mem
  constructor
  · have h : C W [f 1,b 1] [f w.val,b w] := by
      apply conn.ladder
      refine bridge.forward (v := w.val) id rfl ?_
      exact bridge.backward w.property (by simp) (bridge.nil id)
    exact h.symm.trans (conn.fi.append conn.bi)
  · have h : C W [b w,f w.val] [b 1,f 1] := by
      apply conn.ladder
      refine bridge.backward (v := w.val) id (by simp) ?_
      exact bridge.forward w.property rfl (bridge.nil id)
    exact h.trans (conn.bi.append conn.fi)

private theorem slide {a c : W} {u v : M} (h : a.val*u = v*c.val) :
    C W [b a,f v] [f u,b c] := by
  have mid : C W [f v,f c.val] [f a.val,f u] := by
    apply (conn.fm _ _).trans
    rw [← h]
    exact (conn.fm _ _).symm
  have insert : C W [b a,f v] [b a,f v,f c.val,b c] :=
    (conn.refl [b a,f v]).append (cancel c).1.symm
  have middle : C W [b a,f v,f c.val,b c] [b a,f a.val,f u,b c] :=
    (conn.refl [b a]).append (mid.append (conn.refl [b c]))
  exact insert.trans (middle.trans ((cancel a).2.append (conn.refl [f u,b c])))

private theorem move {u t : M} {l r : Word W} (h : bridge W (fun _ => True) u l r t) :
    C W (l ++ [f t]) (f u :: r) := by
  induction h with
  | nil => exact conn.refl _
  | @forward u v t a c l r _ eq _ ih =>
    have step : C W [f a,f v] [f u,f c] := by
      apply (conn.fm _ _).trans
      rw [eq]
      exact (conn.fm _ _).symm
    exact ((conn.refl [f a]).append ih).trans (step.append (conn.refl r))
  | @backward u v t a c l r _ eq _ ih =>
    exact ((conn.refl [b a]).append ih).trans ((slide eq).append (conn.refl r))

private theorem replaceLadders {P Q : M → Prop}
    (h : ∀ {l r}, bridge W P 1 l r 1 → conn W Q l r)
    {l r : Word W} (e : conn W P l r) : conn W Q l r := by
  induction e with
  | refl _ => exact conn.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | append _ _ ih jh => exact ih.append jh
  | fi => exact conn.fi
  | bi => exact conn.bi
  | fm _ _ => exact conn.fm _ _
  | bm _ _ => exact conn.bm _ _
  | ladder b => exact h b

private theorem relax {u v : M} {l r : Word W} (h : bridge W (fun u => u ∈ W) u l r v) :
    bridge W (fun _ => True) u l r v := by
  induction h with
  | nil => exact bridge.nil trivial
  | forward _ he _ ih => exact bridge.forward trivial he ih
  | backward _ he _ ih => exact bridge.backward trivial he ih

theorem OMA.solution : type_of% @OMA.S_mo_351366_c2.main := by
  intro M m W l r
  constructor
  · apply replaceLadders
    intro a c h
    have left : C W (a ++ [f 1]) a := by
      simpa using (conn.refl (V := fun u => u ∈ W) a).append conn.fi
    have right : C W (f 1 :: c) c := conn.fi.append (conn.refl c)
    exact left.symm.trans ((move h).trans right)
  · apply replaceLadders
    intro a c h
    apply conn.ladder
    exact relax h

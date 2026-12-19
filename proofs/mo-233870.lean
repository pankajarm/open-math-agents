import OMAStatements.S_mo_233870
import Mathlib
-- Credit: @pankajarm

namespace OMA.X266w1

open OMA.S_mo_233870

theorem jetCongr {T F : Type} (C : Calculus T F) {u v w : T → F} (h : C.jet u v)
    (hvw : ∀ t, v t = w t) : C.jet u w := by
  have : v = w := funext hvw
  subst this
  exact h

theorem flowNegO {T F : Type} {C : Calculus T F} {X : F → F} (P : Flow C X) (g : F) :
    P.atT (C.neg C.o) g = g := by
  have := P.inv C.o g
  rwa [P.start] at this

theorem stepOne {T F : Type} (C : Calculus T F) (X Y : F → F)
    (P : Flow C X) (B : T → F → F) (hBo : B C.o = Y)
    (hB : ∀ u v, C.jet u v →
      C.jet (fun t => B t (u t)) (fun t =>
        C.add (C.add (C.minus (X (B t (u t)))) (B t (X (u t)))) (B t (v t))))
    (hBm : ∀ t f, B t (C.minus f) = C.minus (B t f)) :
    ∀ t f, B t f = P.atT (C.neg t) (Y (P.atT t f)) := by
  have key : ∀ g t, P.atT t (B t (P.atT (C.neg t) g)) = Y g := by
    intro g
    have h1 := hB _ _ (P.backward g)
    have h2 : C.jet (fun t => B t (P.atT (C.neg t) g))
        (fun t => C.minus (X (B t (P.atT (C.neg t) g)))) := by
      refine jetCongr C h1 (fun t => ?_)
      simp only [hBm]
      rw [C.assoc, C.cancel, C.right]
    have h3 := P.forward _ _ h2
    have h4 := C.flat _ _ h3 (fun t => by simp only [C.cancel, P.zero])
    intro t
    rw [h4 t]
    simp only [P.start, hBo, flowNegO]
  intro t f
  rw [← key (P.atT t f) t, P.inv, P.inv]

end OMA.X266w1

theorem OMA.solution : type_of% @OMA.S_mo_233870.main := by
  intro T F C X Y P Q B hBo hB hBm hPm hPj t R s f0
  have S1 := OMA.X266w1.stepOne C X Y P B hBo hB hBm
  have key : ∀ f s, R.atT s (P.atT (C.neg t) (Q.atT (C.neg s) (P.atT t f))) = f := by
    intro f
    have h1 := hPj (C.neg t) _ _ (Q.backward (P.atT t f))
    have h2 : C.jet (fun s => P.atT (C.neg t) (Q.atT (C.neg s) (P.atT t f)))
        (fun s => C.minus (B t (P.atT (C.neg t) (Q.atT (C.neg s) (P.atT t f))))) := by
      refine OMA.X266w1.jetCongr C h1 (fun s => ?_)
      rw [hPm, S1, P.inv']
    have h3 := R.forward _ _ h2
    have h4 := C.flat _ _ h3 (fun s => by simp only [C.cancel, R.zero])
    intro s
    rw [h4 s, R.start, OMA.X266w1.flowNegO, P.inv]
  have := key (P.atT (C.neg t) (Q.atT s (P.atT t f0))) s
  rw [P.inv', Q.inv, P.inv] at this
  exact this

import OMAStatements.S_mo_160482
import Mathlib
-- Credit: @pankajarm

namespace OMA.X274w1d

open OMA.S_mo_160482

def actF (a : F) : Frame → F
  | .n => F.neg a
  | .b => F.box a
  | .u x => F.univ x a
  | .left q => F.arr a q
  | .right p => F.arr p a

def runF : List Frame → F → F
  | [], a => a
  | f :: fs, a => runF fs (actF a f)

def rel (s4 : Bool) (a b : F) : Prop := ∀ c, Der s4 (runF c a) ↔ Der s4 (runF c b)

def lsetoid (s4 : Bool) : Setoid F where
  r := rel s4
  iseqv := ⟨fun _ _ => Iff.rfl, fun h c => (h c).symm, fun h1 h2 c => (h1 c).trans (h2 c)⟩

theorem rel_frame (s4 : Bool) (f : Frame) (a b : F) (h : rel s4 a b) :
    rel s4 (actF a f) (actF b f) := fun c => h (f :: c)

theorem rel_arr (s4 : Bool) (a1 a2 b1 b2 : F) (h1 : rel s4 a1 b1) (h2 : rel s4 a2 b2) :
    rel s4 (F.arr a1 a2) (F.arr b1 b2) :=
  fun c => ((rel_frame s4 (.left a2) a1 b1 h1) c).trans ((rel_frame s4 (.right b1) a2 b2 h2) c)

def LM (s4 : Bool) : MatrixModel where
  A := Quotient (lsetoid s4)
  pred k l := Quotient.mk (lsetoid s4) (F.atom k l)
  N := Quotient.lift (fun a => Quotient.mk (lsetoid s4) (F.neg a))
    (fun a b h => Quotient.sound (rel_frame s4 .n a b h))
  I := Quotient.lift₂ (fun a b => Quotient.mk (lsetoid s4) (F.arr a b))
    (fun a1 a2 b1 b2 h1 h2 => Quotient.sound (rel_arr s4 a1 a2 b1 b2 h1 h2))
  B := Quotient.lift (fun a => Quotient.mk (lsetoid s4) (F.box a))
    (fun a b h => Quotient.sound (rel_frame s4 .b a b h))
  U x := Quotient.lift (fun a => Quotient.mk (lsetoid s4) (F.univ x a))
    (fun a b h => Quotient.sound (rel_frame s4 (.u x) a b h))
  D := Quotient.lift (Der s4) (fun _ _ h => propext (h []))

theorem val_LM (s4 : Bool) (p : F) : val (LM s4) p = Quotient.mk (lsetoid s4) p := by
  induction p with
  | atom k l => rfl
  | neg p ih => show (LM s4).N (val (LM s4) p) = _; rw [ih]; rfl
  | arr p q ih1 ih2 => show (LM s4).I (val (LM s4) p) (val (LM s4) q) = _; rw [ih1, ih2]; rfl
  | box p ih => show (LM s4).B (val (LM s4) p) = _; rw [ih]; rfl
  | univ x p ih => show (LM s4).U x (val (LM s4) p) = _; rw [ih]; rfl

theorem run_LM (s4 : Bool) (c : List Frame) (a : F) :
    run (LM s4) c (Quotient.mk (lsetoid s4) a) = Quotient.mk (lsetoid s4) (runF c a) := by
  induction c generalizing a with
  | nil => rfl
  | cons f fs ih =>
    have : act (LM s4) (Quotient.mk (lsetoid s4) a) f = Quotient.mk (lsetoid s4) (actF a f) := by
      cases f with
      | n => rfl
      | b => rfl
      | u x => rfl
      | left q => show (LM s4).I _ (val (LM s4) q) = _; rw [val_LM]; rfl
      | right p => show (LM s4).I (val (LM s4) p) _ = _; rw [val_LM]; rfl
    show run (LM s4) fs (act (LM s4) (Quotient.mk (lsetoid s4) a) f) = _
    rw [this, ih]; rfl

theorem LM_reduced (s4 : Bool) : reduced (LM s4) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | h a =>
  induction b using Quotient.inductionOn with
  | h b =>
  apply Quotient.sound
  intro c
  have := h c
  rw [run_LM, run_LM] at this
  exact this

theorem LM_adm (s4 : Bool) : admissible s4 (LM s4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [val_LM]; exact Der.ax hp
  · intro a b
    induction a using Quotient.inductionOn with
    | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
    exact fun h1 h2 => Der.mp h1 h2
  · intro a
    induction a using Quotient.inductionOn with
    | h a => exact fun h1 => Der.nec h1
  · intro x a
    induction a using Quotient.inductionOn with
    | h a => exact fun h1 => Der.gen x h1

theorem sound (s4 : Bool) (p : F) (hp : Der s4 p) (M : MatrixModel) (hM : admissible s4 M) :
    M.D (val M p) := by
  induction hp with
  | ax h => exact hM.1 _ h
  | mp _ _ ih1 ih2 => exact hM.2.1 _ _ ih1 ih2
  | nec _ ih => exact hM.2.2.1 _ ih
  | gen x _ ih => exact hM.2.2.2 x _ ih

end OMA.X274w1d

theorem OMA.solution : type_of% @OMA.S_mo_160482.main := by
  intro s4 p
  constructor
  · intro hp M hM _
    exact OMA.X274w1d.sound s4 p hp M hM
  · intro h
    have := h (OMA.X274w1d.LM s4) (OMA.X274w1d.LM_adm s4) (OMA.X274w1d.LM_reduced s4)
    rw [OMA.X274w1d.val_LM] at this
    exact this

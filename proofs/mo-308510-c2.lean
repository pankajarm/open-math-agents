import OMAStatements.S_mo_308510_c2
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_308510_c2

theorem OMA.solution : type_of% @OMA.S_mo_308510_c2.main := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨fun _ => true,fun _ => false,?_⟩
    intro e
    exact Bool.noConfusion (congrFun e ())
  · intro I D A F
    let L := {x : ∀ i, D i // ∀ i j (e : A i j), F i j e (x i) = x j}
    let p := fun i (x : L) => x.val i
    refine ⟨L,p,fun i j e t => t.property i j e,?_⟩
    intro T q hq
    let lift : T → L := fun t => ⟨fun i => q i t,fun i j e => hq i j e t⟩
    refine ⟨lift,fun i t => rfl,?_⟩
    intro h hh
    funext t
    apply Subtype.ext
    funext i
    exact hh i t
  · classical
    rintro ⟨P,p,hp⟩
    let q : Pointed → Unit → Bool := fun i _ =>
      if h : i.1 = P then !(p i (cast h i.2)) else true
    obtain ⟨h,hh⟩ := hp Unit q
    have hd := hh ⟨P,h ()⟩ ()
    change p ⟨P,h ()⟩ (h ()) = q ⟨P,h ()⟩ () at hd
    have hflip : p ⟨P,h ()⟩ (h ()) = !(p ⟨P,h ()⟩ (h ())) := by
      simpa [q] using hd
    cases e : p ⟨P,h ()⟩ (h ()) <;> simp [e] at hflip

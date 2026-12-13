import OMAStatements.S_mo_109284
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w6_109284

open OMA.S_mo_109284

theorem osw_cons (a b : Bool) (c : Crossing) (cs : List Crossing) :
    othersSelfWrithe a b (c :: cs) =
      (if sameComp a c.s1 c.s2 then
        if b then unorientedFactor c.s1 * unorientedFactor c.s2 * c.sign.val
        else c.sign.val
      else 0) + othersSelfWrithe a b cs := by
  simp [othersSelfWrithe]

theorem iaw_cons (c : Crossing) (cs : List Crossing) :
    interArcWrithe (c :: cs) =
      (match c.s1, c.s2 with
        | Strand.p1, Strand.p2 => c.sign.val
        | Strand.p2, Strand.p1 => c.sign.val
        | _, _ => 0) + interArcWrithe cs := by
  simp only [interArcWrithe, List.map_cons, List.sum_cons]
  obtain ⟨s1, s2, sg⟩ := c
  cases s1 <;> cases s2 <;> rfl

theorem osw_nil (a b : Bool) : othersSelfWrithe a b [] = 0 := rfl
theorem iaw_nil : interArcWrithe [] = 0 := rfl

theorem lemA (cs : List Crossing) :
    othersSelfWrithe true false cs - othersSelfWrithe false false cs = interArcWrithe cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [osw_cons, osw_cons, iaw_cons]
    obtain ⟨s1, s2, sg⟩ := c
    cases s1 <;> cases s2 <;> cases sg <;> simp [sameComp, Sign.val] <;> omega

theorem lemB (cs : List Crossing) :
    othersSelfWrithe false false cs - othersSelfWrithe true true cs = interArcWrithe cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [osw_cons, osw_cons, iaw_cons]
    obtain ⟨s1, s2, sg⟩ := c
    cases s1 <;> cases s2 <;> cases sg <;>
      simp [sameComp, Sign.val, unorientedFactor] <;> omega

theorem lemM (a b : Bool) (cs : List Crossing) :
    othersSelfWrithe a b (cs.map (fun c => { c with sign := c.sign.flip })) =
      -othersSelfWrithe a b cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, osw_cons, osw_cons, ih]
    obtain ⟨s1, s2, sg⟩ := c
    cases sg <;> simp [Sign.val, Sign.flip] <;> (try split_ifs) <;> (try simp) <;> (try ring)

theorem lemMI (cs : List Crossing) :
    interArcWrithe (cs.map (fun c => { c with sign := c.sign.flip })) =
      -interArcWrithe cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, iaw_cons, iaw_cons, ih]
    obtain ⟨s1, s2, sg⟩ := c
    cases s1 <;> cases s2 <;> cases sg <;> simp [Sign.val, Sign.flip] <;> omega

theorem lemApp (cs extra : List Crossing) :
    interArcWrithe (cs ++ extra) = interArcWrithe cs + interArcWrithe extra := by
  simp [interArcWrithe]

theorem lemDisj (extra : List Crossing) (h : ∀ c, c ∈ extra → isDisjointCrossing c = true) :
    interArcWrithe extra = 0 := by
  induction extra with
  | nil => rfl
  | cons c cs ih =>
    rw [iaw_cons, ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    have hc := h c List.mem_cons_self
    obtain ⟨s1, s2, sg⟩ := c
    cases s1 <;> cases s2 <;> simp_all [isDisjointCrossing]

theorem lemR1 (cs : List Crossing)
    (h : ∀ c, c ∈ cs → ¬((c.s1 = Strand.p1 ∧ c.s2 = Strand.p2) ∨
                              (c.s1 = Strand.p2 ∧ c.s2 = Strand.p1))) :
    interArcWrithe cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [iaw_cons, ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    have hc := h c List.mem_cons_self
    obtain ⟨s1, s2, sg⟩ := c
    cases s1 <;> cases s2 <;> simp_all

end OMA.X210w6_109284

open OMA.X210w6_109284 OMA.S_mo_109284 in
theorem OMA.solution : type_of% @OMA.S_mo_109284.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D
    obtain ⟨isSelf, s0, cs⟩ := D
    have hA := lemA cs
    have hB := lemB cs
    cases isSelf <;> cases s0 <;>
      simp [selfWrithe, FocusedLink.flipCenter, meanWrithe, orientedSmoothWrithe,
        unorientedSmoothWrithe, Sign.val, Sign.flip] <;> omega
  · intro D
    obtain ⟨isSelf, s0, cs⟩ := D
    have h1 := lemM isSelf false cs
    have h2 := lemM (!isSelf) false cs
    have h3 := lemM true true cs
    have h4 := lemMI cs
    cases isSelf <;> cases s0 <;>
      simp_all [selfWrithe, FocusedLink.flipCenter, FocusedLink.mirror, meanWrithe,
        orientedSmoothWrithe, unorientedSmoothWrithe, Sign.val, Sign.flip] <;> omega
  · intro cs extra h
    rw [lemApp, lemDisj extra h, add_zero]
  · intro D h
    obtain ⟨isSelf, s0, cs⟩ := D
    have h0 := lemR1 cs h
    have hA := lemA cs
    have hB := lemB cs
    cases isSelf <;>
      simp_all [meanWrithe, orientedSmoothWrithe, unorientedSmoothWrithe] <;> omega
  · intro s ext
    have hd := lemA ext
    cases s <;> simp [interArcWrithe, Sign.val, Sign.flip]
  · decide

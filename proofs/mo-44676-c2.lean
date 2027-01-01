import OMAStatements.S_mo_44676_c2
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.MulAction

open OMA.S_mo_44676_c2

theorem OMA.solution : type_of% @OMA.S_mo_44676_c2.main := by
  classical
  intro G A _ _ _ _ _ _ _ _ _ _ _
  let j : A →+ sections G A := {
    toFun := fun a => ⟨fun x => x • a, by
      refine ⟨⟨MulAction.stabilizer G a, stabilizer_isOpen G a⟩, fun x u hu => ?_⟩
      change (x * u) • a = x • a
      rw [mul_smul, show u • a = a from hu]⟩
    map_zero' := Subtype.ext (funext fun x => smul_zero x)
    map_add' := fun a b => Subtype.ext (funext fun x => smul_add x a b) }
  have atOne (a : A) : (j a).val 1 = a := one_smul G a
  have obs (g : G) (hg : g ≠ 1) :
      ∃ p : sections G A →+ A, (∀ a, p (j a) = 0) ∧ Function.Surjective p := by
    let p : sections G A →+ A := {
      toFun := fun f => f.val g - g • f.val 1
      map_zero' := by change (0 : A) - g • (0 : A) = 0; simp
      map_add' := by
        intro f k
        change f.val g + k.val g - g • (f.val 1 + k.val 1) =
          (f.val g - g • f.val 1) + (k.val g - g • k.val 1)
        rw [smul_add, add_sub_add_comm] }
    refine ⟨p, fun a => ?_, ?_⟩
    · change g • a - g • (j a).val 1 = 0
      rw [atOne, sub_self]
    intro a
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isClosed_singleton (X := G) (x := g)).isOpen_compl
      (show (1 : G) ∉ ({g} : Set G) from Ne.symm hg)
    let U : OpenSubgroup G := N.toOpenSubgroup
    have hn : g ∉ U := fun h => hN h rfl
    let f : G → A := fun x => if x ∈ U then 0 else a
    have hf : f ∈ sections G A := by
      refine ⟨U, fun x u hu => ?_⟩
      have h : x * u ∈ U ↔ x ∈ U := by
        constructor
        · intro hxu
          simpa using U.mul_mem hxu (U.inv_mem hu)
        exact fun hx => U.mul_mem hx hu
      simp only [f, h]
    refine ⟨⟨f, hf⟩, ?_⟩
    change f g - g • f 1 = a
    simp [f, hn]
  refine ⟨j, fun _ _ => rfl, fun g a x => (mul_smul x g a).symm, ?_, ?_, obs, ?_⟩
  · intro a b h
    rw [← atOne a, h, atOne]
  · intro f
    constructor
    · rintro ⟨a, rfl⟩ g x
      exact mul_smul g x a
    · intro h
      refine ⟨f.val 1, Subtype.ext (funext fun g => ?_)⟩
      change g • f.val 1 = f.val g
      simpa using (h g 1).symm
  · intro hG hA hs
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    obtain ⟨p, hp, hsur⟩ := obs g hg
    obtain ⟨f, hf⟩ := hsur a
    obtain ⟨b, rfl⟩ := hs f
    exact ha (hf.symm.trans (hp b))

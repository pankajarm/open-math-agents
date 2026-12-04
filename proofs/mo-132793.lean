import OMAStatements.S_mo_132793
import Mathlib

namespace OMA.P132793

theorem rw_ctx {α : Type*} (G : OMA.S_mo_132793.Grammar α) (x y : List α)
    (h : Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) x y) (p q : List α) :
    Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) (p ++ x ++ q) (p ++ y ++ q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨l, r, p', q', hG, h1, h2⟩ := hbc
    refine Relation.ReflTransGen.tail ih ⟨l, r, p ++ p', q' ++ q, hG, ?_, ?_⟩
    · subst h1; simp [List.append_assoc]
    · subst h2; simp [List.append_assoc]

noncomputable def gen {α : Type*} (G : OMA.S_mo_132793.Grammar α) :
    OMA.S_mo_132793.ClosedLanguage α :=
  ⟨{xy | Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) xy.1 xy.2},
    fun _ => Relation.ReflTransGen.refl,
    fun _ _ _ h1 h2 => Relation.ReflTransGen.trans h1 h2,
    fun x y h p q => rw_ctx G x y h p q⟩

end OMA.P132793

theorem OMA.solution : type_of% @OMA.S_mo_132793.main := by
  intro α
  refine ⟨OMA.P132793.gen, fun G x y => Iff.rfl, ?_, ?_⟩
  · intro G L
    constructor
    · intro h rule hr
      apply h
      show Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) rule.1 rule.2
      exact Relation.ReflTransGen.single ⟨rule.1, rule.2, [], [], hr, by simp, by simp⟩
    · intro h xy hxy
      obtain ⟨R, hrefl, htrans, hctx⟩ := L
      change Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) xy.1 xy.2 at hxy
      change xy ∈ R
      obtain ⟨a, b⟩ := xy
      change Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) a b at hxy
      induction hxy with
      | refl => exact hrefl _
      | tail _ hbc ih =>
        obtain ⟨l, r, p', q', hG, h1, h2⟩ := hbc
        refine htrans _ _ _ ih ?_
        subst h1; subst h2
        exact hctx l r (h hG) p' q'
  · intro G S
    change OrderDual.ofDual S ≤ OMA.S_mo_132793.models G ↔ _
    constructor
    · intro h rule hr L hL
      exact h hL rule hr
    · intro h L hL rule hr
      exact h hr L hL

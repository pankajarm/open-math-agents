import OMAStatements.S_mo_495057_c2
import Mathlib

namespace P495057
open OMA.S_mo_495057_c2

theorem chain {M : Type} (mem : M → M → Prop) (j : M → M) (a : M) (hj : IsEmbedding mem j) (h : mem (j a) a) :
    ∀ n : ℕ, mem (j^[n + 1] a) (j^[n] a) := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' j n a]
    rw [Function.iterate_succ_apply'] at ih
    exact (hj _ _).1 ih

theorem nowf {M : Type} (mem : M → M → Prop) (f : ℕ → M) (h : ∀ n, mem (f (n + 1)) (f n)) : ¬ WellFounded mem :=
  fun hw => (wellFounded_iff_isEmpty_descending_chain.1 hw).false ⟨f, h⟩

theorem noV {M : Type} (mem : M → M → Prop) (j : M → M) (a : M) (hc : ∀ n : ℕ, mem (j^[n + 1] a) (j^[n] a))
    (ha : IsPreordinal mem a) : ¬ ∃ V : M → M, ∀ b c, (b = a ∨ mem b a) → mem c b →
        ∀ S : Set M, (∀ x ∈ S, mem x (V c)) → ∃ y, mem y (V b) ∧ ∀ x, mem x y ↔ x ∈ S := by
  rintro ⟨V, hV⟩
  have hin : ∀ n : ℕ, j^[n] a = a ∨ mem (j^[n] a) a := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      right
      rcases ih with h | h
      · have := hc n; rwa [h] at this
      · exact ha.1 _ h _ (hc n)
  let κ : ℕ → Cardinal := fun n => Cardinal.mk {x // mem x (V (j^[n] a))}
  have hlt : ∀ n, κ (n + 1) < κ n := by
    intro n
    have h1 := hV _ _ (hin n) (hc n)
    have h2 : ∀ S : Set {x // mem x (V (j^[n + 1] a))}, ∃ y, mem y (V (j^[n] a)) ∧ ∀ x, mem x y ↔ x ∈ Subtype.val '' S :=
      fun S => h1 _ (by rintro _ ⟨x, -, rfl⟩; exact x.2)
    choose f hf1 hf2 using h2
    have hinj : Function.Injective (fun S => (⟨f S, hf1 S⟩ : {x // mem x (V (j^[n] a))})) := by
      intro S T hST
      have h3 : f S = f T := congrArg Subtype.val hST
      apply Subtype.val_injective.image_injective
      ext x
      rw [← hf2 S, ← hf2 T, h3]
    calc κ (n + 1) < 2 ^ κ (n + 1) := Cardinal.cantor _
      _ = Cardinal.mk (Set {x // mem x (V (j^[n + 1] a))}) := (Cardinal.mk_set).symm
      _ ≤ κ n := Cardinal.mk_le_of_injective hinj
  exact (wellFounded_iff_isEmpty_descending_chain.1 (wellFounded_lt (α := Cardinal.{0}))).false ⟨κ, hlt⟩

theorem ints : ∃ (mem : ℤ → ℤ → Prop) (j : ℤ → ℤ),
      (∀ x y, (∀ z, mem z x ↔ mem z y) → x = y) ∧
      (∀ x, ∃ y, ∀ z, mem z y ↔ ∃ w, mem w x ∧ mem z w) ∧
      (∀ x, ∃ y, ∀ z, mem z y ↔ Sub mem z x) ∧
      IsEmbedding mem j ∧ Function.Bijective j ∧
      ∀ a, IsPreordinal mem a ∧ mem (j a) a ∧ IsSucc mem (j a) a := by
  refine ⟨fun x y => x < y, fun x => x - 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    have h1 := h x
    have h2 := h y
    dsimp only at h1 h2
    omega
  · intro x
    refine ⟨x - 1, fun z => ⟨fun h => ⟨x - 1, by omega, h⟩, ?_⟩⟩
    rintro ⟨w, h1, h2⟩
    omega
  · intro x
    refine ⟨x + 1, fun z => ⟨fun h w hw => ?_, fun h => ?_⟩⟩
    · omega
    · have := h (z - 1) (by omega)
      omega
  · intro x y
    show x < y ↔ x - 1 < y - 1
    omega
  · exact ⟨fun x y h => by simpa using h, fun y => ⟨y + 1, by simp⟩⟩
  · intro a
    refine ⟨⟨fun x hx z hz => ?_, fun x _ => ?_, fun x y z _ _ _ h1 h2 => ?_, fun x y _ _ => ?_⟩, ?_, fun z => ?_⟩ <;> dsimp only at * <;> omega

end P495057

theorem OMA.solution : type_of% @OMA.S_mo_495057_c2.main := by
  refine ⟨fun M mem j a hj h => ?_, P495057.ints⟩
  have hc := P495057.chain mem j a hj h
  exact ⟨hc, P495057.nowf mem (fun n => j^[n] a) hc, P495057.noV mem j a hc⟩

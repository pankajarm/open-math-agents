import OMAStatements.S_mo_196451
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_196451.sub_aux (n : Nat) (H E : Nat → Type)
    (z : ∀ i, H i) (zero : ∀ i, E i)
    (pull : ∀ i, H i → H (i+1)) (edge : ∀ i, H (i+1) → E i)
    (h0 : ∀ v : H 0, v = z 0)
    (hE : ∀ i, i < n → ∀ e, e = zero i)
    (hp : ∀ i, i < n → pull i (z i) = z (i+1))
    (hx : ∀ i, i < n → ∀ v, edge i v = zero i → ∃ u, pull i u = v) :
    ∀ i, i ≤ n → ∀ v : H i, v = z i := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi v
    obtain ⟨u, hu⟩ := hx i (by omega) v (hE i (by omega) _)
    rw [← hu, ih (by omega) u, hp i (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_196451.main := by
  intro n H E z zero pull edge h0 hE hp hx A k V G modπ restrict delta j zeroG hj hdelta hres hsurj
  have hH := OMA.S_mo_196451.sub_aux n H E z zero pull edge h0 hE hp hx n le_rfl
  have hG : ∀ v : G, v = zeroG := fun v => hj v zeroG (by rw [hH (j v), hH (j zeroG)])
  refine ⟨hG, fun t => restrict (Classical.choose (hsurj t)), ?_, ?_, ?_⟩
  · intro a
    exact (hres _ _).2 (Classical.choose_spec (hsurj (modπ a)))
  · intro s t hst
    have := (hres _ _).1 hst
    rwa [Classical.choose_spec (hsurj s), Classical.choose_spec (hsurj t)] at this
  · intro v
    obtain ⟨a, ha⟩ := (hdelta v).1 (hG _)
    refine ⟨modπ a, ?_⟩
    rw [← ha]
    exact (hres _ _).2 (Classical.choose_spec (hsurj (modπ a)))

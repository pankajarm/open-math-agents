import OMAStatements.S_mo_199110
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Basic

theorem OMA.solution : type_of% @OMA.S_mo_199110.main := by
  intro K E _ add e f hf0 hadd hel hfin htor hall hsurj
  obtain ⟨a, n, hae, hn, hrep⟩ := htor
  have hrepf : ∀ (y : K) (m : Nat),
      OMA.S_mo_199110.rep add e (f y) m = f (m • y) := by
    intro y m
    induction m with
    | zero =>
      show e = f ((0:Nat) • y)
      rw [← hf0]
      congr 1
      grind
    | succ m ih =>
      show add (OMA.S_mo_199110.rep add e (f y) m) (f y) = _
      rw [ih, ← hadd]
      congr 1
      grind
  have hrepe : ∀ m : Nat, OMA.S_mo_199110.rep add e e m = e := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      show add (OMA.S_mo_199110.rep add e e m) e = e
      rw [ih, hel]
  obtain ⟨x, hx⟩ := hsurj a
  rcases hfin with hall0 | ⟨l, hl⟩
  · exact hae (hx ▸ hall0 x)
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hae (hx ▸ hf0)
    have hker : ∀ j : Nat, (fun j : Nat => j • (n • x)) j ∈ {z | z ∈ l} := by
      intro j
      apply hl
      show f (j • (n • x)) = e
      rw [← hrepf, ← hrepf, hx, hrep, hrepe]
    obtain ⟨j₁, j₂, hlt, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hker l.finite_toSet
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hN : ∀ y : K, ((d + 1) * n) • y = 0 := by
      intro y
      grind
    obtain ⟨b, hb⟩ := hall ((d + 1) * n) (Nat.mul_pos (Nat.succ_pos d) hn)
    obtain ⟨y, rfl⟩ := hsurj b
    apply hb
    rw [hrepf, hN, hf0]

import OMAStatements.S_wp_cap_set_c2
import Mathlib

namespace V1CapSet

open OMA.S_wp_cap_set_c2

theorem bdd (n : ℕ) : BddAbove {c : ℕ | ∃ S : Finset (CapSpace n), IsCapSet n S ∧ S.card = c} := by
  refine ⟨Fintype.card (CapSpace n), ?_⟩
  rintro c ⟨S, _, rfl⟩
  exact Finset.card_le_univ S

theorem le_capMax (n : ℕ) (S : Finset (CapSpace n)) (h : IsCapSet n S) : S.card ≤ capSetMaxSize n :=
  le_csSup (bdd n) ⟨S, h, rfl⟩

theorem capMax_le (n m : ℕ) (h : ∀ S : Finset (CapSpace n), IsCapSet n S → S.card ≤ m) :
    capSetMaxSize n ≤ m := by
  apply csSup_le ⟨0, (⟨∅, by simp [IsCapSet], rfl⟩ : ∃ S : Finset (CapSpace n), IsCapSet n S ∧ S.card = 0)⟩
  rintro c ⟨S, hS, rfl⟩; exact h S hS

def emb (n : ℕ) (b : Fin n → Bool) : CapSpace n := fun i => if b i then 1 else 0

theorem emb_inj (n : ℕ) : Function.Injective (emb n) := by
  intro b c h; funext i
  have := congrFun h i
  simp only [emb] at this
  cases hb : b i <;> cases hc : c i <;> simp_all

theorem cube_cap (n : ℕ) : IsCapSet n (Finset.univ.image (emb n)) := by
  intro x hx y hy z hz hs
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hz
  left; funext i
  have hi := congrFun hs i
  simp only [Pi.add_apply, Pi.zero_apply, emb] at hi ⊢
  have key : ∀ p q r : Bool, ((if p then 1 else 0 : ZMod 3) + (if q then 1 else 0) +
      (if r then 1 else 0) = 0) → p = q := by decide
  rw [key _ _ _ hi]

theorem slice (n : ℕ) (S : Finset (CapSpace (n + 1))) (hS : IsCapSet (n + 1) S) (c : ZMod 3) :
    (S.filter (fun x => x 0 = c)).card ≤ capSetMaxSize n := by
  have hinj : Set.InjOn (fun x : CapSpace (n + 1) => Fin.tail x) (S.filter (fun x => x 0 = c) : Set _) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hx.2, hy.2]
    · exact congrFun hxy j
  rw [← Finset.card_image_of_injOn hinj]
  apply le_capMax
  intro x' hx' y' hy' z' hz' hs
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
  rw [Finset.mem_filter] at hx hy hz
  have h3 : ∀ t : ZMod 3, t + t + t = 0 := by decide
  have hsum : x + y + z = 0 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Pi.add_apply, Pi.zero_apply]; rw [hx.2, hy.2, hz.2]; exact h3 c
    · have := congrFun hs j
      simpa [Fin.tail] using this
  rcases hS x hx.1 y hy.1 z hz.1 hsum with h | h | h
  · left; rw [h]
  · right; left; rw [h]
  · right; right; rw [h]

end V1CapSet

open V1CapSet OMA.S_wp_cap_set_c2 in
theorem OMA.solution : type_of% @OMA.S_wp_cap_set_c2.main := by
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · have := le_capMax n _ (cube_cap n)
    rwa [Finset.card_image_of_injective _ (emb_inj n), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] at this
  · apply capMax_le
    intro S hS
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x 0) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)]
    calc ∑ c : ZMod 3, (S.filter (fun x => x 0 = c)).card
        ≤ ∑ _c : ZMod 3, capSetMaxSize n := Finset.sum_le_sum (fun c _ => slice n S hS c)
      _ = 3 * capSetMaxSize n := by simp
  · apply le_antisymm
    · apply capMax_le
      intro S hS
      by_contra hlt
      have h3 : S = Finset.univ := by
        apply Finset.eq_univ_of_card
        have : S.card ≤ 3 := by
          have := Finset.card_le_univ S
          simpa using this
        simp; omega
      have := hS (fun _ => 0) (by simp [h3]) (fun _ => 1) (by simp [h3]) (fun _ => 2) (by simp [h3])
        (by funext i; simp; decide)
      simp [funext_iff] at this
      revert this; decide
    · have := (show 2 ^ 1 ≤ capSetMaxSize 1 from by
        have := le_capMax 1 _ (cube_cap 1)
        rwa [Finset.card_image_of_injective _ (emb_inj 1), Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin] at this)
      simpa using this

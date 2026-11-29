import OMAStatements.S_mo_260612
import Mathlib

-- Problem: generally regular monoids versus eventually regular monoids (MathOverflow 260612)
-- The claim is false.  Counterexample: the monoid `M` of all maps `f : ℕ → ℕ` that are either
-- the identity or injective with infinite complement of the range, with product
-- `a * b = b ∘ a` (first `a`, then `b`).
-- * Generally regular: for `s = 1` take `n = 1`, `x = 1`.  Otherwise take `n = 2` and let `x`
--   send `s (s k)` to `s k` and send the complement of `range (s ∘ s)` injectively into
--   `(range s)ᶜ`, leaving infinitely many points of `(range s)ᶜ` uncovered.  Then `x ∈ M` and
--   `s ∘ x ∘ s ∘ s = s ∘ s`, i.e. `s ^ 2 = s ^ 2 * x * s`.
-- * Not eventually regular: for `s₀ k = 2 * k`, if `p = s₀ ^ n` satisfied `p = p * y * p`, then
--   `p ∘ y ∘ p = p`, so `y ∘ p = id` by injectivity of `p`, so `y` is surjective, so `y = id`
--   (elements of `M` other than `id` are not surjective), hence `p 1 = 1`, but `p 1 = 2 ^ n`.

namespace OMA.P260612

open OMA.S_mo_260612 Function

/-- The carrier predicate of the counterexample monoid. -/
def Good (f : ℕ → ℕ) : Prop := f = id ∨ (Injective f ∧ (Set.range f)ᶜ.Infinite)

theorem Good.inj {f : ℕ → ℕ} (h : Good f) : Injective f := by
  rcases h with rfl | h
  · exact injective_id
  · exact h.1

theorem Good.comp {f g : ℕ → ℕ} (hf : Good f) (hg : Good g) : Good (g ∘ f) := by
  rcases hg with rfl | hg
  · exact hf
  rcases hf with rfl | hf
  · exact Or.inr hg
  · refine Or.inr ⟨hg.1.comp hf.1, hg.2.mono ?_⟩
    exact Set.compl_subset_compl.mpr (Set.range_comp_subset_range f g)

/-- The counterexample monoid. -/
def M : Type := {f : ℕ → ℕ // Good f}

instance : Monoid M where
  mul a b := ⟨b.1 ∘ a.1, a.2.comp b.2⟩
  one := ⟨id, Or.inl rfl⟩
  mul_assoc a b c := Subtype.ext rfl
  one_mul a := Subtype.ext rfl
  mul_one a := Subtype.ext rfl

theorem mul_val (a b : M) : (a * b).1 = b.1 ∘ a.1 := rfl

theorem one_val : (1 : M).1 = id := rfl

theorem genReg : GenerallyRegular M := by
  intro s
  have hs := s.2
  rcases hs with hid | ⟨hinj, hinf⟩
  · refine ⟨1, one_pos, 1, ?_⟩
    have hs1 : s = 1 := Subtype.ext hid
    rw [hs1, pow_one, mul_one, mul_one]
  · have hsf : ∃ f : ℕ → ℕ, f = s.1 := ⟨s.1, rfl⟩
    obtain ⟨f, hf⟩ := hsf
    rw [← hf] at hinj hinf
    have e := hinf.natEmbedding
    have htinj : Injective (f ∘ f) := hinj.comp hinj
    classical
    let x : ℕ → ℕ := fun m =>
      if m ∈ Set.range (f ∘ f) then f (invFun (f ∘ f) m) else (e (2 * m) : ℕ)
    have hx1 : ∀ k, x (f (f k)) = f k := by
      intro k
      have hmem : f (f k) ∈ Set.range (f ∘ f) := ⟨k, rfl⟩
      have h1 : x (f (f k)) = f (invFun (f ∘ f) (f (f k))) := if_pos hmem
      rw [h1]
      exact congrArg f (leftInverse_invFun htinj k)
    have hx2 : ∀ m, m ∉ Set.range (f ∘ f) → x m = (e (2 * m) : ℕ) := fun m hm => if_neg hm
    have hx2' : ∀ m, m ∉ Set.range (f ∘ f) → x m ∉ Set.range f := by
      intro m hm
      rw [hx2 m hm]
      exact (e (2 * m)).2
    have hxinj : Injective x := by
      intro a b hab
      by_cases ha : a ∈ Set.range (f ∘ f) <;> by_cases hb : b ∈ Set.range (f ∘ f)
      · obtain ⟨k, rfl⟩ := ha
        obtain ⟨l, rfl⟩ := hb
        have h1 : x (f (f k)) = x (f (f l)) := hab
        rw [hx1, hx1] at h1
        rw [hinj h1]
      · exfalso
        obtain ⟨k, rfl⟩ := ha
        apply hx2' b hb
        refine ⟨k, ?_⟩
        rw [← hab]
        exact (hx1 k).symm
      · exfalso
        obtain ⟨l, rfl⟩ := hb
        apply hx2' a ha
        refine ⟨l, ?_⟩
        rw [hab]
        exact (hx1 l).symm
      · rw [hx2 a ha, hx2 b hb] at hab
        have h1 : (2 * a) = (2 * b) := e.injective (Subtype.ext hab)
        omega
    have hxrange : (Set.range x)ᶜ.Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (e (2 * m + 1) : ℕ)) ?_ ?_
      · intro a b hab
        have h1 : (2 * a + 1) = (2 * b + 1) := e.injective (Subtype.ext hab)
        omega
      · rintro m ⟨c, hc⟩
        by_cases hcm : c ∈ Set.range (f ∘ f)
        · obtain ⟨k, rfl⟩ := hcm
          have h1 : x (f (f k)) = (e (2 * m + 1) : ℕ) := hc
          rw [hx1] at h1
          exact (e (2 * m + 1)).2 ⟨k, h1⟩
        · rw [hx2 c hcm] at hc
          have h1 : (2 * c) = (2 * m + 1) := e.injective (Subtype.ext hc)
          omega
    obtain ⟨q, hq⟩ : ∃ q : M, q.1 = x := ⟨⟨x, Or.inr ⟨hxinj, hxrange⟩⟩, rfl⟩
    refine ⟨2, two_pos, q, ?_⟩
    rw [pow_two]
    apply Subtype.ext
    funext k
    have h1 : (s * s).1 k = f (f k) := by
      rw [hf]
      rfl
    have h2 : (s * s * q * s).1 k = f (x (f (f k))) := by
      rw [hf, ← hq]
      rfl
    rw [h1, h2, hx1]

/-- Doubling, an element of `M` no power of which is regular. -/
def s0 : M :=
  ⟨fun k => 2 * k, Or.inr ⟨fun a b (h : 2 * a = 2 * b) => by omega,
    Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 2 * m + 1)
      (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
      (fun m => by
        rintro ⟨k, hk⟩
        have hk' : 2 * k = 2 * m + 1 := hk
        omega)⟩⟩

theorem s0_pow (n k : ℕ) : (s0 ^ n).1 k = 2 ^ n * k := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    rfl
  | succ n ih =>
    rw [pow_succ, mul_val]
    have h1 : (s0.1 ∘ (s0 ^ n).1) k = 2 * (s0 ^ n).1 k := rfl
    rw [h1, ih, pow_succ]
    ring

theorem notEvReg : ¬ EventuallyRegular M := by
  intro h
  obtain ⟨n, hn, y, hy⟩ := h s0
  have hpinj : Injective (s0 ^ n).1 := (s0 ^ n).2.inj
  have h1 : ∀ k, (s0 ^ n).1 (y.1 ((s0 ^ n).1 k)) = (s0 ^ n).1 k := fun k =>
    (congrArg (fun q : M => q.1 k) hy).symm
  have h2 : ∀ k, y.1 ((s0 ^ n).1 k) = k := fun k => hpinj (h1 k)
  have hsurj : Surjective y.1 := fun k => ⟨(s0 ^ n).1 k, h2 k⟩
  have hy1 : y.1 = id := by
    rcases y.2 with h | ⟨_, hinf⟩
    · exact h
    · exfalso
      rw [hsurj.range_eq, Set.compl_univ] at hinf
      exact hinf Set.finite_empty
  have h3 : y.1 ((s0 ^ n).1 1) = 1 := h2 1
  rw [hy1, s0_pow] at h3
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ] at h3
  have h4 : 2 ^ m * 2 * 1 = 1 := h3
  omega

end OMA.P260612

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260612.main) :=
  fun h => OMA.P260612.notEvReg (h OMA.P260612.M OMA.P260612.genReg)

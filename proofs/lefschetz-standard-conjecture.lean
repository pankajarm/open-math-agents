import OMAStatements.S_lefschetz_standard_conjecture
import Mathlib

namespace OMA_H_O
open OMA.S_lefschetz_standard_conjecture

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (X : LefschetzData K V)

lemma pow_mem {f : Module.End K V} {a : ℤ} (hf : f ∈ X.C a) (n : ℕ) :
    f ^ n ∈ X.C ((n : ℤ) * a) := by
  induction n with
  | zero => simpa using X.diagonal
  | succ n ih =>
    have h := X.compose ih hf
    have e : ((n + 1 : ℕ) : ℤ) * a = (n : ℤ) * a + a := by push_cast; ring
    rw [e, pow_succ]; exact h

lemma Lpow_mem (n : ℕ) : X.L ^ n ∈ X.C (n : ℤ) := by
  simpa using pow_mem X X.hyperplane n

lemma comp_mem {a b c : ℤ} {f g : Module.End K V} (hf : f ∈ X.C a) (hg : g ∈ X.C b)
    (h : a + b = c) : f * g ∈ X.C c := h ▸ X.compose hf hg

lemma shift' {a j c : ℤ} {f : Module.End K V} (hf : f ∈ X.C a) {x : V} (hx : x ∈ X.H j)
    (h : j + 2 * a = c) : f x ∈ X.H c := h ▸ X.shift hf j x hx

lemma vanish (hS : X.Spanned) {j : ℤ} (hj : (X.d : ℤ) < |j|) {y : V} (hy : y ∈ X.H j) :
    y = 0 := by
  have h := hS j hy
  have e : {y | ∃ s ≤ X.d, ∃ r ≤ s,
    2 * (r : ℤ) - s = j ∧ ∃ x, X.Primitive s x ∧ (X.L ^ r) x = y} = ∅ := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨s, hs, r, hr, h1, _⟩
    rcases lt_abs.mp hj with h2 | h2 <;> omega
  rw [e] at h
  simpa using h

def Good (j : ℤ) (p : Module.End K V) : Prop :=
  p ∈ X.C 0 ∧ ∀ k : ℤ, ∀ y ∈ X.H k, p y = if k = j then y else 0

lemma sigma (S : Finset ℤ) (h : ∀ j ∈ S, ∃ p, Good X j p) :
    ∃ q ∈ X.C 0, ∀ k : ℤ, ∀ y ∈ X.H k, q y = if k ∈ S then 0 else y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, X.diagonal, by simp⟩
  | insert a S ha ih =>
    obtain ⟨q, hq, hq'⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨p, hp, hp'⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨q - p, sub_mem hq hp, fun k y hy => ?_⟩
    rw [LinearMap.sub_apply, hq' k y hy, hp' k y hy]
    by_cases h1 : k = a
    · subst h1; simp [ha]
    · simp [h1]

lemma kunneth (hS : X.Spanned) (hI : X.Inverses) (N : ℕ) :
    ∀ j : ℤ, (X.d : ℤ) < |j| + N → ∃ p, Good X j p := by
  classical
  induction N with
  | zero =>
    intro j hj
    refine ⟨0, zero_mem _, fun k y hy => ?_⟩
    split_ifs with h
    · subst h
      rw [vanish X hS (by simpa using hj) hy]; simp
    · simp
  | succ N ih =>
    intro j hj
    by_cases h0 : (X.d : ℤ) < |j| + N
    · exact ih j h0
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = |j| := ⟨j.natAbs, by simp⟩
    push_cast at hj
    have hnd : (n : ℤ) + N = X.d := by omega
    obtain ⟨q, hq, hq'⟩ := sigma X ((Finset.Icc (-(X.d : ℤ)) X.d).filter (fun k => (n : ℤ) < |k|))
      (fun k hk => ih k (by have := (Finset.mem_filter.mp hk).2; omega))
    have q0 : ∀ k : ℤ, (n : ℤ) < |k| → ∀ y ∈ X.H k, q y = 0 := by
      intro k hk y hy
      by_cases h : (X.d : ℤ) < |k|
      · rw [vanish X hS h hy, map_zero]
      · rw [hq' k y hy, if_pos]
        have := abs_le.mp (not_lt.mp h)
        simp [hk, this.1, this.2]
    have q1 : ∀ k : ℤ, |k| ≤ (n : ℤ) → ∀ y ∈ X.H k, q y = y := by
      intro k hk y hy
      rw [hq' k y hy, if_neg]
      simp only [Finset.mem_filter, not_and, not_lt]
      exact fun _ => hk
    obtain ⟨Z, hZ, hZ1, hZ2⟩ := hI n (by omega)
    have hL := Lpow_mem X n
    have gneg : Good X (-(n : ℤ)) (Z * (q * (X.L ^ n * q))) := by
      refine ⟨comp_mem X hZ (comp_mem X hq (comp_mem X hL hq rfl) rfl) (by ring), ?_⟩
      intro k y hy
      simp only [Module.End.mul_apply]
      by_cases hk : (n : ℤ) < |k|
      · rw [q0 k hk y hy, if_neg]
        · simp
        · rintro rfl; simp at hk
      · have hk2 := abs_le.mp (not_lt.mp hk)
        rw [q1 k (not_lt.mp hk) y hy]
        have hm : (X.L ^ n) y ∈ X.H (k + 2 * n) := shift' X hL hy rfl
        split_ifs with h
        · subst h
          rw [q1 _ (by rw [abs_le]; omega) _ hm, hZ1 y hy]
        · rw [q0 _ (by rw [lt_abs]; omega) _ hm, map_zero]
    rcases abs_choice j with h | h
    · have hjn : j = n := by omega
      subst hjn
      refine ⟨X.L ^ n * ((Z * (q * (X.L ^ n * q))) * (Z * q)),
        comp_mem X hL (comp_mem X gneg.1 (comp_mem X hZ hq rfl) rfl) (by ring), ?_⟩
      intro k y hy
      rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply Z q]
      by_cases hk : (n : ℤ) < |k|
      · rw [q0 k hk y hy, if_neg]
        · simp only [map_zero]
        · rintro rfl; simp at hk
      · rw [q1 k (not_lt.mp hk) y hy, gneg.2 (k - 2 * n) (Z y) (shift' X hZ hy (by ring))]
        by_cases h3 : k = n
        · subst h3
          rw [if_pos (by ring), if_pos rfl, hZ2 y hy]
        · rw [if_neg (by omega), if_neg h3, map_zero]
    · have : j = -(n : ℤ) := by omega
      subst this
      exact ⟨_, gneg⟩

lemma kunneth' (hS : X.Spanned) (hI : X.Inverses) (j : ℤ) : ∃ p, Good X j p :=
  kunneth X hS hI (X.d + 1) j (by have := abs_nonneg j; push_cast; omega)

lemma glue (hS : X.Spanned) (hI : X.Inverses) (S : Finset ℤ) (a : ℤ)
    (f : ℤ → Module.End K V) (hf : ∀ j, f j ∈ X.C a) :
    ∃ g ∈ X.C a, ∀ k ∈ S, ∀ y ∈ X.H k, g y = f k y := by
  classical
  choose p hp using kunneth' X hS hI
  refine ⟨∑ j ∈ S, f j * p j,
    sum_mem (fun j _ => comp_mem X (hf j) (hp j).1 (by ring)), fun k hk y hy => ?_⟩
  rw [LinearMap.sum_apply, Finset.sum_eq_single k]
  · rw [Module.End.mul_apply, (hp k).2 k y hy, if_pos rfl]
  · intro b _ hb
    rw [Module.End.mul_apply, (hp b).2 k y hy, if_neg (Ne.symm hb), map_zero]
  · exact fun h => absurd hk h

lemma pow_app (a b : ℕ) (x : V) : (X.L ^ a) ((X.L ^ b) x) = (X.L ^ (a + b)) x := by
  rw [pow_add, Module.End.mul_apply]

/-- local lowering operators, degree by degree -/
lemma piece (hI : X.Inverses) (j : ℤ) : ∃ f ∈ X.C (-1), ∀ s ≤ X.d, ∀ x, X.Primitive s x →
    (-(s : ℤ) = j → f x = 0) ∧
    ∀ r < s, 2 * ((r : ℤ) + 1) - s = j → f ((X.L ^ (r + 1)) x) = (X.L ^ r) x := by
  by_cases hj : 1 ≤ j
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = (m : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    by_cases hd : m + 1 ≤ X.d
    · obtain ⟨Z, hZ, hZ1, -⟩ := hI (m + 1) hd
      refine ⟨X.L ^ m * Z, comp_mem X (Lpow_mem X m) hZ (by push_cast; ring), ?_⟩
      intro s hs x hx
      refine ⟨fun h => by omega, fun r hr h => ?_⟩
      obtain ⟨t, rfl⟩ : ∃ t, r = t + m := ⟨r - m, by omega⟩
      have hm : (X.L ^ t) x ∈ X.H (-((m + 1 : ℕ) : ℤ)) :=
        shift' X (Lpow_mem X t) hx.1 (by push_cast at h ⊢; omega)
      have e := hZ1 _ hm
      rw [pow_app] at e
      rw [Module.End.mul_apply, show t + m + 1 = m + 1 + t by ring, e, pow_app, add_comm m t]
    · refine ⟨0, zero_mem _, fun s hs x hx => ⟨fun h => by omega, fun r hr h => by omega⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = 1 - (m : ℤ) := ⟨(1 - j).toNat, by omega⟩
    by_cases hd : m + 1 ≤ X.d
    · obtain ⟨Z, hZ, hZ1, -⟩ := hI (m + 1) hd
      refine ⟨Z * X.L ^ m, comp_mem X hZ (Lpow_mem X m) (by push_cast; ring), ?_⟩
      intro s hs x hx
      refine ⟨fun h => ?_, fun r hr h => ?_⟩
      · have : m = s + 1 := by omega
        rw [Module.End.mul_apply, this, hx.2, map_zero]
      · have hm : (X.L ^ r) x ∈ X.H (-((m + 1 : ℕ) : ℤ)) :=
          shift' X (Lpow_mem X r) hx.1 (by push_cast; omega)
        have e := hZ1 _ hm
        rw [pow_app] at e
        rw [Module.End.mul_apply, pow_app, show m + (r + 1) = m + 1 + r by ring, e]
    · refine ⟨0, zero_mem _, fun s hs x hx => ⟨fun h => by simp, fun r hr h => by omega⟩⟩

lemma lowering (hS : X.Spanned) (hI : X.Inverses) : X.Lowering := by
  choose f hf hf' using piece X hI
  obtain ⟨g, hg, hg'⟩ := glue X hS hI (Finset.Icc (-(X.d : ℤ)) X.d) (-1) f hf
  refine ⟨g, hg, fun s hs x hx => ⟨?_, fun r hr => ?_⟩⟩
  · rw [hg' (-(s : ℤ)) (by rw [Finset.mem_Icc]; omega) x hx.1]
    exact (hf' _ s hs x hx).1 rfl
  · rw [hg' (2 * ((r : ℤ) + 1) - s) (by rw [Finset.mem_Icc]; omega) _
      (shift' X (Lpow_mem X (r + 1)) hx.1 (by push_cast; ring))]
    exact (hf' _ s hs x hx).2 r hr rfl

lemma inverses (hS : X.Spanned) (hL : X.Lowering) : X.Inverses := by
  obtain ⟨g, hg, h⟩ := hL
  have low : ∀ s ≤ X.d, ∀ x, X.Primitive s x → ∀ n r : ℕ, r + n ≤ s →
      (g ^ n) ((X.L ^ (r + n)) x) = (X.L ^ r) x := by
    intro s hs x hx n
    induction n with
    | zero => intro r _; simp
    | succ n ih =>
      intro r hr
      rw [pow_succ, Module.End.mul_apply, ← add_assoc, (h s hs x hx).2 (r + n) (by omega)]
      exact ih r (by omega)
  intro n hn
  refine ⟨g ^ n, by simpa using pow_mem X hg n, fun x hx => ?_, fun y hy => ?_⟩
  · have key : X.H (-(n : ℤ)) ≤ LinearMap.eqLocus (g ^ n * X.L ^ n) (1 : Module.End K V) := by
      refine (hS _).trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨s, hs, r, hr, e, x, hx, rfl⟩
      change (g ^ n) ((X.L ^ n) ((X.L ^ r) x)) = (X.L ^ r) x
      rw [pow_app, add_comm n r]
      exact low s hs x hx n r (by omega)
    exact key hx
  · have key : X.H (n : ℤ) ≤ LinearMap.eqLocus (X.L ^ n * g ^ n) (1 : Module.End K V) := by
      refine (hS _).trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨s, hs, r, hr, e, x, hx, rfl⟩
      change (X.L ^ n) ((g ^ n) ((X.L ^ r) x)) = (X.L ^ r) x
      obtain ⟨t, rfl⟩ : ∃ t, r = t + n := ⟨r - n, by omega⟩
      rw [low s hs x hx n t hr, pow_app, add_comm n t]
    exact key hy

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_lefschetz_standard_conjecture.main := by
  intro K V _ _ _ X hS
  exact ⟨⟨OMA_H_O.lowering X hS, OMA_H_O.inverses X hS⟩, fun hI j => OMA_H_O.kunneth' X hS hI j⟩

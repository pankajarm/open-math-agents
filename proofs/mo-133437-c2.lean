import OMAStatements.S_mo_133437_c2
import Mathlib.Tactic.Linarith
open OMA.S_mo_133437_c2 Filter

theorem OMA.solution : type_of% @OMA.S_mo_133437_c2.main := by
  intro A R _ _ _ _ _ t s zero faithful U V W free X M bound diagram
  obtain ⟨e, he⟩ := exists_surjective_nat (A × A × ℕ)
  let P := fun (m i j : ℕ) => test t s (X i j) (e m).1 (e m).2.1 (e m).2.2
  have pick (k : ℕ) : ∃ i j, ∀ m ∈ Set.Iic k, P m i j := by
    have hi : ∀ᶠ i in (U : Filter ℕ), ∀ m ∈ Set.Iic k,
        ∀ᶠ j in (V : Filter ℕ), P m i j :=
      (eventually_all_finite (Set.finite_Iic k)).2 fun m _ => diagram _ _ _
    obtain ⟨i, h⟩ := hi.exists
    exact ⟨i, ((eventually_all_finite (Set.finite_Iic k)).2 h).exists⟩
  choose p q H using pick
  rw [Nat.cofinite_eq_atTop] at free
  have target (a b : A) (n : ℕ) : ∀ᶠ k in (W : Filter ℕ), test t s (X (p k) (q k)) a b n := by
    obtain ⟨m, hm⟩ := he (a,b,n)
    filter_upwards [(eventually_ge_atTop m).filter_mono free] with k hk
    simpa only [P, hm] using H k m hk
  refine ⟨p, q, fun k => bound _ _, target, ?_⟩
  intro a b
  constructor
  · intro h
    by_contra hn
    have hδ := faithful a b hn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
    obtain ⟨k, hk, hl⟩ := ((target a b n).and (h _ (half_pos hδ))).exists
    have hh := (abs_lt.mp hk.2.2.2.2.2).1
    linarith
  · rintro rfl ε hε
    exact Eventually.of_forall fun k => by simpa [traceSq, zero] using hε

import OMAStatements.S_mo_369827_c2
import Mathlib

namespace P369827
open OMA.S_mo_369827_c2 Cardinal

lemma mem_cnt {x : ZFSet.{0}} (h : HC x) : {y | y ∈ x}.Countable := by
  obtain ⟨t, _, h2, h3⟩ := h
  exact h2.mono h3

lemma trans {x y : ZFSet.{0}} (h : HC x) (hy : y ∈ x) : HC y := by
  obtain ⟨t, h1, h2, h3⟩ := h
  exact ⟨t, h1, h2, h1 y (h3 y hy)⟩

lemma build (S : Set ZFSet.{0}) (hS : S.Countable) (h : ∀ x ∈ S, HC x) : ∃ b, HC b ∧ ∀ x, x ∈ b ↔ x ∈ S := by
  haveI := hS.to_subtype
  choose t h1 h2 h3 using fun x : S => h x.1 x.2
  have hb : ∀ x, x ∈ ZFSet.range (fun y : S => y.1) ↔ x ∈ S := fun x => by simp
  refine ⟨ZFSet.range (fun y : S => y.1), ⟨ZFSet.sUnion (ZFSet.range t) ∪ ZFSet.range (fun y : S => y.1),
    ?_, ?_, fun y hy => ZFSet.mem_union.2 (Or.inr hy)⟩, hb⟩
  · intro y hy z hz
    rw [ZFSet.mem_union, ZFSet.mem_sUnion] at hy ⊢
    left
    rcases hy with ⟨a, ha, hya⟩ | hy
    · obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 ha
      exact ⟨_, ha, h1 i y hya z hz⟩
    · exact ⟨t ⟨y, (hb y).1 hy⟩, ZFSet.mem_range.2 ⟨_, rfl⟩, h3 ⟨y, (hb y).1 hy⟩ z hz⟩
  · refine ((Set.countable_iUnion h2).union hS).mono fun y hy => ?_
    rcases ZFSet.mem_union.1 hy with hy | hy
    · obtain ⟨a, ha, hya⟩ := ZFSet.mem_sUnion.1 hy
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 ha
      exact Or.inl (Set.mem_iUnion.2 ⟨i, hya⟩)
    · exact Or.inr ((hb y).1 hy)

noncomputable def nat : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (nat n) (nat n)

lemma nat_omega (n : ℕ) : nat n ∈ ZFSet.omega := by
  induction n with
  | zero => exact ZFSet.omega_zero
  | succ n ih => exact ZFSet.omega_succ ih

lemma nat_lt {m n : ℕ} (h : m < n) : nat m ∈ nat n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [nat, ZFSet.mem_insert_iff]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact Or.inr (ih h)
    · exact Or.inl rfl

lemma nat_inj : Function.Injective nat := by
  intro m n h
  rcases lt_trichotomy m n with h1 | h1 | h1
  · exact absurd (h ▸ nat_lt h1) (ZFSet.mem_irrefl _)
  · exact h1
  · exact absurd (h ▸ nat_lt h1) (ZFSet.mem_irrefl _)

lemma HC_nat (n : ℕ) : HC (nat n) := by
  induction n with
  | zero => exact ⟨∅, by simp, by simp, by simp [nat]⟩
  | succ n ih =>
    obtain ⟨b, hb, h⟩ := build (insert (nat n) {y | y ∈ nat n}) ((mem_cnt ih).insert _) (by
      rintro x (rfl | hx)
      · exact ih
      · exact trans ih hx)
    have : b = nat (n + 1) := by
      ext z; rw [h, nat, ZFSet.mem_insert_iff]; rfl
    exact this ▸ hb

lemma omega_sub {x : ZFSet.{0}} (hx : x ∈ ZFSet.omega) : ∃ n, nat n = x := by
  have key : ∀ n, ZFSet.mk (PSet.ofNat n) = nat n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [nat, ← ih]; rfl
  induction x using Quotient.inductionOn with
  | h x =>
    obtain ⟨⟨n⟩, hn⟩ := hx
    exact ⟨n, (key n).symm.trans (ZFSet.sound hn).symm⟩

lemma HC_omega : HC ZFSet.omega := by
  obtain ⟨b, hb, h⟩ := build (Set.range nat) (Set.countable_range _) (by
    rintro _ ⟨n, rfl⟩; exact HC_nat n)
  have : b = ZFSet.omega := by
    ext z; rw [h]
    exact ⟨fun ⟨n, hn⟩ => hn ▸ nat_omega n, omega_sub⟩
  exact this ▸ hb

/-- Sets of natural numbers as members of HC. -/
lemma reals : ∃ f : Set ℕ → ZFSet.{0}, Function.Injective f ∧ ∀ S, HC (f S) ∧ ∀ y ∈ f S, y ∈ ZFSet.omega := by
  choose f h1 h2 using fun S : Set ℕ => build (nat '' S) ((Set.to_countable S).image _) (by
    rintro _ ⟨n, _, rfl⟩; exact HC_nat n)
  refine ⟨f, fun S T h => ?_, fun S => ⟨h1 S, fun y hy => ?_⟩⟩
  · apply nat_inj.image_injective
    ext y
    rw [← h2, ← h2, h]
  · obtain ⟨n, _, rfl⟩ := (h2 S y).1 hy
    exact nat_omega n

lemma ch (s : Ordinal.{0} → ZFSet.{0}) (h1 : ∀ a < Ordinal.omega 1, HC (s a))
    (h2 : ∀ x, HC x → ∃ a < Ordinal.omega 1, x ∈ s a) : Cardinal.continuum.{0} = Cardinal.aleph 1 := by
  obtain ⟨f, hf, hf'⟩ := reals
  refine le_antisymm ?_ Cardinal.aleph_one_le_continuum
  have hsub : Set.range f ⊆ ⋃ i : Set.Iio (Ordinal.omega.{0} 1), {y | y ∈ s i.1} := by
    rintro _ ⟨S, rfl⟩
    obtain ⟨a, ha, h⟩ := h2 _ (hf' S).1
    exact Set.mem_iUnion.2 ⟨⟨a, ha⟩, h⟩
  have e1 : Cardinal.lift.{1, 0} Cardinal.continuum.{0} = #(Set.range f) := by
    have h := Cardinal.mk_range_eq_of_injective hf
    rw [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0] at h
    simpa using h.symm
  have e2 : #(Set.Iio (Ordinal.omega.{0} 1)) = Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
    rw [Cardinal.mk_Iio_ordinal, Ordinal.card_omega]
  have h3 : #(Set.range f) ≤ Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
    have h4 : (⨆ i : Set.Iio (Ordinal.omega.{0} 1), #{y | y ∈ s i.1}) ≤ Cardinal.aleph0.{1} :=
      ciSup_le' fun i => Cardinal.mk_le_aleph0_iff.2 (mem_cnt (h1 i.1 i.2)).to_subtype
    have h5 := (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_iUnion_le _)
    rw [e2] at h5
    have hc : Cardinal.aleph0.{1} ≤ Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) :=
      Cardinal.aleph0_le_lift.2 (Cardinal.aleph0_le_aleph 1)
    generalize Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) = c at h5 hc ⊢
    exact h5.trans ((mul_le_mul' le_rfl h4).trans
      (Cardinal.mul_eq_left hc hc Cardinal.aleph0_ne_zero).le)
  rw [← e1] at h3
  exact Cardinal.lift_le.1 h3

end P369827

theorem OMA.solution : type_of% @OMA.S_mo_369827_c2.main := by
  refine ⟨fun x h y hy => P369827.trans h hy, P369827.HC_omega, fun x y hx hy => ?_, fun x hx => ?_,
    fun A x hx => ?_, fun R x hx h => ?_, ?_, P369827.ch⟩
  · exact P369827.build {x, y} (by simp) (by rintro z (rfl | rfl) <;> assumption)
  · refine P369827.build {z | ∃ y ∈ x, z ∈ y} ?_ ?_
    · have := (P369827.mem_cnt hx).biUnion (t := fun y _ => {z | z ∈ y})
        fun y hy => P369827.mem_cnt (P369827.trans hx hy)
      refine this.mono ?_
      rintro z ⟨y, hy, hz⟩
      exact Set.mem_biUnion hy hz
    · rintro z ⟨y, hy, hz⟩
      exact P369827.trans (P369827.trans hx hy) hz
  · exact P369827.build {z | z ∈ x ∧ A z} ((P369827.mem_cnt hx).mono fun z hz => hz.1)
      fun z hz => P369827.trans hx hz.1
  · choose g h1 h2 using fun y : {y | y ∈ x} => h y.1 y.2
    haveI := (P369827.mem_cnt hx).to_subtype
    obtain ⟨b, hb, h3⟩ := P369827.build (Set.range g) (Set.countable_range g) (by
      rintro _ ⟨y, rfl⟩; exact h1 y)
    exact ⟨b, hb, fun y hy => ⟨g ⟨y, hy⟩, (h3 _).2 ⟨_, rfl⟩, h2 ⟨y, hy⟩⟩⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨f, hf, hf'⟩ := P369827.reals
    have h1 : (Set.range f).Countable := (P369827.mem_cnt hp).mono (by
      rintro _ ⟨S, rfl⟩
      exact (h _ (hf' S).1).2 (hf' S).2)
    have h2 : Countable (Set.range f) := h1.to_subtype
    have h3 : Countable (Set ℕ) := (Equiv.ofInjective f hf).countable_iff.2 h2
    have h4 := Cardinal.mk_le_aleph0_iff.2 h3
    rw [Cardinal.mk_set, Cardinal.mk_nat] at h4
    exact absurd h4 (not_le.2 (Cardinal.cantor _))

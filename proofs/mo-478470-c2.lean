import OMAStatements.S_mo_478470_c2
import Mathlib

namespace W4e478470
open OMA.S_mo_478470_c2

/-- Even numbers code finite sets, odd numbers code their complements. -/
def E (n : ℕ) : Set ℕ :=
  if n % 2 = 0 then {a | a ∈ (n / 2).bitIndices} else {a | a ∉ (n / 2).bitIndices}

lemma bit_lt {m a : ℕ} (h : a ∈ m.bitIndices) : a < m :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.two_pow_le_of_mem_bitIndices h)

lemma E_even (m : ℕ) : E (2 * m) = {a | a ∈ m.bitIndices} := by
  unfold E; rw [if_pos (by omega)]; congr!; omega

lemma E_odd (m : ℕ) : E (2 * m + 1) = {a | a ∉ m.bitIndices} := by
  unfold E; rw [if_neg (by omega)]; congr!; omega

lemma lt_even {m a : ℕ} (h : a ∈ E (2 * m)) : a < 2 * m := by
  rw [E_even] at h; have := bit_lt h; omega

lemma lt_odd {m a : ℕ} (h : a ∉ E (2 * m + 1)) : a < 2 * m + 1 := by
  rw [E_odd] at h; have := bit_lt (not_not.1 h); omega

lemma fin_even (m : ℕ) : (E (2 * m)).Finite :=
  (Set.finite_Iio (2 * m)).subset fun _ h => lt_even h

lemma cofin_odd (m : ℕ) : (E (2 * m + 1))ᶜ.Finite :=
  (Set.finite_Iio (2 * m + 1)).subset fun _ h => lt_odd h

lemma exists_even {s : Set ℕ} (hs : s.Finite) : ∃ m, E (2 * m) = s := by
  refine ⟨Finset.equivBitIndices.symm hs.toFinset, ?_⟩
  rw [E_even]
  ext a
  have key : ∀ m, a ∈ m.bitIndices ↔ a ∈ Finset.equivBitIndices m := fun m => by
    simp [Finset.equivBitIndices]
  change a ∈ Nat.bitIndices _ ↔ _
  rw [key, Equiv.apply_symm_apply, Set.Finite.mem_toFinset]

lemma exists_odd {s : Set ℕ} (hs : sᶜ.Finite) : ∃ m, E (2 * m + 1) = s := by
  obtain ⟨m, hm⟩ := exists_even hs
  refine ⟨m, ?_⟩
  rw [E_even] at hm
  rw [E_odd]
  ext a
  have := congrArg (a ∈ ·) hm
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, eq_iff_iff] at this ⊢
  tauto

lemma bits_inj {m n : ℕ} (h : ∀ a, a ∈ m.bitIndices ↔ a ∈ n.bitIndices) : m = n := by
  apply Finset.equivBitIndices.injective
  ext a
  simpa [Finset.equivBitIndices] using h a

lemma E_inj : Function.Injective E := by
  intro a b h
  rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩ <;> rcases Nat.even_or_odd' b with ⟨n, rfl | rfl⟩
  · rw [E_even, E_even] at h
    have e : m = n := bits_inj fun a => by simpa using congrArg (a ∈ ·) h
    rw [e]
  · exfalso
    have h1 := fin_even m
    rw [h] at h1
    exact Set.infinite_univ (by simpa using h1.union (cofin_odd n))
  · exfalso
    have h1 := fin_even n
    rw [← h] at h1
    exact Set.infinite_univ (by simpa using h1.union (cofin_odd m))
  · rw [E_odd, E_odd] at h
    have e : m = n := bits_inj fun a => by
      have := congrArg (a ∈ ·) h
      simp only [Set.mem_ofPred_eq, eq_iff_iff] at this
      tauto
    rw [e]

def mem (x y : Set ℕ) : Prop := ∃ n ∈ y, x = E n

lemma mem_E {n : ℕ} {y : Set ℕ} : mem (E n) y ↔ n ∈ y :=
  ⟨fun ⟨_, hk, h⟩ => E_inj h ▸ hk, fun h => ⟨n, h, rfl⟩⟩

lemma isSet_E (n : ℕ) : IsSet mem (E n) := ⟨Set.univ, n, trivial, rfl⟩

lemma isSet_iff {x : Set ℕ} : IsSet mem x ↔ ∃ n, x = E n :=
  ⟨fun ⟨_, n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => h ▸ isSet_E n⟩

lemma clo_set {a : ℕ} {z : Set ℕ} (h : InClosure mem (E a) z) : ∃ n, z = E n := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨_, _, n, _, h⟩
  · exact ⟨a, h⟩
  · exact ⟨n, h⟩

lemma clo_step {x y z : Set ℕ} (h : InClosure mem x y) (hz : mem z y) : InClosure mem x z :=
  Relation.ReflTransGen.tail h hz

lemma clo_full {x : Set ℕ} {m : ℕ} (h : InClosure mem x (E (2 * m + 1))) (k : ℕ) :
    InClosure mem x (E k) := by
  have hc : ∀ t : ℕ, ∃ w, E (2 * w + 1) = {t}ᶜ := fun t => exists_odd (by simp)
  choose w hw using hc
  have winj : Function.Injective fun t => 2 * w t + 1 := by
    intro s t hst
    have := congrArg E hst
    simp only [hw] at this
    simpa using this
  have hinf : (Set.range fun t => 2 * w t + 1).Infinite := Set.infinite_range_of_injective winj
  obtain ⟨_, ⟨⟨t, rfl⟩, ht2⟩⟩ :=
    (hinf.sdiff ((cofin_odd m).union (Set.finite_singleton (2 * w k + 1)))).nonempty
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, not_or, not_not] at ht2
  have htk : k ≠ t := fun e => ht2.2 (by rw [e])
  refine clo_step (clo_step h (mem_E.2 ht2.1)) (mem_E.2 ?_)
  rw [hw]; simpa using htk

lemma clo_bdd {b : ℕ} (hno : ∀ m, ¬ InClosure mem (E b) (E (2 * m + 1))) :
    ∀ z, InClosure mem (E b) z → ∃ n ≤ b, z = E n := by
  intro z h
  induction h with
  | refl => exact ⟨b, le_rfl, rfl⟩
  | tail h1 h2 ih =>
    obtain ⟨n, hn, rfl⟩ := ih
    obtain ⟨k, hk, rfl⟩ := h2
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact ⟨k, ((lt_even hk).le).trans hn, rfl⟩
    · exact absurd h1 (hno m)

lemma clo_full' {a b m : ℕ} (e : {z // InClosure mem (E a) z} ≃ {z // InClosure mem (E b) z})
    (h : InClosure mem (E a) (E (2 * m + 1))) (k : ℕ) : InClosure mem (E b) (E k) := by
  by_contra hk
  have hno : ∀ m, ¬ InClosure mem (E b) (E (2 * m + 1)) := fun m hm => hk (clo_full hm k)
  have hf : {z | InClosure mem (E b) z}.Finite := by
    refine ((Set.finite_Iic b).image E).subset fun z hz => ?_
    obtain ⟨n, hn, rfl⟩ := clo_bdd hno z hz
    exact ⟨n, hn, rfl⟩
  have : Finite {z // InClosure mem (E b) z} := hf
  have : Finite {z // InClosure mem (E a) z} := Finite.of_equiv _ e.symm
  exact not_injective_infinite_finite
    (fun k : ℕ => (⟨E k, clo_full h k⟩ : {z // InClosure mem (E a) z}))
    fun s t hst => E_inj (congrArg Subtype.val hst)

lemma rigid {a b : ℕ} (e : {z // InClosure mem (E a) z} ≃ {z // InClosure mem (E b) z})
    (he : ∀ u v, mem u.val v.val ↔ mem (e u).val (e v).val) :
    ∀ n, ∀ h : InClosure mem (E a) (E n), (e ⟨E n, h⟩).val = E n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h
  obtain ⟨n', hn'⟩ := clo_set (e ⟨E n, h⟩).2
  -- a code w whose set lies in the second closure comes from some v
  have back : ∀ w, InClosure mem (E b) (E w) →
      ∃ v, ∃ hv : InClosure mem (E a) (E v), (e ⟨E v, hv⟩).val = E w := by
    intro w hw
    obtain ⟨⟨u, hu⟩, hu'⟩ := e.surjective ⟨E w, hw⟩
    obtain ⟨v, rfl⟩ := clo_set hu
    exact ⟨v, hu, congrArg Subtype.val hu'⟩
  have tr : ∀ v (hv : InClosure mem (E a) (E v)) w, (e ⟨E v, hv⟩).val = E w →
      (v ∈ E n ↔ w ∈ E n') := by
    intro v hv w hw
    have := he ⟨E v, hv⟩ ⟨E n, h⟩
    rwa [hw, hn', mem_E, mem_E] at this
  rw [hn']
  ext w
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · constructor
    · intro hw
      have hwc : InClosure mem (E b) (E w) := by
        have := (e ⟨_, h⟩).2
        rw [hn'] at this
        exact clo_step this (mem_E.2 hw)
      obtain ⟨v, hv, hvw⟩ := back w hwc
      have hvn := (tr v hv w hvw).2 hw
      have := ih v (lt_even hvn) hv
      rw [hvw] at this
      rwa [E_inj this]
    · intro hw
      have hv := clo_step h (mem_E.2 hw)
      exact (tr w hv w (ih w (lt_even hw) hv)).1 hw
  · rw [← not_iff_not]
    constructor
    · intro hw
      obtain ⟨v, hv, hvw⟩ := back w (clo_full' e h w)
      have hvn := fun q => hw ((tr v hv w hvw).1 q)
      have := ih v (lt_odd hvn) hv
      rw [hvw] at this
      rwa [E_inj this]
    · intro hw
      have hv := clo_full h w
      exact fun q => hw ((tr w hv w (ih w (lt_odd hw) hv)).2 q)

lemma dich (n : ℕ) : (E n).Finite ∨ (E n)ᶜ.Finite := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact Or.inl (fin_even m)
  · exact Or.inr (cofin_odd m)

lemma code {s : Set ℕ} (h : s.Finite ∨ sᶜ.Finite) : ∃ n, E n = s := by
  rcases h with h | h
  · exact ⟨_, (exists_even h).choose_spec⟩
  · exact ⟨_, (exists_odd h).choose_spec⟩

end W4e478470

open W4e478470 OMA.S_mo_478470_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_478470_c2.main := by
  have mk : ∀ s : Set ℕ, (s.Finite ∨ sᶜ.Finite) → IsSet mem s := by
    intro s hs
    obtain ⟨n, rfl⟩ := code hs
    exact isSet_E n
  refine ⟨Set ℕ, mem, ?_, ?_, ⟨Set.univ, mk _ (by simp), ?_⟩, ⟨∅, mk _ (by simp), ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · intro x y h
    ext n
    rw [← mem_E, h, mem_E]
  · intro P
    refine ⟨{n | P (E n)}, fun z => ⟨?_, ?_⟩⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨isSet_E n, hn⟩
    · rintro ⟨hz, hP⟩
      obtain ⟨n, rfl⟩ := isSet_iff.1 hz
      exact ⟨n, hP, rfl⟩
  · intro z
    rw [isSet_iff]
    exact ⟨fun ⟨n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨n, trivial, h⟩⟩
  · rintro z ⟨n, hn, _⟩
    exact hn
  · intro x hx
    obtain ⟨n, rfl⟩ := isSet_iff.1 hx
    refine ⟨{n}, mk _ (by simp), fun z => ⟨?_, ?_⟩⟩
    · rintro ⟨k, rfl, h⟩
      exact h
    · rintro rfl
      exact ⟨n, rfl, rfl⟩
  · intro x hx
    obtain ⟨n, rfl⟩ := isSet_iff.1 hx
    refine ⟨(E n)ᶜ, mk _ (by rw [compl_compl]; exact (dich n).symm), fun z => ⟨?_, ?_⟩⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨isSet_E k, fun h => hk (mem_E.1 h)⟩
    · rintro ⟨hz, hn⟩
      obtain ⟨k, rfl⟩ := isSet_iff.1 hz
      exact ⟨k, fun h => hn (mem_E.2 h), rfl⟩
  · intro x y hx hy
    obtain ⟨n, rfl⟩ := isSet_iff.1 hx
    obtain ⟨m, rfl⟩ := isSet_iff.1 hy
    refine ⟨E n ∪ E m, mk _ ?_, fun z => ⟨?_, ?_⟩⟩
    · rw [Set.compl_union]
      rcases dich n with h | h
      · rcases dich m with h' | h'
        · exact Or.inl (h.union h')
        · exact Or.inr (h'.subset Set.inter_subset_right)
      · exact Or.inr (h.subset Set.inter_subset_left)
    · rintro ⟨k, hk | hk, rfl⟩
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr ⟨k, hk, rfl⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact ⟨k, Or.inl hk, rfl⟩
      · exact ⟨k, Or.inr hk, rfl⟩
  · intro x y hx hy
    obtain ⟨a, rfl⟩ := isSet_iff.1 hx
    obtain ⟨b, rfl⟩ := isSet_iff.1 hy
    rintro ⟨e, h1, h2⟩
    rw [← h1]
    exact (rigid e h2 a Relation.ReflTransGen.refl).symm

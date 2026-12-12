import OMAStatements.S_mo_322983
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_322983

open Filter

theorem mem_uadd (p q : Ultrafilter ℕ+) (s : Set ℕ+) :
    s ∈ uadd p q ↔ {m | {r | m + r ∈ s} ∈ q} ∈ p := Iff.rfl

instance ufAddSemigroup : AddSemigroup (Ultrafilter ℕ+) := Ultrafilter.addSemigroup

theorem add_eq_uadd (p q : Ultrafilter ℕ+) : p + q = uadd p q := by
  apply Ultrafilter.ext
  intro s
  rw [mem_uadd]
  exact Ultrafilter.eventually_add p q (· ∈ s)

theorem tail_drop' (x : Stream' ℕ+) (K : ℕ) :
    (Stream'.drop K x).tail = Stream'.drop (K + 1) x := by
  rw [Stream'.tail_eq_drop, Stream'.drop_drop, add_comm]

theorem head_drop' (x : ℕ → ℕ+) (K : ℕ) : (Stream'.drop K x).head = x K :=
  Stream'.head_drop x K

theorem fs_to_finset (x : ℕ → ℕ+) :
    ∀ (a : Stream' ℕ+) (m : ℕ+), m ∈ Hindman.FS a → ∀ K, a = Stream'.drop K x →
      ∃ F : Finset ℕ, F.Nonempty ∧ (∀ i ∈ F, K ≤ i) ∧ (m : ℤ) = ∑ i ∈ F, (x i : ℤ) := by
  intro a m h
  induction h with
  | head' a =>
    rintro K rfl
    refine ⟨{K}, by simp, by simp, ?_⟩
    simp [head_drop']
  | tail' a m _ ih =>
    rintro K rfl
    obtain ⟨F, hF, hFK, hs⟩ := ih (K + 1) (tail_drop' x K)
    exact ⟨F, hF, fun i hi => by have := hFK i hi; omega, hs⟩
  | cons' a m _ ih =>
    rintro K rfl
    obtain ⟨F, hF, hFK, hs⟩ := ih (K + 1) (tail_drop' x K)
    have hK : K ∉ F := fun h => by have := hFK K h; omega
    refine ⟨insert K F, by simp, ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · exact le_refl _
      · have := hFK i hi; omega
    · rw [Finset.sum_insert hK, ← hs, PNat.add_coe, Nat.cast_add, head_drop']

theorem exists_idem_tails (x : ℕ → ℕ+) :
    ∃ U : Ultrafilter ℕ+, U + U = U ∧ ∀ n, Hindman.FS (Stream'.drop n x) ∈ U := by
  let a : Stream' ℕ+ := x
  let S : Set (Ultrafilter ℕ+) := ⋂ n, { U | ∀ᶠ m in U, m ∈ Hindman.FS (a.drop n) }
  have h := exists_idempotent_in_compact_add_subsemigroup ?_ S ?_ ?_ ?_
  · rcases h with ⟨U, hU, U_idem⟩
    refine ⟨U, U_idem, ?_⟩
    intro n
    exact Set.mem_iInter.mp hU n
  · exact Ultrafilter.continuous_add_left
  · apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · intro n U hU
      filter_upwards [hU]
      rw [← Stream'.drop_drop, ← Stream'.tail_eq_drop]
      exact Hindman.FS.tail _
    · intro n
      exact ⟨pure _, mem_pure.mpr <| Hindman.FS.head _⟩
    · exact (ultrafilter_isClosed_basic _).isCompact
    · intro n
      apply ultrafilter_isClosed_basic
  · exact IsClosed.isCompact (isClosed_iInter fun i => ultrafilter_isClosed_basic _)
  · intro U hU V hV
    rw [Set.mem_iInter] at *
    intro n
    rw [Set.mem_ofPred_eq, Ultrafilter.eventually_add]
    filter_upwards [hU n] with m hm
    obtain ⟨n', hn⟩ := Hindman.FS.add hm
    filter_upwards [hV (n' + n)] with m' hm'
    apply hn
    simpa only [Stream'.drop_drop, add_comm] using hm'

theorem forward (A : Set ℕ+) (h : HasStarProp A) : HasCombinatorialStarProp A := by
  intro x
  obtain ⟨U, hU, hFS⟩ := exists_idem_tails x
  rw [add_eq_uadd] at hU
  obtain ⟨A', hA', a, b, hab⟩ := h U hU
  refine ⟨a, b, fun K => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hA' (hFS K))
  obtain ⟨F, hF, hFK, hs⟩ := fs_to_finset x _ n hn2 K rfl
  obtain ⟨m, hm, hm'⟩ := hab n hn1
  exact ⟨F, hF, hFK, m, hm, by rw [← hs]; exact hm'⟩

/-- Core Galvin-Glazer construction with a decreasing family of large sets. -/
theorem core (p : Ultrafilter ℕ+) (hp : uadd p p = p) (C : ℕ → Set ℕ+) (hC : ∀ n, C n ∈ p) :
    ∃ x : ℕ → ℕ+, ∀ F : Finset ℕ, F.Nonempty → ∀ K, (∀ i ∈ F, K ≤ i) →
      ∃ n ∈ C K, (n : ℤ) = ∑ i ∈ F, (x i : ℤ) := by
  have ex : ∀ s : Set ℕ+, s ∈ p → (s ∩ {m | {r | m + r ∈ s} ∈ p}).Nonempty := by
    intro s hs
    apply Ultrafilter.nonempty_of_mem
    apply Filter.inter_mem hs
    have : s ∈ uadd p p := by rw [hp]; exact hs
    exact (mem_uadd p p s).mp this
  let elem : {s // s ∈ p} → ℕ+ := fun q => (ex q.1 q.2).some
  have elem_spec : ∀ q : {s // s ∈ p}, elem q ∈ q.1 ∧ {r | elem q + r ∈ q.1} ∈ p :=
    fun q => (ex q.1 q.2).some_mem
  let succ : ℕ → {s // s ∈ p} → {s // s ∈ p} := fun n q =>
    ⟨q.1 ∩ {r | elem q + r ∈ q.1} ∩ C (n + 1),
      Filter.inter_mem (Filter.inter_mem q.2 (elem_spec q).2) (hC (n + 1))⟩
  let st : ℕ → {s // s ∈ p} := fun n => Nat.rec ⟨C 0, hC 0⟩ succ n
  have st_succ : ∀ n, (st (n + 1)).1 = (st n).1 ∩ {r | elem (st n) + r ∈ (st n).1} ∩ C (n + 1) :=
    fun n => rfl
  have st_sub_C : ∀ n, (st n).1 ⊆ C n := by
    intro n
    cases n with
    | zero => exact le_refl _
    | succ n => rw [st_succ]; exact Set.inter_subset_right
  have st_anti : Antitone (fun n => (st n).1) := by
    apply antitone_nat_of_succ_le
    intro n
    show (st (n + 1)).1 ⊆ (st n).1
    rw [st_succ]
    exact fun r hr => hr.1.1
  have P : ∀ F : Finset ℕ, F.Nonempty → ∀ K, (∀ i ∈ F, K ≤ i) →
      ∃ n ∈ (st K).1, (n : ℤ) = ∑ i ∈ F, (elem (st i) : ℤ) := by
    intro F
    induction F using Finset.induction_on_min with
    | empty => intro h; exact absurd h (by simp)
    | insert a s hlt ih =>
      intro _ K hK
      have haK : K ≤ a := hK a (Finset.mem_insert_self a s)
      have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
      suffices hS : ∃ n ∈ (st a).1, (n : ℤ) = ∑ i ∈ insert a s, (elem (st i) : ℤ) by
        obtain ⟨n, hn, he⟩ := hS
        exact ⟨n, st_anti haK hn, he⟩
      rw [Finset.sum_insert has]
      rcases s.eq_empty_or_nonempty with hs | hs
      · subst hs
        exact ⟨elem (st a), (elem_spec _).1, by simp⟩
      · obtain ⟨n', hn', he'⟩ := ih hs (a + 1) (fun i hi => hlt i hi)
        rw [st_succ] at hn'
        refine ⟨elem (st a) + n', hn'.1.2, ?_⟩
        rw [PNat.add_coe, Nat.cast_add, he']
  refine ⟨fun n => elem (st n), ?_⟩
  intro F hF K hK
  obtain ⟨n, hn, he⟩ := P F hF K hK
  exact ⟨n, st_sub_C K hn, he⟩

theorem backward (A : Set ℕ+) (h : HasCombinatorialStarProp A) : HasStarProp A := by
  intro p hp
  by_contra hne
  push Not at hne
  let B : ℕ+ × ℤ → Set ℕ+ := fun ab => {n : ℕ+ | ∀ m ∈ A, (ab.1 : ℤ) * (n : ℤ) + ab.2 ≠ (m : ℤ)}
  have hB : ∀ ab : ℕ+ × ℤ, B ab ∈ p := by
    intro ab
    by_contra hc
    rw [← Ultrafilter.compl_mem_iff_notMem] at hc
    obtain ⟨n, hn, hn'⟩ := hne _ hc ab.1 ab.2
    exact hn hn'
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ+ × ℤ)
  let C : ℕ → Set ℕ+ := fun n => ⋂ i ∈ Finset.range (n + 1), B (e i)
  have hC : ∀ n, C n ∈ p := fun n =>
    (Filter.biInter_finset_mem _).mpr (fun i _ => hB (e i))
  obtain ⟨x, hx⟩ := core p hp C hC
  obtain ⟨a, b, hab⟩ := h x
  obtain ⟨i, hi⟩ := he (a, b)
  obtain ⟨F, hF, hFK, m, hm, hm'⟩ := hab i
  obtain ⟨n, hn, hn'⟩ := hx F hF i hFK
  have hnB : n ∈ B (e i) := Set.mem_iInter₂.mp hn i (Finset.self_mem_range_succ i)
  rw [hi] at hnB
  apply hnB m hm
  rw [hn']
  exact hm'

end OMA.S_mo_322983

theorem OMA.solution : type_of% @OMA.S_mo_322983.main := fun A =>
  ⟨OMA.S_mo_322983.forward A, OMA.S_mo_322983.backward A⟩

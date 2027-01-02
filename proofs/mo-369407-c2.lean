import OMAStatements.S_mo_369407_c2
import Mathlib

namespace P369407
open OMA.S_mo_369407_c2
variable {R : Type} [CommRing R]

lemma joined_of_le {a b : PrimeSpectrum R} (h : a ≤ b) : Joined a b :=
  joinedIn_univ.1 (((PrimeSpectrum.le_iff_specializes a b).1 h).joinedIn trivial trivial)

lemma joined_of_meet {a b : PrimeSpectrum R} (h : Meet a b) : Joined a b := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h.2.2
  exact (joined_of_le (b := ⟨m, hm.isPrime⟩) (le_sup_left.trans hle)).trans
    (joined_of_le (b := ⟨m, hm.isPrime⟩) (le_sup_right.trans hle)).symm

lemma joined_of_chained {p q : PrimeSpectrum R} (h : Chained p q) : Joined p q := by
  induction h with
  | refl => exact Joined.refl _
  | tail _ h ih => exact ih.trans (joined_of_meet h)

lemma idem_of_joined {p q : PrimeSpectrum R} (h : Joined p q) (e : R) (he : e * e = e) :
    e ∈ p.asIdeal ↔ e ∈ q.asIdeal := by
  have hc : IsClopen ((PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R))) :=
    PrimeSpectrum.isClopen_iff.2 ⟨e, he, rfl⟩
  obtain ⟨γ⟩ := h
  have hr := (isPreconnected_range γ.continuous).subset_isClopen hc
  have hp : p ∈ Set.range γ := ⟨0, γ.source⟩
  have hq : q ∈ Set.range γ := ⟨1, γ.target⟩
  rw [← not_iff_not]
  exact ⟨fun h => hr ⟨p, hp, h⟩ hq, fun h => hr ⟨q, hq, h⟩ hp⟩

lemma exists_min_le (P : PrimeSpectrum R) : ∃ r : PrimeSpectrum R, IsMin r ∧ r ≤ P := by
  obtain ⟨r, hr, hle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := P.asIdeal) bot_le
  exact ⟨⟨r, hr.1.1⟩, fun s hs => hr.2 ⟨s.2, bot_le⟩ hs, hle⟩

lemma chained_of_idem (hfin : {r : PrimeSpectrum R | IsMin r}.Finite) {p q : PrimeSpectrum R}
    (hp : IsMin p) (hq : IsMin q)
    (H : ∀ e : R, e * e = e → (e ∈ p.asIdeal ↔ e ∈ q.asIdeal)) : Chained p q := by
  have cl : ∀ S : Set (PrimeSpectrum R), S ⊆ {r | IsMin r} →
      IsClosed (⋃ r ∈ S, PrimeSpectrum.zeroLocus (r.asIdeal : Set R)) := fun S hS =>
    (hfin.subset hS).isClosed_biUnion fun r _ => PrimeSpectrum.isClosed_zeroLocus _
  let A : Set (PrimeSpectrum R) := {r | IsMin r ∧ Chained p r}
  let B : Set (PrimeSpectrum R) := {r | IsMin r ∧ ¬ Chained p r}
  have hc : (⋃ r ∈ A, PrimeSpectrum.zeroLocus (r.asIdeal : Set R))ᶜ =
      ⋃ r ∈ B, PrimeSpectrum.zeroLocus (r.asIdeal : Set R) := by
    ext P
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, PrimeSpectrum.mem_zeroLocus,
      SetLike.coe_subset_coe]
    constructor
    · intro h
      obtain ⟨r, hr, hle⟩ := exists_min_le P
      exact ⟨r, ⟨hr, fun hch => h r ⟨hr, hch⟩ hle⟩, hle⟩
    · rintro ⟨r, ⟨hr, hn⟩, hle⟩ s ⟨hs, hch⟩ hle'
      exact hn (hch.tail ⟨hs, hr, fun ht => P.2.ne_top (top_le_iff.1 (ht ▸ sup_le hle' hle))⟩)
  have hclopen : IsClopen (⋃ r ∈ A, PrimeSpectrum.zeroLocus (r.asIdeal : Set R)) :=
    ⟨cl A fun r h => h.1, by rw [← isClosed_compl_iff, hc]; exact cl B fun r h => h.1⟩
  obtain ⟨e, he, heq⟩ := PrimeSpectrum.isClopen_iff.1 hclopen
  have hpA : p ∈ ⋃ r ∈ A, PrimeSpectrum.zeroLocus (r.asIdeal : Set R) :=
    Set.mem_biUnion (show p ∈ A from ⟨hp, .refl⟩) (fun _ h => h)
  rw [heq] at hpA
  have hqA : q ∈ ⋃ r ∈ A, PrimeSpectrum.zeroLocus (r.asIdeal : Set R) := by
    rw [heq]
    exact fun h => hpA ((H e he).2 h)
  simp only [Set.mem_iUnion] at hqA
  obtain ⟨r, ⟨hr, hch⟩, hle⟩ := hqA
  have : r = q := le_antisymm hle (hq hle)
  exact this ▸ hch

theorem fin : ∀ (R : Type) [CommRing R] (p q : PrimeSpectrum R), IsMin p → IsMin q →
    (Chained p q → Joined p q) ∧
    (Joined p q → ∀ e : R, e * e = e → (e ∈ p.asIdeal ↔ e ∈ q.asIdeal)) ∧
    (IsNoetherianRing R → {r : PrimeSpectrum R | IsMin r}.Finite) ∧
    ({r : PrimeSpectrum R | IsMin r}.Finite →
      (Joined p q ↔ Chained p q) ∧
      (Joined p q ↔ ∀ e : R, e * e = e → (e ∈ p.asIdeal ↔ e ∈ q.asIdeal))) := by
  intro R _ p q hp hq
  exact ⟨joined_of_chained, idem_of_joined, fun hN => by
    have h := minimalPrimes.finite_of_isNoetherianRing R
    refine Set.Finite.of_finite_image (f := PrimeSpectrum.asIdeal) (h.subset ?_) fun a _ b _ h => PrimeSpectrum.ext h
    rintro _ ⟨r, hr, rfl⟩
    exact PrimeSpectrum.isMin_iff.1 hr,
  fun hf =>
    ⟨⟨fun h => chained_of_idem hf hp hq (idem_of_joined h), joined_of_chained⟩,
      ⟨idem_of_joined, fun h => joined_of_chained (chained_of_idem hf hp hq h)⟩⟩⟩
end P369407

theorem OMA.solution : type_of% @OMA.S_mo_369407_c2.main := P369407.fin

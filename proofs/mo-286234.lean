import OMAStatements.S_mo_286234
import Mathlib

namespace W241

open Function

theorem rep_ex (f : ℕ+ → ℕ+) (n : ℕ) (c : OMA.S_mo_286234.InvariantOrbits f n) :
    ∃ x : {x : ℕ+ // minimalPeriod f x = n}, periodicOrbit f x.val = c.val := c.2

theorem orbit_iter (f : ℕ+ → ℕ+) (n : ℕ) (hn : 0 < n) (x : ℕ+) (hx : minimalPeriod f x = n)
    (k : ℕ) : minimalPeriod f (f^[k] x) = n ∧ periodicOrbit f (f^[k] x) = periodicOrbit f x := by
  have hp : x ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.1 (hx ▸ hn)
  exact ⟨by rw [minimalPeriod_apply_iterate hp]; exact hx, periodicOrbit_apply_iterate_eq hp k⟩

theorem bij (f : ℕ+ → ℕ+) (n : ℕ) (hn : 0 < n) :
    ∃ g : OMA.S_mo_286234.InvariantOrbits f n × Fin n → {x : ℕ+ // minimalPeriod f x = n},
      Bijective g := by
  choose r hr using rep_ex f n
  refine ⟨fun p => ⟨f^[p.2.val] (r p.1).val, (orbit_iter f n hn _ (r p.1).2 _).1⟩, ?_, ?_⟩
  · rintro ⟨c, k⟩ ⟨c', k'⟩ h
    simp only [Subtype.mk.injEq] at h
    have hc : c = c' := by
      apply Subtype.ext
      rw [← hr c, ← hr c', ← (orbit_iter f n hn _ (r c).2 k).2,
        ← (orbit_iter f n hn _ (r c').2 k').2, h]
    subst hc
    have hk := iterate_injOn_Iio_minimalPeriod (f := f) (x := (r c).val)
      (by rw [Set.mem_Iio, (r c).2]; exact k.2) (by rw [Set.mem_Iio, (r c).2]; exact k'.2) h
    rw [Fin.ext hk]
  · rintro ⟨x, hx⟩
    let c : OMA.S_mo_286234.InvariantOrbits f n := ⟨periodicOrbit f x, ⟨⟨x, hx⟩, rfl⟩⟩
    have hp : x ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.1 (hx ▸ hn)
    have hrp : (r c).val ∈ periodicPts f :=
      minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [(r c).2]; exact hn)
    have hmem : x ∈ periodicOrbit f (r c).val := by
      rw [hr c]; exact self_mem_periodicOrbit hp
    rw [mem_periodicOrbit_iff hrp] at hmem
    obtain ⟨m, hm⟩ := hmem
    refine ⟨⟨c, ⟨m % n, Nat.mod_lt _ hn⟩⟩, ?_⟩
    apply Subtype.ext
    simp only
    have h2 := iterate_mod_minimalPeriod_eq (f := f) (x := (r c).val) (n := m)
    rw [(r c).2] at h2
    rw [h2, hm]

end W241

theorem OMA.solution : type_of% @OMA.S_mo_286234.main := by
  intro f n hn
  obtain ⟨g, hg⟩ := W241.bij f n hn
  exact ⟨(Equiv.ofBijective g hg).symm⟩

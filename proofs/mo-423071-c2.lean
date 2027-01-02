import OMAStatements.S_mo_423071_c2
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.Algebra.DualNumber

open TrivSqZeroExt

theorem OMA.solution : type_of% @OMA.S_mo_423071_c2.main := by
  intro C A B _ _ _ g f hi hd
  have adequate (b : B) : ∃ n > 0, b ^ (n : ℕ) ∈ f.range := by
    obtain ⟨n, hn, c, d, h⟩ := hd (b, 0)
    refine ⟨n, hn, g c, ?_⟩
    exact (congrArg (fun x : DualNumber B => x.fst) h).trans (fst_pow ((b, 0) : TrivSqZeroExt B B) n)
  have nil : RingHom.ker f ≤ nilradical A := by
    intro a ha
    have eq : f a = f 0 := (RingHom.mem_ker.mp ha).trans (map_zero f).symm
    rw [hi eq]
    exact Ideal.zero_mem _
  have torsion (b : B) : ∃ n : ℕ, 0 < n ∧ ∃ a : A, f a = (n : B) * b := by
    obtain ⟨n, hn, c, d, h⟩ := hd (1, b)
    refine ⟨n, hn, g d, ?_⟩
    refine (congrArg (fun x : DualNumber B => x.snd) h).trans ?_
    refine (snd_pow ((1, b) : TrivSqZeroExt B B) n).trans ?_
    simp only [snd_mk, fst_mk, one_pow, one_smul, nsmul_eq_mul]
  refine ⟨PrimeSpectrum.isHomeomorph_comap f adequate nil, torsion, fun units => ⟨hi, ?_⟩⟩
  intro b
  obtain ⟨n, hn, a, ha⟩ := torsion b
  obtain ⟨v, hv⟩ := (units n hn).exists_left_inv
  refine ⟨v * a, ?_⟩
  rw [map_mul, ha, ← mul_assoc, ← map_natCast f, ← map_mul, hv, map_one, one_mul]

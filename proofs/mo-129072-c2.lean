import OMAStatements.S_mo_129072_c2
import Mathlib.Analysis.Normed.Field.Basic

open OMA.S_mo_129072_c2

theorem OMA.solution : type_of% @OMA.S_mo_129072_c2.main := by
  intro K _ _ q hq
  have inj : Function.Injective (fun n : ℤ => (q : K) ^ n) := by
    intro m n eq
    apply (zpow_right_strictAnti₀ (norm_pos_iff.mpr q.ne_zero) hq).injective
    simpa only [norm_zpow] using congrArg norm eq
  constructor
  · intro u hu i hi
    by_contra ne
    apply hi
    apply inj
    apply mul_right_cancel₀ ne
    simp only [hu, zpow_zero, one_mul]
  intro t s a
  have classify (b : K) (g : ℤ → K) : Gauge q t s a b g ↔
      ∃ (n : ℤ) (c : K), c ≠ 0 ∧ s = q ^ n * t ∧ b = a + n ∧
        ∀ i, g i = if i = n then c else 0 := by
    constructor
    · rintro ⟨⟨n,hn⟩,h⟩
      have expo (i : ℤ) (hi : g i ≠ 0) : (i : K) = b - a :=
        mul_right_cancel₀ hi (h i).2
      refine ⟨n, g n, hn, ?_, ?_, ?_⟩
      · apply Units.ext
        simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val] using
          (mul_right_cancel₀ hn (h n).1).symm
      · rw [expo n hn, add_comm, sub_add_cancel]
      · intro i
        split
        · congr 1
        · rename_i ne
          by_contra nz
          exact ne (Int.cast_injective (α := K) ((expo i nz).trans (expo n hn).symm))
    · rintro ⟨n,c,hc,rfl,rfl,hg⟩
      refine ⟨⟨n, by simpa [hg] using hc⟩, ?_⟩
      intro i
      by_cases hi : i = n
      · subst i
        simp
      · simp [hg, hi]
  refine ⟨classify, ?_⟩
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨a + n, ⟨fun i => if i = n then 1 else 0,
      (classify _ _).mpr ⟨n,1,one_ne_zero,hn,rfl,fun _ => rfl⟩⟩, ?_⟩
    rintro b ⟨g,hg⟩
    obtain ⟨m,_,_,hm,hb,_⟩ := (classify b g).mp hg
    have eq : q ^ m = q ^ n := mul_right_cancel (hm.symm.trans hn)
    have same : m = n := inj (by simpa using congrArg (fun x : Kˣ => (x : K)) eq)
    rw [hb, same]
  · rintro ⟨b,⟨g,hg⟩,_⟩
    obtain ⟨n,_,_,hn,_⟩ := (classify b g).mp hg
    exact ⟨n,hn⟩

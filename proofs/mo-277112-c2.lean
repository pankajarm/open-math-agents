import OMAStatements.S_mo_277112_c2
open OMA.S_mo_277112_c2

theorem OMA.solution : type_of% @OMA.S_mo_277112_c2.main := by
  classical
  intro G I R K _ _ _ _ _ _ _ _ _ _ _ he
  have inj := IsFractionRing.injective R K
  have nz (r : R) (hr : r ≠ 0) : algebraMap R K r ≠ 0 :=
    fun h => hr (inj (h.trans (map_zero _).symm))
  constructor
  · intro s
    constructor
    · intro hs
      choose a b hb hab using fun i => IsFractionRing.div_surjective R (s i)
      have hb' (i : I) : b i ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (hb i)
      let B := ∏ i, b i
      have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hb' i)
      let D := ∏ g : G, g • B
      have hD : D ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro g _ hz
        exact hB (by simpa using congrArg (fun r : R => g⁻¹ • r) hz)
      have hd (g : G) : g • D = D := Finset.smul_prod_perm B g
      have hdiv : B ∣ D := by
        have ht := Finset.dvd_prod_of_mem (fun g : G => g • B) (Finset.mem_univ (1 : G))
        simpa [D] using ht
      have hbi (i : I) : b i ∣ D :=
        dvd_trans (Finset.dvd_prod_of_mem b (Finset.mem_univ i)) hdiv
      choose c hc using hbi
      have hnum (i : I) : algebraMap R K (a i * c i) = s i * algebraMap R K D := by
        rw [hc i, map_mul, map_mul, ← mul_assoc,
          ← (div_eq_iff (nz _ (hb' i))).mp (hab i)]
      refine ⟨D, fun i => a i * c i, hD, hd, ?_, ?_⟩
      · intro g i
        apply inj
        rw [he, hnum, hnum, hs, smul_mul', ← he, hd]
      · intro i
        exact (eq_div_iff (nz D hD)).mpr (hnum i).symm
    · rintro ⟨d, a, _, hd, ha, h⟩ g i
      rw [h, h, smul_div₀', ← he, ← he, hd, ha]
  · intro i hi x
    constructor
    · intro hx
      choose t ht using hi
      have key (g : G) (j : I) (hg : g • i = j) : t j • x = g • x := by
        have hs := hx (g⁻¹ * t j) (by rw [mul_smul, ht, ← hg, inv_smul_smul])
        rw [mul_smul] at hs
        simpa using congrArg (fun y : K => g • y) hs
      refine ⟨fun j => t j • x, ⟨?_, ?_⟩, ?_⟩
      · intro g j
        exact (key (g * t j) (g • j) (by rw [mul_smul, ht])).trans (mul_smul _ _ _)
      · simpa using key 1 i (one_smul _ i)
      · rintro s ⟨hs, hsi⟩
        funext j
        exact (congrArg s (ht j).symm).trans ((hs (t j) i).trans (by rw [hsi]))
    · rintro ⟨s, ⟨hs, rfl⟩, _⟩ g hg
      rw [← hs g i, hg]

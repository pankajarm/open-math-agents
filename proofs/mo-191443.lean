import OMAStatements.S_mo_191443
import Mathlib

namespace OMA_H_S

theorem pic (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Finite (MaximalSpectrum R)] (I J : Submodule R S)
    (hinj : Function.Injective (algebraMap R S)) (h : I * J = 1) :
    ∃ x ∈ I, ∃ y ∈ J, x * y = 1 ∧ I = Submodule.span R {x} := by
  classical
  have := Fintype.ofFinite (MaximalSpectrum R)
  have hmem : ∀ x ∈ I, ∀ y ∈ J, ∃ r : R, algebraMap R S r = x * y := by
    intro x hx y hy
    have : x * y ∈ (1 : Submodule R S) := h ▸ Submodule.mul_mem_mul hx hy
    exact Submodule.mem_one.mp this
  have hex : ∀ m : MaximalSpectrum R, ∃ x ∈ I, ∃ y ∈ J, ∃ r : R,
      algebraMap R S r = x * y ∧ r ∉ m.asIdeal := by
    intro m
    by_contra hc
    push Not at hc
    have h1 : (1 : S) ∈ I * J := by
      rw [h]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
    have h2 : ∀ z ∈ I * J, ∃ r ∈ m.asIdeal, algebraMap R S r = z := by
      intro z hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro x hx y hy
        obtain ⟨r, hr⟩ := hmem x hx y hy
        exact ⟨r, hc x hx y hy r hr, hr⟩
      · rintro a b ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
        exact ⟨r + s, add_mem hr hs, map_add _ _ _⟩
    obtain ⟨r, hr, e⟩ := h2 1 h1
    have : r = 1 := hinj (by rw [e, map_one])
    subst this
    exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr hr)
  choose a ha b hb r hr hrm using hex
  have he : ∀ m : MaximalSpectrum R, ∃ e : R, e ∉ m.asIdeal ∧
      ∀ n : MaximalSpectrum R, n ≠ m → e ∈ n.asIdeal := by
    intro m
    have : ¬ (Finset.univ.erase m).inf (fun n : MaximalSpectrum R => n.asIdeal) ≤ m.asIdeal := by
      intro hle
      obtain ⟨n, hn, hnm⟩ := (Ideal.IsPrime.inf_le' m.isMaximal.isPrime).mp hle
      have := n.isMaximal.eq_of_le m.isMaximal.ne_top hnm
      exact (Finset.mem_erase.mp hn).1 (MaximalSpectrum.ext this)
    obtain ⟨e, he1, he2⟩ := SetLike.not_le_iff_exists.mp this
    refine ⟨e, he2, fun n hn => ?_⟩
    exact (Finset.inf_le (f := fun n : MaximalSpectrum R => n.asIdeal)
      (Finset.mem_erase.mpr ⟨hn, Finset.mem_univ n⟩)) he1
  choose e he1 he2 using he
  set x := ∑ m, e m • a m with hx
  set y := ∑ m, e m • b m with hy
  have hxI : x ∈ I := Submodule.sum_mem _ (fun m _ => Submodule.smul_mem _ _ (ha m))
  have hyJ : y ∈ J := Submodule.sum_mem _ (fun m _ => Submodule.smul_mem _ _ (hb m))
  obtain ⟨t, ht⟩ := hmem x hxI y hyJ
  choose c hc using fun i j => hmem (a i) (ha i) (b j) (hb j)
  have htc : t = ∑ i, ∑ j, e i * e j * c i j := by
    apply hinj
    rw [ht, hx, hy, Finset.sum_mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_mul, map_mul, hc, Algebra.smul_def, Algebra.smul_def]
    ring
  have htu : IsUnit t := by
    by_contra hnu
    obtain ⟨M, hM, htM⟩ := exists_max_ideal_of_mem_nonunits hnu
    let m : MaximalSpectrum R := ⟨M, hM⟩
    have hz : ∀ i j, (i ≠ m ∨ j ≠ m) → e i * e j * c i j ∈ M := by
      rintro i j (hi | hj)
      · exact M.mul_mem_right _ (M.mul_mem_right _ (he2 i m hi.symm))
      · exact M.mul_mem_right _ (M.mul_mem_left _ (he2 j m hj.symm))
    have hcm : c m m = r m := hinj (by rw [hc, hr])
    have hmain : e m * e m * c m m ∈ M := by
      rw [htc, ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ m), add_assoc] at htM
      refine (Submodule.add_mem_iff_left M (add_mem ?_ ?_)).mp htM
      · exact sum_mem (fun j hj => hz _ _ (Or.inr (Finset.mem_erase.mp hj).1))
      · exact sum_mem (fun i hi => sum_mem (fun j _ => hz _ _ (Or.inl (Finset.mem_erase.mp hi).1)))
    rcases hM.isPrime.mem_or_mem hmain with h3 | h3
    · rcases hM.isPrime.mem_or_mem h3 with h4 | h4 <;> exact he1 m h4
    · rw [hcm] at h3; exact hrm m h3
  obtain ⟨u, hu⟩ := htu
  set y' := (↑u⁻¹ : R) • y with hy'
  have hy'J : y' ∈ J := Submodule.smul_mem _ _ hyJ
  have hxy : x * y' = 1 := by
    rw [hy', mul_smul_comm, ← ht, Algebra.smul_def, ← map_mul, ← hu, Units.inv_mul, map_one]
  refine ⟨x, hxI, y', hy'J, hxy, le_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨s, hs⟩ := hmem z hz y' hy'J
    refine Submodule.mem_span_singleton.mpr ⟨s, ?_⟩
    rw [Algebra.smul_def, hs, mul_assoc, mul_comm y', hxy, mul_one]
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hxI

theorem crt (R : Type) [CommRing R] (n : ℕ) (m : Fin n → Ideal R)
    (hm : ∀ i : Fin n, (m i).IsMaximal) (hd : ∀ i j : Fin n, i ≠ j → m i ≠ m j) :
    ∃ r : Fin n → R, ∀ i j : Fin n,
      (i = j → r i - 1 ∈ m j) ∧ (i ≠ j → r i ∈ m j) := by
  classical
  have hco : Pairwise (Function.onFun IsCoprime m) := by
    intro i j hij
    have := hm i
    have := hm j
    exact Ideal.isCoprime_of_isMaximal (hd i j hij)
  have : ∀ i : Fin n, ∃ r : R, ∀ j, r - (if i = j then 1 else 0) ∈ m j :=
    fun i => Ideal.exists_forall_sub_mem_ideal hco (fun j => if i = j then 1 else 0)
  choose r hr using this
  refine ⟨r, fun i j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa [h] using hr i j
  · simpa [h] using hr i j

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_191443.main :=
  ⟨fun R S _ _ _ _ I J hinj h => OMA_H_S.pic R S I J hinj h,
   fun R _ n m hm hd => OMA_H_S.crt R n m hm hd⟩

import OMAStatements.S_mo_431909
import Mathlib

namespace OMA_H_S
open OMA.S_mo_431909

lemma ad0 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {L : ℤ → Module.End K V} {c : Module.End K V} (h : IsVirasoro L c) (n : ℤ) :
    L 0 * L n - L n * L 0 = (-(n:K)) • L n := by
  have := h 0 n
  rw [this]
  split_ifs <;> simp_all

lemma van {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {L : ℤ → Module.End K V} {c : Module.End K V} (h : IsVirasoro L c) :
    (∀ n, L n = 0) ∧ c = 0 := by
  let f : Module.End K (Module.End K V) := LinearMap.mulLeft K (L 0) - LinearMap.mulRight K (L 0)
  let S : Set ℤ := {n | L n ≠ 0}
  have li : LinearIndependent K (fun n : S => L n.1) := by
    refine Module.End.eigenvectors_linearIndependent' f (fun n : S => -(n.1 : K)) ?_ _ ?_
    · intro a b hab
      exact Subtype.ext (Int.cast_injective (neg_injective hab))
    · intro n
      refine ⟨?_, n.2⟩
      rw [Module.End.mem_eigenspace_iff]
      simpa [f] using ad0 h n.1
  have : Finite S := li.finite
  have hS : S.Finite := Set.toFinite S
  obtain ⟨B, hB⟩ := (hS.image Int.natAbs).bddAbove
  have big : ∀ n : ℤ, B < n.natAbs → L n = 0 := by
    intro n hn
    by_contra hc
    have := hB (Set.mem_image_of_mem Int.natAbs (show n ∈ S from hc))
    omega
  have nz : ∀ m : ℤ, m ≠ 0 → L m = 0 := by
    intro m hm
    set n : ℤ := (B:ℤ) + m.natAbs + 1 with hn
    have := h n (m - n)
    rw [big n (by omega), big (m - n) (by omega), if_neg (by omega)] at this
    simp only [mul_zero, sub_self, add_zero] at this
    rw [show n + (m - n) = m by ring] at this
    rcases smul_eq_zero.mp this.symm with h1 | h1
    · have : n - (m - n) = 0 := by exact_mod_cast h1
      omega
    · exact h1
  have z : L 0 = 0 := by
    have := h 1 (-1)
    rw [nz 1 one_ne_zero, nz (-1) (by norm_num)] at this
    norm_num at this
    have e : (2:K) • L 0 = 0 := by
      exact this.symm
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero
  refine ⟨fun n => ?_, ?_⟩
  · by_cases hn : n = 0
    · rw [hn, z]
    · exact nz n hn
  · have := h 2 (-2)
    rw [nz 2 two_ne_zero, nz (-2) (by norm_num)] at this
    norm_num [z] at this
    exact (smul_eq_zero.mp this.symm).resolve_left (by norm_num)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_431909.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ _ _ L L' c c' h h'
    obtain ⟨a, b⟩ := OMA_H_S.van h
    obtain ⟨a', b'⟩ := OMA_H_S.van h'
    refine ⟨a, a', b, b', ?_, ?_⟩ <;> simp [a, a']
  · intro K V _ _ _ L c h k n v hv
    have := LinearMap.congr_fun (OMA_H_S.ad0 h (-n)) v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
    rw [hv, map_smul, sub_eq_iff_eq_add] at this
    rw [this, add_smul, add_comm]
    push_cast
    rw [neg_neg]
  · intro K _ _
    let L : ℤ → Module.End K (ℤ →₀ K) := fun n =>
      Finsupp.linearCombination K (fun j : ℤ => Finsupp.single (j+n) (-(j:K)))
    have ap : ∀ (n j : ℤ) (a : K), L n (Finsupp.single j a) = Finsupp.single (j+n) (a * -(j:K)) := by
      intro n j a
      simp [L, Finsupp.linearCombination_single]
    refine ⟨L, ?_, ?_, ?_⟩
    · intro m n
      rw [smul_zero, ite_self, add_zero]
      refine Finsupp.lhom_ext (fun j a => ?_)
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, ap,
        Finsupp.smul_single, smul_eq_mul]
      rw [show j + n + m = j + (m+n) by ring, show j + m + n = j + (m+n) by ring,
        ← Finsupp.single_sub]
      congr 1
      push_cast
      ring
    · intro n h
      have := LinearMap.congr_fun h (Finsupp.single 1 1)
      rw [ap] at this
      simp at this
    · intro j
      rw [ap, add_zero, Finsupp.smul_single, smul_eq_mul, one_mul, mul_one]

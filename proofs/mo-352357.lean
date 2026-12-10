import OMAStatements.S_mo_352357
import Mathlib

namespace OMA.W217

theorem ann_mem {S : Type*} [Ring S] (a x : S) :
    x ∈ OMA.S_mo_352357.annihilator a ↔ x * a = 0 := by
  simp [OMA.S_mo_352357.annihilator, LinearMap.mem_ker, LinearMap.smulRight_apply]

theorem key {S : Type*} [Ring S]
    (hns : ∀ a : S, OMA.S_mo_352357.essentialIn (OMA.S_mo_352357.annihilator a) ⊤ → a = 0)
    (a : S) (K : Ideal S) (hI : OMA.S_mo_352357.essentialIn (OMA.S_mo_352357.annihilator a) K)
    (k : S) (hk : k ∈ K) : k * a = 0 := by
  apply hns
  refine ⟨le_top, ?_⟩
  intro J _ hJ
  by_cases hJk : ∀ j ∈ J, j * k = 0
  · obtain ⟨j, hj, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    refine ⟨j, hj, ?_, hj0⟩
    rw [ann_mem, ← mul_assoc, hJk j hj, zero_mul]
  · push Not at hJk
    let J' : Ideal S := Submodule.map (LinearMap.toSpanSingleton S S k) J
    have hJ'K : J' ≤ K := by
      rintro _ ⟨j, -, rfl⟩
      simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact K.mul_mem_left j hk
    have hJ'0 : J' ≠ ⊥ := by
      obtain ⟨j, hj, hjk⟩ := hJk
      intro h
      apply hjk
      have : j * k ∈ J' := ⟨j, hj, by simp⟩
      rw [h] at this
      simpa using this
    obtain ⟨x, ⟨j, hj, rfl⟩, hxI, hx0⟩ := hI.2 J' hJ'K hJ'0
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hxI hx0
    refine ⟨j, hj, ?_, ?_⟩
    · rw [ann_mem] at hxI ⊢
      rw [mul_assoc] at hxI; exact hxI
    · rintro rfl; simp at hx0

theorem gen {S : Type*} [Ring S]
    (hns : ∀ a : S, OMA.S_mo_352357.essentialIn (OMA.S_mo_352357.annihilator a) ⊤ → a = 0)
    (hext : ∀ I : Ideal S, ∃ K L : Ideal S, IsCompl K L ∧ OMA.S_mo_352357.essentialIn I K)
    (a : S) : ∃ e : S, e * e = e ∧ ∀ x : S, x * a = 0 ↔ ∃ y : S, x = y * e := by
  obtain ⟨K, L, hKL, hI⟩ := hext (OMA.S_mo_352357.annihilator a)
  have h1 : (1 : S) ∈ K ⊔ L := by rw [hKL.sup_eq_top]; trivial
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp h1
  -- every k in K satisfies k = k * e
  have hKe : ∀ k ∈ K, k = k * e := by
    intro k hk
    have hkf : k * f ∈ K ⊓ L := by
      refine ⟨?_, L.mul_mem_left k hf⟩
      have : k * f = k - k * e := by
        have h2 : k * (e + f) = k := by rw [hef, mul_one]
        rw [mul_add] at h2
        rw [eq_sub_iff_add_eq, add_comm]; exact h2
      rw [this]; exact K.sub_mem hk (K.mul_mem_left k he)
    rw [hKL.inf_eq_bot] at hkf
    have h0 : k * f = 0 := by simpa using hkf
    have : k * (e + f) = k := by rw [hef, mul_one]
    rw [mul_add, h0, add_zero] at this
    exact this.symm
  have hK : ∀ x, x ∈ K ↔ x * a = 0 := by
    intro x
    constructor
    · exact key hns a K hI x
    · intro hx
      exact hI.1 ((ann_mem a x).mpr hx)
  refine ⟨e, (hKe e he).symm, ?_⟩
  intro x
  rw [← hK]
  constructor
  · intro hx; exact ⟨x, hKe x hx⟩
  · rintro ⟨y, rfl⟩; exact K.mul_mem_left y he

end OMA.W217

theorem OMA.solution : type_of% @OMA.S_mo_352357.main := by
  intro R _ hns hext a
  exact OMA.W217.gen hns hext a


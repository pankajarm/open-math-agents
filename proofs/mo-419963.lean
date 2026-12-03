import OMAStatements.S_mo_419963
import Mathlib

namespace OMA.S_mo_419963.Aux

open TrivSqZeroExt

lemma memU (k : Type*) [Field k] (x : OMA.S_mo_419963.A k) :
    x ∈ OMA.S_mo_419963.U k ↔ x.fst = 0 ∧ x.snd.2 = 0 := by
  unfold OMA.S_mo_419963.U
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    simp [OMA.S_mo_419963.u]
  · rintro ⟨h1, h2⟩
    refine ⟨inl x.snd.1, ?_⟩
    ext
    · simp [OMA.S_mo_419963.u, h1]
    · simp [OMA.S_mo_419963.u]
    · simp [OMA.S_mo_419963.u, h2]

lemma memV (k : Type*) [Field k] (x : OMA.S_mo_419963.A k) :
    x ∈ OMA.S_mo_419963.V k ↔ x.fst = 0 ∧ x.snd.1 = 0 := by
  unfold OMA.S_mo_419963.V
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    simp [OMA.S_mo_419963.v]
  · rintro ⟨h1, h2⟩
    refine ⟨inl x.snd.2, ?_⟩
    ext
    · simp [OMA.S_mo_419963.v, h1]
    · simp [OMA.S_mo_419963.v, h2]
    · simp [OMA.S_mo_419963.v]

end OMA.S_mo_419963.Aux

open TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_419963.main := by
  intro k _
  have hu : OMA.S_mo_419963.u k ∈ OMA.S_mo_419963.U k := Ideal.subset_span rfl
  have hv : OMA.S_mo_419963.v k ∈ OMA.S_mo_419963.V k := Ideal.subset_span rfl
  have hu0 : OMA.S_mo_419963.u k ≠ 0 := by
    intro h
    have := congrArg (fun z : OMA.S_mo_419963.A k => z.snd.1) h
    simp [OMA.S_mo_419963.u] at this
  have hv0 : OMA.S_mo_419963.v k ≠ 0 := by
    intro h
    have := congrArg (fun z : OMA.S_mo_419963.A k => z.snd.2) h
    simp [OMA.S_mo_419963.v] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun h => hu0 (by rw [h] at hu; simpa using hu), fun J hJ => ?_⟩
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨h1, h2⟩ := (OMA.S_mo_419963.Aux.memU k x).mp (hJ.1 hx)
    have hr : x.snd.1 ≠ 0 := by
      intro h; apply hx0; ext <;> simp [h1, h2, h]
    apply hJ.2
    unfold OMA.S_mo_419963.U
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have := J.mul_mem_left (inl (x.snd.1)⁻¹) hx
    have e : OMA.S_mo_419963.u k = inl (x.snd.1)⁻¹ * x := by
      ext <;> simp [OMA.S_mo_419963.u, h1, h2, hr]
    rw [e]
    exact this
  · refine ⟨fun h => hv0 (by rw [h] at hv; simpa using hv), fun J hJ => ?_⟩
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨h1, h2⟩ := (OMA.S_mo_419963.Aux.memV k x).mp (hJ.1 hx)
    have hr : x.snd.2 ≠ 0 := by
      intro h; apply hx0; ext <;> simp [h1, h2, h]
    apply hJ.2
    unfold OMA.S_mo_419963.V
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have := J.mul_mem_left (inl (x.snd.2)⁻¹) hx
    have e : OMA.S_mo_419963.v k = inl (x.snd.2)⁻¹ * x := by
      ext <;> simp [OMA.S_mo_419963.v, h1, h2, hr]
    rw [e]
    exact this
  · rw [Submodule.disjoint_def]
    intro x hU hV
    obtain ⟨h1, h2⟩ := (OMA.S_mo_419963.Aux.memU k x).mp hU
    obtain ⟨_, h3⟩ := (OMA.S_mo_419963.Aux.memV k x).mp hV
    ext <;> simp [h1, h2, h3]
  · rintro ⟨e, he, himg⟩
    have hvs : OMA.S_mo_419963.v k ∈ (OMA.S_mo_419963.U k ⊔ OMA.S_mo_419963.V k) :=
      Submodule.mem_sup_right hv
    have hus : OMA.S_mo_419963.u k ∈ (OMA.S_mo_419963.U k ⊔ OMA.S_mo_419963.V k) :=
      Submodule.mem_sup_left hu
    have h1 : OMA.S_mo_419963.v k * e ∈ OMA.S_mo_419963.U k := by
      have : OMA.S_mo_419963.v k * e ∈ (fun x : OMA.S_mo_419963.A k => x * e) ''
        ((OMA.S_mo_419963.U k ⊔ OMA.S_mo_419963.V k : Ideal (OMA.S_mo_419963.A k)) :
          Set (OMA.S_mo_419963.A k)) := ⟨_, hvs, rfl⟩
      rw [himg] at this
      exact this
    have hef : e.fst = 0 := by
      have := ((OMA.S_mo_419963.Aux.memU k _).mp h1).2
      simpa [OMA.S_mo_419963.v] using this
    have hes : e.snd = 0 := by
      have := congrArg TrivSqZeroExt.snd he
      simp [hef] at this
      exact this.symm
    have h2 : OMA.S_mo_419963.u k ∈ (fun x : OMA.S_mo_419963.A k => x * e) ''
        ((OMA.S_mo_419963.U k ⊔ OMA.S_mo_419963.V k : Ideal (OMA.S_mo_419963.A k)) :
          Set (OMA.S_mo_419963.A k)) := by
      rw [himg]; exact hu
    obtain ⟨x, _, hx⟩ := h2
    have := congrArg (fun z : OMA.S_mo_419963.A k => z.snd.1) hx
    simp [OMA.S_mo_419963.u, hef, hes] at this

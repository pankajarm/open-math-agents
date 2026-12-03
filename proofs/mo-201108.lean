import OMAStatements.S_mo_201108
import Mathlib

open scoped ComplexOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201108.main) := by
  intro H
  set v : Fin (2 * 1) → (Fin 1 → ℂ) := ![fun _ => 1, fun _ => Complex.I] with hv
  have hP : ∀ ℓ ∈ Submodule.span ℤ (Set.range v), ∃ p q : ℤ, ℓ 0 = (p : ℂ) + (q : ℂ) * Complex.I := by
    intro ℓ hℓ
    induction hℓ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · exact ⟨1, 0, by simp [hv]⟩
      · exact ⟨0, 1, by simp [hv]⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, q, hpq⟩ := hx
      obtain ⟨r, s, hrs⟩ := hy
      exact ⟨p + r, q + s, by simp [hpq, hrs]; ring⟩
    | smul a x _ hx =>
      obtain ⟨p, q, hpq⟩ := hx
      exact ⟨a * p, a * q, by simp [hpq]; ring⟩
  have hli : LinearIndependent ℝ v := by
    rw [show v = ![fun _ => (1 : ℂ), fun _ => Complex.I] from rfl, LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    simp at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    exact ⟨hre, him⟩
  have hsurj : Set.range (fun z : ℂ => (fun _ : Fin 1 => z ^ 2)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w 0) (by norm_num : 0 < 2)
    refine ⟨z, ?_⟩
    funext i
    fin_cases i
    simp [hz]
  obtain ⟨a, b, hab⟩ := H 1 le_rfl (fun z => fun _ => z ^ 2)
    (by
      rw [differentiable_pi]
      intro i
      exact differentiable_id.pow 2)
    v hli
    ⟨1, Matrix.PosDef.one, by
      intro ℓ hℓ ℓ' hℓ'
      obtain ⟨p, q, hpq⟩ := hP ℓ hℓ
      obtain ⟨r, s, hrs⟩ := hP ℓ' hℓ'
      refine ⟨p * s - q * r, ?_⟩
      simp [dotProduct, hpq, hrs]
      ring⟩
    (by
      intro ℓ _
      rw [hsurj, Set.image_univ_of_surjective]
      intro y
      exact ⟨y - ℓ, by simp⟩)
  have h0 := congrFun (hab 0) 0
  have h1 := congrFun (hab 1) 0
  have h2 := congrFun (hab (-1)) 0
  simp at h0 h1 h2
  rw [← h0] at h1 h2
  have : (2 : ℂ) = 0 := by linear_combination h1 + h2
  norm_num at this

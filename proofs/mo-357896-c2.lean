import OMAStatements.S_mo_357896_c2
import Mathlib

namespace P357896

open OMA.S_mo_357896_c2

lemma cx_bot (n : ℕ) : cx (⊥ : Submodule ℚ (Fin n → ℚ)) = ⊥ := by
  rw [cx, Submodule.span_eq_bot]
  rintro _ ⟨v, hv, rfl⟩
  have : v = 0 := hv
  subst this; ext; simp

lemma cx_top (n : ℕ) : cx (⊤ : Submodule ℚ (Fin n → ℚ)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have : x = ∑ i, x i • (Pi.single i 1 : Fin n → ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨Pi.single i 1, trivial, ?_⟩
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma mem_conj {n : ℕ} (S : Submodule ℂ (Fin n → ℂ)) (v : Fin n → ℂ) :
    v ∈ conjSub S ↔ star v ∈ S := Iff.rfl

lemma conj_bot (n : ℕ) : conjSub (⊥ : Submodule ℂ (Fin n → ℂ)) = ⊥ := by
  ext v; simp [mem_conj]

lemma conj_top (n : ℕ) : conjSub (⊤ : Submodule ℂ (Fin n → ℂ)) = ⊤ := by
  ext v; simp [mem_conj]

/-- Purity for a filtration with a single weight `w`. -/
lemma pure_single {n : ℕ} (w : ℤ) (F : ℤ → Submodule ℂ (Fin n → ℂ))
    (h : ∀ p q : ℤ, p + q = w + 1 → F p ⊔ conjSub (F q) = ⊤ ∧ F p ⊓ conjSub (F q) = ⊥)
    (k p q : ℤ) (hpq : p + q = k + 1) :
    let W : ℤ → Submodule ℚ (Fin n → ℚ) := fun k => if w ≤ k then ⊤ else ⊥
    grF W F k p ⊔ conjSub (grF W F k q) = cx (W k) ∧
    grF W F k p ⊓ conjSub (grF W F k q) = cx (W (k - 1)) := by
  intro W
  rcases lt_trichotomy k w with hk | hk | hk
  · have h1 : W k = ⊥ := if_neg (by omega)
    have h2 : W (k - 1) = ⊥ := if_neg (by omega)
    simp [grF, h1, h2, cx_bot, conj_bot]
  · subst hk
    have h1 : W k = ⊤ := if_pos le_rfl
    have h2 : W (k - 1) = ⊥ := if_neg (by omega)
    simpa [grF, h1, h2, cx_bot, cx_top] using h p q hpq
  · have h1 : W k = ⊤ := if_pos (by omega)
    have h2 : W (k - 1) = ⊤ := if_pos (by omega)
    simp [grF, h1, h2, cx_top, conj_top]

lemma mem_line (τ : ℂ) (x : Fin 2 → ℂ) : x ∈ periodLine τ ↔ x 0 + τ * x 1 = 0 := by
  simp [periodLine, LinearMap.mem_ker]

lemma mem_conj_line (τ : ℂ) (x : Fin 2 → ℂ) :
    x ∈ conjSub (periodLine τ) ↔ x 0 + star τ * x 1 = 0 := by
  rw [mem_conj, mem_line, ← star_eq_zero]
  simp [mul_comm]

lemma ell (τ : ℂ) (hτ : 0 < τ.im) : ∃ E : MHS 2, IsEllipticH1 τ E := by
  have hd : τ - star τ ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  refine ⟨⟨fun k => if -1 ≤ k then ⊤ else ⊥,
    fun p => if p ≤ -1 then ⊤ else if p = 0 then periodLine τ else ⊥, ?_, ?_, ⟨-2, by simp⟩,
    ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨-1, by simp⟩, pure_single (-1) _ ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · intro a b hab
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  · intro a b hab
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  · intro p q hpq
    rcases lt_trichotomy p 0 with hp | hp | hp
    · have h1 : p ≤ -1 := by omega
      have h2 : ¬ q ≤ -1 := by omega
      have h3 : ¬ q = 0 := by omega
      simp [h1, h2, h3, conj_bot]
    · have h1 : q = 0 := by omega
      subst hp; subst h1
      simp only [show ¬ (0 : ℤ) ≤ -1 by omega, if_false, if_true]
      constructor
      · rw [eq_top_iff]
        intro x _
        rw [Submodule.mem_sup]
        refine ⟨![τ * ((x 0 + star τ * x 1) / (τ - star τ)), -((x 0 + star τ * x 1) / (τ - star τ))],
          (mem_line _ _).2 (by simp),
          ![-(star τ * ((x 0 + τ * x 1) / (τ - star τ))), (x 0 + τ * x 1) / (τ - star τ)],
          (mem_conj_line _ _).2 (by simp), ?_⟩
        ext i
        fin_cases i
        · simp only [Pi.add_apply, Fin.zero_eta, Matrix.cons_val_zero]
          field_simp; ring
        · simp only [Pi.add_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          field_simp; ring
      · rw [eq_bot_iff]
        rintro x ⟨h1, h2⟩
        have e1 := (mem_line _ _).1 h1
        have e2 := (mem_conj_line _ _).1 h2
        have e3 : (τ - star τ) * x 1 = 0 := by linear_combination e1 - e2
        have e4 := (mul_eq_zero.1 e3).resolve_left hd
        rw [e4, mul_zero, add_zero] at e1
        rw [Submodule.mem_bot]
        ext i
        fin_cases i
        · simpa using e1
        · simpa using e4
    · have h1 : q ≤ -1 := by omega
      have h2 : ¬ p ≤ -1 := by omega
      have h3 : ¬ p = 0 := by omega
      simp [h1, h2, h3, conj_top]

lemma tate : ∃ H : MHS 1, (∀ k, H.W k = if -2 ≤ k then ⊤ else ⊥) ∧
    ∀ p, H.F p = if p ≤ -1 then ⊤ else ⊥ := by
  refine ⟨⟨fun k => if -2 ≤ k then ⊤ else ⊥, fun p => if p ≤ -1 then ⊤ else ⊥, ?_, ?_, ⟨-3, by simp⟩,
    ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨-1, by simp⟩, pure_single (-2) _ ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · intro a b hab
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  · intro a b hab
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  · intro p q hpq
    by_cases hp : p ≤ -1
    · have h2 : ¬ q ≤ -1 := by omega
      simp [hp, h2, conj_bot]
    · have h2 : q ≤ -1 := by omega
      simp [hp, h2, conj_top]

/-- A subspace of a one-dimensional space `𝕜¹` is zero or everything. -/
lemma one_dim {k : Type} [Field k] (S : Submodule k (Fin 1 → k)) : S = ⊥ ∨ S = ⊤ := by
  by_cases h : S = ⊥
  · exact Or.inl h
  · right
    obtain ⟨x, hx, hx0⟩ := S.ne_bot_iff.1 h
    have h0 : x 0 ≠ 0 := by
      intro h0; apply hx0; ext i; rw [Subsingleton.elim i 0]; exact h0
    rw [eq_top_iff]
    intro y _
    have : y = (y 0 / x 0) • x := by
      ext i; rw [Subsingleton.elim i 0]; simp [h0]
    rw [this]; exact S.smul_mem _ hx

lemma jump (H : MHS 1) : ∃ k, H.W k = ⊤ ∧ H.W (k - 1) = ⊥ := by
  obtain ⟨a, ha⟩ := H.W_bot
  obtain ⟨b, hb⟩ := H.W_top
  have hne : (⊥ : Submodule ℚ (Fin 1 → ℚ)) ≠ ⊤ := bot_ne_top
  have hbd : ∀ z, H.W z = ⊤ → a ≤ z := by
    intro z hz
    by_contra hlt
    have := H.W_mono (by omega : z ≤ a)
    rw [hz, ha] at this
    exact hne (le_antisymm bot_le this)
  obtain ⟨k, hk, hmin⟩ := Int.exists_least_of_bdd (P := fun z => H.W z = ⊤) ⟨a, hbd⟩ ⟨b, hb⟩
  refine ⟨k, hk, (one_dim _).resolve_right fun h => ?_⟩
  have := hmin _ h
  omega

lemma no_morphism (τ : ℂ) (hτ : 0 < τ.im) (E : MHS 2) (hE : IsEllipticH1 τ E) (H : MHS 1)
    (f : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) (hf : f ≠ 0) : ¬ IsMorphism f H E := by
  rintro ⟨hW, hF⟩
  obtain ⟨k, hk, hk'⟩ := jump H
  let v := f (fun _ => 1)
  have hv : v ≠ 0 := by
    intro hv
    apply hf
    refine LinearMap.ext fun x => ?_
    have : x = x 0 • (fun _ => 1 : Fin 1 → ℚ) := by
      ext j; rw [Subsingleton.elim j 0]; simp
    rw [this, map_smul]; change x 0 • v = 0; rw [hv, smul_zero]
  have hk1 : -1 ≤ k := by
    by_contra hlt
    have := hW k (fun _ => 1) (by rw [hk]; trivial)
    rw [hE.1, if_neg hlt] at this
    exact hv this
  have hF0 : H.F 0 = ⊤ := by
    refine (one_dim _).resolve_left fun h0 => ?_
    have h1 : H.F (k + 1) = ⊥ := by
      have := H.F_anti (by omega : 0 ≤ k + 1)
      rw [h0] at this
      exact le_antisymm this bot_le
    have := (H.pure k 0 (k + 1) (by ring)).1
    simp [grF, hk, hk', h0, h1, cx_bot, cx_top, conj_bot] at this
  have h := hF 0 (fun _ => 1) (by rw [hF0]; trivial)
  rw [hE.2, if_neg (by omega), if_pos rfl, mem_line] at h
  have hc : ∀ i, ((LinearMap.toMatrix' f).map (algebraMap ℚ ℂ)).mulVec (fun _ => 1) i = (v i : ℂ) := by
    intro i
    have : v = (LinearMap.toMatrix' f).mulVec (fun _ => 1) := by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rw [this]
    simp [Matrix.mulVec, dotProduct]
  rw [hc, hc] at h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp at him hre
  have h1 : v 1 = 0 := by
    rcases him with him | him
    · exact absurd him hτ.ne'
    · exact him
  apply hv
  ext i
  fin_cases i
  · rw [h1] at hre
    simpa using hre
  · simpa using h1

end P357896

theorem OMA.solution : type_of% @OMA.S_mo_357896_c2.main := by
  intro τ hτ
  exact ⟨P357896.ell τ hτ, P357896.tate, P357896.no_morphism τ hτ⟩

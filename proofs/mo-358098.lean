import OMAStatements.S_mo_358098
import Mathlib
-- Credit: @pankajarm

namespace OMA.X358098

open OMA.S_mo_358098

theorem mk_cont (G : Type) [TopologicalSpace G] [Group G] :
    Continuous (Quotient.mk (conjSetoid G)) := continuous_quotient_mk'

theorem mk_eq (G : Type) [Group G] (g x : G) :
    Quotient.mk (conjSetoid G) x = Quotient.mk (conjSetoid G) (g * x * g⁻¹) :=
  Quotient.sound (s := conjSetoid G) ⟨g, rfl⟩

theorem mk_comm (G : Type) [Group G] (x y : G) :
    Quotient.mk (conjSetoid G) (x * y) = Quotient.mk (conjSetoid G) (y * x) := by
  rw [mk_eq G y (x * y)]; congr 1; group

theorem openMap (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    IsOpenMap (Quotient.mk (conjSetoid G)) := by
  intro U hU
  rw [← (isQuotientMap_quotient_mk' (s := conjSetoid G)).isOpen_preimage]
  have : @Quotient.mk' G (conjSetoid G) ⁻¹' (Quotient.mk (conjSetoid G) '' U) =
      ⋃ g : G, (fun x => g⁻¹ * x * g) ⁻¹' U := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have : (conjSetoid G) x y := Quotient.exact (s := conjSetoid G) hxy
      obtain ⟨g, rfl⟩ := this
      exact ⟨g, by simpa [mul_assoc] using hx⟩
    · rintro ⟨g, hg⟩
      refine ⟨_, hg, ?_⟩
      rw [mk_eq G g]
      show _ = Quotient.mk (conjSetoid G) y
      congr 1; group
  rw [this]
  exact isOpen_iUnion fun g => hU.preimage (by fun_prop)

theorem oqm (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    IsOpenQuotientMap (Quotient.mk (conjSetoid G)) :=
  ⟨Quotient.mk_surjective, mk_cont G, openMap G⟩

theorem t2q (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] : T2Space (Quotient (conjSetoid G)) := by
  rw [t2Space_iff_of_isOpenQuotientMap (oqm G)]
  have : {q : G × G | Quotient.mk (conjSetoid G) q.1 = Quotient.mk (conjSetoid G) q.2} =
      Set.range (fun p : G × G => (p.2, p.1 * p.2 * p.1⁻¹)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨g, rfl⟩ := Quotient.exact (s := conjSetoid G) h
      exact ⟨g, x, rfl, rfl⟩
    · rintro ⟨g, x', rfl, rfl⟩
      exact mk_eq G g x'
  rw [this]
  exact (isCompact_range (by fun_prop)).isClosed

theorem sep {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (p q : X)
    (h : ∀ f : C(X, ℂ), f p = f q) : p = q := by
  by_contra hpq
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := p))
    (isClosed_singleton (x := q)) (Set.disjoint_singleton.mpr hpq)
  have := h ⟨fun x => ((f x : ℝ) : ℂ), by fun_prop⟩
  have e0 := hf0 (Set.mem_singleton p)
  have e1 := hf1 (Set.mem_singleton q)
  simp only [ContinuousMap.coe_mk] at this
  simp only [Pi.zero_apply, Pi.one_apply] at e0 e1
  rw [e0, e1] at this
  norm_num at this


noncomputable def pullHom (G : Type) [TopologicalSpace G] [Group G] :
    C(Quotient (conjSetoid G), ℂ) →⋆ₐ[ℂ] classFunctionSubalgebra G :=
  StarAlgHom.codRestrict
    (ContinuousMap.compStarAlgHom' ℂ ℂ ⟨Quotient.mk (conjSetoid G), mk_cont G⟩)
    (classFunctionSubalgebra G) (fun f x y => by
      show f (Quotient.mk (conjSetoid G) (x * y)) = f (Quotient.mk (conjSetoid G) (y * x))
      rw [mk_comm])

theorem classfn_conj {G : Type} [TopologicalSpace G] [Group G] (F : C(G, ℂ))
    (hF : ∀ x y : G, F (x * y) = F (y * x)) (g a : G) : F (g * a * g⁻¹) = F a := by
  rw [hF (g * a), ← mul_assoc, inv_mul_cancel, one_mul]

theorem pull_bij (G : Type) [TopologicalSpace G] [Group G] :
    Function.Bijective (pullHom G) := by
  constructor
  · intro f g h
    ext q
    induction q using Quotient.ind with
    | _ x =>
      have := congrArg (fun F : classFunctionSubalgebra G => (F : C(G, ℂ)) x) h
      exact this
  · rintro ⟨F, hF⟩
    have wd : ∀ a b : G, (conjSetoid G) a b → F a = F b := by
      rintro a b ⟨g, rfl⟩
      exact (classfn_conj F hF g a).symm
    refine ⟨⟨Quotient.lift F wd, F.continuous.quotient_lift wd⟩, ?_⟩
    apply Subtype.ext
    ext x
    rfl

theorem part1 (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] :
    CompactSpace (Quotient (conjSetoid G)) ∧
      T2Space (Quotient (conjSetoid G)) ∧
      IsOpenMap (Quotient.mk (conjSetoid G)) ∧
      ∃ e : C(Quotient (conjSetoid G), ℂ) ≃⋆ₐ[ℂ] classFunctionSubalgebra G,
        (∀ f : C(Quotient (conjSetoid G), ℂ), ∀ x : G,
          (e f : C(G, ℂ)) x = f (Quotient.mk (conjSetoid G) x)) ∧
        (∀ f : C(Quotient (conjSetoid G), ℂ), ‖(e f : C(G, ℂ))‖ = ‖f‖) := by
  refine ⟨inferInstance, t2q G, openMap G, StarAlgEquiv.ofBijective (pullHom G) (pull_bij G),
    fun f x => rfl, fun f => ?_⟩
  have hx : ∀ x, (StarAlgEquiv.ofBijective (pullHom G) (pull_bij G) f : C(G, ℂ)) x =
      f (Quotient.mk (conjSetoid G) x) := fun x => rfl
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x
    rw [hx]
    exact ContinuousMap.norm_coe_le_norm f _
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro q
    induction q using Quotient.ind with
    | _ x =>
      rw [← hx]
      exact ContinuousMap.norm_coe_le_norm _ x


theorem sep_conj (H : Type) [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] (a b : H)
    (h : ∀ f : C(Quotient (conjSetoid H), ℂ),
      f (Quotient.mk (conjSetoid H) a) = f (Quotient.mk (conjSetoid H) b)) :
    ∃ k : H, k * a * k⁻¹ = b := by
  have := t2q H
  exact Quotient.exact (s := conjSetoid H) (sep _ _ h)

theorem part2a (G H : Type) [TopologicalSpace G] [Group G]
    [TopologicalSpace H] [Group H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    (φ : C(G, H)) :
    (∃ ψ : C(Quotient (conjSetoid H), ℂ) →⋆ₐ[ℂ] C(Quotient (conjSetoid G), ℂ),
          ∀ f : C(Quotient (conjSetoid H), ℂ), ∀ x : G,
            ψ f (Quotient.mk (conjSetoid G) x) = f (Quotient.mk (conjSetoid H) (φ x))) ↔
        IsConjPreserving φ := by
  constructor
  · rintro ⟨ψ, hψ⟩ g x
    apply sep_conj
    intro f
    rw [← hψ, ← hψ, ← mk_eq]
  · intro hφ
    have wd : ∀ a b : G, (conjSetoid G) a b →
        Quotient.mk (conjSetoid H) (φ a) = Quotient.mk (conjSetoid H) (φ b) := by
      rintro a b ⟨g, rfl⟩
      obtain ⟨k, hk⟩ := hφ g a
      rw [← hk]
      exact mk_eq H k _
    let φt : C(Quotient (conjSetoid G), Quotient (conjSetoid H)) :=
      ⟨Quotient.lift (fun a => Quotient.mk (conjSetoid H) (φ a)) wd,
        ((mk_cont H).comp φ.continuous).quotient_lift wd⟩
    exact ⟨ContinuousMap.compStarAlgHom' ℂ ℂ φt, fun f x => rfl⟩

theorem part2b (G H : Type) [Group G] [Group H] (φ : G → H)
    (h : (∀ x y : G, φ (x * y) = φ x * φ y) ∨ (∀ x y : G, φ (x * y) = φ y * φ x)) :
    IsConjPreserving φ := by
  intro g x
  rcases h with h | h
  · have h1 : φ 1 = 1 := by
      have := h 1 1
      rw [mul_one] at this
      exact left_eq_mul.mp this |>.symm ▸ rfl
    have hinv : φ g⁻¹ = (φ g)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← h, inv_mul_cancel, h1]
    exact ⟨φ g, by rw [h, h, hinv]⟩
  · have h1 : φ 1 = 1 := by
      have := h 1 1
      rw [mul_one] at this
      exact left_eq_mul.mp this |>.symm ▸ rfl
    have hinv : φ g⁻¹ = (φ g)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← h, mul_inv_cancel, h1]
    refine ⟨(φ g)⁻¹, ?_⟩
    rw [h, h, hinv, inv_inv, mul_assoc]

theorem part2c (G H K : Type) [TopologicalSpace G] [Group G] [TopologicalSpace H] [Group H]
    [TopologicalSpace K] [Group K]
    (φ₁ : C(G, H)) (φ₂ : C(H, K)) (h1 : IsConjPreserving φ₁) (h2 : IsConjPreserving φ₂) :
    IsConjPreserving (φ₂.comp φ₁) ∧
        ∀ (ψ₁ : C(Quotient (conjSetoid H), ℂ) →⋆ₐ[ℂ] C(Quotient (conjSetoid G), ℂ))
          (ψ₂ : C(Quotient (conjSetoid K), ℂ) →⋆ₐ[ℂ] C(Quotient (conjSetoid H), ℂ))
          (ψ₁₂ : C(Quotient (conjSetoid K), ℂ) →⋆ₐ[ℂ] C(Quotient (conjSetoid G), ℂ)),
          (∀ f x, ψ₁ f (Quotient.mk (conjSetoid G) x) = f (Quotient.mk (conjSetoid H) (φ₁ x))) →
          (∀ f y, ψ₂ f (Quotient.mk (conjSetoid H) y) = f (Quotient.mk (conjSetoid K) (φ₂ y))) →
          (∀ f x, ψ₁₂ f (Quotient.mk (conjSetoid G) x) =
            f (Quotient.mk (conjSetoid K) (φ₂ (φ₁ x)))) →
          ψ₁₂ = ψ₁.comp ψ₂ := by
  refine ⟨fun g x => ?_, fun ψ₁ ψ₂ ψ₁₂ e1 e2 e12 => ?_⟩
  · obtain ⟨k, hk⟩ := h1 g x
    obtain ⟨k', hk'⟩ := h2 k (φ₁ x)
    exact ⟨k', by simp only [ContinuousMap.comp_apply]; rw [hk', hk]⟩
  · ext f q
    induction q using Quotient.ind with
    | _ x =>
      show ψ₁₂ f (Quotient.mk (conjSetoid G) x) = ψ₁ (ψ₂ f) (Quotient.mk (conjSetoid G) x)
      rw [e12, e1, e2]

theorem sah_cont {A B : Type} [CStarAlgebra A] [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B) :
    Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 (fun a => by
    simpa using NonUnitalStarAlgHom.norm_apply_le φ a)

theorem part3a (A A₂ : Type) [CStarAlgebra A] [CStarAlgebra A₂]
    (Δ : A →⋆ₐ[ℂ] A₂) (σ : A₂ →⋆ₐ[ℂ] A₂) :
    IsClosed (cocommSubalgebra Δ σ : Set A) :=
  isClosed_eq (sah_cont Δ) ((sah_cont σ).comp (sah_cont Δ))

theorem part3b (A A₂ B B₂ : Type) [CStarAlgebra A] [CStarAlgebra A₂] [CStarAlgebra B]
    [CStarAlgebra B₂]
    (ΔA : A →⋆ₐ[ℂ] A₂) (σA : A₂ →⋆ₐ[ℂ] A₂)
    (ΔB : B →⋆ₐ[ℂ] B₂) (σB : B₂ →⋆ₐ[ℂ] B₂)
    (Φ : A →⋆ₐ[ℂ] B) :
      ((∃ Ψ : cocommSubalgebra ΔA σA →⋆ₐ[ℂ] cocommSubalgebra ΔB σB,
          ∀ a : cocommSubalgebra ΔA σA, (Ψ a : B) = Φ a) ↔
        (∀ a ∈ cocommSubalgebra ΔA σA, Φ a ∈ cocommSubalgebra ΔB σB)) ∧
      ((∃ Φ₂ : A₂ →⋆ₐ[ℂ] B₂,
          (∀ x, Φ₂ (σA x) = σB (Φ₂ x)) ∧
          ((∀ a, ΔB (Φ a) = Φ₂ (ΔA a)) ∨ (∀ a, ΔB (Φ a) = σB (Φ₂ (ΔA a))))) →
        ∀ a ∈ cocommSubalgebra ΔA σA, Φ a ∈ cocommSubalgebra ΔB σB) := by
  refine ⟨⟨?_, fun h => ?_⟩, ?_⟩
  · rintro ⟨Ψ, hΨ⟩ a ha
    rw [← hΨ ⟨a, ha⟩]
    exact (Ψ ⟨a, ha⟩).2
  · exact ⟨StarAlgHom.codRestrict (Φ.comp (StarSubalgebra.subtype _)) _
      (fun a => h a a.2), fun a => rfl⟩
  · rintro ⟨Φ₂, hσ, hΔ⟩ a ha
    have ha' : ΔA a = σA (ΔA a) := ha
    show ΔB (Φ a) = σB (ΔB (Φ a))
    rcases hΔ with hΔ | hΔ
    · rw [hΔ, ← hσ, ← ha']
    · have : ΔB (Φ a) = Φ₂ (ΔA a) := by rw [hΔ, ← hσ, ← ha']
      rw [this, ← hΔ, this]

theorem cocomm_eq (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] :
    cocommSubalgebra (classicalCoprod G) (classicalFlip G) = classFunctionSubalgebra G := by
  ext f
  show classicalCoprod G f = classicalFlip G (classicalCoprod G f) ↔ ∀ x y : G, f (x * y) = f (y * x)
  constructor
  · intro h x y
    exact congrArg (fun F : C(G × G, ℂ) => F (x, y)) h
  · intro h
    ext ⟨x, y⟩
    exact h x y

theorem part4 (G H : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G]
    [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] :
    cocommSubalgebra (classicalCoprod G) (classicalFlip G) = classFunctionSubalgebra G ∧
      ∀ φ : C(G, H),
        (∀ f ∈ cocommSubalgebra (classicalCoprod H) (classicalFlip H),
          ContinuousMap.compStarAlgHom' ℂ ℂ φ f ∈
            cocommSubalgebra (classicalCoprod G) (classicalFlip G)) ↔
        IsConjPreserving φ := by
  refine ⟨cocomm_eq G, fun φ => ?_⟩
  rw [cocomm_eq G, cocomm_eq H]
  constructor
  · intro h g x
    apply sep_conj
    intro f
    have hF := h (f.comp ⟨Quotient.mk (conjSetoid H), mk_cont H⟩) (fun a b => by
      show f (Quotient.mk (conjSetoid H) (a * b)) = f (Quotient.mk (conjSetoid H) (b * a))
      rw [mk_comm])
    have := hF g (x * g⁻¹)
    simp only [ContinuousMap.compStarAlgHom'_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk] at this
    rw [mul_assoc, inv_mul_cancel, mul_one] at this
    rw [← mul_assoc] at this
    exact this.symm
  · intro hφ f hf x y
    simp only [ContinuousMap.compStarAlgHom'_apply, ContinuousMap.comp_apply]
    obtain ⟨k, hk⟩ := hφ x⁻¹ (x * y)
    have : x⁻¹ * (x * y) * x⁻¹⁻¹ = y * x := by group
    rw [this] at hk
    rw [← hk, classfn_conj f hf]

end OMA.X358098

theorem OMA.solution : type_of% @OMA.S_mo_358098.main := by
  refine ⟨fun G _ _ _ _ _ => OMA.X358098.part1 G, fun G H _ _ _ _ _ _ _ => ⟨OMA.X358098.part2a G H,
    fun φ h => OMA.X358098.part2b G H φ h, fun K _ _ φ₁ φ₂ h1 h2 => OMA.X358098.part2c G H K φ₁ φ₂ h1 h2⟩,
    fun A A₂ _ _ Δ σ => OMA.X358098.part3a A A₂ Δ σ,
      fun A A₂ B B₂ _ _ _ _ ΔA σA ΔB σB Φ => OMA.X358098.part3b A A₂ B B₂ ΔA σA ΔB σB Φ,
    fun G H _ _ _ _ _ _ _ _ _ => OMA.X358098.part4 G H⟩

import OMAStatements.S_arxiv_2106_03782
import Mathlib

namespace OMA.W234

theorem fg_noncomm {ι : Type} (g1 g2 : ι) (h : g1 ≠ g2) :
    FreeGroup.of g1 * FreeGroup.of g2 ≠ FreeGroup.of g2 * FreeGroup.of g1 := by
  classical
  intro e
  have := congrArg (FreeGroup.lift (fun g : ι => if g = g1 then Equiv.swap (0 : Fin 3) 1 else Equiv.swap (1 : Fin 3) 2)) e
  simp [Ne.symm h] at this
  have h2 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) this
  revert h2
  decide

theorem fg_cyclic {ι : Type} [Subsingleton ι] :
    ∃ u : FreeGroup ι, ∀ v : FreeGroup ι, ∃ n : ℤ, v = u ^ n := by
  classical
  by_cases hn : Nonempty ι
  · refine ⟨FreeGroup.of hn.some, fun v => ?_⟩
    induction v using FreeGroup.induction_on with
    | C1 => exact ⟨0, by simp⟩
    | of x => exact ⟨1, by rw [Subsingleton.elim x hn.some]; simp⟩
    | inv_of x ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨-n, by rw [hn, zpow_neg]⟩
    | mul x y ihx ihy =>
      obtain ⟨n, hn⟩ := ihx
      obtain ⟨m, hm⟩ := ihy
      exact ⟨n + m, by rw [hn, hm, zpow_add]⟩
  · refine ⟨1, fun v => ⟨0, ?_⟩⟩
    induction v using FreeGroup.induction_on with
    | C1 => simp
    | of x => exact absurd ⟨x⟩ hn
    | inv_of x ih => exact absurd ⟨x⟩ hn
    | mul x y ihx ihy => simp at ihx ihy; simp [ihx, ihy]

theorem free_commute {X : Type} (a b : FreeGroup X) (hab : a * b = b * a) :
    ∃ (u : FreeGroup X) (m n : ℤ), a = u ^ m ∧ b = u ^ n := by
  classical
  let S : Subgroup (FreeGroup X) := Subgroup.closure {a, b}
  have hcomm : ∀ x y : S, x * y = y * x := by
    have : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
      intro x hx y hy
      induction hx using Subgroup.closure_induction generalizing y with
      | mem x hx' =>
        induction hy using Subgroup.closure_induction with
        | mem y hy' =>
          rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
          all_goals first | rfl | exact hab | exact hab.symm
        | one => simp
        | mul y z _ _ h1 h2 => rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]
        | inv y _ h1 => rw [mul_inv_eq_iff_eq_mul, mul_assoc, h1, inv_mul_cancel_left]
      | one => simp
      | mul x z _ _ h1 h2 => rw [mul_assoc, h2 y hy, ← mul_assoc, h1 y hy, mul_assoc]
      | inv x _ h1 => rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h1 y hy, mul_inv_cancel_right]
    intro x y; exact Subtype.ext (this x.1 x.2 y.1 y.2)
  have e := IsFreeGroup.toFreeGroup S
  have hsub : Subsingleton (IsFreeGroup.Generators S) := by
    constructor
    intro g1 g2
    by_contra hne
    apply fg_noncomm g1 g2 hne
    have := hcomm (e.symm (FreeGroup.of g1)) (e.symm (FreeGroup.of g2))
    have := congrArg e this
    simpa using this
  obtain ⟨u, hu⟩ := fg_cyclic (ι := IsFreeGroup.Generators S)
  obtain ⟨m, hm⟩ := hu (e ⟨a, Subgroup.subset_closure (by simp)⟩)
  obtain ⟨n, hn⟩ := hu (e ⟨b, Subgroup.subset_closure (by simp)⟩)
  refine ⟨(e.symm u : FreeGroup X), m, n, ?_, ?_⟩
  · have := congrArg (fun z => ((e.symm z : S) : FreeGroup X)) hm
    simpa using this
  · have := congrArg (fun z => ((e.symm z : S) : FreeGroup X)) hn
    simpa using this

end OMA.W234

namespace OMA.W234

open FirstOrder FirstOrder.Language OMA.S_arxiv_2106_03782

instance gs (G : Type) [Group G] : groupLanguage.Structure G := groupStructure G

def mulT {k : ℕ} (t s : groupLanguage.Term (Empty ⊕ Fin k)) : groupLanguage.Term (Empty ⊕ Fin k) :=
  Functions.apply₂ (GroupSymbol.mul : groupLanguage.Functions 2) t s

def vr {k : ℕ} (i : Fin k) : groupLanguage.Term (Empty ⊕ Fin k) := Term.var (Sum.inr i)

def phi : groupLanguage.Sentence :=
  BoundedFormula.ex (BoundedFormula.ex (
    Term.bdEqual (mulT (vr 0) (vr 1)) (mulT (vr 1) (vr 0)) ⊓
    (BoundedFormula.ex (Term.bdEqual (mulT (vr 2) (vr 2)) (vr 0))).not ⊓
    (BoundedFormula.ex (Term.bdEqual (mulT (vr 2) (vr 2)) (vr 1))).not ⊓
    (BoundedFormula.ex (Term.bdEqual (mulT (vr 2) (vr 2)) (mulT (vr 0) (vr 1)))).not))

theorem realize_phi (M : Type) [Group M] : (M ⊨ phi) ↔
    ∃ x y : M, x * y = y * x ∧ (¬ ∃ z, z * z = x) ∧ (¬ ∃ z, z * z = y) ∧
      (¬ ∃ z, z * z = x * y) := by
  simp only [phi, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    mulT, vr, Term.realize_var, Sum.elim_inr]
  simp [Fin.snoc, and_assoc]
  rfl


def G0 : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun a b => a = 0 ∧ b = 1)

def A0 : Set (Fin 4) := {2, 3}

def H0 : SimpleGraph A0 := G0.induce A0

theorem G0adj {a b : Fin 4} (h : G0.Adj a b) : (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) := by
  simp only [G0, SimpleGraph.fromRel_adj] at h
  omega

theorem noRed {X : Type} (K : SimpleGraph X) (hK : ∀ a b, ¬ K.Adj a b)
    (h2 : ∀ v w1 w2 : X, w1 ≠ v → w2 ≠ v → w1 = w2) (v : X) : ¬ Redundant K v := by
  rintro ⟨_, W, hW, hL⟩
  by_cases hne : W.Nonempty
  · obtain ⟨w, hw⟩ := hne
    have := (hL w).1 (fun w' hw' => Or.inl (h2 v w w' (hW w hw) (hW w' hw')))
    exact hK _ _ this
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact SimpleGraph.irrefl K ((hL v).1 (by simp))

theorem memA0 (a : A0) : a.1 = 2 ∨ a.1 = 3 := by
  have := a.2; simpa [A0] using this

theorem h2A0 : ∀ v w1 w2 : A0, w1 ≠ v → w2 ≠ v → w1 = w2 := by
  intro v w1 w2 h1 h2
  rw [Ne, Subtype.ext_iff] at h1 h2
  apply Subtype.ext
  rcases memA0 v with hv | hv <;> rcases memA0 w1 with h3 | h3 <;>
    rcases memA0 w2 with h4 | h4 <;> simp_all

theorem noAdjA0 (a b : A0) : ¬ G0.Adj a.1 b.1 := by
  intro h
  have := G0adj h
  rcases memA0 a with h1 | h1 <;> rw [h1] at this <;> simp at this

theorem coreG : IsCore G0 A0 := by
  classical
  refine ⟨fun a => noRed _ (fun x y => noAdjA0 x y) h2A0 a, ?_⟩
  intro B hAB hB x hx
  by_contra hxA
  have h2B : (2 : Fin 4) ∈ B := hAB (by simp [A0])
  have h3B : (3 : Fin 4) ∈ B := hAB (by simp [A0])
  have hx01 : x = 0 ∨ x = 1 := by
    simp only [A0, Set.mem_insert_iff, Set.mem_singleton_iff] at hxA
    omega
  have no2 : ∀ b, ¬ G0.Adj 2 b := fun b h => by have := (G0adj h).1; simp at this
  have no3 : ∀ b, ¬ G0.Adj b 3 := fun b h => by have := (G0adj h).2; simp at this
  have no3' : ∀ b, ¬ G0.Adj 3 b := fun b h => by have := (G0adj h).1; simp at this
  let W : Finset B := {⟨3, h3B⟩, ⟨x, hx⟩}
  have hWL : WitnessesLink (G0.induce B) ⟨2, h2B⟩ W := by
    intro u
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
    constructor
    · intro h
      have e1 := h ⟨3, h3B⟩ (by simp [W])
      have e2 := h ⟨x, hx⟩ (by simp [W])
      rcases e1 with e1 | e1
      · subst e1
        rcases e2 with e2 | e2
        · rw [Subtype.ext_iff] at e2
          simp at e2; rcases hx01 with h | h <;> simp [h] at e2
        · exact absurd e2 (by simpa using no3 x)
      · exact absurd e1 (no3' _)
    · intro h; exact absurd h (no2 _)
  have hred : Redundant (G0.induce B) ⟨2, h2B⟩ := by
    refine ⟨⟨W, ?_, hWL⟩, W, ?_, hWL⟩
    · intro w _ h; exact no2 _ h
    · intro w hw
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · simp
      · rw [Ne, Subtype.ext_iff]; simp; rcases hx01 with h | h <;> simp [h]
  exact hB ⟨2, h2B⟩ hred

theorem coreH : IsCore H0 Set.univ := by
  refine ⟨fun a => noRed _ (fun x y h => noAdjA0 x.1 y.1 h) ?_ a, fun B _ _ => Set.subset_univ B⟩
  intro v w1 w2 h1 h2
  apply Subtype.ext
  apply h2A0 v.1 w1.1 w2.1
  · intro e; exact h1 (Subtype.ext e)
  · intro e; exact h2 (Subtype.ext e)

def chi : Fin 4 → Multiplicative (ZMod 2 × ZMod 2) := fun i =>
  Multiplicative.ofAdd (if i = 0 then (1, 0) else if i = 1 then (0, 1) else 0)

theorem chi_rel : ∀ r ∈ relators G0, FreeGroup.lift chi r = 1 := by
  rintro r ⟨u, v, _, rfl⟩
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [mul_comm (chi u) (chi v)]
  simp

theorem sq_one (m : Multiplicative (ZMod 2 × ZMod 2)) : m * m = 1 := by
  revert m; decide

theorem bodyG : ∃ x y : RAAG G0, x * y = y * x ∧ (¬ ∃ z, z * z = x) ∧ (¬ ∃ z, z * z = y) ∧
      (¬ ∃ z, z * z = x * y) := by
  let f := PresentedGroup.toGroup chi_rel
  have hr : (FreeGroup.of (0 : Fin 4) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹)
      ∈ relators G0 := ⟨0, 1, by simp [G0, SimpleGraph.fromRel_adj], rfl⟩
  have hc : (PresentedGroup.mk (relators G0)) (FreeGroup.of (0 : Fin 4) * FreeGroup.of 1 *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) = 1 := by
    show ((QuotientGroup.mk _ : FreeGroup (Fin 4) ⧸ Subgroup.normalClosure (relators G0))) = 1
    rw [QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure hr
  simp only [map_mul, map_inv] at hc
  refine ⟨PresentedGroup.of 0, PresentedGroup.of 1, ?_, ?_, ?_, ?_⟩
  · have := hc
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    exact this
  · rintro ⟨z, hz⟩
    have := congrArg f hz
    rw [map_mul, sq_one] at this
    simp [f, PresentedGroup.toGroup.of, chi] at this
    exact absurd this (by decide)
  · rintro ⟨z, hz⟩
    have := congrArg f hz
    rw [map_mul, sq_one] at this
    simp [f, PresentedGroup.toGroup.of, chi] at this
    exact absurd this (by decide)
  · rintro ⟨z, hz⟩
    have := congrArg f hz
    rw [map_mul, sq_one, map_mul] at this
    simp [f, PresentedGroup.toGroup.of, chi] at this
    exact absurd this (by decide)

theorem notH : ¬ ∃ x y : RAAG H0, x * y = y * x ∧ (¬ ∃ z, z * z = x) ∧ (¬ ∃ z, z * z = y) ∧
      (¬ ∃ z, z * z = x * y) := by
  have hrel : ∀ r ∈ relators H0, FreeGroup.lift FreeGroup.of r = 1 := by
    rintro r ⟨u, v, huv, rfl⟩
    exact absurd huv (noAdjA0 u v)
  let ψ := PresentedGroup.toGroup hrel
  let φ := PresentedGroup.mk (relators H0)
  have hφψ : φ.comp ψ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro x
    simp [ψ, φ, PresentedGroup.toGroup.of]
    rfl
  have back : ∀ x, φ (ψ x) = x := fun x => DFunLike.congr_fun hφψ x
  have sq : ∀ (x : RAAG H0) (u : FreeGroup A0) (k : ℤ), ψ x = u ^ (k + k) → ∃ z, z * z = x := by
    intro x u k h
    refine ⟨φ (u ^ k), ?_⟩
    rw [← map_mul, ← zpow_add, ← h, back]
  rintro ⟨x, y, hxy, nx, ny, nxy⟩
  have hc : ψ x * ψ y = ψ y * ψ x := by rw [← map_mul, hxy, map_mul]
  obtain ⟨u, m, n, hm, hn⟩ := free_commute _ _ hc
  rcases Int.even_or_odd m with ⟨k, hk⟩ | hmo
  · exact nx (sq x u k (by rw [hm, hk]))
  rcases Int.even_or_odd n with ⟨k, hk⟩ | hno
  · exact ny (sq y u k (by rw [hn, hk]))
  obtain ⟨k, hk⟩ := Odd.add_odd hmo hno
  exact nxy (sq (x * y) u k (by rw [map_mul, hm, hn, ← zpow_add, hk]))

theorem aux : ¬ (∀ (V W : Type) [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W),
      FirstOrder.Language.ElementarilyEquivalent groupLanguage (RAAG G) (RAAG H) ↔
        ∃ (A : Set V) (B : Set W), IsCore G A ∧ IsCore H B ∧
          Nonempty ((G.induce A) ≃g (H.induce B))) := by
  intro h
  have he := (h (Fin 4) A0 G0 H0).2 ⟨A0, Set.univ, coreG, coreH, ⟨(SimpleGraph.induceUnivIso H0).symm⟩⟩
  have h1 := he.realize_sentence phi
  exact notH ((realize_phi _).1 (h1.1 ((realize_phi _).2 bodyG)))

end OMA.W234

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2106_03782.main) := OMA.W234.aux

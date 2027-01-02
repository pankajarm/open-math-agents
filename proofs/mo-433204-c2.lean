import OMAStatements.S_mo_433204_c2
import Mathlib

open OMA.S_mo_433204_c2

namespace W4b433204

/-- An atom of `ℕᵏ` is a coordinate vector. -/
theorem atom {k : ℕ} (x : Fin k → ℕ) (h0 : x ≠ 0) (h : ∀ a b, a + b = x → a = 0 ∨ b = 0) :
    ∃ i, x = Pi.single i 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
  have hi : x i ≠ 0 := hi
  have hle : Pi.single i 1 ≤ x := by
    intro j
    by_cases hj : j = i
    · rw [hj, Pi.single_eq_same]; exact Nat.one_le_iff_ne_zero.mpr hi
    · rw [Pi.single_eq_of_ne hj]; exact Nat.zero_le _
  rcases h _ _ (add_tsub_cancel_of_le hle) with h1 | h1
  · have := congrFun h1 i
    simp at this
  · exact ⟨i, by rw [← add_tsub_cancel_of_le hle, h1, add_zero]⟩

theorem rank_le {k l : ℕ} (e : (Fin k → ℕ) ≃+ (Fin l → ℕ)) : k ≤ l := by
  have h (i : Fin k) : ∃ j, e (Pi.single i 1) = Pi.single j 1 := by
    apply atom
    · intro h
      have h := e.injective (h.trans (map_zero e).symm)
      have := congrFun h i
      simp at this
    · intro a b hab
      have hs : e.symm a + e.symm b = Pi.single i 1 := by
        rw [← map_add, hab, e.symm_apply_apply]
      have hz (j : Fin k) (hj : j ≠ i) : e.symm a j = 0 ∧ e.symm b j = 0 := by
        have := congrFun hs j
        rw [Pi.single_eq_of_ne hj, Pi.add_apply] at this
        omega
      have hi := congrFun hs i
      rw [Pi.single_eq_same, Pi.add_apply] at hi
      have : e.symm a i = 0 ∨ e.symm b i = 0 := by omega
      rcases this with h | h
      · left
        apply e.symm.injective
        rw [map_zero]
        funext j
        by_cases hj : j = i
        · rw [hj]; exact h
        · exact (hz j hj).1
      · right
        apply e.symm.injective
        rw [map_zero]
        funext j
        by_cases hj : j = i
        · rw [hj]; exact h
        · exact (hz j hj).2
  choose f hf using h
  have inj : Function.Injective f := by
    intro i j hij
    have h1 : e (Pi.single i 1) = e (Pi.single j 1) := by rw [hf, hf, hij]
    have h2 := congrFun (e.injective h1) i
    by_contra hne
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h2
    omega
  simpa using Fintype.card_le_of_injective f inj

theorem face {P : Type} [AddCommMonoid P] {k : ℕ} (F : AddSubmonoid P) (e : P ≃+ (Fin k → ℕ))
    (hF : IsFace F) : ∃ j ≤ k, FreeOfRank (faceCon F).Quotient j := by
  classical
  let Out := {i : Fin k // e.symm (Pi.single i 1) ∉ F}
  let π : P →+ (Out → ℕ) :=
    { toFun := fun p i => e p i.1
      map_zero' := by funext i; simp
      map_add' := by intro a b; funext i; simp }
  have surj : Function.Surjective π := by
    intro v
    refine ⟨e.symm fun i => if h : e.symm (Pi.single i 1) ∉ F then v ⟨i, h⟩ else 0, ?_⟩
    funext i
    change e (e.symm _) i.1 = _
    rw [e.apply_symm_apply, dif_pos i.2]
  have mem0 (f : P) (hf : f ∈ F) (i : Out) : e f i.1 = 0 := by
    by_contra h
    apply i.2
    have hle : Pi.single i.1 1 ≤ e f := by
      intro j
      by_cases hj : j = i.1
      · rw [hj, Pi.single_eq_same]; exact Nat.one_le_iff_ne_zero.mpr h
      · rw [Pi.single_eq_of_ne hj]; exact Nat.zero_le _
    refine (hF _ (e.symm (e f - Pi.single i.1 1)) ?_).1
    rw [← map_add, add_tsub_cancel_of_le hle, e.symm_apply_apply]
    exact hf
  let cut (v : Fin k → ℕ) : Fin k → ℕ := fun i => if e.symm (Pi.single i 1) ∈ F then v i else 0
  have cutF (v : Fin k → ℕ) : e.symm (cut v) ∈ F := by
    rw [← Finset.univ_sum_single (cut v), map_sum]
    refine F.sum_mem fun i _ => ?_
    have : (Pi.single i (cut v i) : Fin k → ℕ) = cut v i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_nsmul]
    by_cases h : e.symm (Pi.single i 1) ∈ F
    · exact F.nsmul_mem h _
    · simp only [cut, if_neg h, zero_smul]
      exact F.zero_mem
  have con : faceCon F = AddCon.ker π := by
    ext a b
    rw [AddCon.ker_rel]
    constructor
    · rintro ⟨f, hf, g, hg, h⟩
      funext i
      have := congrFun (congrArg e h) i.1
      rw [map_add, map_add, Pi.add_apply, Pi.add_apply, mem0 f hf, mem0 g hg] at this
      exact this
    · intro h
      refine ⟨e.symm (cut (e b)), cutF _, e.symm (cut (e a)), cutF _, ?_⟩
      apply e.injective
      rw [map_add, map_add, e.apply_symm_apply, e.apply_symm_apply]
      funext i
      simp only [Pi.add_apply, cut]
      by_cases hi : e.symm (Pi.single i 1) ∈ F
      · rw [if_pos hi, if_pos hi, add_comm]
      · rw [if_neg hi, if_neg hi]
        exact congrArg (· + 0) (congrFun h ⟨i, hi⟩)
  refine ⟨Fintype.card Out, (Fintype.card_subtype_le _).trans (by simp), ?_⟩
  rw [con]
  exact ⟨(AddCon.quotientKerEquivOfSurjective π surj).trans
    (AddEquiv.arrowCongr (Fintype.equivFin Out) (AddEquiv.refl ℕ))⟩

def X : evenCone := ⟨(2, 0), by simp [evenCone]⟩
def Y : evenCone := ⟨(0, 2), by simp [evenCone]⟩
def Z : evenCone := ⟨(1, 1), by simp [evenCone]⟩

theorem ext' {x y : evenCone} (h1 : x.1.1 = y.1.1) (h2 : x.1.2 = y.1.2) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

theorem fg : AddMonoid.FG evenCone := by
  refine ⟨⟨{X, Y, Z}, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨⟨a, b⟩, h⟩ _
  have h : Even (a + b) := h
  have hX : X ∈ AddSubmonoid.closure ((({X, Y, Z} : Finset evenCone)) : Set evenCone) :=
    AddSubmonoid.subset_closure (by simp)
  have hY : Y ∈ AddSubmonoid.closure ((({X, Y, Z} : Finset evenCone)) : Set evenCone) :=
    AddSubmonoid.subset_closure (by simp)
  have hZ : Z ∈ AddSubmonoid.closure ((({X, Y, Z} : Finset evenCone)) : Set evenCone) :=
    AddSubmonoid.subset_closure (by simp)
  have e : (⟨(a, b), h⟩ : evenCone) = (a / 2) • X + (b / 2) • Y + (a % 2) • Z := by
    rw [Nat.even_iff] at h
    apply ext'
    · change a = a / 2 * 2 + b / 2 * 0 + a % 2 * 1
      omega
    · change b = a / 2 * 0 + b / 2 * 2 + a % 2 * 1
      omega
  rw [e]
  exact add_mem (add_mem (nsmul_mem hX _) (nsmul_mem hY _)) (nsmul_mem hZ _)

theorem notfree (k : ℕ) : ¬ FreeOfRank evenCone k := by
  rintro ⟨e⟩
  have at' (x : evenCone) (h0 : x ≠ 0) (h : ∀ a b : evenCone, a + b = x → a = 0 ∨ b = 0) :
      ∃ i, e x = Pi.single i 1 := by
    apply atom
    · intro h'
      exact h0 (e.injective (h'.trans (map_zero e).symm))
    · intro a b hab
      rcases h (e.symm a) (e.symm b) (by rw [← map_add, hab, e.symm_apply_apply]) with h | h
      · exact Or.inl (by simpa using congrArg e h)
      · exact Or.inr (by simpa using congrArg e h)
  have split (a b x : evenCone) (h : a + b = x) : a.1.1 + b.1.1 = x.1.1 ∧ a.1.2 + b.1.2 = x.1.2 :=
    ⟨congrArg (fun t : evenCone => t.1.1) h, congrArg (fun t : evenCone => t.1.2) h⟩
  have ev (a : evenCone) : (a.1.1 + a.1.2) % 2 = 0 := Nat.even_iff.mp a.2
  obtain ⟨i, hi⟩ := at' X (fun h => by simpa [X] using congrArg (fun t : evenCone => t.1.1) h) (by
    intro a b h
    obtain ⟨h1, h2⟩ := split a b _ h
    have := ev a; have := ev b
    change _ = 2 at h1; change _ = 0 at h2
    have : a.1.1 = 0 ∨ b.1.1 = 0 := by omega
    rcases this with h | h
    · exact Or.inl (ext' h (by change _ = 0; omega))
    · exact Or.inr (ext' h (by change _ = 0; omega)))
  obtain ⟨j, hj⟩ := at' Y (fun h => by simpa [Y] using congrArg (fun t : evenCone => t.1.2) h) (by
    intro a b h
    obtain ⟨h1, h2⟩ := split a b _ h
    have := ev a; have := ev b
    change _ = 0 at h1; change _ = 2 at h2
    have : a.1.2 = 0 ∨ b.1.2 = 0 := by omega
    rcases this with h | h
    · exact Or.inl (ext' (by change _ = 0; omega) h)
    · exact Or.inr (ext' (by change _ = 0; omega) h))
  have rel : e X + e Y = e Z + e Z := by
    rw [← map_add, ← map_add]
    congr 1
  have hne : i ≠ j := by
    rintro rfl
    have := congrArg (fun t : evenCone => t.1.1) (e.injective (hi.trans hj.symm))
    simp [X, Y] at this
  have := congrFun rel i
  rw [hi, hj] at this
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  omega

end W4b433204

open W4b433204

theorem OMA.solution : type_of% @OMA.S_mo_433204_c2.main := by
  refine ⟨?_, fun P _ k F ⟨e⟩ hF => face F e hF, ?_, fg, ?_, notfree⟩
  · rintro P _ k l ⟨e⟩ ⟨f⟩
    exact le_antisymm (rank_le (e.symm.trans f)) (rank_le (f.symm.trans e))
  · intro x y h
    have h1 := congrArg (fun t : evenCone => t.1.1) h
    have h2 := congrArg (fun t : evenCone => t.1.2) h
    change x.1.1 + y.1.1 = 0 at h1
    change x.1.2 + y.1.2 = 0 at h2
    exact ext' (by change _ = 0; omega) (by change _ = 0; omega)
  · intro n x y z hn h
    have h1 := congrArg (fun t : evenCone => t.1.1) h
    have h2 := congrArg (fun t : evenCone => t.1.2) h
    change n * x.1.1 = n * y.1.1 + z.1.1 at h1
    change n * x.1.2 = n * y.1.2 + z.1.2 at h2
    have l1 : y.1.1 ≤ x.1.1 := Nat.le_of_mul_le_mul_left (by omega) hn
    have l2 : y.1.2 ≤ x.1.2 := Nat.le_of_mul_le_mul_left (by omega) hn
    have ex := Nat.even_iff.mp x.2
    have ey := Nat.even_iff.mp y.2
    refine ⟨⟨(x.1.1 - y.1.1, x.1.2 - y.1.2), Nat.even_iff.mpr ?_⟩, ext' ?_ ?_⟩
    · change (x.1.1 - y.1.1 + (x.1.2 - y.1.2)) % 2 = 0
      omega
    · change _ = y.1.1 + (x.1.1 - y.1.1)
      omega
    · change _ = y.1.2 + (x.1.2 - y.1.2)
      omega

import OMAStatements.S_mo_484138
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_484138

theorem OMA.mo484138_trunc_neg (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (n : ℤ) (hn : n < 0) (x : A) : x ∈ truncLe0 A gr d n ↔ x ∈ gr n := by
  unfold truncLe0; rw [if_pos hn]

theorem OMA.mo484138_trunc_zero (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (x : A) : x ∈ truncLe0 A gr d 0 ↔ (x ∈ gr 0 ∧ d x = 0) := by
  unfold truncLe0; rw [if_neg (lt_irrefl 0), if_pos rfl]; rfl

theorem OMA.mo484138_trunc_pos (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (n : ℤ) (hn : 0 < n) (x : A) : x ∈ truncLe0 A gr d n ↔ x = 0 := by
  unfold truncLe0; rw [if_neg (by omega), if_neg (by omega)]; exact AddSubgroup.mem_bot

theorem OMA.mo484138_trunc_le (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (n : ℤ) (x : A) (hx : x ∈ truncLe0 A gr d n) : x ∈ gr n := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · exact (OMA.mo484138_trunc_neg A gr d n h x).1 hx
  · exact ((OMA.mo484138_trunc_zero A gr d x).1 hx).1
  · rw [(OMA.mo484138_trunc_pos A gr d n h x).1 hx]; exact zero_mem _

theorem OMA.mo484138_d_one (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (hA : IsDGAlgebra A gr d) : d 1 = 0 := by
  have h := hA.2.2.2.2 0 1 1 hA.1
  simp at h
  exact h

theorem OMA.mo484138_leib0 (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (hA : IsDGAlgebra A gr d) (a b : A) (ha : a ∈ gr 0) :
    d (a * b) = d a * b + a * d b := by
  have h := hA.2.2.2.2 0 a b ha
  simpa using h

theorem OMA.mo484138_leibR (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (hA : IsDGAlgebra A gr d) (m : ℤ) (a b : A) (ha : a ∈ gr m) (hb : d b = 0) :
    d (a * b) = d a * b := by
  have h := hA.2.2.2.2 m a b ha
  rw [h, hb]; split_ifs <;> simp

theorem OMA.mo484138_isdg (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (hA : IsDGAlgebra A gr d) : IsDGAlgebra A (truncLe0 A gr d) d := by
  obtain ⟨h1, hmul, hdd, hdeg, hleib⟩ := hA
  have hA' : IsDGAlgebra A gr d := ⟨h1, hmul, hdd, hdeg, hleib⟩
  refine ⟨?_, ?_, hdd, ?_, ?_⟩
  · rw [OMA.mo484138_trunc_zero]; exact ⟨h1, OMA.mo484138_d_one A gr d hA'⟩
  · intro m n a b ha hb
    by_cases hm : 0 < m
    · rw [(OMA.mo484138_trunc_pos A gr d m hm a).1 ha, zero_mul]; exact zero_mem _
    by_cases hn : 0 < n
    · rw [(OMA.mo484138_trunc_pos A gr d n hn b).1 hb, mul_zero]; exact zero_mem _
    have hab : a * b ∈ gr (m + n) :=
      hmul m n a b (OMA.mo484138_trunc_le A gr d m a ha) (OMA.mo484138_trunc_le A gr d n b hb)
    by_cases hs : m + n < 0
    · exact (OMA.mo484138_trunc_neg A gr d _ hs _).2 hab
    · have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm0; subst hn0
      simp only [add_zero] at hab ⊢
      rw [OMA.mo484138_trunc_zero] at ha hb ⊢
      refine ⟨hab, ?_⟩
      rw [OMA.mo484138_leib0 A gr d hA' a b ha.1, ha.2, hb.2]; simp
  · intro n x hx
    rcases lt_trichotomy n (-1) with h | rfl | h
    · exact (OMA.mo484138_trunc_neg A gr d _ (by omega) _).2
        (hdeg n x ((OMA.mo484138_trunc_neg A gr d _ (by omega) _).1 hx))
    · have hx' := hdeg (-1) x ((OMA.mo484138_trunc_neg A gr d _ (by omega) _).1 hx)
      norm_num at hx' ⊢
      rw [OMA.mo484138_trunc_zero]; exact ⟨hx', hdd x⟩
    · rcases (show n = 0 ∨ 0 < n by omega) with rfl | hp
      · rw [((OMA.mo484138_trunc_zero A gr d x).1 hx).2]; exact zero_mem _
      · rw [(OMA.mo484138_trunc_pos A gr d n hp x).1 hx, map_zero]; exact zero_mem _
  · intro m a b ha
    exact hleib m a b (OMA.mo484138_trunc_le A gr d m a ha)

/-- the relation for H0 -/
def OMA.mo484138_con (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (hA : IsDGAlgebra A gr d) (Z0 : Subring A) (hZ : ∀ x : A, x ∈ Z0 ↔ (x ∈ gr 0 ∧ d x = 0)) :
    RingCon Z0 where
  r a b := ∃ y : A, y ∈ gr (-1) ∧ d y = (a : A) - (b : A)
  iseqv := by
    refine ⟨fun a => ⟨0, zero_mem _, by simp⟩, fun ⟨y, hy, h⟩ => ⟨-y, neg_mem hy, by
      rw [map_neg, h, neg_sub]⟩, fun ⟨y, hy, h⟩ ⟨y', hy', h'⟩ => ⟨y + y', add_mem hy hy', by
      rw [map_add, h, h']; abel⟩⟩
  add' := by
    rintro a b c e ⟨y, hy, h⟩ ⟨y', hy', h'⟩
    refine ⟨y + y', add_mem hy hy', ?_⟩
    rw [map_add, h, h']; push_cast; abel
  mul' := by
    rintro a b c e ⟨y, hy, h⟩ ⟨y', hy', h'⟩
    have ha := (hZ a).1 a.2
    have he := (hZ e).1 e.2
    have h1 : (a : A) * y' ∈ gr (-1) := by
      have := hA.2.1 0 (-1) a y' ha.1 hy'; simpa using this
    have h2 : y * (e : A) ∈ gr (-1) := by
      have := hA.2.1 (-1) 0 y e hy he.1; simpa using this
    refine ⟨(a : A) * y' + y * (e : A), add_mem h1 h2, ?_⟩
    rw [map_add, OMA.mo484138_leib0 A gr d hA _ _ ha.1, ha.2,
      OMA.mo484138_leibR A gr d hA (-1) _ _ hy he.2, h, h']
    push_cast
    noncomm_ring

theorem OMA.mo484138_part1 (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (hA : IsDGAlgebra A gr d) (hac : ∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A gr d n) :
       IsDGAlgebra A (truncLe0 A gr d) d ∧
       IsDGMorphism A A (truncLe0 A gr d) d gr d (RingHom.id A) ∧
       (∀ n : ℤ, IsCohomIsoAt A A (truncLe0 A gr d) d gr d (RingHom.id A) n) ∧
       ∃ (Z0 : Subring A) (H0 : Type) (_ : Ring H0) (π : Z0 →+* H0),
         (∀ x : A, x ∈ Z0 ↔ x ∈ truncLe0 A gr d 0) ∧
         (∀ x : Z0, ∀ y : A, y ∈ gr (-1) →
           ∃ dy : Z0, (dy : A) = d y ∧ π (x + dy) = π x) ∧
         (∀ x : Z0, π x = 0 → ∃ y : A, y ∈ gr (-1) ∧ d y = (x : A)) ∧
         (∀ h : H0, ∃ x : Z0, π x = h) ∧
         (∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A (truncLe0 A gr d) d n ∧
           IsSubAcyclicAt H0 (concDeg0 H0) 0 n) := by
  have hT := OMA.mo484138_isdg A gr d hA
  refine ⟨hT, ⟨fun n x hx => OMA.mo484138_trunc_le A gr d n x hx, fun x => rfl⟩, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · intro x hx _ ⟨y', hy', h'⟩
      by_cases hn : 0 < n
      · rw [(OMA.mo484138_trunc_pos A gr d n hn x).1 hx]; exact ⟨0, zero_mem _, map_zero _⟩
      · exact ⟨y', (OMA.mo484138_trunc_neg A gr d _ (by omega) _).2 hy', h'⟩
    · intro x hx hdx
      rcases lt_trichotomy n 0 with h | rfl | h
      · exact ⟨x, (OMA.mo484138_trunc_neg A gr d _ h _).2 hx, hdx, 0, zero_mem _, by simp⟩
      · exact ⟨x, (OMA.mo484138_trunc_zero A gr d x).2 ⟨hx, hdx⟩, hdx, 0, zero_mem _, by simp⟩
      · obtain ⟨y, hy, hdy⟩ := hac n (by omega) x hx hdx
        exact ⟨0, (OMA.mo484138_trunc_pos A gr d n h 0).2 rfl, map_zero _, y, hy, by simp [hdy]⟩
  · have hmulZ : ∀ a b : A, (a ∈ gr 0 ∧ d a = 0) → (b ∈ gr 0 ∧ d b = 0) →
        (a * b ∈ gr 0 ∧ d (a * b) = 0) := by
      intro a b ha hb
      refine ⟨by simpa using hA.2.1 0 0 a b ha.1 hb.1, ?_⟩
      rw [OMA.mo484138_leib0 A gr d hA a b ha.1, ha.2, hb.2]; simp
    let Z0 : Subring A :=
      { carrier := { x | x ∈ gr 0 ∧ d x = 0 }
        zero_mem' := ⟨zero_mem _, map_zero _⟩
        add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
        neg_mem' := fun hx => ⟨neg_mem hx.1, by rw [map_neg, hx.2, neg_zero]⟩
        one_mem' := ⟨hA.1, OMA.mo484138_d_one A gr d hA⟩
        mul_mem' := fun hx hy => hmulZ _ _ hx hy }
    have hZ : ∀ x : A, x ∈ Z0 ↔ (x ∈ gr 0 ∧ d x = 0) := fun x => Iff.rfl
    let c := OMA.mo484138_con A gr d hA Z0 hZ
    refine ⟨Z0, c.Quotient, inferInstance, RingCon.mk' c, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; rw [hZ, OMA.mo484138_trunc_zero]
    · intro x y hy
      have hdy : d y ∈ gr 0 := by simpa using hA.2.2.2.1 (-1) y hy
      refine ⟨⟨d y, hdy, hA.2.2.1 y⟩, rfl, ?_⟩
      exact (c.eq).2 ⟨y, hy, by simp⟩
    · intro x hx
      obtain ⟨y, hy, h⟩ := (c.eq).1 (hx.trans (map_zero (RingCon.mk' c)).symm)
      exact ⟨y, hy, by simpa using h⟩
    · intro h
      obtain ⟨x, rfl⟩ := Quotient.exists_rep h
      exact ⟨x, rfl⟩
    · intro n hn
      refine ⟨?_, ?_⟩
      · intro x hx hdx
        by_cases hp : 0 < n
        · rw [(OMA.mo484138_trunc_pos A gr d n hp x).1 hx]; exact ⟨0, zero_mem _, map_zero _⟩
        · obtain ⟨y, hy, h⟩ := hac n hn x ((OMA.mo484138_trunc_neg A gr d _ (by omega) _).1 hx) hdx
          exact ⟨y, (OMA.mo484138_trunc_neg A gr d _ (by omega) _).2 hy, h⟩
      · intro x hx _
        unfold concDeg0 at hx
        rw [if_neg hn, AddSubgroup.mem_bot] at hx
        exact ⟨0, zero_mem _, by simp [hx]⟩

/-- grading for the witness -/
def OMA.mo484138_gr (n : ℤ) : AddSubgroup ℤ := if 0 ≤ n then ⊤ else ⊥

theorem OMA.mo484138_part2 :
    (∃ (A : Type) (_ : Ring A) (gr : ℤ → AddSubgroup A) (d : A →+ A),
       IsDGAlgebra A gr d ∧
       ¬ IsSubAcyclicAt A gr d 1 ∧
       ∀ (H0 : Type) [Ring H0] (φ : A →+* H0),
         IsDGMorphism A H0 gr d (concDeg0 H0) 0 φ →
         ¬ IsCohomIsoAt A H0 gr d (concDeg0 H0) 0 φ 1) := by
  have hpos : ∀ n : ℤ, 0 ≤ n → ∀ x : ℤ, x ∈ OMA.mo484138_gr n := by
    intro n hn x; unfold OMA.mo484138_gr; rw [if_pos hn]; trivial
  have hneg : ∀ n : ℤ, n < 0 → ∀ x : ℤ, x ∈ OMA.mo484138_gr n → x = 0 := by
    intro n hn x hx; unfold OMA.mo484138_gr at hx; rw [if_neg (by omega)] at hx
    exact (AddSubgroup.mem_bot).1 hx
  refine ⟨ℤ, inferInstance, OMA.mo484138_gr, 0, ⟨hpos 0 le_rfl 1, ?_, fun _ => rfl,
    fun n x _ => by simp, fun m a b _ => by simp⟩, ?_, ?_⟩
  · intro m n a b ha hb
    by_cases hm : 0 ≤ m
    · by_cases hn : 0 ≤ n
      · exact hpos _ (by omega) _
      · rw [hneg n (by omega) b hb, mul_zero]; exact zero_mem _
    · rw [hneg m (by omega) a ha, zero_mul]; exact zero_mem _
  · intro h
    obtain ⟨y, _, hy⟩ := h 1 (hpos 1 (by norm_num) 1) rfl
    simp at hy
  · intro H0 _ φ hφ hiso
    have h1 : φ 1 = 0 := by
      have := hφ.1 1 1 (hpos 1 (by norm_num) 1)
      unfold concDeg0 at this
      rw [if_neg (by norm_num), AddSubgroup.mem_bot] at this
      exact this
    obtain ⟨y, _, hy⟩ := hiso.1 1 (hpos 1 (by norm_num) 1) rfl
      ⟨0, by unfold concDeg0; rw [if_pos (by norm_num)]; trivial, by simp [h1]⟩
    simp at hy

theorem OMA.mo484138_part3 (R : Type) [CommRing R]
       (B C : ℤ → Type)
       [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
       [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
       (dB : ∀ n : ℤ, B n →ₗ[R] B (n + 1))
       (dC : ∀ n : ℤ, C n →ₗ[R] C (n + 1))
       (p : ∀ n : ℤ, B n →ₗ[R] C n)
       (σ : ∀ n : ℤ, C n →ₗ[R] B n)
       (hBB : ∀ n (x : B n), dB (n + 1) (dB n x) = 0)
       (hCC : ∀ n (x : C n), dC (n + 1) (dC n x) = 0)
       (hp : ∀ n (x : B n), p (n + 1) (dB n x) = dC n (p n x))
       (hσ : ∀ n (c : C n), p n (σ n c) = c)
       (hc : IsContractible R C dC) :
       (∀ n (c : C (n + 1)), dC (n + 1) c = 0 → ∃ u : C n, dC n u = c) ∧
       ∃ σ' : ∀ n : ℤ, C (n + 1) →ₗ[R] B (n + 1),
         (∀ n (c : C (n + 1)), p (n + 1) (σ' n c) = c) ∧
         (∀ n (c : C (n + 1)), dB (n + 1) (σ' n c) = σ' (n + 1) (dC (n + 1) c)) := by
  obtain ⟨s, hs⟩ := hc
  refine ⟨fun n c h => ⟨s n c, by have := hs n c; rw [h, map_zero, add_zero] at this; exact this⟩,
    fun n => (dB n ∘ₗ σ n ∘ₗ s n) + (σ (n + 1) ∘ₗ s (n + 1) ∘ₗ dC (n + 1)), ?_, ?_⟩
  · intro n c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, hp, hσ]
    exact hs n c
  · intro n c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, hBB, hCC, map_zero, zero_add,
      add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_484138.main := by
  refine ⟨?_, OMA.mo484138_part2, ?_⟩
  · intro A _ gr d hA hac; exact OMA.mo484138_part1 A gr d hA hac
  · intro R _ B C _ _ _ _ dB dC p σ h1 h2 h3 h4 h5
    exact OMA.mo484138_part3 R B C dB dC p σ h1 h2 h3 h4 h5

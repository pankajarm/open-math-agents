import OMAStatements.S_arxiv_2309_04310_c2
import Mathlib

/-!
Proof for modules. Unary polynomial functions of a module are the maps `x ↦ r x + c`, and its congruences come from
submodules. If interpolation holds, a function supported at `x` on `{0, x, r x, x - r x}` gives `r (r x) = r x`.
Conversely the scalars then act as commuting idempotents, and local solutions are glued by products.
-/

namespace AffMod

open OMA.S_arxiv_2309_04310_c2

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

lemma poly_form {p : M → M} (h : UnaryPolynomial (moduleAlgebra R M) p) :
    ∃ (r : R) (c : M), ∀ x, p x = r • x + c := by
  induction h with
  | var => exact ⟨1, 0, fun x => by simp⟩
  | const a => exact ⟨0, a, fun x => by simp⟩
  | apply ho f _ ih =>
    cases ho with
    | add =>
      obtain ⟨r, c, h⟩ := ih 0
      obtain ⟨s, d, h'⟩ := ih 1
      exact ⟨r + s, c + d, fun x => by
        change f 0 x + f 1 x = _
        rw [h, h', add_smul]; abel⟩
    | smul t =>
      obtain ⟨r, c, h⟩ := ih 0
      exact ⟨t * r, t • c, fun x => by
        change t • f 0 x = _
        rw [h, smul_add, mul_smul]⟩

lemma form_poly (r : R) (c : M) : UnaryPolynomial (moduleAlgebra R M) fun x => r • x + c := by
  have h1 : UnaryPolynomial (moduleAlgebra R M) fun x => r • x :=
    UnaryPolynomial.apply (ops := moduleAlgebra R M) (ModuleOps.smul r) (fun _ x => x) fun _ => .var
  exact UnaryPolynomial.apply (ops := moduleAlgebra R M) ModuleOps.add ![fun x => r • x, fun _ => c] fun i => by
    fin_cases i
    · exact h1
    · exact .const c

/-- The congruence of a submodule. -/
def cong (N : Submodule R M) : Setoid M where
  r a b := a - b ∈ N
  iseqv := ⟨fun a => by simp, fun {a b} h => by simpa using N.neg_mem h, fun {a b c} h h' => by
    simpa using N.add_mem h h'⟩

lemma cong_isCongruence (N : Submodule R M) : IsCongruence (moduleAlgebra R M) (cong N) := by
  intro n o ho a b h
  cases ho with
  | add =>
    change a 0 + a 1 - (b 0 + b 1) ∈ N
    have := N.add_mem (h 0) (h 1)
    rwa [show a 0 + a 1 - (b 0 + b 1) = a 0 - b 0 + (a 1 - b 1) by abel]
  | smul r =>
    change r • a 0 - r • b 0 ∈ N
    rw [← smul_sub]; exact N.smul_mem r (h 0)

lemma cong_sub {c : Setoid M} (hc : IsCongruence (moduleAlgebra R M) c) {a b a' b' : M} (h : c.r a b) (h' : c.r a' b') :
    c.r (a + a') (b + b') :=
  hc 2 _ ModuleOps.add ![a, a'] ![b, b'] fun i => by fin_cases i <;> assumption

/-- If `u - v` is a multiple of `x - y`, every congruence that identifies `x, y` identifies `u, v`. -/
lemma cong_of_smul {c : Setoid M} (hc : IsCongruence (moduleAlgebra R M) c) {x y u v : M} (h : c.r x y) (r : R)
    (hr : u - v = r • (x - y)) : c.r u v := by
  have h1 := cong_sub hc h (c.refl (-y))
  have h2 : c.r (r • (x + -y)) (r • (y + -y)) := hc 1 _ (ModuleOps.smul r) ![x + -y] ![y + -y] fun i => by
    fin_cases i; exact h1
  have h3 := cong_sub hc h2 (c.refl v)
  have e1 : r • (x + -y) + v = u := by rw [← sub_eq_add_neg, ← hr]; abel
  have e2 : r • (y + -y) + v = v := by simp
  rwa [e1, e2] at h3

lemma necessary (H : StrictlyOneAffineComplete (moduleAlgebra R M)) (s : R) (x : M) : s • s • x = s • x := by
  classical
  by_cases h0 : x = 0
  · simp [h0]
  by_cases h1 : s • x = x
  · rw [h1, h1]
  by_cases h2 : x - s • x = x
  · have : s • x = 0 := by simpa using h2
    simp [this]
  set z := s • x - s • s • x with hz
  have key : ∀ b ∈ ({0, x, s • x, x - s • x} : Finset M), b ≠ x → ∃ r : R, z - 0 = r • (x - b) := by
    intro b hb hbx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨s - s * s, by rw [sub_zero, sub_zero, sub_smul, mul_smul]⟩
    · exact absurd rfl hbx
    · exact ⟨s, by rw [sub_zero, smul_sub]⟩
    · exact ⟨1 - s, by rw [sub_zero, sub_sub_cancel, sub_smul, one_smul]⟩
  obtain ⟨p, hp, hpf⟩ := H {0, x, s • x, x - s • x} (fun a => if a = x then z else 0) (by
    intro c hc a ha b hb hab
    by_cases hax : a = x <;> by_cases hbx : b = x
    · simp only [hax, hbx, if_true]; exact c.refl z
    · obtain ⟨r, hr⟩ := key b hb hbx
      simp only [hax, hbx, if_true, if_false]
      exact cong_of_smul hc (hax ▸ hab) r hr
    · obtain ⟨r, hr⟩ := key a ha hax
      simp only [hax, hbx, if_true, if_false]
      exact c.symm (cong_of_smul hc (c.symm (hbx ▸ hab)) r hr)
    · simp only [hax, hbx, if_false]; exact c.refl 0)
  obtain ⟨t, d, hpt⟩ := poly_form hp
  have e0 := hpf 0 (by simp)
  have e1 := hpf x (by simp)
  have e2 := hpf (s • x) (by simp)
  have e3 := hpf (x - s • x) (by simp)
  rw [hpt] at e0 e1 e2 e3
  simp only [Ne.symm h0, h1, h2, if_true, if_false, smul_zero, zero_add] at e0 e1 e2 e3
  rw [e0, add_zero] at e1 e2 e3
  rw [smul_sub, e1, e2, sub_zero, hz] at e3
  exact (sub_eq_zero.1 e3).symm

lemma add_self (H : ∀ (r : R) (x : M), r • r • x = r • x) (x : M) : x + x = 0 := by
  have := H (-1) x
  simp only [neg_smul, one_smul, smul_neg, neg_neg] at this
  nth_rewrite 1 [this]; simp

lemma comm (H : ∀ (r : R) (x : M), r • r • x = r • x) (r s : R) (x : M) : r • s • x = s • r • x := by
  have h := H (r + s) x
  simp only [add_smul, smul_add, H] at h
  have h1 : r • s • x + s • r • x = 0 := by
    have : r • x + s • r • x + (r • s • x + s • x) = r • x + s • x + (r • s • x + s • r • x) := by abel
    rw [this] at h; simpa using h
  have h2 := add_self H (s • r • x)
  exact add_right_cancel (h1.trans h2.symm)

/-- If `a x - b y` is a multiple of `x - y`, some scalar kills `x` and acts on `y` as `a - b`. -/
lemma pair (H : ∀ (r : R) (x : M), r • r • x = r • x) {a b t : R} {x y : M} (h : a • x - b • y = t • (x - y)) :
    ∃ u : R, u • x = 0 ∧ u • y = (a - b) • y := by
  have hpq : (a - t) • x = (b - t) • y := by
    rw [smul_sub] at h
    rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add]
    have := sub_eq_sub_iff_add_eq_add.1 h
    rw [this]; abel
  set p := a - t
  set q := b - t
  have hab : a - b = p - q := by simp only [p, q]; abel
  refine ⟨p - q * p, ?_, ?_⟩
  · rw [sub_smul, mul_smul, hpq, H, sub_self]
  · have : q • p • y = q • y := by
      rw [comm H, ← hpq, H]
    rw [hab, sub_smul p (q * p), sub_smul p q, mul_smul, this]

/-- Gluing: a scalar that kills a finite set and acts on `y` as `d`. -/
lemma glue (H : ∀ (r : R) (x : M), r • r • x = r • x) (d : R) (y : M) (S : Finset M)
    (h : ∀ x ∈ S, ∃ u : R, u • x = 0 ∧ u • y = d • y) : ∃ u : R, (∀ x ∈ S, u • x = 0) ∧ u • y = d • y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨d, by simp, rfl⟩
  | insert z S _ ih =>
    obtain ⟨u, hu, huy⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨v, hv, hvy⟩ := h z (Finset.mem_insert_self _ _)
    refine ⟨u * v, fun x hx => ?_, ?_⟩
    · rw [mul_smul]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [hv, smul_zero]
      · rw [comm H, hu x hx, smul_zero]
    · rw [mul_smul, hvy, comm H, huy, H]

/-- Interpolation of a function with `f 0 = 0` by a scalar. -/
lemma interp (H : ∀ (r : R) (x : M), r • r • x = r • x) (f : M → M) (S : Finset M)
    (h0 : ∀ x ∈ S, ∃ r : R, f x = r • x) (h : ∀ x ∈ S, ∀ y ∈ S, ∃ r : R, f x - f y = r • (x - y)) :
    ∃ r : R, ∀ x ∈ S, r • x = f x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert y S _ ih =>
    obtain ⟨r, hr⟩ := ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
      fun x hx z hz => h x (Finset.mem_insert_of_mem hx) z (Finset.mem_insert_of_mem hz)
    obtain ⟨b, hb⟩ := h0 y (Finset.mem_insert_self _ _)
    obtain ⟨u, hu, huy⟩ := glue H (r - b) y S fun x hx => by
      obtain ⟨t, ht⟩ := h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_self _ _)
      rw [← hr x hx, hb] at ht
      exact pair H ht
    refine ⟨r - u, fun x hx => ?_⟩
    rw [sub_smul]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [huy, hb, sub_smul]; abel
    · rw [hu x hx, hr x hx, sub_zero]

lemma sufficient (H : ∀ (r : R) (x : M), r • r • x = r • x) : StrictlyOneAffineComplete (moduleAlgebra R M) := by
  classical
  intro D f hf
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨_, .var, by simp⟩
  have hd : ∀ x ∈ D, ∀ y ∈ D, ∃ r : R, f x - f y = r • (x - y) := by
    intro x hx y hy
    have := hf (cong (Submodule.span R {x - y})) (cong_isCongruence _) x hx y hy
      (Submodule.mem_span_singleton_self (x - y))
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨r, hr.symm⟩
  obtain ⟨r, hr⟩ := interp H (fun z => f (z + x₀) - f x₀) (D.image fun x => x - x₀)
    (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      simpa using hd x hx x₀ hx₀)
    (fun z hz z' hz' => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hz'
      simpa using hd x hx x' hx')
  refine ⟨_, form_poly r (f x₀ - r • x₀), fun x hx => ?_⟩
  have := hr _ (Finset.mem_image_of_mem (fun x => x - x₀) hx)
  simp only [sub_add_cancel, smul_sub] at this
  rw [add_sub, add_comm, ← add_sub, this]; abel

end AffMod

open AffMod OMA.S_arxiv_2309_04310_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_04310_c2.main := by
  have h1 : ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M],
      StrictlyOneAffineComplete (moduleAlgebra R M) ↔ ∀ (r : R) (x : M), r • r • x = r • x :=
    fun R M _ _ _ => ⟨necessary, sufficient⟩
  refine ⟨h1, fun G _ => (h1 ℤ G).trans ⟨fun H x => add_self H x, fun H r x => ?_⟩⟩
  obtain ⟨k, hk⟩ := (Int.even_mul_pred_self r).two_dvd
  have : (r * (r - 1)) • x = 0 := by rw [hk, mul_comm, mul_smul, two_smul, H, smul_zero]
  rw [← sub_eq_zero, ← mul_smul, ← sub_smul, ← this]; congr 1; ring

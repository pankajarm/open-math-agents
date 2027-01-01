import OMAStatements.S_arxiv_2107_10918_c2
import Mathlib

namespace P210710918
open OMA.S_arxiv_2107_10918_c2

section
variable {F : Type} [Field F] {Γ : Subgroup SL3}

noncomputable def S (Γ : Subgroup SL3) (x y z : Fin 3 → F) : StCo Γ F := (relations Γ F).mkQ (sym x y z)

lemma rel0 {r} (h : Rel Γ F r) : (relations Γ F).mkQ r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)

lemma act_mul (g h : SL3) (v : Fin 3 → F) : act (g * h) v = act g (act h v) := by
  have : (g * h).1.map (Int.cast : ℤ → F) = g.1.map (Int.cast : ℤ → F) * h.1.map (Int.cast : ℤ → F) := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    exact Matrix.map_mul (f := Int.castRingHom F)
  rw [act, this, act, act, Matrix.mulVec_mulVec]

lemma act_one (v : Fin 3 → F) : act 1 v = v := by
  have : (1 : SL3).1.map (Int.cast : ℤ → F) = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_one]
    exact Matrix.map_one _ (by simp) (by simp)
  rw [act, this, Matrix.one_mulVec]

lemma act_zero (g : SL3) : act g (0 : Fin 3 → F) = 0 := Matrix.mulVec_zero _

lemma act_ne (g : SL3) {v : Fin 3 → F} (h : v ≠ 0) : act g v ≠ 0 := by
  intro h0
  apply h
  rw [← act_one v, ← inv_mul_cancel g, act_mul, h0, act_zero]

variable {p q : Fin 3 → F}

lemma dep {a b c : Fin 3 → F} (ha : a ∈ Submodule.span F {p, q}) (hb : b ∈ Submodule.span F {p, q})
    (hc : c ∈ Submodule.span F {p, q}) : ¬ LinearIndependent F ![a, b, c] := by
  intro hli
  have h1 := linearIndependent_iff_card_eq_finrank_span.mp hli
  have h2 : Submodule.span F (Set.range ![a, b, c]) ≤ Submodule.span F {p, q} := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> assumption
  have h3 := Submodule.finrank_mono h2
  have h4 : Module.finrank F (Submodule.span F {p, q}) ≤ 2 := by
    classical
    have := finrank_span_finset_le_card (R := F) ({p, q} : Finset (Fin 3 → F))
    rw [Finset.coe_insert, Finset.coe_singleton] at this
    exact this.trans Finset.card_le_two
  unfold Set.finrank at h1
  rw [Fintype.card_fin] at h1
  omega

lemma S_add {a b c z : Fin 3 → F} (ha : a ∈ Submodule.span F {p, q}) (hb : b ∈ Submodule.span F {p, q})
    (hc : c ∈ Submodule.span F {p, q}) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hz : z ≠ 0) :
    S Γ a c z = S Γ a b z + S Γ b c z := by
  have h := rel0 (Rel.pass (Γ := Γ) a c z b ha0 hc0 hz hb0)
  have hd := rel0 (Rel.dependent (Γ := Γ) a c b (dep ha hc hb))
  rw [map_sub, map_add, map_add, hd, add_zero, sub_eq_zero] at h
  rw [S, h, add_comm]; rfl

lemma S_neg (x y z : Fin 3 → F) : S Γ x y (-z) = S Γ x y z := by
  have a1 := rel0 (Rel.swapLast (Γ := Γ) x y z)
  have a2 := rel0 (Rel.swapFirst (Γ := Γ) x z y)
  have b1 := rel0 (Rel.swapLast (Γ := Γ) x y (-z))
  have b2 := rel0 (Rel.swapFirst (Γ := Γ) x (-z) y)
  have c := rel0 (Rel.scale (Γ := Γ) z x y (-1) (by simp))
  rw [neg_one_smul, map_sub, sub_eq_zero] at c
  rw [map_add] at a1 a2 b1 b2
  rw [c] at b2
  rw [S, S, eq_neg_of_add_eq_zero_left a1, eq_neg_of_add_eq_zero_left b1, eq_neg_of_add_eq_zero_left a2,
    eq_neg_of_add_eq_zero_left b2]

lemma S_act {g : SL3} (hg : g ∈ Γ) {z : Fin 3 → F} (hz : act g z = z ∨ act g z = -z) (x y : Fin 3 → F) :
    S Γ (act g x) (act g y) z = S Γ x y z := by
  have h := rel0 (Rel.orbit (Γ := Γ) x y z g hg)
  rw [map_sub, sub_eq_zero] at h
  change S Γ _ _ _ = S Γ _ _ _ at h
  rcases hz with hz | hz
  · rwa [hz] at h
  · rwa [hz, S_neg] at h

lemma act_mem {g : SL3} (hp : act g p ∈ Submodule.span F {p, q}) (hq : act g q ∈ Submodule.span F {p, q})
    {x : Fin 3 → F} (hx : x ∈ Submodule.span F {p, q}) : act g x ∈ Submodule.span F {p, q} := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
  have : act g (a • p + b • q) = a • act g p + b • act g q := by
    simp only [act, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ hp) (Submodule.smul_mem _ _ hq)

lemma pow_mem' {g : SL3} (hp : act g p ∈ Submodule.span F {p, q}) (hq : act g q ∈ Submodule.span F {p, q})
    {x : Fin 3 → F} (hx : x ∈ Submodule.span F {p, q}) (k : ℕ) : act (g ^ k) x ∈ Submodule.span F {p, q} := by
  induction k with
  | zero => rwa [pow_zero, act_one]
  | succ k ih => rw [pow_succ', act_mul]; exact act_mem hp hq ih

lemma S_pow {g : SL3} (hg : g ∈ Γ) {z : Fin 3 → F} (hz0 : z ≠ 0) (hz : act g z = z ∨ act g z = -z)
    (hp : act g p ∈ Submodule.span F {p, q}) (hq : act g q ∈ Submodule.span F {p, q})
    {x : Fin 3 → F} (hx : x ∈ Submodule.span F {p, q}) (hx0 : x ≠ 0) (k : ℕ) :
    S Γ x (act (g ^ k) x) z = (k : ℚ) • S Γ x (act g x) z := by
  induction k with
  | zero =>
    rw [pow_zero, act_one, Nat.cast_zero, zero_smul]
    refine rel0 (Rel.dependent x x z fun h => ?_)
    have := h.injective (a₁ := 0) (a₂ := 1) (by simp)
    simp at this
  | succ k ih =>
    rw [S_add hx (act_mem hp hq hx) (pow_mem' hp hq hx (k + 1)) hx0 (act_ne g hx0) (act_ne _ hx0) hz0,
      pow_succ', act_mul, S_act hg hz, ih]
    push_cast
    rw [add_smul, one_smul, add_comm]

lemma S_indep {g : SL3} (hg : g ∈ Γ) {z : Fin 3 → F} (hz0 : z ≠ 0) (hz : act g z = z ∨ act g z = -z)
    (hp : act g p ∈ Submodule.span F {p, q}) (hq : act g q ∈ Submodule.span F {p, q})
    {x y : Fin 3 → F} (hx : x ∈ Submodule.span F {p, q}) (hx0 : x ≠ 0)
    (hy : y ∈ Submodule.span F {p, q}) (hy0 : y ≠ 0) :
    S Γ x (act g x) z = S Γ y (act g y) z := by
  rw [S_add hx hy (act_mem hp hq hx) hx0 hy0 (act_ne g hx0) hz0,
    S_add hy (act_mem hp hq hx) (act_mem hp hq hy) hy0 (act_ne g hx0) (act_ne g hy0) hz0, S_act hg hz, add_comm]

/-- An eigenvector of a power kills the class. -/
lemma S_zero {g : SL3} (hg : g ∈ Γ) {z : Fin 3 → F} (hz0 : z ≠ 0) (hz : act g z = z ∨ act g z = -z)
    (hp : act g p ∈ Submodule.span F {p, q}) (hq : act g q ∈ Submodule.span F {p, q})
    {x v : Fin 3 → F} (hx : x ∈ Submodule.span F {p, q}) (hx0 : x ≠ 0)
    (hv : v ∈ Submodule.span F {p, q}) (hv0 : v ≠ 0) {k : ℕ} (hk : 0 < k) {c : F} (hc : act (g ^ k) v = c • v) :
    S Γ x (act g x) z = 0 := by
  rw [S_indep hg hz0 hz hp hq hx hx0 hv hv0]
  have h := S_pow hg hz0 hz hp hq hv hv0 k
  have h0 : S Γ v (act (g ^ k) v) z = 0 := by
    rw [hc]
    refine rel0 (Rel.dependent _ _ _ fun h => ?_)
    have h2 := Fintype.linearIndependent_iff.1 h ![-c, 1, 0] (by simp [Fin.sum_univ_three]) 1
    exact one_ne_zero (α := F) h2
  rw [h0] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (by exact_mod_cast hk.ne')

end

section
variable {E : Type} [Field E] [Algebra ℚ E]

lemma ext_act (g : SL3) (v : Fin 3 → ℚ) : ext E (act g v) = act g (ext E v) := by
  haveI : CharZero E := algebraRat.charZero E
  funext i
  simp [ext, act, Matrix.mulVec, dotProduct]

lemma ext_ne {v : Fin 3 → ℚ} (h : v ≠ 0) : ext E v ≠ 0 := by
  haveI : CharZero E := algebraRat.charZero E
  intro h0
  apply h
  funext i
  have := congrFun h0 i
  simpa [ext] using this

lemma ext_mem {p q x : Fin 3 → ℚ} (h : x ∈ Submodule.span ℚ {p, q}) :
    ext E x ∈ Submodule.span E {ext E p, ext E q} := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 h
  refine Submodule.mem_span_pair.2 ⟨algebraMap ℚ E a, algebraMap ℚ E b, ?_⟩
  haveI : CharZero E := algebraRat.charZero E
  funext i
  simp [ext]

lemma part1 (Γ : Subgroup SL3) (g : SL3) (hg : g ∈ Γ) (p q z : Fin 3 → ℚ) (hz0 : z ≠ 0)
    (hz : act g z = z ∨ act g z = -z)
    (hp : act g p ∈ Submodule.span ℚ {p, q}) (hq : act g q ∈ Submodule.span ℚ {p, q})
    (hv : ∃ k : ℕ, 0 < k ∧ ∃ v ∈ Submodule.span E {ext E p, ext E q}, v ≠ 0 ∧ ∃ c : E, act (g ^ k) v = c • v)
    (x : Fin 3 → ℚ) (hx : x ∈ Submodule.span ℚ {p, q}) (hx0 : x ≠ 0) :
    (relations Γ ℚ).mkQ (sym x (act g x) z) ∈ H Γ E := by
  obtain ⟨k, hk, v, hv, hv0, c, hc⟩ := hv
  refine Submodule.mem_map_of_mem ?_
  rw [Submodule.mem_comap]
  have h1 : (Finsupp.lmapDomain ℚ ℚ fun (v : Fin 3 → Fin 3 → ℚ) i => ext E (v i)) (sym x (act g x) z) =
      sym (ext E x) (act g (ext E x)) (ext E z) := by
    rw [sym, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, sym, ← ext_act]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [h1]
  refine (Submodule.Quotient.mk_eq_zero _).1 (S_zero hg (ext_ne hz0) ?_ ?_ ?_ (ext_mem hx) (ext_ne hx0) hv hv0 hk hc)
  · rw [← ext_act]
    rcases hz with h | h
    · left; rw [h]
    · right; rw [h]; funext i; simp [ext]
  · rw [← ext_act]; exact ext_mem hp
  · rw [← ext_act]; exact ext_mem hq

def M (d A B : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![A, d * B, 0; B, A, 0; 0, 0, 1]

lemma act_M {F : Type} [Field F] {d A B : ℤ} {g : SL3} (hg : g.1 = M d A B) (x : Fin 3 → F) :
    act g x = ![A * x 0 + d * B * x 1, B * x 0 + A * x 1, x 2] := by
  rw [act, hg]
  funext i
  fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma exM (Γ : Subgroup SL3) (hΓ : Γ.FiniteIndex) (d : ℤ) (hd : 0 < d) (hs : ¬ IsSquare d) :
    ∃ g ∈ Γ, ∃ A B : ℤ, 0 < B ∧ g.1 = M d A B := by
  obtain ⟨a', ha', hb'⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hd hs
  obtain ⟨a, b, h1, ha, hb⟩ : ∃ a b : ℤ, a ^ 2 - d * b ^ 2 = 1 ∧ 1 < a ∧ 0 < b := ⟨_, _, a'.prop, ha', hb'⟩
  let g₀ : SL3 := ⟨M d a b, by simp [M, Matrix.det_fin_three]; linarith⟩
  have hpow : ∀ n : ℕ, ∃ A B : ℤ, 0 < A ∧ 0 < B ∧ (g₀ ^ (n + 1)).1 = M d A B := by
    intro n
    induction n with
    | zero => exact ⟨a, b, by linarith, hb, by rw [zero_add, pow_one]⟩
    | succ n ih =>
      obtain ⟨A, B, hA, hB, h⟩ := ih
      refine ⟨A * a + d * B * b, B * a + A * b, by positivity, by positivity, ?_⟩
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, h]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [g₀, M, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  obtain ⟨n, hn, _, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hΓ.index_ne_zero g₀
  obtain ⟨A, B, _, hB, h⟩ := hpow (n - 1)
  rw [Nat.sub_add_cancel hn] at h
  exact ⟨_, hmem, A, B, hB, h⟩

end

end P210710918

open P210710918 OMA.S_arxiv_2107_10918_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2107_10918_c2.main := by
  intro Γ E _ _
  refine ⟨fun g hg p q z hz0 hz hp hq hv x hx hx0 => part1 Γ g hg p q z hz0 hz hp hq hv x hx hx0, ?_⟩
  rintro hΓ d hd hs ⟨s, hs2⟩
  obtain ⟨g, hg, A, B, hB, hM⟩ := exM Γ hΓ d hd hs
  have hspan : ∀ x : Fin 3 → ℚ, x 2 = 0 → x ∈ Submodule.span ℚ {(![1, 0, 0] : Fin 3 → ℚ), ![0, 1, 0]} := by
    intro x hx
    refine Submodule.mem_span_pair.2 ⟨x 0, x 1, ?_⟩
    funext i
    fin_cases i <;> simp [hx]
  have hfix : act g ![0, 0, 1] = (![0, 0, 1] : Fin 3 → ℚ) := by
    rw [act_M hM]; simp
  have hpres : ∀ x : Fin 3 → ℚ, x 2 = 0 → act g x 2 = 0 := by
    intro x hx; rw [act_M hM]; simpa using hx
  refine ⟨g, hg, hfix, hpres, fun x hx hx0 c hc => ?_, fun x hx hx0 => ?_⟩
  · rw [act_M hM] at hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h0 h1
    have hB' : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
    have h2 : x 0 ^ 2 = d * x 1 ^ 2 := by
      apply mul_left_cancel₀ hB'
      linear_combination x 0 * h1 - x 1 * h0
    by_cases hx1 : x 1 = 0
    · apply hx0
      have : x 0 = 0 := by simpa [hx1] using h2
      funext i
      fin_cases i <;> simp [*]
    · apply hs
      have : IsSquare (d : ℚ) := ⟨x 0 / x 1, by field_simp; linarith⟩
      exact Rat.isSquare_intCast_iff.1 this
  · refine part1 Γ g hg _ _ _ ?_ (Or.inl hfix) (hspan _ (hpres _ (by simp))) (hspan _ (hpres _ (by simp)))
      ⟨1, one_pos, ![s, 1, 0], ?_, ?_, A + B * s, ?_⟩ x (hspan x hx) hx0
    · intro h; simpa using congrFun h 2
    · refine Submodule.mem_span_pair.2 ⟨s, 1, ?_⟩
      funext i
      fin_cases i <;> simp [ext]
    · intro h; simpa using congrFun h 1
    · rw [pow_one, act_M hM]
      funext i
      fin_cases i
      · simp; linear_combination (-(B : E)) * hs2
      · simp; ring
      · simp

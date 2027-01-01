import OMAStatements.S_arxiv_2505_08211_c2
import Mathlib

namespace Splice

open OMA.S_arxiv_2505_08211_c2

/-- first columns for a sequence `a` -/
noncomputable def Q (a : ℕ → ℂ) : ℕ → ℂ × ℂ
  | 0 => (1, 0)
  | 1 => (a 0, 1)
  | n + 2 => (a (n+1) * (Q a (n+1)).1 - (Q a n).1, a (n+1) * (Q a (n+1)).2 - (Q a n).2)

/-- extension by zero -/
def ext0 {r : ℕ} (z : Fin r → ℂ) (n : ℕ) : ℂ := if h : n < r then z ⟨n, h⟩ else 0

lemma ext0_of {r : ℕ} (g : ℕ → ℂ) {n : ℕ} (hn : n < r) : ext0 (fun i : Fin r => g i) n = g n := by
  simp [ext0, hn]

lemma ext0_fin {r : ℕ} (z : Fin r → ℂ) (i : Fin r) : ext0 z i = z i := by simp [ext0]

lemma pp {r : ℕ} (z : Fin r → ℂ) (n : ℕ) :
    partialProd z (n+1) 0 0 = (Q (ext0 z) (n+1)).1 ∧ partialProd z (n+1) 1 0 = (Q (ext0 z) (n+1)).2 ∧
    partialProd z (n+1) 0 1 = -(Q (ext0 z) n).1 ∧ partialProd z (n+1) 1 1 = -(Q (ext0 z) n).2 := by
  induction n with
  | zero => simp [partialProd, Q, braidMatrix, ext0, Matrix.mul_apply, Fin.sum_univ_two]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e : partialProd z (n+1+1) = partialProd z (n+1) * braidMatrix (ext0 z (n+1)) := rfl
    rw [e]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4, braidMatrix, Q]
    simp
    constructor <;> ring

lemma pp0 {r : ℕ} (z : Fin r → ℂ) (n : ℕ) :
    partialProd z n 0 0 = (Q (ext0 z) n).1 ∧ partialProd z n 1 0 = (Q (ext0 z) n).2 := by
  cases n with
  | zero => simp [partialProd, Q]
  | succ n => exact ⟨(pp z n).1, (pp z n).2.1⟩

lemma Delta_eq {r : ℕ} (z : Fin r → ℂ) (i j : ℕ) :
    Delta z i j = (Q (ext0 z) i).1 * (Q (ext0 z) j).2 - (Q (ext0 z) j).1 * (Q (ext0 z) i).2 := by
  simp [Delta, Matrix.det_fin_two, pp0]

lemma mem_X {r : ℕ} (z : Fin r → ℂ) : z ∈ BraidVariety r ↔ (Q (ext0 z) r).1 = 0 := by
  simp [BraidVariety, Matrix.mul_apply, Fin.sum_univ_two, pp0]

lemma mem_U {r r₁ : ℕ} (z : Fin r → ℂ) :
    z ∈ OpenSet r r₁ ↔ (Q (ext0 z) r).1 = 0 ∧ (Q (ext0 z) r₁).2 ≠ 0 := by
  simp [OpenSet, mem_X, Delta_eq, Q]

lemma det1 (a : ℕ → ℂ) (n : ℕ) : (Q a n).1 * (Q a (n+1)).2 - (Q a (n+1)).1 * (Q a n).2 = 1 := by
  induction n with
  | zero => simp [Q]
  | succ n ih => simp only [Q]; linear_combination ih

lemma Q_congr {a b : ℕ → ℂ} {m : ℕ} (h : ∀ i < m, a i = b i) : ∀ n ≤ m, Q a n = Q b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n, ih, hn with
    | 0, _, _ => rfl
    | 1, _, hn => simp [Q, h 0 (by omega)]
    | n + 2, ih, hn =>
      simp only [Q]
      rw [ih (n+1) (by omega) (by omega), ih n (by omega) (by omega), h (n+1) (by omega)]

/-- first piece -/
noncomputable def F1 (r₁ : ℕ) (a : ℕ → ℂ) (i : ℕ) : ℂ :=
  if i = 0 then a 0 - (Q a r₁).1 / (Q a r₁).2 else a i

lemma Q_shift (a b : ℕ → ℂ) (t : ℂ) (h0 : b 0 = a 0 - t) (h : ∀ i, i ≠ 0 → b i = a i) (n : ℕ) :
    (Q b n).1 = (Q a n).1 - t * (Q a n).2 ∧ (Q b n).2 = (Q a n).2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [Q]
    | 1, _ => simp [Q, h0]
    | n + 2, ih =>
      obtain ⟨a1, a2⟩ := ih (n+1) (by omega)
      obtain ⟨b1, b2⟩ := ih n (by omega)
      simp only [Q]
      rw [a1, a2, b1, b2, h (n+1) (by omega)]
      constructor <;> ring

lemma Q_F1 (r₁ : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    (Q (F1 r₁ a) n).1 = (Q a n).1 - (Q a r₁).1 / (Q a r₁).2 * (Q a n).2 ∧ (Q (F1 r₁ a) n).2 = (Q a n).2 :=
  Q_shift a _ _ (by simp [F1]) (fun i hi => by simp [F1, hi]) n

/-- scaling of the later coordinates -/
noncomputable def sc (c : ℂ) (i : ℕ) : ℂ := if Odd i then c ^ 2 else (c ^ 2)⁻¹

lemma sc_ne {c : ℂ} (hc : c ≠ 0) (i : ℕ) : sc c i ≠ 0 := by unfold sc; split_ifs <;> simp [hc]

/-- second piece -/
noncomputable def F2 (r₁ : ℕ) (a : ℕ → ℂ) (i : ℕ) : ℂ :=
  let c := (Q a r₁).2
  if i = 0 then (Q a r₁).1 / c else
    if i = 1 then sc c i * a r₁ - c * (Q a (r₁ - 1)).2 else sc c i * a (r₁ + i - 1)

lemma Q_F2 {r₁ : ℕ} (hr : 1 ≤ r₁) (a : ℕ → ℂ) (hc : (Q a r₁).2 ≠ 0) (j : ℕ) :
    (Q (F2 r₁ a) (j+1)).1 = weight (Q a r₁).2 (j+1) * (Q a (r₁ + j)).1 ∧
    (Q (F2 r₁ a) (j+1)).2 = weight (Q a r₁).2 (j+1) * (Q a (r₁ + j)).2 := by
  obtain ⟨m, rfl⟩ : ∃ m, r₁ = m + 1 := ⟨r₁ - 1, by omega⟩
  have hdet := det1 a m
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => simp [Q, F2, weight, hc, div_eq_inv_mul]
    | 1, _ =>
      have e1 : F2 (m+1) a 0 = (Q a (m+1)).1 / (Q a (m+1)).2 := by simp [F2]
      have e2 : F2 (m+1) a 1 = (Q a (m+1)).2 ^ 2 * a (m+1) - (Q a (m+1)).2 * (Q a m).2 := by simp [F2, sc]
      have e3 : weight (Q a (m+1)).2 2 = (Q a (m+1)).2 := by simp [weight]
      have e4 : Q (F2 (m+1) a) (1+1) = (F2 (m+1) a 1 * F2 (m+1) a 0 - 1, F2 (m+1) a 1) := by simp [Q]
      have e5 : Q a (m+1+1) = (a (m+1) * (Q a (m+1)).1 - (Q a m).1, a (m+1) * (Q a (m+1)).2 - (Q a m).2) := rfl
      rw [e4, e5, e1, e2, e3]
      constructor
      · simp only
        field_simp
        linear_combination hdet
      · simp only; ring
    | j + 2, ih =>
      obtain ⟨a1, a2⟩ := ih (j+1) (by omega)
      obtain ⟨b1, b2⟩ := ih j (by omega)
      have e1 : F2 (m+1) a (j+2) = sc (Q a (m+1)).2 (j+2) * a (m+1+j+1) := by
        simp [F2]; left; congr 1
      have e4 : Q (F2 (m+1) a) (j+2+1) = (F2 (m+1) a (j+2) * (Q (F2 (m+1) a) (j+1+1)).1 - (Q (F2 (m+1) a) (j+1)).1,
        F2 (m+1) a (j+2) * (Q (F2 (m+1) a) (j+1+1)).2 - (Q (F2 (m+1) a) (j+1)).2) := rfl
      have e5 : Q a (m+1+(j+2)) = (a (m+1+j+1) * (Q a (m+1+(j+1))).1 - (Q a (m+1+j)).1,
        a (m+1+j+1) * (Q a (m+1+(j+1))).2 - (Q a (m+1+j)).2) := rfl
      have w1 : weight (Q a (m+1)).2 (j+2+1) = weight (Q a (m+1)).2 (j+1) := by
        have : Odd (j+2+1) ↔ Odd (j+1) := by simp [Nat.odd_iff]; omega
        simp [weight, this]
      have w2 : sc (Q a (m+1)).2 (j+2) * weight (Q a (m+1)).2 (j+1+1) = weight (Q a (m+1)).2 (j+1) := by
        rcases Nat.even_or_odd j with h | h
        · have h1 : ¬ Odd (j+2) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at h; omega
          have h2 : Odd (j+1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at h; omega
          have h3 : ¬ Odd (j+1+1) := h1
          rw [sc, weight, weight, if_neg h1, if_neg (by omega), if_neg h3, if_neg (by omega), if_pos h2]
          field_simp
        · have h1 : Odd (j+2) := by rw [Nat.odd_iff] at *; omega
          have h2 : ¬ Odd (j+1) := by rw [Nat.odd_iff] at *; omega
          have h3 : Odd (j+1+1) := h1
          rw [sc, weight, weight, if_pos h1, if_neg (by omega), if_pos h3, if_neg (by omega), if_neg h2]
          field_simp
      rw [e4, e5, e1, a1, a2, b1, b2, w1]
      constructor
      · simp only
        linear_combination (a (m+1+j+1) * (Q a (m+1+(j+1))).1) * w2
      · simp only
        linear_combination (a (m+1+j+1) * (Q a (m+1+(j+1))).2) * w2

variable {r r₁ : ℕ}

lemma Q_F1' (h1 : 1 ≤ r₁) (z : Fin r → ℂ) {n : ℕ} (hn : n ≤ r₁) :
    Q (ext0 (fun i : Fin r₁ => F1 r₁ (ext0 z) i)) n = Q (F1 r₁ (ext0 z)) n :=
  Q_congr (m := r₁) (fun i hi => ext0_of _ hi) n hn

lemma Q_F2' (z : Fin r → ℂ) {n s : ℕ} (hn : n ≤ s) :
    Q (ext0 (fun i : Fin s => F2 r₁ (ext0 z) i)) n = Q (F2 r₁ (ext0 z)) n :=
  Q_congr (m := s) (fun i hi => ext0_of _ hi) n hn

lemma weight_ne {c : ℂ} (hc : c ≠ 0) (j : ℕ) : weight c j ≠ 0 := by
  unfold weight; split_ifs <;> simp [hc]

/-- the splicing map -/
noncomputable def Phi (h1 : 1 ≤ r₁) (h2 : r₁ ≤ r) (z : OpenSet r r₁) :
    BraidVariety r₁ × BraidVariety (r - r₁ + 1) :=
  (⟨fun i => F1 r₁ (ext0 z.1) i, by
      have hz := (mem_U z.1).1 z.2
      rw [mem_X, Q_F1' h1 z.1 le_rfl, (Q_F1 _ _ _).1, div_mul_cancel₀ _ hz.2, sub_self]⟩,
   ⟨fun i => F2 r₁ (ext0 z.1) i, by
      have hz := (mem_U z.1).1 z.2
      rw [mem_X, Q_F2' z.1 le_rfl, (Q_F2 h1 _ hz.2 _).1, show r₁ + (r - r₁) = r by omega, hz.1, mul_zero]⟩)

lemma Phi_inj (h1 : 1 ≤ r₁) (h2 : r₁ ≤ r) : Function.Injective (Phi h1 h2) := by
  intro z z' h
  have hz := (mem_U z.1).1 z.2
  have hz' := (mem_U z'.1).1 z'.2
  have e1 : ∀ i < r₁, F1 r₁ (ext0 z.1) i = F1 r₁ (ext0 z'.1) i := fun i hi =>
    congrFun (congrArg (fun w => w.1.1) h) ⟨i, hi⟩
  have e2 : ∀ i < r - r₁ + 1, F2 r₁ (ext0 z.1) i = F2 r₁ (ext0 z'.1) i := fun i hi =>
    congrFun (congrArg (fun w => w.2.1) h) ⟨i, hi⟩
  have hy : ∀ n ≤ r₁, (Q (ext0 z.1) n).2 = (Q (ext0 z'.1) n).2 := by
    intro n hn
    rw [← (Q_F1 r₁ (ext0 z.1) n).2, ← (Q_F1 r₁ (ext0 z'.1) n).2, Q_congr e1 n hn]
  have hc := hy r₁ le_rfl
  have hm := hy (r₁ - 1) (by omega)
  have ht := e2 0 (by omega)
  simp only [F2, if_true] at ht
  have key : ∀ i < r, ext0 z.1 i = ext0 z'.1 i := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      have := e1 0 (by omega)
      simp only [F1, if_true] at this
      linear_combination this + ht
    by_cases hi1 : i < r₁
    · have := e1 i hi1
      simpa [F1, h0] using this
    have hs := sc_ne hz'.2 (i - r₁ + 1)
    have := e2 (i - r₁ + 1) (by omega)
    simp only [F2, hc, hm] at this
    rw [if_neg (show ¬ (i - r₁ + 1 = 0) by omega), if_neg (show ¬ (i - r₁ + 1 = 0) by omega)] at this
    by_cases h3 : i = r₁
    · rw [if_pos (show i - r₁ + 1 = 1 by omega), if_pos (show i - r₁ + 1 = 1 by omega)] at this
      have := mul_left_cancel₀ hs (sub_left_inj.1 this)
      rw [h3]; exact this
    · rw [if_neg (show ¬ (i - r₁ + 1 = 1) by omega), if_neg (show ¬ (i - r₁ + 1 = 1) by omega), show r₁ + (i - r₁ + 1) - 1 = i by omega] at this
      exact mul_left_cancel₀ hs this
  apply Subtype.ext
  funext i
  have := key i i.2
  simpa [ext0] using this

lemma Phi_surj (h1 : 1 ≤ r₁) (h2 : r₁ ≤ r) : Function.Surjective (Phi h1 h2) := by
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  rw [mem_X] at hu hv
  set U := ext0 u with hU
  set W := ext0 v with hW
  set c := (Q U r₁).2 with hc
  have hc0 : c ≠ 0 := by
    intro h
    have := det1 U (r₁ - 1)
    rw [show r₁ - 1 + 1 = r₁ by omega, hu, ← hc, h] at this
    simp at this
  let g : ℕ → ℂ := fun i => if i = 0 then U 0 + W 0 else if i < r₁ then U i else
    if i = r₁ then (sc c 1)⁻¹ * (W 1 + c * (Q U (r₁ - 1)).2) else (sc c (i - r₁ + 1))⁻¹ * W (i - r₁ + 1)
  let z : Fin r → ℂ := fun i => g i
  have hzg : ∀ i < r, ext0 z i = g i := fun i hi => ext0_of g hi
  have hsh : ∀ n ≤ r₁, (Q (ext0 z) n).1 = (Q U n).1 + W 0 * (Q U n).2 ∧ (Q (ext0 z) n).2 = (Q U n).2 := by
    intro n hn
    let b : ℕ → ℂ := fun i => if i = 0 then U 0 - (- W 0) else U i
    have hb : Q (ext0 z) n = Q b n := by
      refine Q_congr (m := r₁) (fun i hi => ?_) n hn
      rw [hzg i (by omega)]
      by_cases h0 : i = 0
      · simp [g, b, h0]
      · simp [g, b, h0, hi]
    have := Q_shift U b (- W 0) (by simp [b]) (fun i hi => by simp [b, hi]) n
    rw [hb, this.1, this.2]
    exact ⟨by ring, rfl⟩
  have hcz : (Q (ext0 z) r₁).2 = c := (hsh r₁ le_rfl).2
  have hxz : (Q (ext0 z) r₁).1 = W 0 * c := by rw [(hsh r₁ le_rfl).1, hu, zero_add]
  have hmz : (Q (ext0 z) (r₁ - 1)).2 = (Q U (r₁ - 1)).2 := (hsh _ (by omega)).2
  have hF2 : ∀ i < r - r₁ + 1, F2 r₁ (ext0 z) i = W i := by
    intro i hi
    simp only [F2, hcz, hxz, hmz]
    by_cases h0 : i = 0
    · rw [if_pos h0, mul_div_cancel_right₀ _ hc0, h0]
    rw [if_neg h0]
    by_cases h3 : i = 1
    · subst h3
      rw [if_pos rfl, hzg r₁ (by omega)]
      simp only [g]
      rw [if_neg (show ¬ r₁ = 0 by omega), if_neg (show ¬ r₁ < r₁ by omega), if_pos trivial, mul_inv_cancel_left₀ (sc_ne hc0 _)]
      ring
    · rw [if_neg h3, hzg _ (by omega)]
      simp only [g]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show r₁ + i - 1 - r₁ + 1 = i by omega,
        mul_inv_cancel_left₀ (sc_ne hc0 _)]
  have hF1 : ∀ i < r₁, F1 r₁ (ext0 z) i = U i := by
    intro i hi
    simp only [F1, hcz, hxz, mul_div_cancel_right₀ _ hc0]
    by_cases h0 : i = 0
    · rw [if_pos h0, hzg 0 (by omega), h0]; simp [g]
    · rw [if_neg h0, hzg i (by omega)]; simp [g, h0, hi]
  have hzU : z ∈ OpenSet r r₁ := by
    rw [mem_U]
    have hne : (Q (ext0 z) r₁).2 ≠ 0 := by rw [hcz]; exact hc0
    refine ⟨?_, hne⟩
    have := (Q_F2 h1 (ext0 z) hne (r - r₁)).1
    rw [Q_congr hF2 _ le_rfl, hv, show r₁ + (r - r₁) = r by omega] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (weight_ne hne _)
  refine ⟨⟨z, hzU⟩, ?_⟩
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_))
  · exact (hF1 i i.2).trans (ext0_fin u i)
  · exact (hF2 i i.2).trans (ext0_fin v i)

end Splice

open Splice OMA.S_arxiv_2505_08211_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_08211_c2.main := by
  intro r r₁ h1 h2
  refine ⟨Equiv.ofBijective (Phi h1 h2) ⟨Phi_inj h1 h2, Phi_surj h1 h2⟩, fun z => ⟨fun i j hij hj => ?_,
    fun j k hjk hk => ?_⟩⟩
  · change Delta (fun i : Fin r₁ => F1 r₁ (ext0 z.1) i) i j = _
    rw [Delta_eq, Delta_eq, Q_F1' h1 z.1 (by omega), Q_F1' h1 z.1 hj, (Q_F1 _ _ _).1, (Q_F1 _ _ _).1,
      (Q_F1 _ _ _).2, (Q_F1 _ _ _).2]
    ring
  · have hz := (mem_U z.1).1 z.2
    have hc : Delta z.1 0 r₁ = (Q (ext0 z.1) r₁).2 := by simp [Delta_eq, Q]
    change Delta (fun i : Fin (r - r₁ + 1) => F2 r₁ (ext0 z.1) i) j k = _
    have key : ∀ n ≤ r - r₁ + 1,
        (Q (ext0 (fun i : Fin (r - r₁ + 1) => F2 r₁ (ext0 z.1) i)) n).1 =
          weight (Q (ext0 z.1) r₁).2 n * (Q (ext0 z.1) (vertex r₁ n)).1 ∧
        (Q (ext0 (fun i : Fin (r - r₁ + 1) => F2 r₁ (ext0 z.1) i)) n).2 =
          weight (Q (ext0 z.1) r₁).2 n * (Q (ext0 z.1) (vertex r₁ n)).2 := by
      intro n hn
      rw [Q_F2' z.1 hn]
      cases n with
      | zero => simp [Q, weight, vertex]
      | succ n =>
        have : vertex r₁ (n+1) = r₁ + n := by simp [vertex]
        rw [this]
        exact Q_F2 h1 _ hz.2 n
    rw [hc, Delta_eq, Delta_eq, (key j (by omega)).1, (key j (by omega)).2, (key k hk).1, (key k hk).2]
    ring

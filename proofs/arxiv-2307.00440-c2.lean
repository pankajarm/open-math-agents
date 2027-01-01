import OMAStatements.S_arxiv_2307_00440_c2
import Mathlib

namespace Frz
open OMA.S_arxiv_2307_00440_c2

/-- Reduction modulo `√2`. -/
private noncomputable def φ : ℤ√2 →+* ZMod 2 := Zsqrtd.lift ⟨0, by decide⟩

private lemma φs : φ Zsqrtd.sqrtd = 0 := by simp [φ]

private lemma φu {x : ℤ√2} (h : IsUnit x) : φ x = 1 := by
  have h1 := h.map φ
  have : ∀ y : ZMod 2, IsUnit y → y = 1 := by decide
  exact this _ h1

private lemma two (x : ZMod 2) : 2 * x = 0 := by revert x; decide

variable {N : ℕ} {D T : ℕ → ℕ → Prop} {f : ℕ → ℕ → ℤ√2}

private lemma ptol (hf : IsFrieze N f) {i k j l : ℕ} (h1 : i < k) (h2 : k < j) (h3 : j < l) (h4 : l < N) :
    φ (f i j) * φ (f k l) = φ (f i l) * φ (f k j) + φ (f i k) * φ (f j l) := by
  have := hf.2.2.2.2 i k j l h1 h2 h3 h4
  rw [hf.2.2.2.1 j k (by omega) (by omega)] at this
  rw [← map_mul, this]; simp

/-- Weights seen from the two ends of an arc of a quadrangulated part, modulo `√2`. -/
private lemma fan (hD : IsDissection N D) (hf : IsFriezeOf N D f) {a b : ℕ}
    (hq : ∀ i k j, a ≤ i → j ≤ b → ¬ Triangle D i k j) : ∀ m i j, j - i ≤ m → a ≤ i → j ≤ b → D i j →
    ((j : ZMod 2) = i + 1) ∧ ∀ x, i < x → x < j →
      φ (f i x) = (x : ZMod 2) - i ∧ φ (f x j) = (j : ZMod 2) - x := by
  intro m
  induction m with
  | zero => intro i j h _ _ hd; have := (hD.1.1 i j hd).1; omega
  | succ m ih =>
    intro i j hm ha hb hd
    obtain ⟨hij, hjN⟩ := hD.1.1 i j hd
    by_cases hs : i + 1 < j
    swap
    · obtain rfl : j = i + 1 := by omega
      exact ⟨by push_cast; ring, fun x h1 h2 => by omega⟩
    obtain ⟨k, hk⟩ | ⟨k, l, hQ⟩ := hD.2 i j hd hs
    · exact absurd hk (hq i k j ha hb)
    obtain ⟨w1, w2⟩ := hf.2.2 i k l j hQ
    obtain ⟨h1, h2, h3, d1, d2, d3, -, -, -⟩ := hQ
    obtain ⟨p1, q1⟩ := ih i k (by omega) ha (by omega) d1
    obtain ⟨p2, q2⟩ := ih k l (by omega) (by omega) (by omega) d2
    obtain ⟨p3, q3⟩ := ih l j (by omega) (by omega) hb d3
    have e1 : φ (f i k) = 1 := by rw [hf.2.1 _ _ d1, map_one]
    have e2 : φ (f k l) = 1 := by rw [hf.2.1 _ _ d2, map_one]
    have e3 : φ (f l j) = 1 := by rw [hf.2.1 _ _ d3, map_one]
    have e4 : φ (f i j) = 1 := by rw [hf.2.1 _ _ hd, map_one]
    have e5 : φ (f i l) = 0 := by rw [w1, φs]
    have e6 : φ (f k j) = 0 := by rw [w2, φs]
    have t1 := two 1
    refine ⟨by linear_combination p3 + p2 + p1 + t1, fun x hx1 hx2 => ?_⟩
    rcases lt_trichotomy x k with hx | rfl | hx
    · refine ⟨(q1 x hx1 hx).1, ?_⟩
      have := ptol hf.1 hx1 hx (by omega : k < j) hjN
      rw [e1, e4, e6, (q1 x hx1 hx).2] at this
      linear_combination this - p3 - p2 - t1
    · refine ⟨by rw [e1]; linear_combination -p1, by rw [e6]; linear_combination -p3 - p2 - t1⟩
    rcases lt_trichotomy x l with hy | rfl | hy
    · constructor
      · have := ptol hf.1 h1 hx hy (by omega)
        rw [e2, e5, e1, (q2 x hx hy).2] at this
        linear_combination this + p2 + p1 + t1 - two (x : ZMod 2) + two (i : ZMod 2)
      · have := ptol hf.1 hx hy h3 hjN
        rw [e2, e6, e3, (q2 x hx hy).1] at this
        linear_combination this - p3 - p2 - t1 + two (x : ZMod 2) - two (k : ZMod 2)
    · exact ⟨by rw [e5]; linear_combination -p2 - p1 - t1, by rw [e3]; linear_combination -p3⟩
    · refine ⟨?_, (q3 x hy hx2).2⟩
      have := ptol hf.1 (by omega : i < l) hy hx2 hjN
      rw [e3, e4, e5, (q3 x hy hx2).1] at this
      linear_combination this - p2 - p1 - t1

/-- In a quadrangulated part the weight modulo `√2` is the parity of the length. -/
private lemma parity (hD : IsDissection N D) (hf : IsFriezeOf N D f) {a b : ℕ} (hab : D a b)
    (hq : ∀ i k j, a ≤ i → j ≤ b → ¬ Triangle D i k j) {i j : ℕ} (hi : a ≤ i) (hij : i < j) (hj : j ≤ b) :
    φ (f i j) = (j : ZMod 2) - i := by
  obtain ⟨p, q⟩ := fan hD hf hq _ a b le_rfl le_rfl le_rfl hab
  have hbN := (hD.1.1 a b hab).2
  have e : φ (f a b) = 1 := by rw [hf.2.1 _ _ hab, map_one]
  rcases hi.eq_or_lt with rfl | hi
  · rcases hj.eq_or_lt with rfl | hj
    · rw [e]; linear_combination -p
    · exact (q j hij hj).1
  · rcases hj.eq_or_lt with rfl | hj
    · exact (q i hi hij).2
    · have := ptol hf.1 hi hij hj hbN
      rw [e, (q j (by omega) hj).1, (q i hi (by omega)).1, (q i hi (by omega)).2, (q j (by omega) hj).2] at this
      rw [p] at this
      linear_combination -this

private lemma noArc (hD : IsDissection N D) (hf : IsFriezeOf N D f) (hT : IsTriangulation N T)
    (hu : ∀ i j, T i j → IsUnit (f i j)) {a b : ℕ} (hab : D a b)
    (hq : ∀ i k j, a ≤ i → j ≤ b → ¬ Triangle D i k j) {i j : ℕ} (hi : a ≤ i) (hj : j ≤ b) (hij : i + 1 < j) :
    ¬ T i j := by
  intro ht
  obtain ⟨k, h1, h2, t1, t2, -⟩ := hT.2 i j ht hij
  have a1 := parity hD hf hab hq hi h1 (by omega : k ≤ b)
  have a2 := parity hD hf hab hq (by omega : a ≤ k) h2 hj
  have a3 := parity hD hf hab hq hi (by omega : i < j) hj
  rw [φu (hu _ _ t1)] at a1
  rw [φu (hu _ _ t2)] at a2
  rw [φu (hu _ _ ht)] at a3
  have : (1 : ZMod 2) = 0 := by linear_combination a1 + a2 - a3
  exact absurd this (by decide)

/-- The triangle of a triangulation lying on a side of the polygon. -/
private lemma apex (hT : IsTriangulation N T) {i : ℕ} : ∀ m p q, q - p ≤ m → T p q → p ≤ i → i + 1 ≤ q → p + 1 < q →
    (∃ c, i + 1 < c ∧ T i c ∧ T (i + 1) c) ∨ ∃ c, c < i ∧ T c i ∧ T c (i + 1) := by
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro p q hm ht hp hq hpq
    obtain ⟨k, h1, h2, t1, t2, t3⟩ := hT.2 p q ht hpq
    rcases Nat.lt_or_ge i k with hk | hk
    · by_cases h : p + 1 < k
      · exact ih p k (by omega) t1 hp (by omega) h
      · obtain rfl : p = i := by omega
        obtain rfl : k = p + 1 := by omega
        exact Or.inl ⟨q, by omega, ht, t2⟩
    · by_cases h : k + 1 < q
      · exact ih k q (by omega) t2 hk hq h
      · obtain rfl : k = i := by omega
        obtain rfl : q = k + 1 := by omega
        exact Or.inr ⟨p, h1, t1, ht⟩

end Frz

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00440_c2.main := by
  intro N D T f hN hD hf hT hu
  constructor
  · by_contra hc
    push Not at hc
    exact Frz.noArc hD hf hT hu hD.1.2.2.1 (fun i k j _ _ => hc i k j) le_rfl le_rfl (by omega) hT.1.2.2.1
  intro a b hab hq
  have hno := fun i j (hi : a ≤ i) (hj : j ≤ b) (hij : i + 1 < j) => Frz.noArc hD hf hT hu hab hq hi hj hij
  refine ⟨hno, fun i hi hib => ?_⟩
  have hbN := (hD.1.1 a b hab).2
  have sym := hf.1.2.2.2.1
  obtain ⟨c, hc, t1, t2⟩ | ⟨c, hc, t1, t2⟩ :=
    Frz.apex hT _ 0 (N - 1) le_rfl hT.1.2.2.1 (Nat.zero_le i) (by omega) (by omega)
  · have hcb : b < c := by
      by_contra h; exact hno i c hi (by omega) hc t1
    exact ⟨c, (hT.1.1 _ _ t1).2, Or.inr ⟨hcb, t1, t2⟩, hu _ _ t1, hu _ _ t2⟩
  · have hca : c < a := by
      by_contra h; exact hno c (i + 1) (by omega) (by omega) (by omega) t2
    have hcN : c < N := by omega
    refine ⟨c, hcN, Or.inl ⟨hca, t1, t2⟩, ?_, ?_⟩
    · rw [sym i c (by omega) hcN]; exact hu _ _ t1
    · rw [sym (i + 1) c (by omega) hcN]; exact hu _ _ t2

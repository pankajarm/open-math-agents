import OMAStatements.S_mo_421395_c2
import Mathlib

namespace GrassLR
open OMA.S_mo_421395_c2

/-- a diagram with at most three nonzero rows -/
def mk3 {k m : ℕ} (hm : 3 ≤ m) (a b c : ℕ) (ha : a ≤ 3) (hab : b ≤ a) (hbc : c ≤ b) : Cell k m :=
  ⟨fun i => ⟨if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then b else if (i : ℕ) = 2 then c else 0, by
      split_ifs <;> omega⟩, by
    intro i j hij
    have h : (i : ℕ) ≤ j := hij
    show (_ : ℕ) ≤ _
    simp only
    split_ifs <;> omega⟩

lemma mk3_val {k m : ℕ} (hm : 3 ≤ m) (a b c : ℕ) (ha : a ≤ 3) (hab : b ≤ a) (hbc : c ≤ b) (i : Fin k) :
    (((mk3 hm a b c ha hab hbc : Cell k m).1 i : Fin (m+1)) : ℕ) =
      if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then b else if (i : ℕ) = 2 then c else 0 := rfl

lemma delta_e {k m : ℕ} (c : Cell k m → Cell k m → ℤ) (l : Cell k m) : delta c (e l) = c l := by
  funext mu
  simp [delta, e, Pi.single_apply]

lemma coeff_zero {k m : ℕ} (l mu : Cell k m)
    (h : ∀ i, AddBox l mu i → Odd ((i : ℕ) + (l.1 i : ℕ) + 1)) : coeff l mu = 0 := by
  unfold coeff
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · rw [(h i hi).neg_one_pow]; simp
  · rfl

lemma ab_self {k m : ℕ} {l mu : Cell k m} {i : Fin k} (h : AddBox l mu i) : (mu.1 i : ℕ) = l.1 i + 1 := by
  simpa using h i

lemma ab_ne {k m : ℕ} {l mu : Cell k m} {i : Fin k} (h : AddBox l mu i) (j : Fin k) (hj : (j : ℕ) ≠ i) :
    (mu.1 j : ℕ) = l.1 j := by
  have : j ≠ i := fun e => hj (by rw [e])
  simpa [this] using h j

lemma anti {k m : ℕ} (l : Cell k m) {i j : Fin k} (h : (i : ℕ) ≤ j) : (l.1 j : ℕ) ≤ l.1 i := l.2 h

lemma card3 {k m : ℕ} (T : Fin k → Fin m → ℕ) (p q r : Fin k × Fin m) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hT : ∀ c : Fin k × Fin m, T c.1 c.2 ≠ 0 → c = p ∨ c = q ∨ c = r) (v : ℕ) (hv : v ≠ 0)
    (Q : Fin k × Fin m → Prop) [DecidablePred Q] [DecidablePred fun c : Fin k × Fin m => T c.1 c.2 = v ∧ Q c] :
    (Finset.univ.filter fun c : Fin k × Fin m => T c.1 c.2 = v ∧ Q c).card =
      (if T p.1 p.2 = v ∧ Q p then 1 else 0) + (if T q.1 q.2 = v ∧ Q q then 1 else 0) +
      (if T r.1 r.2 = v ∧ Q r then 1 else 0) := by
  rw [Finset.card_filter]
  rw [← Finset.sum_subset (Finset.subset_univ ({p, q, r} : Finset (Fin k × Fin m)))]
  · rw [Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_insert (by simp [hqr]), Finset.sum_singleton, add_assoc]
  · intro c _ hc
    rw [if_neg]
    rintro ⟨h, -⟩
    apply hc
    have := hT c (by omega)
    simpa using this

lemma card3' {k m : ℕ} (T : Fin k → Fin m → ℕ) (p q r : Fin k × Fin m) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hT : ∀ c : Fin k × Fin m, T c.1 c.2 ≠ 0 → c = p ∨ c = q ∨ c = r) (v : ℕ) (hv : v ≠ 0)
    [DecidablePred fun c : Fin k × Fin m => T c.1 c.2 = v] :
    (Finset.univ.filter fun c : Fin k × Fin m => T c.1 c.2 = v).card =
      (if T p.1 p.2 = v then 1 else 0) + (if T q.1 q.2 = v then 1 else 0) +
      (if T r.1 r.2 = v then 1 else 0) := by
  have := card3 T p q r hpq hpr hqr hT v hv (fun _ => True)
  simpa using this

section
variable {k m : ℕ} (hk : 3 ≤ k) (hm : 3 ≤ m)

abbrev c0 : Fin k × Fin m := (⟨0, by omega⟩, ⟨2, by omega⟩)
abbrev c1 : Fin k × Fin m := (⟨1, by omega⟩, ⟨1, by omega⟩)
abbrev c2 : Fin k × Fin m := (⟨2, by omega⟩, ⟨0, by omega⟩)

def tab (x y z : ℕ) (i : Fin k) (j : Fin m) : ℕ :=
  if (i : ℕ) = 0 ∧ (j : ℕ) = 2 then x else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then y else
    if (i : ℕ) = 2 ∧ (j : ℕ) = 0 then z else 0

include hk in
lemma tab_LR (y z : ℕ) (h : (y = 1 ∧ z = 2) ∨ (y = 2 ∧ z = 1)) :
    IsLR (mk3 hm 2 1 0 (by omega) (by omega) (by omega) : Cell k m) (mk3 hm 2 1 0 (by omega) (by omega) (by omega))
      (mk3 hm 3 2 1 (by omega) (by omega) (by omega)) (tab 1 y z) := by
  classical
  have hT : ∀ c : Fin k × Fin m, tab 1 y z c.1 c.2 ≠ 0 → c = c0 hk hm ∨ c = c1 hk hm ∨ c = c2 hk hm := by
    rintro ⟨i, j⟩ h
    simp only [tab] at h
    simp only [c0, c1, c2, Prod.mk.injEq, Fin.ext_iff]
    split_ifs at h <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    show ((_ : Fin (m+1)) : ℕ) ≤ ((_ : Fin (m+1)) : ℕ)
    rw [mk3_val, mk3_val]; split_ifs <;> omega
  · intro i j
    rw [mk3_val, mk3_val]
    simp only [tab]
    constructor
    · intro h'; split_ifs at h' ⊢ <;> omega
    · intro h'; split_ifs at h' ⊢ <;> omega
  · intro i j j' hj h1 h2
    have hj' : (j : ℕ) < j' := hj
    simp only [tab] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> omega
  · intro i i' j hi h1 h2
    have hi' : (i : ℕ) < i' := hi
    simp only [tab] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> omega
  · intro v
    rw [card3' _ (c0 hk hm) (c1 hk hm) (c2 hk hm) (by simp) (by simp) (by simp) hT _ (by omega), mk3_val]
    simp only [tab, c0, c1, c2]
    norm_num
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> omega
  · intro d v hv
    rw [card3 _ (c0 hk hm) (c1 hk hm) (c2 hk hm) (by simp) (by simp) (by simp) hT _ (by omega),
      card3 _ (c0 hk hm) (c1 hk hm) (c2 hk hm) (by simp) (by simp) (by simp) hT _ (by omega)]
    have a1 : ReadBefore (c1 hk hm) d → ReadBefore (c0 hk hm) d := by
      simp only [ReadBefore, c0, c1, Fin.lt_def, Fin.ext_iff, Fin.le_def]; omega
    have a2 : ReadBefore (c2 hk hm) d → ReadBefore (c1 hk hm) d := by
      simp only [ReadBefore, c2, c1, Fin.lt_def, Fin.ext_iff, Fin.le_def]; omega
    simp only [tab, c0, c1, c2] at a1 a2 ⊢
    norm_num
    by_cases q0 : ReadBefore (c0 hk hm) d <;> by_cases q1 : ReadBefore (c1 hk hm) d <;>
      by_cases q2 : ReadBefore (c2 hk hm) d <;> simp only [c0, c1, c2] at q0 q1 q2 <;>
      simp only [q0, q1, q2, and_true, and_false, if_false] at a1 a2 ⊢ <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (try simp at a1 a2) <;> (try split_ifs) <;> omega

include hk in
lemma LR_tab (T : Fin k → Fin m → ℕ)
    (h : IsLR (mk3 hm 2 1 0 (by omega) (by omega) (by omega) : Cell k m)
      (mk3 hm 2 1 0 (by omega) (by omega) (by omega)) (mk3 hm 3 2 1 (by omega) (by omega) (by omega)) T) :
    T = tab 1 1 2 ∨ T = tab 1 2 1 := by
  classical
  obtain ⟨-, hs, -, -, hc, hl⟩ := h
  have hs' : ∀ i j, T i j ≠ 0 ↔ ((i : ℕ) = 0 ∧ (j : ℕ) = 2) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 1) ∨
      ((i : ℕ) = 2 ∧ (j : ℕ) = 0) := by
    intro i j
    rw [hs, mk3_val, mk3_val]
    split_ifs <;> omega
  have hT : ∀ c : Fin k × Fin m, T c.1 c.2 ≠ 0 → c = c0 hk hm ∨ c = c1 hk hm ∨ c = c2 hk hm := by
    rintro ⟨i, j⟩ h
    have := (hs' i j).1 h
    simpa only [c0, c1, c2, Prod.mk.injEq, Fin.ext_iff] using this
  have n0 : T (c0 hk hm).1 (c0 hk hm).2 ≠ 0 := (hs' _ _).2 (by simp)
  have n1 : T (c1 hk hm).1 (c1 hk hm).2 ≠ 0 := (hs' _ _).2 (by simp)
  have n2 : T (c2 hk hm).1 (c2 hk hm).2 ≠ 0 := (hs' _ _).2 (by simp)
  have k0 := hc ⟨0, by omega⟩
  have k1 := hc ⟨1, by omega⟩
  rw [card3' _ (c0 hk hm) (c1 hk hm) (c2 hk hm) (by simp) (by simp) (by simp) hT _ (by omega), mk3_val] at k0 k1
  have x1 : T (c0 hk hm).1 (c0 hk hm).2 = 1 := by
    by_contra hx
    have := hl (c0 hk hm) (T (c0 hk hm).1 (c0 hk hm).2 - 1) (by omega)
    rw [card3 _ (c0 hk hm) (c1 hk hm) (c2 hk hm) (by simp) (by simp) (by simp) hT _ (by omega),
      card3 _ (c0 hk hm) (c1 hk hm) (c2 hk hm) (by simp) (by simp) (by simp) hT _ (by omega)] at this
    have r0 : ReadBefore (c0 hk hm) (c0 hk hm) := by simp [ReadBefore]
    have r1 : ¬ ReadBefore (c1 hk hm) (c0 hk hm) := by simp [ReadBefore]
    have r2 : ¬ ReadBefore (c2 hk hm) (c0 hk hm) := by simp [ReadBefore]
    simp only [r0, r1, r2, and_true, and_false, if_false] at this
    have n0' : T ⟨0, by omega⟩ ⟨2, by omega⟩ ≠ 0 := n0
    rw [if_pos (by omega), if_neg (by omega)] at this
    omega
  rw [x1] at k0 k1
  have hyz : (T (c1 hk hm).1 (c1 hk hm).2 = 1 ∧ T (c2 hk hm).1 (c2 hk hm).2 = 2) ∨
      (T (c1 hk hm).1 (c1 hk hm).2 = 2 ∧ T (c2 hk hm).1 (c2 hk hm).2 = 1) := by
    generalize T (c1 hk hm).1 (c1 hk hm).2 = y at k0 k1 n1 ⊢
    generalize T (c2 hk hm).1 (c2 hk hm).2 = z at k0 k1 n2 ⊢
    norm_num at k0 k1
    split_ifs at k0 k1 <;> omega
  have hE : ∀ y z, T (c1 hk hm).1 (c1 hk hm).2 = y → T (c2 hk hm).1 (c2 hk hm).2 = z → T = tab 1 y z := by
    intro y z hy hz
    funext i j
    unfold tab
    split_ifs with h1 h2 h3
    · rw [← x1]; congr 1 <;> exact Fin.ext (by simp [h1])
    · rw [← hy]; congr 1 <;> exact Fin.ext (by simp [h2])
    · rw [← hz]; congr 1 <;> exact Fin.ext (by simp [h3])
    · by_contra hn
      have := (hs' i j).1 hn
      tauto
  rcases hyz with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl (hE _ _ a b)
  · exact Or.inr (hE _ _ a b)

include hk in
lemma LR_two : LR (mk3 hm 2 1 0 (by omega) (by omega) (by omega) : Cell k m)
      (mk3 hm 2 1 0 (by omega) (by omega) (by omega)) (mk3 hm 3 2 1 (by omega) (by omega) (by omega)) = 2 := by
  unfold LR
  have : {T : Fin k → Fin m → ℕ | IsLR (mk3 hm 2 1 0 (by omega) (by omega) (by omega) : Cell k m)
      (mk3 hm 2 1 0 (by omega) (by omega) (by omega)) (mk3 hm 3 2 1 (by omega) (by omega) (by omega)) T} =
      {tab 1 1 2, tab 1 2 1} := by
    ext T
    constructor
    · exact fun h => LR_tab hk hm T h
    · rintro (rfl | rfl)
      · exact tab_LR hk hm _ _ (Or.inl ⟨rfl, rfl⟩)
      · exact tab_LR hk hm _ _ (Or.inr ⟨rfl, rfl⟩)
  have h2 := congrArg Set.ncard this
  rw [Set.ncard_pair] at h2
  · exact h2
  · intro h
    have := congrFun (congrFun h ⟨1, by omega⟩) ⟨1, by omega⟩
    simp [tab] at this

end

theorem part1 (k m : ℕ) (hk : 3 ≤ k) (hm : 3 ≤ m) (c : Cell k m → Cell k m → ℤ)
    (hc : ∀ l mu, |c l mu| = |coeff l mu|) :
      ¬ ∃ B : Cochain k m →ₗ[ℤ] Cochain k m →ₗ[ℤ] Cochain k m,
        Leibniz c B ∧ ∀ l mu rho, |B (e l) (e mu) rho| = (LR l mu rho : ℤ) := by
  rintro ⟨B, hB, hLR⟩
  have hc0 : ∀ l mu, coeff l mu = 0 → c l mu = 0 := fun l mu h => by
    have := hc l mu; rw [h] at this; simpa using this
  set l0 : Cell k m := mk3 hm 2 1 0 (by omega) (by omega) (by omega) with hl0
  set l1 : Cell k m := mk3 hm 3 2 1 (by omega) (by omega) (by omega) with hl1
  set l2 : Cell k m := mk3 hm 3 3 1 (by omega) (by omega) (by omega) with hl2
  have hd : delta c (e l0) = 0 := by
    rw [delta_e]
    funext nu
    refine hc0 _ _ (coeff_zero _ _ fun i hi => ?_)
    rw [hl0, mk3_val]
    by_cases h3 : (i : ℕ) < 3
    · have : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by omega
      rcases this with h | h | h <;> simp [h] <;> decide
    · exfalso
      have a := ab_self hi
      have b := ab_ne hi ⟨2, by omega⟩ (by show 2 ≠ (i : ℕ); omega)
      have hh := anti nu (i := ⟨2, by omega⟩) (j := i) (by show 2 ≤ (i : ℕ); omega)
      rw [a, b, hl0, mk3_val, mk3_val] at hh
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hh
      simp at hh
  have h0 := hB l0 l0
  rw [hd] at h0
  simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero] at h0
  have h1 := congrFun h0 l2
  simp only [delta, Pi.zero_apply] at h1
  have hu : ∀ l i, AddBox l l2 i → ((i : ℕ) = 1 ∧ l = l1) ∨ ((i : ℕ) = 2 ∧ (l.1 i : ℕ) = 0) := by
    intro l i hi
    have a := hi i
    rw [hl2, mk3_val] at a
    have hi3 : (i : ℕ) < 3 := by
      by_contra h
      simp at a
      split_ifs at a <;> omega
    have : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by omega
    rcases this with h | h | h
    · exfalso
      have a := ab_self hi
      have b := ab_ne hi ⟨1, by omega⟩ (by show 1 ≠ (i : ℕ); omega)
      have hh := anti l (i := i) (j := ⟨1, by omega⟩) (by show (i : ℕ) ≤ 1; omega)
      rw [← b] at hh
      rw [hl2, mk3_val, if_pos h] at a
      rw [hl2, mk3_val] at hh
      simp at hh
      omega
    · left
      refine ⟨h, Subtype.ext (funext fun j => Fin.ext ?_)⟩
      have b := hi j
      rw [hl1, mk3_val]
      rw [hl2, mk3_val] at b
      have : j = i ↔ (j : ℕ) = 1 := by rw [Fin.ext_iff, h]
      simp only [this] at b
      split_ifs at b ⊢ <;> omega
    · right
      refine ⟨h, ?_⟩
      have a := ab_self hi
      rw [hl2, mk3_val, if_neg (by omega), if_neg (by omega), if_pos h] at a
      omega
  rw [Finset.sum_eq_single l1] at h1
  · have h2 : |c l1 l2| = 2 := by
      rw [hc]
      unfold coeff
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin k)]
      · rw [if_pos]
        · rw [abs_mul, abs_pow, hl1, mk3_val]
          norm_num
        · intro j
          rw [hl1, hl2, mk3_val, mk3_val]
          simp only [Fin.ext_iff]
          split_ifs <;> omega
      · intro i _ hi
        rw [if_neg]
        intro h
        rcases hu _ _ h with h' | h'
        · exact hi (Fin.ext h'.1)
        · have := h'.2
          rw [hl1, mk3_val] at this
          simp [h'.1] at this
      · simp
    have h3 : B (e l0) (e l0) l1 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · rw [h] at h2; simp at h2
    have h4 := hLR l0 l0 l1
    rw [h3, hl0, hl1, LR_two hk hm] at h4
    simp at h4
  · intro l _ hl
    rw [hc0, mul_zero]
    refine coeff_zero _ _ fun i hi => ?_
    rcases hu _ _ hi with h | h
    · exact absurd h.2 hl
    · rw [h.1, h.2]; decide
  · simp


/-! projective space -/

def mk1 {m : ℕ} (n : ℕ) (h : n ≤ m) : Cell 1 m := ⟨fun _ => ⟨n, by omega⟩, fun _ _ _ => le_rfl⟩

def len {m : ℕ} (l : Cell 1 m) : ℕ := (l.1 0 : ℕ)

lemma len_le {m : ℕ} (l : Cell 1 m) : len l ≤ m := by
  have := (l.1 0).2; unfold len; omega

lemma len_mk1 {m : ℕ} (n : ℕ) (h : n ≤ m) : len (mk1 n h) = n := rfl

lemma eq_mk1 {m : ℕ} (l : Cell 1 m) (n : ℕ) (h : n ≤ m) (hl : n = len l) : l = mk1 n h := by
  apply Subtype.ext; funext i
  rw [Subsingleton.elim i 0]
  exact Fin.ext hl.symm

lemma sum1 {m : ℕ} (s : ℕ) (F : Cell 1 m → ℤ) :
    (∑ l, if s = len l then F l else 0) = if h : s ≤ m then F (mk1 s h) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (mk1 s h)]
    · rw [if_pos (len_mk1 s h).symm]
    · intro l _ hl
      rw [if_neg]
      exact fun h' => hl (eq_mk1 l s h h')
    · simp
  · refine Finset.sum_eq_zero fun l _ => if_neg ?_
    have := len_le l
    omega

lemma coeff1 {m : ℕ} (l mu : Cell 1 m) :
    coeff l mu = if len l + 1 = len mu then -(1 + (-1) ^ (len l + 1)) else 0 := by
  unfold coeff
  rw [Fin.sum_univ_one]
  have h : AddBox l mu 0 ↔ len l + 1 = len mu := by
    unfold AddBox len
    constructor
    · intro h; have := h 0; simp at this; omega
    · intro h j; rw [Subsingleton.elim j 0]; simp; omega
  simp only [h]
  split_ifs with h1
  · rw [Fin.sum_univ_one]
    have : ((mu.1 0 : ℕ) - ((l.1 0 : ℕ) + 1)) = 0 := by unfold len at h1; omega
    rw [this]
    unfold len
    simp
  · rfl

noncomputable def prod1 (m : ℕ) : Cochain 1 m →ₗ[ℤ] Cochain 1 m →ₗ[ℤ] Cochain 1 m :=
  LinearMap.mk₂ ℤ (fun f g rho => ∑ l, ∑ mu, if len l + len mu = len rho then f l * g mu else 0)
    (by intro a b c; funext r; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        split_ifs <;> ring)
    (by intro a b c; funext r; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        split_ifs <;> ring)
    (by intro a b c; funext r; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        split_ifs <;> ring)
    (by intro a b c; funext r; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        split_ifs <;> ring)

lemma prod1_apply {m : ℕ} (f g : Cochain 1 m) (rho : Cell 1 m) :
    prod1 m f g rho = ∑ l, ∑ mu, if len l + len mu = len rho then f l * g mu else 0 := rfl

lemma prod1_right {m : ℕ} (f : Cochain 1 m) (b rho : Cell 1 m) :
    prod1 m f (e b) rho = ∑ l, if len l + len b = len rho then f l else 0 := by
  rw [prod1_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single b]
  · simp [e]
  · intro c _ hc; simp [e, hc]
  · simp

lemma prod1_left {m : ℕ} (g : Cochain 1 m) (a rho : Cell 1 m) :
    prod1 m (e a) g rho = ∑ l, if len a + len l = len rho then g l else 0 := by
  rw [prod1_apply, Finset.sum_eq_single a]
  · simp [e]
  · intro c _ hc; simp [e, hc]
  · simp

lemma prod1_ee {m : ℕ} (a b rho : Cell 1 m) :
    prod1 m (e a) (e b) rho = if len a + len b = len rho then 1 else 0 := by
  rw [prod1_right, Finset.sum_eq_single a]
  · simp [e]
  · intro c _ hc; simp [e, hc]
  · simp

lemma prod1_assoc {m : ℕ} (x y z : Cochain 1 m) : prod1 m (prod1 m x y) z = prod1 m x (prod1 m y z) := by
  have key : ∀ a b c : Cell 1 m, prod1 m (prod1 m (e a) (e b)) (e c) = prod1 m (e a) (prod1 m (e b) (e c)) := by
    intro a b c
    funext rho
    rw [prod1_right, prod1_left]
    have h1 : ∀ l : Cell 1 m, (if len l + len c = len rho then prod1 m (e a) (e b) l else 0) =
        if len a + len b = len l then (if len l + len c = len rho then (1:ℤ) else 0) else 0 := by
      intro l; rw [prod1_ee]; split_ifs <;> rfl
    have h2 : ∀ l : Cell 1 m, (if len a + len l = len rho then prod1 m (e b) (e c) l else 0) =
        if len b + len c = len l then (if len a + len l = len rho then (1:ℤ) else 0) else 0 := by
      intro l; rw [prod1_ee]; split_ifs <;> rfl
    simp only [h1, h2, sum1, len_mk1]
    have := len_le rho
    by_cases h : len a + len b + len c = len rho
    · have q1 : len a + len b ≤ m := by omega
      have q2 : len b + len c ≤ m := by omega
      have q3 : len a + (len b + len c) = len rho := by omega
      simp [h, q1, q2, q3]
    · have e2 : ¬ (len a + (len b + len c) = len rho) := by omega
      simp [h, e2]
  have hx : ∀ x : Cochain 1 m, x = ∑ l, x l • e l := by
    intro x; funext j; simp [e, Pi.single_apply]
  rw [hx x, hx y, hx z]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, key]

lemma prod1_leibniz (m : ℕ) : Leibniz coeff (prod1 m) := by
  intro a b
  funext rho
  rw [delta_e, delta_e]
  simp only [delta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [prod1_right, prod1_left]
  have hs : size a = len a := by simp [size, len]
  have h0 : ∀ l : Cell 1 m, prod1 m (e a) (e b) l * coeff l rho =
      if len a + len b = len l then coeff l rho else 0 := by
    intro l; rw [prod1_ee]; split_ifs <;> simp
  have h1 : ∀ l : Cell 1 m, (if len l + len b = len rho then coeff a l else 0) =
      if len a + 1 = len l then (if len l + len b = len rho then -(1 + (-1:ℤ) ^ (len a + 1)) else 0) else 0 := by
    intro l; rw [coeff1]; split_ifs <;> rfl
  have h2 : ∀ l : Cell 1 m, (if len a + len l = len rho then coeff b l else 0) =
      if len b + 1 = len l then (if len a + len l = len rho then -(1 + (-1:ℤ) ^ (len b + 1)) else 0) else 0 := by
    intro l; rw [coeff1]; split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun l _ => h0 l, Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_congr rfl fun l _ => h2 l]
  simp only [sum1, len_mk1, coeff1, hs]
  have hr := len_le rho
  by_cases h : len a + len b + 1 = len rho
  · have q1 : len a + len b ≤ m := by omega
    have q2 : len a + 1 ≤ m := by omega
    have q3 : len b + 1 ≤ m := by omega
    have q4 : len a + 1 + len b = len rho := by omega
    have q5 : len a + (len b + 1) = len rho := by omega
    have q6 : (-1 : ℤ) ^ len rho = (-1) ^ len a * (-1) ^ len b * (-1) := by rw [← h]; ring
    simp only [h, q1, q2, q3, q4, q5, dif_pos, if_true]
    rcases neg_one_pow_eq_or ℤ (len a) with h | h <;> rcases neg_one_pow_eq_or ℤ (len b) with h' | h' <;>
      simp [pow_add, h, h', q6]
  · have e1 : ¬ (len a + 1 + len b = len rho) := by omega
    have e2 : ¬ (len a + (len b + 1) = len rho) := by omega
    simp [h, e1, e2]

lemma card_row {m : ℕ} (a b : ℕ) (hb : b ≤ m) [DecidablePred fun c : Fin 1 × Fin m => a ≤ (c.2 : ℕ) ∧ (c.2 : ℕ) < b] :
    (Finset.univ.filter fun c : Fin 1 × Fin m => a ≤ (c.2 : ℕ) ∧ (c.2 : ℕ) < b).card = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun c _ => (c.2 : ℕ)) ?_ ?_ ?_
  · intro c hc; simpa using hc
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
    have h2 : j = j' := Fin.ext h
    rw [Subsingleton.elim i i', h2]
  · intro n hn
    have hn' := Finset.mem_Ico.1 hn
    exact ⟨(0, ⟨n, by omega⟩), by simpa using hn, rfl⟩

def row1 {m : ℕ} (l rho : Cell 1 m) (_ : Fin 1) (j : Fin m) : ℕ :=
  if len l ≤ (j : ℕ) ∧ (j : ℕ) < len rho then 1 else 0

lemma LR_row {m : ℕ} (l mu rho : Cell 1 m) (T : Fin 1 → Fin m → ℕ) :
    IsLR l mu rho T ↔ (len l + len mu = len rho ∧ T = row1 l rho) := by
  classical
  constructor
  · rintro ⟨h0, hs, hr, -, hc, hl⟩
    have hs' : ∀ j, T 0 j ≠ 0 ↔ len l ≤ (j : ℕ) ∧ (j : ℕ) < len rho := hs 0
    have hT : T = row1 l rho := by
      funext i j
      rw [Subsingleton.elim i 0]
      unfold row1
      split_ifs with h
      · have hjm := j.2
        have hrm := len_le rho
        let d : Fin m := ⟨len rho - 1, by omega⟩
        have hd : T 0 d ≠ 0 := (hs' d).2 (by show _ ≤ len rho - 1 ∧ len rho - 1 < _; omega)
        have hj : T 0 j ≠ 0 := (hs' j).2 h
        have hd1 : T 0 d = 1 := by
          by_contra hne
          have h3 := hl (0, d) (T 0 d - 1) (by omega)
          have h4 : (Finset.univ.filter fun c : Fin 1 × Fin m => T c.1 c.2 = T 0 d - 1 ∧ ReadBefore c (0, d)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            rintro ⟨i, c⟩ - ⟨h5, h6⟩
            rw [Subsingleton.elim i 0] at h5 h6
            have h7 : T 0 c ≠ 0 := by simp only at h5; omega
            have h8 := (hs' c).1 h7
            have h9 : d ≤ c := by simpa [ReadBefore] using h6
            have h10 : len rho - 1 ≤ (c : ℕ) := h9
            have : c = d := Fin.ext (by show (c : ℕ) = len rho - 1; omega)
            rw [this] at h5
            simp only at h5; omega
          rw [h4] at h3
          have h5 := Finset.card_eq_zero.1 (Nat.le_zero.1 h3)
          have h6 := Finset.filter_eq_empty_iff.1 h5 (Finset.mem_univ ((0 : Fin 1), d))
          apply h6
          refine ⟨by simp only; omega, by simp [ReadBefore]⟩
        rcases lt_trichotomy j d with h' | h' | h'
        · have := hr 0 j d h' hj hd; omega
        · rw [h']; exact hd1
        · have : len rho - 1 < (j : ℕ) := h'
          omega
      · by_contra hn
        exact h ((hs' j).1 hn)
    refine ⟨?_, hT⟩
    have h1 := hc 0
    have h2 : (Finset.univ.filter fun c : Fin 1 × Fin m => T c.1 c.2 = ((0 : Fin 1) : ℕ) + 1) =
        Finset.univ.filter fun c : Fin 1 × Fin m => len l ≤ (c.2 : ℕ) ∧ (c.2 : ℕ) < len rho := by
      ext c; rw [hT]; simp [row1]
    rw [h2, card_row _ _ (len_le rho)] at h1
    have h3 : len l ≤ len rho := h0 0
    have h4 : len rho - len l = len mu := h1
    omega
  · rintro ⟨h, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; rw [Subsingleton.elim i 0]; show len l ≤ len rho; omega
    · intro i j; rw [Subsingleton.elim i 0]
      show _ ↔ len l ≤ (j : ℕ) ∧ (j : ℕ) < len rho
      simp [row1]
    · intro i j j' _ h1 h2
      simp only [row1] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> omega
    · intro i i' j hi; exact absurd hi (by rw [Subsingleton.elim i i']; exact lt_irrefl _)
    · intro v
      rw [Subsingleton.elim v 0]
      have h2 : (Finset.univ.filter fun c : Fin 1 × Fin m => row1 l rho c.1 c.2 = ((0 : Fin 1) : ℕ) + 1) =
        Finset.univ.filter fun c : Fin 1 × Fin m => len l ≤ (c.2 : ℕ) ∧ (c.2 : ℕ) < len rho := by
        ext c; simp [row1]
      rw [h2, card_row _ _ (len_le rho)]
      show _ = len mu
      omega
    · intro d v hv
      rw [Finset.card_eq_zero.2]
      · exact Nat.zero_le _
      · rw [Finset.filter_eq_empty_iff]
        rintro c - ⟨h1, -⟩
        simp only [row1] at h1
        split_ifs at h1 <;> omega

lemma LR_one {m : ℕ} (l mu rho : Cell 1 m) : LR l mu rho = if len l + len mu = len rho then 1 else 0 := by
  unfold LR
  simp only [LR_row]
  split_ifs with h
  · have : Unique {T : Fin 1 → Fin m → ℕ // len l + len mu = len rho ∧ T = row1 l rho} :=
      ⟨⟨⟨row1 l rho, h, rfl⟩⟩, fun T => Subtype.ext T.2.2⟩
    exact Nat.card_unique
  · have : IsEmpty {T : Fin 1 → Fin m → ℕ // len l + len mu = len rho ∧ T = row1 l rho} :=
      ⟨fun T => h T.2.1⟩
    exact Nat.card_of_isEmpty

end GrassLR

theorem OMA.solution : type_of% @OMA.S_mo_421395_c2.main := by
  refine ⟨fun k m hk hm c hc => GrassLR.part1 k m hk hm c hc, fun m => ⟨GrassLR.prod1 m, GrassLR.prod1_leibniz m,
    GrassLR.prod1_assoc, fun l mu rho => ?_⟩⟩
  rw [GrassLR.prod1_ee, GrassLR.LR_one]
  split_ifs <;> simp

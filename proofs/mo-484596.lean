import OMAStatements.S_mo_484596
import Mathlib
-- Credit: @pankajarm

namespace OMA.X484596

open Finset

def sZ (n : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec 0 (fun k acc => acc + f k) n

def sN (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k acc => acc + f k) n

theorem sZ_eq (n : ℕ) (f : ℕ → ℤ) : sZ n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem sN_eq (n : ℕ) (f : ℕ → ℕ) : sN n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

def lapl (n : ℕ) (adj : ℕ → ℕ → ℕ) (f : ℕ → ℤ) (v : ℕ) : ℤ :=
  sZ n (fun u => (adj v u : ℤ) * (f v - f u))

theorem lapl_eq (n : ℕ) (adj : ℕ → ℕ → ℕ) (f : ℕ → ℤ) (v : ℕ) :
    lapl n adj f v = ∑ u ∈ range n, (adj v u : ℤ) * (f v - f u) := sZ_eq _ _

def aW (n : ℕ) (adj : ℕ → ℕ → ℕ) (u : ℕ) (w : List ℕ) (v : ℕ) : Prop :=
  List.rec (motive := fun _ => ℕ → Prop) (fun a => a < n ∧ a = v)
    (fun x _ ih a => a < n ∧ 0 < adj a x ∧ ih x) w u

theorem aW_nil (n : ℕ) (adj : ℕ → ℕ → ℕ) (u v : ℕ) :
    aW n adj u [] v ↔ (u < n ∧ u = v) := Iff.rfl

theorem aW_cons (n : ℕ) (adj : ℕ → ℕ → ℕ) (u x v : ℕ) (w : List ℕ) :
    aW n adj u (x :: w) v ↔ (u < n ∧ 0 < adj u x ∧ aW n adj x w v) := Iff.rfl

theorem aW_start (n : ℕ) (adj : ℕ → ℕ → ℕ) (u v : ℕ) (w : List ℕ) (h : aW n adj u w v) :
    u < n := by
  cases w with
  | nil => exact h.1
  | cons x w => exact h.1

section P1
variable (n : ℕ) (adj : ℕ → ℕ → ℕ) (hs : ∀ u v, u < n → v < n → adj u v = adj v u)
include hs

theorem hsym (G : ℕ → ℕ → ℤ) :
    ∑ v ∈ range n, ∑ u ∈ range n, (adj v u : ℤ) * G v u =
      ∑ v ∈ range n, ∑ u ∈ range n, (adj u v : ℤ) * G v u := by
  apply sum_congr rfl; intro v hv; apply sum_congr rfl; intro u hu
  rw [hs v u (mem_range.mp hv) (mem_range.mp hu)]

theorem XY_sym (f g : ℕ → ℤ) :
    ∑ v ∈ range n, ∑ u ∈ range n, (adj v u : ℤ) * (f v * g u) =
      ∑ v ∈ range n, ∑ u ∈ range n, (adj v u : ℤ) * (g v * f u) := by
  rw [hsym n adj hs, Finset.sum_comm]
  apply sum_congr rfl; intro v _; apply sum_congr rfl; intro u _; ring

theorem lap_split (f g : ℕ → ℤ) :
    ∑ v ∈ range n, f v * lapl n adj g v =
      ∑ v ∈ range n, ∑ u ∈ range n, (adj v u : ℤ) * (f v * g v) -
      ∑ v ∈ range n, ∑ u ∈ range n, (adj v u : ℤ) * (f v * g u) := by
  rw [← sum_sub_distrib]; apply sum_congr rfl; intro v _
  rw [lapl_eq, mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro u _; ring

theorem p1a (f : ℕ → ℤ) : ∑ v ∈ range n, lapl n adj f v = 0 := by
  have h := lap_split n adj hs (fun _ => 1) f
  have h2 := XY_sym n adj hs (fun _ => 1) f
  have h3 : ∑ v ∈ range n, ∑ u ∈ range n, (adj v u : ℤ) * (f v * 1) =
      ∑ v ∈ range n, ∑ u ∈ range n, (adj v u : ℤ) * (1 * f v) := by
    apply sum_congr rfl; intro v _; apply sum_congr rfl; intro u _; ring
  have h4 : ∑ v ∈ range n, ∑ u ∈ range n, (adj v u : ℤ) * (1 * f v) =
      ∑ v ∈ range n, ∑ u ∈ range n, (adj v u : ℤ) * (1 * f u) := by
    rw [hsym n adj hs, Finset.sum_comm]
  simp only [one_mul] at h ⊢
  rw [h]
  simp only [mul_one, one_mul] at h2 h3 h4
  linarith

theorem p1b (f g : ℕ → ℤ) : ∑ v ∈ range n, f v * lapl n adj g v =
    ∑ v ∈ range n, g v * lapl n adj f v := by
  rw [lap_split n adj hs, lap_split n adj hs, XY_sym n adj hs f g]
  congr 1
  apply sum_congr rfl; intro v _; apply sum_congr rfl; intro u _; ring

theorem p1c (f : ℕ → ℤ) : 2 * ∑ v ∈ range n, f v * lapl n adj f v =
    ∑ u ∈ range n, ∑ v ∈ range n, (adj u v : ℤ) * (f u - f v) * (f u - f v) := by
  rw [lap_split n adj hs]
  have e1 : ∑ u ∈ range n, ∑ v ∈ range n, (adj u v : ℤ) * (f u - f v) * (f u - f v) =
      ∑ u ∈ range n, ∑ v ∈ range n, (adj u v : ℤ) * (f u * f u) -
      2 * ∑ u ∈ range n, ∑ v ∈ range n, (adj u v : ℤ) * (f u * f v) +
      ∑ u ∈ range n, ∑ v ∈ range n, (adj u v : ℤ) * (f v * f v) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro u _
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; apply sum_congr rfl; intro v _; ring
  have e2 : ∑ u ∈ range n, ∑ v ∈ range n, (adj u v : ℤ) * (f v * f v) =
      ∑ u ∈ range n, ∑ v ∈ range n, (adj u v : ℤ) * (f u * f u) := by
    rw [hsym n adj hs, Finset.sum_comm]
  rw [e1, e2]; ring

theorem p1c' (f : ℕ → ℤ) : 0 ≤ ∑ u ∈ range n, ∑ v ∈ range n,
    (adj u v : ℤ) * (f u - f v) * (f u - f v) := by
  apply sum_nonneg; intro u _; apply sum_nonneg; intro v _
  rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)

theorem p1d (hc : ∀ u v, u < n → v < n → ∃ w : List ℕ, aW n adj u w v)
    (f : ℕ → ℤ) (hf : ∀ v, v < n → lapl n adj f v = 0) :
    ∀ u v, u < n → v < n → f u = f v := by
  have h0 : ∑ v ∈ range n, f v * lapl n adj f v = 0 := by
    apply sum_eq_zero; intro v hv; rw [hf v (mem_range.mp hv), mul_zero]
  have h1 := p1c n adj hs f
  rw [h0, mul_zero] at h1
  have hedge : ∀ u v, u < n → v < n → 0 < adj u v → f u = f v := by
    intro u v hu hv ha
    have hz := (sum_eq_zero_iff_of_nonneg (fun u _ => sum_nonneg (fun v _ => by
      rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg (adj u v)) (mul_self_nonneg _)))).mp
      h1.symm u (mem_range.mpr hu)
    have hz2 := (sum_eq_zero_iff_of_nonneg (fun v _ => by
      rw [mul_assoc]; exact mul_nonneg (Nat.cast_nonneg (adj u v)) (mul_self_nonneg _))).mp
      hz v (mem_range.mpr hv)
    rw [mul_assoc] at hz2
    rcases mul_eq_zero.mp hz2 with h | h
    · exact absurd h (by exact_mod_cast ha.ne')
    · have := mul_self_eq_zero.mp h; linarith
  intro u v hu hv
  obtain ⟨w, hw⟩ := hc u v hu hv
  clear hu hv
  induction w generalizing u with
  | nil => exact (hw.2 ▸ rfl)
  | cons x w ih =>
    rw [aW_cons] at hw
    rw [hedge u x hw.1 (aW_start n adj x v w hw.2.2) hw.2.1]
    exact ih x hw.2.2

end P1

theorem part1a : ∀ (n : ℕ) (adj : ℕ → ℕ → ℕ),
        (∀ u v, u < n → v < n → adj u v = adj v u) →
        (∀ f : ℕ → ℤ, sZ n (lapl n adj f) = 0) ∧
        (∀ f g : ℕ → ℤ,
          sZ n (fun v => f v * lapl n adj g v) =
            sZ n (fun v => g v * lapl n adj f v)) ∧
        (∀ f : ℕ → ℤ,
          2 * sZ n (fun v => f v * lapl n adj f v) =
            sZ n (fun u => sZ n (fun v =>
              (adj u v : ℤ) * (f u - f v) * (f u - f v))) ∧
          0 ≤ sZ n (fun v => f v * lapl n adj f v)) ∧
        ((∀ u v, u < n → v < n → ∃ w : List ℕ, aW n adj u w v) →
          ∀ f : ℕ → ℤ, (∀ v, v < n → lapl n adj f v = 0) →
            ∀ u v, u < n → v < n → f u = f v) := by
  intro n adj hs
  simp only [sZ_eq]
  refine ⟨p1a n adj hs, p1b n adj hs, fun f => ⟨p1c n adj hs f, ?_⟩, p1d n adj hs⟩
  have := p1c n adj hs f
  have := p1c' n adj hs f
  linarith

def aK (u v : ℕ) : ℕ := if u = v then 0 else 1

theorem part1K : ∀ n : ℕ, 2 ≤ n → ∀ D : ℕ → ℤ, sZ n D = 0 →
        ∃ f : ℕ → ℤ, ∀ v, v < n → lapl n aK f v = (n : ℤ) * D v := by
  intro n _ D hD
  refine ⟨D, fun v _ => ?_⟩
  rw [sZ_eq] at hD
  rw [lapl_eq]
  have : ∀ u ∈ range n, (aK v u : ℤ) * (D v - D u) = D v - D u := by
    intro u _; unfold aK; split_ifs with h
    · subst h; simp
    · simp
  rw [sum_congr rfl this, sum_sub_distrib, hD, sum_const, card_range]; simp

def aC (n u v : ℕ) : ℕ := if (u + 1) % n = v ∨ (v + 1) % n = u then 1 else 0

def sc (n v : ℕ) : ℕ := if v + 1 = n then 0 else v + 1
def pr (n v : ℕ) : ℕ := if v = 0 then n - 1 else v - 1

theorem mod_sc (n v : ℕ) (hv : v < n) : (v + 1) % n = sc n v := by
  unfold sc; split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem lapC (n : ℕ) (hn : 3 ≤ n) (f : ℕ → ℤ) (v : ℕ) (hv : v < n) :
    lapl n (aC n) f v = 2 * f v - f (sc n v) - f (pr n v) := by
  rw [lapl_eq]
  have hsc : sc n v < n := by unfold sc; split_ifs <;> omega
  have hpr : pr n v < n := by unfold pr; split_ifs <;> omega
  have hne : sc n v ≠ pr n v := by unfold sc pr; split_ifs <;> omega
  have key : ∀ u, u < n → aC n v u = if u = sc n v ∨ u = pr n v then 1 else 0 := by
    intro u hu
    unfold aC
    rw [mod_sc n v hv, mod_sc n u hu]
    have e : (sc n v = u ∨ sc n u = v) ↔ (u = sc n v ∨ u = pr n v) := by
      unfold sc pr; split_ifs <;> omega
    by_cases h1 : sc n v = u ∨ sc n u = v
    · rw [if_pos h1, if_pos (e.mp h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (e.mpr h))]
  rw [sum_eq_add_of_mem (sc n v) (pr n v) (mem_range.mpr hsc) (mem_range.mpr hpr) hne]
  · rw [key _ hsc, key _ hpr]; simp; ring
  · intro c hc hc2
    rw [key c (mem_range.mp hc), if_neg (by tauto)]; simp

theorem part1Ca (n : ℕ) (hn : 3 ≤ n) (f : ℕ → ℤ) :
    sZ n (fun i => (i : ℤ) * lapl n (aC n) f i) % (n : ℤ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sZ_eq]
  have hl : ∀ i ∈ range (m + 1), (i : ℤ) * lapl (m + 1) (aC (m + 1)) f i =
      2 * ((i : ℤ) * f i) - (i : ℤ) * f (sc (m + 1) i) - (i : ℤ) * f (pr (m + 1) i) := by
    intro i hi; rw [lapC _ hn f i (mem_range.mp hi)]; ring
  rw [sum_congr rfl hl, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
  have h2 : ∑ i ∈ range (m + 1), (i : ℤ) * f (sc (m + 1) i) =
      ∑ i ∈ range m, (i : ℤ) * f (i + 1) + m * f 0 := by
    rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl; intro i hi
      have : sc (m + 1) i = i + 1 := by unfold sc; have := mem_range.mp hi; split_ifs <;> omega
      rw [this]
    · simp [sc]
  have h3 : ∑ i ∈ range (m + 1), (i : ℤ) * f (pr (m + 1) i) =
      ∑ i ∈ range m, ((i : ℤ) + 1) * f i := by
    rw [sum_range_succ']
    simp [pr]
  have h4 : ∑ i ∈ range (m + 1), (i : ℤ) * f i = ∑ i ∈ range m, ((i : ℤ) + 1) * f (i + 1) := by
    rw [sum_range_succ']; simp
  have h5 : ∑ i ∈ range (m + 1), (i : ℤ) * f i = ∑ i ∈ range m, (i : ℤ) * f i + m * f m := by
    rw [sum_range_succ]
  have h6 : ∑ i ∈ range m, ((i : ℤ) + 1) * f (i + 1) - ∑ i ∈ range m, (i : ℤ) * f (i + 1) =
      ∑ i ∈ range m, f (i + 1) := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
  have h7 : ∑ i ∈ range m, ((i : ℤ) + 1) * f i - ∑ i ∈ range m, (i : ℤ) * f i =
      ∑ i ∈ range m, f i := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
  have h8 : ∑ i ∈ range m, f (i + 1) - ∑ i ∈ range m, f i = f m - f 0 := by
    rw [← sum_sub_distrib]; exact sum_range_sub f m
  rw [h2, h3]
  have : 2 * ∑ i ∈ range (m + 1), (i : ℤ) * f i - (∑ i ∈ range m, (i : ℤ) * f (i + 1) + m * f 0)
      - ∑ i ∈ range m, ((i : ℤ) + 1) * f i = ((m + 1 : ℕ) : ℤ) * (f m - f 0) := by
    push_cast
    linear_combination h4 + h5 + h6 - h7 + h8
  rw [this]; simp

theorem part1Cb (n : ℕ) (hn : 3 ≤ n) (D : ℕ → ℤ) (hD : sZ n D = 0)
    (hW : sZ n (fun i => (i : ℤ) * D i) % (n : ℤ) = 0) :
    ∃ f : ℕ → ℤ, ∀ v, v < n → lapl n (aC n) f v = D v := by
  rw [sZ_eq] at hD hW
  set W := ∑ i ∈ range n, (i : ℤ) * D i with hWdef
  set c : ℤ := -(W / n) with hc
  let T : ℕ → ℤ := fun m => ∑ j ∈ range m, D j
  let f : ℕ → ℤ := fun m => m * c - m * T m + ∑ j ∈ range m, (j : ℤ) * D j
  have hstep : ∀ m, f (m + 1) - f m = c - T (m + 1) := by
    intro m; simp only [f, T, sum_range_succ]; push_cast; ring
  have hTstep : ∀ m, T (m + 1) - T m = D m := by intro m; simp [T, sum_range_succ]
  have hf0 : f 0 = 0 := by simp [f]
  have hTn : T n = 0 := hD
  have hfn : f n = 0 := by
    show (n : ℤ) * c - n * T n + W = 0
    rw [hTn, hc]
    have : (n : ℤ) * (W / n) = W := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hW)
    linear_combination -this
  refine ⟨f, fun v hv => ?_⟩
  rw [lapC n hn f v hv]
  unfold sc pr
  by_cases h0 : v = 0
  · subst h0
    rw [if_neg (by omega), if_pos rfl]
    have a1 := hstep 0
    have a2 := hstep (n - 1)
    rw [show n - 1 + 1 = n by omega, hfn, hTn] at a2
    have a3 := hTstep 0
    simp only [zero_add] at a1 a3 ⊢
    have : T 0 = 0 := by simp [T]
    linear_combination -a1 + a2 + a3 + hf0 + this
  · rw [if_neg h0]
    obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
    have a1 := hstep (k + 1)
    have a2 := hstep k
    have a3 := hTstep (k + 1)
    simp only [Nat.add_sub_cancel]
    split_ifs with h1
    · rw [h1, hfn] at a1
      rw [h1] at a3
      rw [hf0]
      linear_combination -a1 + a2 + a3
    · linear_combination -a1 + a2 + a3

theorem part1Cc (n : ℕ) (hn : 3 ≤ n) (r : ℕ) (hr : r < n) :
    ∃ D : ℕ → ℤ, sZ n D = 0 ∧ sZ n (fun i => (i : ℤ) * D i) % (n : ℤ) = (r : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  refine ⟨fun i => if i = 1 then (r : ℤ) else if i = 0 then -(r : ℤ) else 0, ?_, ?_⟩
  · rw [sZ_eq, sum_range_succ', sum_range_succ']
    rw [sum_eq_zero (fun i _ => by simp)]; simp
  · rw [sZ_eq, sum_range_succ', sum_range_succ']
    rw [sum_eq_zero (fun i _ => by simp)]; simp
    exact Int.emod_eq_of_lt (by positivity) (by omega)

section P2
variable {H : Type} [Group H]

def gA (g : ℕ → H) (A : ℕ → ℕ → H) (u v : ℕ) : H := g u * (A u v * (g v)⁻¹)

theorem gA_one_iff (g : ℕ → H) (A : ℕ → ℕ → H) (u v : ℕ) :
    gA g A u v = 1 ↔ g u = g v * (A u v)⁻¹ := by
  unfold gA
  constructor
  · intro h; rw [mul_eq_one_iff_eq_inv] at h; rw [h]; group
  · intro h; rw [h]; group

theorem depth_ind (n r : ℕ) (parent depth : ℕ → ℕ)
    (hpd : ∀ v, v < n → v ≠ r → parent v < n ∧ depth (parent v) < depth v)
    (P : ℕ → Prop) (hr : P r) (hstep : ∀ v, v < n → v ≠ r → P (parent v) → P v) :
    ∀ v, v < n → P v := by
  have : ∀ d v, depth v ≤ d → v < n → P v := by
    intro d
    induction d with
    | zero =>
      intro v hd hv
      by_cases h : v = r
      · exact h ▸ hr
      · have := hpd v hv h; omega
    | succ d ih =>
      intro v hd hv
      by_cases h : v = r
      · exact h ▸ hr
      · have := hpd v hv h
        exact hstep v hv h (ih _ (by omega) this.1)
  exact fun v hv => this _ v le_rfl hv

def gk (n r : ℕ) (parent : ℕ → ℕ) (A : ℕ → ℕ → H) : ℕ → ℕ → H
  | 0, _ => 1
  | k + 1, v => if v = r ∨ ¬ v < n then 1 else gk n r parent A k (parent v) * (A v (parent v))⁻¹

theorem gk_stab (n r : ℕ) (parent depth : ℕ → ℕ)
    (hpd : ∀ v, v < n → v ≠ r → parent v < n ∧ depth (parent v) < depth v)
    (A : ℕ → ℕ → H) :
    ∀ d v, depth v ≤ d → ∀ k j, d < k → d < j → gk n r parent A k v = gk n r parent A j v := by
  intro d
  induction d with
  | zero =>
    intro v hd k j hk hj
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [gk]
    by_cases h : v = r ∨ ¬ v < n
    · rw [if_pos h, if_pos h]
    · push Not at h
      have := hpd v h.2 h.1; omega
  | succ d ih =>
    intro v hd k j hk hj
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [gk]
    by_cases h : v = r ∨ ¬ v < n
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      push Not at h
      have := hpd v h.2 h.1
      rw [ih (parent v) (by omega) k j (by omega) (by omega)]

theorem part2G (H : Type) [Group H] :
      (∀ (A : ℕ → ℕ → H) (u v : ℕ), gA (fun _ => 1) A u v = A u v) ∧
      (∀ (g1 g2 : ℕ → H) (A : ℕ → ℕ → H) (u v : ℕ),
        gA (fun w => g1 w * g2 w) A u v = gA g1 (gA g2 A) u v) ∧
      (∀ (n : ℕ) (g : ℕ → H) (A : ℕ → ℕ → H),
        (∀ u v, u < n → v < n → A v u = (A u v)⁻¹) →
        (∀ u v, u < n → v < n → gA g A v u = (gA g A u v)⁻¹)) ∧
      (∀ (n r : ℕ) (parent depth : ℕ → ℕ),
        (∀ v, v < n → v ≠ r → parent v < n ∧ depth (parent v) < depth v) →
        (∀ A : ℕ → ℕ → H,
          ∃ g : ℕ → H, g r = 1 ∧
            (∀ v, v < n → v ≠ r → gA g A v (parent v) = 1) ∧
            (∀ g' : ℕ → H, g' r = 1 →
              (∀ v, v < n → v ≠ r → gA g' A v (parent v) = 1) →
              ∀ v, v < n → g' v = g v)) ∧
        (∀ A1 A2 : ℕ → ℕ → H,
          (∀ v, v < n → v ≠ r → A1 v (parent v) = 1) →
          (∀ v, v < n → v ≠ r → A2 v (parent v) = 1) →
          ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gA g A1 u v = A2 u v) ↔
           (∃ h : H, ∀ u v, u < n → v < n → A2 u v = h * (A1 u v * h⁻¹)))) ∧
        ((∀ x y : H, x * y = y * x) →
          ∀ A1 A2 : ℕ → ℕ → H,
            (∀ v, v < n → v ≠ r → A1 v (parent v) = 1) →
            (∀ v, v < n → v ≠ r → A2 v (parent v) = 1) →
            ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gA g A1 u v = A2 u v) ↔
             (∀ u v, u < n → v < n → A1 u v = A2 u v)))) := by
  refine ⟨fun A u v => by simp [gA], fun g1 g2 A u v => by simp only [gA]; group, ?_, ?_⟩
  · intro n g A hA u v hu hv
    simp only [gA]; rw [hA u v hu hv]; group
  · intro n r parent depth hpd
    -- equivalence direction shared
    have conj : ∀ A1 A2 : ℕ → ℕ → H,
        (∀ v, v < n → v ≠ r → A1 v (parent v) = 1) →
        (∀ v, v < n → v ≠ r → A2 v (parent v) = 1) →
        ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gA g A1 u v = A2 u v) ↔
         (∃ h : H, ∀ u v, u < n → v < n → A2 u v = h * (A1 u v * h⁻¹))) := by
      intro A1 A2 h1 h2
      constructor
      · rintro ⟨g, hg⟩
        have hc : ∀ v, v < n → g v = g r := by
          apply depth_ind n r parent depth hpd (fun v => g v = g r) rfl
          intro v hv hvr ih
          have hp := (hpd v hv hvr).1
          have e := hg v (parent v) hv hp
          rw [h2 v hv hvr, gA_one_iff, h1 v hv hvr] at e
          rw [e, ih]; group
        refine ⟨g r, fun u v hu hv => ?_⟩
        rw [← hg u v hu hv]; simp only [gA]; rw [hc u hu, hc v hv]
      · rintro ⟨h, hh⟩
        exact ⟨fun _ => h, fun u v hu hv => by rw [hh u v hu hv]; rfl⟩
    refine ⟨?_, conj, ?_⟩
    · intro A
      let g : ℕ → H := fun v => gk n r parent A (depth v + 1) v
      have hgr : g r = 1 := by simp [g, gk]
      have hgv : ∀ v, v < n → v ≠ r → g v = g (parent v) * (A v (parent v))⁻¹ := by
        intro v hv hvr
        have hp := hpd v hv hvr
        have step : gk n r parent A (depth v + 1) v =
            gk n r parent A (depth v) (parent v) * (A v (parent v))⁻¹ := by
          simp only [gk]; rw [if_neg (by tauto)]
        show gk n r parent A (depth v + 1) v = _
        rw [step, gk_stab n r parent depth hpd A (depth (parent v)) (parent v) le_rfl (depth v)
          (depth (parent v) + 1) hp.2 (by omega)]
      refine ⟨g, hgr, fun v hv hvr => (gA_one_iff _ _ _ _).mpr (hgv v hv hvr), ?_⟩
      intro g' hg'r hg' v hv
      apply depth_ind n r parent depth hpd (fun v => g' v = g v) (by rw [hg'r, hgr]) _ v hv
      intro v hv hvr ih
      rw [(gA_one_iff _ _ _ _).mp (hg' v hv hvr), hgv v hv hvr, ih]
    · intro hcomm A1 A2 h1 h2
      rw [conj A1 A2 h1 h2]
      constructor
      · rintro ⟨h, hh⟩ u v hu hv
        rw [hh u v hu hv, hcomm, mul_assoc, inv_mul_cancel, mul_one]
      · intro hh
        exact ⟨1, fun u v hu hv => by rw [← hh u v hu hv]; simp⟩

end P2

theorem part2 : ∀ (H : Type) (one : H) (mul : H → H → H) (inv : H → H),
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) →
      (∀ x, mul one x = x) →
      (∀ x, mul x one = x) →
      (∀ x, mul (inv x) x = one) →
      (∀ x, mul x (inv x) = one) →
      let gaugeAct : (ℕ → H) → (ℕ → ℕ → H) → (ℕ → ℕ → H) :=
        fun g A u v => mul (g u) (mul (A u v) (inv (g v)))
      (∀ (A : ℕ → ℕ → H) (u v : ℕ), gaugeAct (fun _ => one) A u v = A u v) ∧
      (∀ (g1 g2 : ℕ → H) (A : ℕ → ℕ → H) (u v : ℕ),
        gaugeAct (fun w => mul (g1 w) (g2 w)) A u v =
          gaugeAct g1 (gaugeAct g2 A) u v) ∧
      (∀ (n : ℕ) (g : ℕ → H) (A : ℕ → ℕ → H),
        (∀ u v, u < n → v < n → A v u = inv (A u v)) →
        (∀ u v, u < n → v < n → gaugeAct g A v u = inv (gaugeAct g A u v))) ∧
      (∀ (n r : ℕ) (parent depth : ℕ → ℕ),
        (∀ v, v < n → v ≠ r → parent v < n ∧ depth (parent v) < depth v) →
        (∀ A : ℕ → ℕ → H,
          ∃ g : ℕ → H, g r = one ∧
            (∀ v, v < n → v ≠ r → gaugeAct g A v (parent v) = one) ∧
            (∀ g' : ℕ → H, g' r = one →
              (∀ v, v < n → v ≠ r → gaugeAct g' A v (parent v) = one) →
              ∀ v, v < n → g' v = g v)) ∧
        (∀ A1 A2 : ℕ → ℕ → H,
          (∀ v, v < n → v ≠ r → A1 v (parent v) = one) →
          (∀ v, v < n → v ≠ r → A2 v (parent v) = one) →
          ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gaugeAct g A1 u v = A2 u v) ↔
           (∃ h : H, ∀ u v, u < n → v < n → A2 u v = mul h (mul (A1 u v) (inv h))))) ∧
        ((∀ x y, mul x y = mul y x) →
          ∀ A1 A2 : ℕ → ℕ → H,
            (∀ v, v < n → v ≠ r → A1 v (parent v) = one) →
            (∀ v, v < n → v ≠ r → A2 v (parent v) = one) →
            ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gaugeAct g A1 u v = A2 u v) ↔
             (∀ u v, u < n → v < n → A1 u v = A2 u v)))) := by
  intro H one mul inv h1 h2 _ h4 _
  letI : Mul H := ⟨mul⟩
  letI : One H := ⟨one⟩
  letI : Inv H := ⟨inv⟩
  letI : Group H := Group.ofLeftAxioms h1 h2 h4
  exact part2G H

abbrev Q4 := ℚ × ℚ × ℚ × ℚ

def mm (A B : Q4) : Q4 :=
  (A.1 * B.1 + A.2.1 * B.2.2.1,
   A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
   A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

def mO : Q4 := (1, 0, 0, 1)
def mD (A : Q4) : ℚ := A.1 * A.2.2.2 - A.2.1 * A.2.2.1
def mT (A : Q4) : ℚ := A.1 + A.2.2.2

theorem mm_assoc (A B C : Q4) : mm (mm A B) C = mm A (mm B C) := by
  obtain ⟨a, b, c, d⟩ := A
  obtain ⟨e, f, g, h⟩ := B
  obtain ⟨i, j, k, l⟩ := C
  simp only [mm, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩

theorem mm_one_left (A : Q4) : mm mO A = A := by
  obtain ⟨a, b, c, d⟩ := A
  simp [mm, mO]

theorem mm_one_right (A : Q4) : mm A mO = A := by
  obtain ⟨a, b, c, d⟩ := A
  simp [mm, mO]

theorem mD_mm (A B : Q4) : mD (mm A B) = mD A * mD B := by
  obtain ⟨a, b, c, d⟩ := A
  obtain ⟨e, f, g, h⟩ := B
  simp only [mD, mm]; ring

theorem mT_comm (A B : Q4) : mT (mm A B) = mT (mm B A) := by
  obtain ⟨a, b, c, d⟩ := A
  obtain ⟨e, f, g, h⟩ := B
  simp only [mT, mm]; ring

def hol (A : ℕ → ℕ → Q4) (u : ℕ) (w : List ℕ) : Q4 :=
  List.rec (motive := fun _ => ℕ → Q4) (fun _ => mO)
    (fun v _ ih cur => mm (A cur v) (ih v)) w u

theorem hol_cons (A : ℕ → ℕ → Q4) (u v : ℕ) (w : List ℕ) :
    hol A u (v :: w) = mm (A u v) (hol A v w) := rfl

theorem hol_nil (A : ℕ → ℕ → Q4) (u : ℕ) : hol A u [] = mO := rfl

theorem hol_conj (n : ℕ) (A : ℕ → ℕ → Q4) (g ginv : ℕ → Q4)
    (hgi : ∀ v, v < n → mm (ginv v) (g v) = mO) (e : ℕ) :
    ∀ (mid : List ℕ) (u : ℕ), (∀ v, v ∈ mid → v < n) →
      hol (fun u v => mm (g u) (mm (A u v) (ginv v))) u (mid ++ [e]) =
        mm (g u) (mm (hol A u (mid ++ [e])) (ginv e)) := by
  intro mid
  induction mid with
  | nil => intro u _; simp only [List.nil_append, hol_cons, hol_nil, mm_one_right]
  | cons x mid ih =>
    intro u hm
    simp only [List.cons_append, hol_cons]
    rw [ih x (fun v hv => hm v (List.mem_cons_of_mem _ hv))]
    simp only [mm_assoc]
    rw [← mm_assoc (ginv x) (g x), hgi x (hm x List.mem_cons_self), mm_one_left]

theorem part3 : ∀ (n : ℕ) (A : ℕ → ℕ → Q4) (g ginv : ℕ → Q4),
      (∀ u v, u < n → v < n → mm (A u v) (A v u) = mO) →
      (∀ v, v < n → mm (g v) (ginv v) = mO ∧ mm (ginv v) (g v) = mO) →
      let A' : ℕ → ℕ → Q4 := fun u v => mm (g u) (mm (A u v) (ginv v))
      (∀ u v, u < n → v < n →
        mm (A' u v) (A' v u) = mO ∧
        mD (A' u v) = mD (g u) * mD (A u v) * mD (ginv v) ∧
        mD (g v) * mD (ginv v) = 1) ∧
      (∀ (u0 : ℕ) (mid : List ℕ),
        u0 < n → (∀ v, v ∈ mid → v < n) →
        hol A' u0 (mid ++ [u0]) = mm (g u0) (mm (hol A u0 (mid ++ [u0])) (ginv u0)) ∧
        mT (hol A' u0 (mid ++ [u0])) = mT (hol A u0 (mid ++ [u0]))) := by
  intro n A g ginv hA hg A'
  refine ⟨fun u v hu hv => ⟨?_, ?_, ?_⟩, fun u0 mid hu0 hmid => ?_⟩
  · simp only [A', mm_assoc]
    rw [← mm_assoc (ginv v) (g v), (hg v hv).2, mm_one_left, ← mm_assoc (A u v), hA u v hu hv,
      mm_one_left, (hg u hu).1]
  · simp only [A', mD_mm]; ring
  · rw [← mD_mm, (hg v hv).1]; simp [mD, mO]
  · have h := hol_conj n A g ginv (fun v hv => (hg v hv).2) u0 mid u0 hmid
    refine ⟨h, ?_⟩
    simp only [A']
    rw [h, mT_comm, mm_assoc, (hg u0 hu0).2, mm_one_right]

abbrev admT (k a b c : ℕ) : Prop :=
  a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k ∧ (a + b + c) % 2 = 0

theorem part4a (k a b c : ℕ) :
    admT k a b c ↔ ∃ x y z : ℕ, x + y + z ≤ k ∧ a = y + z ∧ b = x + z ∧ c = x + y := by
  unfold admT
  constructor
  · intro h
    exact ⟨(b + c - a) / 2, (a + c - b) / 2, (a + b - c) / 2, by omega, by omega, by omega,
      by omega⟩
  · rintro ⟨x, y, z, h1, rfl, rfl, rfl⟩
    omega

theorem tri_sum (m : ℕ) : ∑ j ∈ range (m + 1), (j + 1) = Nat.choose (m + 2) 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ (m + 2) 1, Nat.choose_one_right]; ring

theorem tet_sum (k : ℕ) : ∑ j ∈ range (k + 1), Nat.choose (j + 2) 2 = Nat.choose (k + 3) 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ (k + 3) 2]; ring

theorem inner_z (k s : ℕ) :
    ∑ z ∈ range (k + 1), (if s + z ≤ k then 1 else 0) = if s ≤ k then k - s + 1 else 0 := by
  rw [Finset.sum_boole]
  split_ifs with h
  · have : (range (k + 1)).filter (fun z => s + z ≤ k) = range (k - s + 1) := by
      ext z; simp; omega
    simp [this]
  · have : (range (k + 1)).filter (fun z => s + z ≤ k) = ∅ := by
      ext z; simp; omega
    simp [this]

theorem mid_y (k x : ℕ) (hx : x ≤ k) :
    ∑ y ∈ range (k + 1), (if x + y ≤ k then k - (x + y) + 1 else 0) =
      Nat.choose (k - x + 2) 2 := by
  have hsplit : range (k + 1) = range (k - x + 1) ∪ (Ico (k - x + 1) (k + 1)) := by
    ext y; simp; omega
  rw [hsplit, sum_union (by
    rw [disjoint_left]; intro a ha hb; simp at ha hb; omega)]
  rw [sum_eq_zero (s := Ico _ _) (fun y hy => by simp at hy; rw [if_neg (by omega)]), add_zero]
  rw [← tri_sum (k - x), ← sum_range_reflect]
  apply sum_congr rfl; intro y hy; simp at hy
  rw [if_pos (by omega)]; omega

theorem count_xyz (k : ℕ) :
    ∑ x ∈ range (k + 1), ∑ y ∈ range (k + 1), ∑ z ∈ range (k + 1),
      (if x + y + z ≤ k then 1 else 0) = Nat.choose (k + 3) 3 := by
  have e1 : ∀ x ∈ range (k + 1), ∑ y ∈ range (k + 1), ∑ z ∈ range (k + 1),
      (if x + y + z ≤ k then 1 else 0) = Nat.choose (k - x + 2) 2 := by
    intro x hx
    rw [← mid_y k x (by simp at hx; omega)]
    apply sum_congr rfl; intro y _
    rw [inner_z k (x + y)]
  rw [sum_congr rfl e1, ← tet_sum k, ← sum_range_reflect]
  apply sum_congr rfl; intro x hx; simp at hx
  congr 1; omega

theorem part4b (k : ℕ) : sN (k + 1) (fun a => sN (k + 1) (fun b => sN (k + 1) (fun c =>
    if admT k a b c then 1 else 0))) = Nat.choose (k + 3) 3 := by
  simp only [sN_eq]
  rw [← count_xyz k]
  have hL : ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1), ∑ c ∈ range (k + 1),
      (if admT k a b c then 1 else 0) = ((range (k + 1) ×ˢ range (k + 1) ×ˢ range (k + 1)).filter
        (fun p : ℕ × ℕ × ℕ => admT k p.1 p.2.1 p.2.2)).card := by
    simp only [card_filter, sum_product]
  have hR : ∑ x ∈ range (k + 1), ∑ y ∈ range (k + 1), ∑ z ∈ range (k + 1),
      (if x + y + z ≤ k then 1 else 0) = ((range (k + 1) ×ˢ range (k + 1) ×ˢ range (k + 1)).filter
        (fun p : ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2 ≤ k)).card := by
    simp only [card_filter, sum_product]
  rw [hL, hR]
  apply Finset.card_nbij' (fun p => ((p.2.1 + p.2.2 - p.1) / 2, (p.1 + p.2.2 - p.2.1) / 2,
      (p.1 + p.2.1 - p.2.2) / 2))
    (fun p => (p.2.1 + p.2.2, p.1 + p.2.2, p.1 + p.2.1))
  · intro p hp
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at hp ⊢
    omega
  · intro p hp
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at hp ⊢
    omega
  · intro p hp
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at hp
    obtain ⟨a, b, c⟩ := p
    simp only [Prod.mk.injEq] at hp ⊢
    omega
  · intro p hp
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at hp
    obtain ⟨a, b, c⟩ := p
    simp only [Prod.mk.injEq]
    omega

end OMA.X484596

open OMA.X484596 in
theorem OMA.solution : type_of% @OMA.S_mo_484596.main := by
  intro sumZ sumN lap adjWalk adjKn adjCn mat2Mul mat2One mat2Det mat2Tr hol2 admissibleTheta
  exact ⟨⟨part1a, part1K, fun n hn => ⟨part1Ca n hn, part1Cb n hn, part1Cc n hn⟩⟩, part2, part3,
    ⟨fun k a b c => part4a k a b c, part4b⟩⟩

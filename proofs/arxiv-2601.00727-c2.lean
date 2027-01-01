import OMAStatements.S_arxiv_2601_00727_c2
import Mathlib

namespace DragonAux
open OMA.S_arxiv_2601_00727_c2

/-! ### Integer polynomials in `y` as lists -/

def ladd : List ℤ → List ℤ → List ℤ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: ladd l m
def lsm (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: l => (k * a) :: lsm k l
def lmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => ladd (lsm a m) (0 :: lmul l m)
def lconj : List ℤ → List ℤ
  | [] => []
  | a :: l => a :: lsm (-1) (lconj l)
def evens : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: evens l
def odds : List ℤ → List ℤ
  | [] => []
  | [_] => []
  | _ :: b :: l => b :: odds l

def ev (y : ℂ) : List ℤ → ℂ
  | [] => 0
  | a :: l => a + y * ev y l
def evr (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: l => a + t * evr t l

lemma ev_add (y : ℂ) : ∀ l m, ev y (ladd l m) = ev y l + ev y m
  | [], m => by simp [ladd, ev]
  | a :: l, [] => by simp [ladd, ev]
  | a :: l, b :: m => by simp only [ladd, ev, ev_add y l m]; push_cast; ring
lemma ev_sm (y : ℂ) (k : ℤ) : ∀ l, ev y (lsm k l) = k * ev y l
  | [] => by simp [lsm, ev]
  | a :: l => by simp only [lsm, ev, ev_sm y k l]; push_cast; ring
lemma ev_mul (y : ℂ) : ∀ l m, ev y (lmul l m) = ev y l * ev y m
  | [], m => by simp [lmul, ev]
  | a :: l, m => by simp only [lmul, ev, ev_add, ev_sm, ev_mul y l m]; push_cast; ring
lemma ev_conj (y : ℂ) : ∀ l, ev y (lconj l) = ev (-y) l
  | [] => by simp [lconj, ev]
  | a :: l => by simp only [lconj, ev, ev_sm, ev_conj y l]; push_cast; ring
lemma star_ev (x : ℝ) : ∀ l, (starRingEnd ℂ) (ev (x * Complex.I) l) = ev (-(x * Complex.I)) l
  | [] => by simp [ev]
  | a :: l => by simp [ev, star_ev x l]
lemma ev_split (x : ℝ) : ∀ l, ev (x * Complex.I) l =
    (evr (-(x ^ 2)) (evens l) : ℂ) + ((x * evr (-(x ^ 2)) (odds l) : ℝ) : ℂ) * Complex.I
  | [] => by simp [ev, evens, odds, evr]
  | [a] => by simp [ev, evens, odds, evr]
  | a :: b :: l => by
      simp only [ev, evens, odds, evr, ev_split x l]
      push_cast
      linear_combination (x ^ 2 * (evr (-(x ^ 2)) (evens l) : ℂ)
        + x ^ 2 * (x * evr (-(x ^ 2)) (odds l)) * Complex.I) * Complex.I_sq
lemma normSq_ev (x : ℝ) (l : List ℤ) : Complex.normSq (ev (x * Complex.I) l) =
    evr (-(x ^ 2)) (evens l) ^ 2 + x ^ 2 * evr (-(x ^ 2)) (odds l) ^ 2 := by
  rw [ev_split, Complex.normSq_add_mul_I]; ring
lemma im_ev (x : ℝ) (l : List ℤ) : (ev (x * Complex.I) l).im = x * evr (-(x ^ 2)) (odds l) := by
  rw [ev_split]; simp

/-! ### Interval evaluation -/

def M : ℤ := 1099511627776
def Q : ℤ := 1000000

def rng (s0 s1 : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0, 0)
  | c :: l =>
    let r := rng s0 s1 l
    (c * M - ((if 0 ≤ r.2 then r.2 * s1 else r.2 * s0) / Q + 1),
     c * M - (if 0 ≤ r.1 then r.1 * s0 else r.1 * s1) / Q)

def mig (r : ℤ × ℤ) : ℤ := if 0 < r.1 then r.1 else if r.2 < 0 then -r.2 else 0
def mag (r : ℤ × ℤ) : ℤ := max (-r.1) r.2

lemma div_le' (a : ℤ) : ((a / Q : ℤ) : ℝ) ≤ a / 1000000 := by
  rw [le_div_iff₀ (by norm_num)]
  have := Int.ediv_mul_le a (show Q ≠ 0 by decide)
  have h2 : a / Q * 1000000 ≤ a := this
  exact_mod_cast h2
lemma le_div' (a : ℤ) : (a : ℝ) / 1000000 ≤ ((a / Q + 1 : ℤ) : ℝ) := by
  rw [div_le_iff₀ (by norm_num)]
  have := (Int.lt_ediv_add_one_mul_self a (show (0 : ℤ) < Q by decide)).le
  have h2 : a ≤ (a / Q + 1) * 1000000 := this
  exact_mod_cast h2

lemma rng_spec {s0 s1 : ℤ} {s : ℝ} (h0 : (0 : ℝ) ≤ s0) (h1 : (s0 : ℝ) / 1000000 ≤ s) (h2 : s ≤ s1 / 1000000) :
    ∀ l, ((rng s0 s1 l).1 : ℝ) ≤ 1099511627776 * evr (-s) l ∧
      1099511627776 * evr (-s) l ≤ ((rng s0 s1 l).2 : ℝ)
  | [] => by simp [rng, evr]
  | c :: l => by
      obtain ⟨a, b⟩ := rng_spec h0 h1 h2 l
      have hs : 0 ≤ s := le_trans (by positivity) h1
      rw [div_le_iff₀ (by norm_num)] at h1
      rw [le_div_iff₀ (by norm_num)] at h2
      set lo := (rng s0 s1 l).1
      set hi := (rng s0 s1 l).2
      set v := 1099511627776 * evr (-s) l with hv
      have key : 1099511627776 * evr (-s) (c :: l) = c * 1099511627776 - s * v := by
        simp only [evr, hv]; ring
      have hM : ((M : ℤ) : ℝ) = 1099511627776 := by norm_num [M]
      rw [key]
      have e1 : (rng s0 s1 (c :: l)).1 = c * M - ((if 0 ≤ hi then hi * s1 else hi * s0) / Q + 1) := rfl
      have e2 : (rng s0 s1 (c :: l)).2 = c * M - (if 0 ≤ lo then lo * s0 else lo * s1) / Q := rfl
      rw [e1, e2]
      constructor
      · have := le_div' (if 0 ≤ hi then hi * s1 else hi * s0)
        have h3 : s * v ≤ ((if 0 ≤ hi then hi * s1 else hi * s0 : ℤ) : ℝ) / 1000000 := by
          rw [le_div_iff₀ (by norm_num)]
          split_ifs with h
          · have h' : (0 : ℝ) ≤ hi := by exact_mod_cast h
            push_cast; nlinarith
          · have h' : (hi : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
            push_cast; nlinarith
        rw [Int.cast_sub, Int.cast_mul, hM]; linarith
      · have := div_le' (if 0 ≤ lo then lo * s0 else lo * s1)
        have h3 : ((if 0 ≤ lo then lo * s0 else lo * s1 : ℤ) : ℝ) / 1000000 ≤ s * v := by
          rw [div_le_iff₀ (by norm_num)]
          split_ifs with h
          · have h' : (0 : ℝ) ≤ lo := by exact_mod_cast h
            push_cast; nlinarith
          · have h' : (lo : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h).le
            push_cast; nlinarith
        rw [Int.cast_sub, Int.cast_mul, hM]; linarith

lemma mig_nonneg (r : ℤ × ℤ) : 0 ≤ mig r := by unfold mig; split_ifs <;> omega
lemma mig_le {r : ℤ × ℤ} {v : ℝ} (h1 : (r.1 : ℝ) ≤ v) (h2 : v ≤ r.2) : (mig r : ℝ) ≤ |v| := by
  unfold mig; split_ifs with a b
  · exact h1.trans (le_abs_self v)
  · push_cast; exact (neg_le_neg h2).trans (neg_le_abs v)
  · simp
lemma le_mag {r : ℤ × ℤ} {v : ℝ} (h1 : (r.1 : ℝ) ≤ v) (h2 : v ≤ r.2) : |v| ≤ (mag r : ℝ) := by
  unfold mag; push_cast
  exact abs_le'.2 ⟨h2.trans (le_max_right _ _), (neg_le_neg h1).trans (le_max_left _ _)⟩

/-! ### The search -/

def sg (p : Bool) : ℤ := if p then 1 else -1
/-- multiply by `1 + k y` -/
def um (k : ℤ) (E : List ℤ) : List ℤ := ladd E (0 :: lsm k E)

/-- lower bound (times `M² Q`) for the squared modulus -/
def nlow (s0 s1 : ℤ) (D : List ℤ) : ℤ :=
  let a := mig (rng s0 s1 (evens D))
  let b := mig (rng s0 s1 (odds D))
  a * a * Q + b * b * s0

def crossOK (s0 s1 : ℤ) (D E F : List ℤ) : Bool :=
  decide (mag (rng s0 s1 (odds (lmul (lconj F) E))) < mig (rng s0 s1 (odds (lmul (lconj F) D))))

def check (s0 s1 ρ : ℤ) : ℕ → ℕ → List ℤ → List ℤ → List ℤ → Bool → Bool → Bool
  | 0, _, _, _, _, _, _ => false
  | f + 1, m, D, E, F, p, q =>
    let N := nlow s0 s1 D * Q ^ m
    let L := 4 * (Q + s1) ^ m * (M * M * Q)
    decide (ρ * ρ * L < (Q - ρ) * (Q - ρ) * N) ||
    ((decide (L < N) || (decide (0 < s0) && (crossOK s0 s1 D E F || crossOK s0 s1 D F E))) &&
      (let D2 := lsm 2 D
       let e1 := um (sg p) E
       let e2 := um (-sg p) E
       let f1 := um (sg q) F
       let f2 := um (-sg q) F
       check s0 s1 ρ f (m + 1) (ladd (ladd D2 (lsm (-1) e2)) f2) e1 f1 false false &&
       check s0 s1 ρ f (m + 1) (ladd (ladd D2 (lsm (-1) e2)) (lsm (-1) f1)) e1 f2 false true &&
       check s0 s1 ρ f (m + 1) (ladd (ladd D2 e1) f2) e2 f1 true false &&
       check s0 s1 ρ f (m + 1) (ladd (ladd D2 e1) (lsm (-1) f1)) e2 f2 true true))

/-- the three non-adjacent pairs among the halves of two adjacent edges -/
def root (s0 s1 ρ : ℤ) (p t : Bool) : Bool :=
  let D2 : List ℤ := [-4]
  let E : List ℤ := [1, sg t]
  let F : List ℤ := [1, -sg t]
  let q := !p
  let e1 := um (sg p) E
  let e2 := um (-sg p) E
  let f1 := um (sg q) F
  let f2 := um (-sg q) F
  check s0 s1 ρ 40 2 (ladd (ladd D2 (lsm (-1) e2)) f2) e1 f1 false false &&
  check s0 s1 ρ 40 2 (ladd (ladd D2 (lsm (-1) e2)) (lsm (-1) f1)) e1 f2 false true &&
  check s0 s1 ρ 40 2 (ladd (ladd D2 e1) (lsm (-1) f1)) e2 f2 true true

def allRoots (s0 s1 ρ : ℤ) : Bool :=
  root s0 s1 ρ false false && root s0 s1 ρ false true && root s0 s1 ρ true false && root s0 s1 ρ true true

lemma run1 : allRoots 0 532763 619041 = true := by decide +kernel
lemma run2 : allRoots 532763 810901 672849 = true := by decide +kernel

/-! ### Geometry of the polygons -/

noncomputable def hh (α : ℝ) : ℝ := Real.tan ((Real.pi - α) / 2)
noncomputable def yy (α : ℝ) : ℂ := (hh α : ℂ) * Complex.I
noncomputable def EE (α : ℝ) (N i : ℕ) : ℂ := vertex α N (i + 1) - vertex α N i
noncomputable def SS (α : ℝ) (N i : ℕ) : ℂ := vertex α N (i + 1) + vertex α N i
def od (i : ℕ) : Bool := decide (i % 2 = 1)

lemma ev_um (y : ℂ) (k : ℤ) (E : List ℤ) : ev y (um k E) = (1 + k * y) * ev y E := by
  simp only [um, ev_add, ev, ev_sm]; push_cast; ring

lemma sg_cast (p : Bool) : ((sg p : ℤ) : ℂ) = if p then 1 else -1 := by cases p <;> simp [sg]

lemma v_even (α : ℝ) (N i : ℕ) : vertex α (N + 1) (2 * i) = vertex α N i := by
  simp [vertex]
lemma v_odd (α : ℝ) (N i : ℕ) : vertex α (N + 1) (2 * i + 1) =
    vertex α N i + EE α N i * (1 + (sg (od i) : ℂ) * yy α) / 2 := by
  have h1 : ¬ Even (2 * i + 1) := by simp
  have h2 : (2 * i + 1) / 2 = i := by omega
  have h3 : (sg (od i) : ℂ) = if Even i then -1 else 1 := by
    rw [sg_cast]; unfold od
    by_cases h : Even i
    · have := Nat.even_iff.1 h; simp [h, this]
    · have := Nat.not_even_iff.1 h; simp [h, this]
  simp only [vertex, h1, if_false, h2, apex, h3, EE, yy, hh]
  split_ifs <;> · push_cast; ring

lemma E_even (α : ℝ) (N i : ℕ) : EE α (N + 1) (2 * i) = EE α N i * (1 + (sg (od i) : ℂ) * yy α) / 2 := by
  rw [EE, v_odd, v_even]; ring
lemma E_odd (α : ℝ) (N i : ℕ) :
    EE α (N + 1) (2 * i + 1) = EE α N i * (1 - (sg (od i) : ℂ) * yy α) / 2 := by
  rw [EE, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, v_odd, v_even]
  rw [show vertex α N (i + 1) = vertex α N i + EE α N i by rw [EE]; ring]; ring
lemma S_even (α : ℝ) (N i : ℕ) : SS α (N + 1) (2 * i) = SS α N i - EE α (N + 1) (2 * i + 1) := by
  rw [E_odd, SS, v_odd, v_even, SS]
  rw [show vertex α N (i + 1) = vertex α N i + EE α N i by rw [EE]; ring]; ring
lemma S_odd (α : ℝ) (N i : ℕ) : SS α (N + 1) (2 * i + 1) = SS α N i + EE α (N + 1) (2 * i) := by
  rw [E_even, SS, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, v_odd, v_even, SS]; ring

lemma normSq_one (α : ℝ) (k : ℤ) (hk : k = 1 ∨ k = -1) : Complex.normSq (1 + k * yy α) = 1 + hh α ^ 2 := by
  have : (1 + k * yy α : ℂ) = ((1 : ℝ) : ℂ) + ((k * hh α : ℝ) : ℂ) * Complex.I := by
    simp [yy]; ring
  rw [this, Complex.normSq_add_mul_I]; rcases hk with h | h <;> subst h <;> push_cast <;> ring
lemma sg_cases (p : Bool) : sg p = 1 ∨ sg p = -1 := by cases p <;> simp [sg]
lemma one_ne (α : ℝ) (k : ℤ) (hk : k = 1 ∨ k = -1) : (1 + k * yy α : ℂ) ≠ 0 := by
  rw [← Complex.normSq_pos, normSq_one α k hk]; positivity
lemma norm_one (α : ℝ) (k : ℤ) (hk : k = 1 ∨ k = -1) : ‖(1 + k * yy α : ℂ)‖ = √(1 + hh α ^ 2) := by
  rw [Complex.norm_def, normSq_one α k hk]

lemma E_ne (α : ℝ) : ∀ N i, EE α N i ≠ 0
  | 0, i => by simp [EE, vertex]
  | N + 1, i => by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [E_even]
        exact div_ne_zero (mul_ne_zero (E_ne α N k) (one_ne α _ (sg_cases _))) two_ne_zero
      · rw [E_odd]
        refine div_ne_zero (mul_ne_zero (E_ne α N k) ?_) two_ne_zero
        have := one_ne α (-sg (od k)) (by rcases sg_cases (od k) with h | h <;> simp [h])
        rw [sub_eq_add_neg, ← neg_mul]; exact_mod_cast this

lemma norm_E (α : ℝ) (N i c : ℕ) (hc : c / 2 = i) :
    ‖EE α (N + 1) c‖ = ‖EE α N i‖ * (√(1 + hh α ^ 2) / 2) := by
  have : c = 2 * i ∨ c = 2 * i + 1 := by omega
  rcases this with rfl | rfl
  · rw [E_even, norm_div, norm_mul, norm_one α _ (sg_cases _)]; norm_num; ring
  · rw [E_odd, norm_div, norm_mul]
    have := norm_one α (-sg (od i)) (by rcases sg_cases (od i) with h | h <;> simp [h])
    rw [sub_eq_add_neg, ← neg_mul, show (-(sg (od i) : ℂ)) = ((-sg (od i) : ℤ) : ℂ) by push_cast; rfl, this]
    norm_num; ring

lemma norm_SS (α : ℝ) (N i c : ℕ) (hc : c / 2 = i) :
    ‖SS α (N + 1) c - SS α N i‖ = ‖EE α N i‖ * (√(1 + hh α ^ 2) / 2) := by
  have : c = 2 * i ∨ c = 2 * i + 1 := by omega
  rcases this with rfl | rfl
  · rw [S_even, sub_sub_cancel_left, norm_neg, norm_E α N i _ (by omega)]
  · rw [S_odd, add_sub_cancel_left, norm_E α N i _ (by omega)]

lemma mem_edge {α : ℝ} {N i : ℕ} {z : ℂ} (hz : z ∈ edge α N i) :
    ∃ t : ℝ, |t| ≤ 1 ∧ 2 * z = SS α N i + t * EE α N i := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  refine ⟨b - a, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  have : a = 1 - b := by linarith
  subst this
  simp only [SS, EE, Complex.real_smul]; push_cast; ring

/-- the discs -/
lemma ball (α R : ℝ) (h1 : 1 ≤ R) (hR : √(1 + hh α ^ 2) / 2 * (1 + R) ≤ R) :
    ∀ n N i i', i' / 2 ^ n = i → ∀ z ∈ edge α (N + n) i', ‖2 * z - SS α N i‖ ≤ R * ‖EE α N i‖
  | 0, N, i, i', hi, z, hz => by
      simp at hi; subst hi
      obtain ⟨t, ht, h⟩ := mem_edge hz
      rw [h]; simp only [add_zero, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (ht.trans h1) (norm_nonneg _)
  | n + 1, N, i, i', hi, z, hz => by
      have hc : (i' / 2 ^ n) / 2 = i := by rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hi
      rw [show N + (n + 1) = (N + 1) + n by ring] at hz
      have ih := ball α R h1 hR n (N + 1) _ i' rfl z hz
      rw [norm_E α N i _ hc] at ih
      have h3 := norm_SS α N i _ hc
      calc ‖2 * z - SS α N i‖ ≤ ‖2 * z - SS α (N + 1) (i' / 2 ^ n)‖ + ‖SS α (N + 1) (i' / 2 ^ n) - SS α N i‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (√(1 + hh α ^ 2) / 2 * (1 + R)) * ‖EE α N i‖ := by rw [h3]; nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)

/-- A pair of edges is described, up to a common factor, by three integer polynomials. -/
def State (α : ℝ) (N i j m : ℕ) (D E F : List ℤ) (p q : Bool) : Prop :=
  ∃ G : ℂ, G ≠ 0 ∧ SS α N i - SS α N j = G * ev (yy α) D ∧ EE α N i = G * ev (yy α) E ∧
    EE α N j = G * ev (yy α) F ∧ Complex.normSq (ev (yy α) E) = (1 + hh α ^ 2) ^ m ∧
    Complex.normSq (ev (yy α) F) = (1 + hh α ^ 2) ^ m ∧ od i = p ∧ od j = q

lemma ev_neg (y : ℂ) (l : List ℤ) : ev y (lsm (-1) l) = - ev y l := by rw [ev_sm]; push_cast; ring

lemma od_even (i : ℕ) : od (2 * i) = false := by simp [od]
lemma od_odd (i : ℕ) : od (2 * i + 1) = true := by simp [od]

lemma State.child {α : ℝ} {N i j m : ℕ} {D E F : List ℤ} {p q : Bool} (h : State α N i j m D E F p q) :
    State α (N + 1) (2 * i) (2 * j) (m + 1)
      (ladd (ladd (lsm 2 D) (lsm (-1) (um (-sg p) E))) (um (-sg q) F)) (um (sg p) E) (um (sg q) F) false false ∧
    State α (N + 1) (2 * i) (2 * j + 1) (m + 1)
      (ladd (ladd (lsm 2 D) (lsm (-1) (um (-sg p) E))) (lsm (-1) (um (sg q) F))) (um (sg p) E) (um (-sg q) F)
      false true ∧
    State α (N + 1) (2 * i + 1) (2 * j) (m + 1)
      (ladd (ladd (lsm 2 D) (um (sg p) E)) (um (-sg q) F)) (um (-sg p) E) (um (sg q) F) true false ∧
    State α (N + 1) (2 * i + 1) (2 * j + 1) (m + 1)
      (ladd (ladd (lsm 2 D) (um (sg p) E)) (lsm (-1) (um (sg q) F))) (um (-sg p) E) (um (-sg q) F) true true := by
  obtain ⟨G, hG, hD, hE, hF, nE, nF, rfl, rfl⟩ := h
  have hns : ∀ k : ℤ, (k = 1 ∨ k = -1) → ∀ L : List ℤ, Complex.normSq (ev (yy α) L) = (1 + hh α ^ 2) ^ m →
      Complex.normSq (ev (yy α) (um k L)) = (1 + hh α ^ 2) ^ (m + 1) := by
    intro k hk L hL
    rw [ev_um, Complex.normSq_mul, normSq_one α k hk, hL]; ring
  have a1 := sg_cases (od i)
  have a2 := sg_cases (od j)
  have a1' : -sg (od i) = 1 ∨ -sg (od i) = -1 := by rcases a1 with h | h <;> simp [h]
  have a2' : -sg (od j) = 1 ∨ -sg (od j) = -1 := by rcases a2 with h | h <;> simp [h]
  have hG2 : G / 2 ≠ 0 := div_ne_zero hG two_ne_zero
  refine ⟨⟨G / 2, hG2, ?_, ?_, ?_, hns _ a1 _ nE, hns _ a2 _ nF, od_even _, od_even _⟩,
    ⟨G / 2, hG2, ?_, ?_, ?_, hns _ a1 _ nE, hns _ a2' _ nF, od_even _, od_odd _⟩,
    ⟨G / 2, hG2, ?_, ?_, ?_, hns _ a1' _ nE, hns _ a2 _ nF, od_odd _, od_even _⟩,
    ⟨G / 2, hG2, ?_, ?_, ?_, hns _ a1' _ nE, hns _ a2' _ nF, od_odd _, od_odd _⟩⟩ <;>
  simp only [S_even, S_odd, E_even, E_odd, hE, hF, ev_add, ev_neg, ev_um, ev_sm] <;> push_cast <;>
  first | ring1 | linear_combination hD

lemma nlow_spec {α : ℝ} {s0 s1 : ℤ} (h0 : (0 : ℝ) ≤ s0) (h1 : (s0 : ℝ) / 1000000 ≤ hh α ^ 2)
    (h2 : hh α ^ 2 ≤ s1 / 1000000) (D : List ℤ) :
    ((nlow s0 s1 D : ℤ) : ℝ) ≤ 1099511627776 ^ 2 * 1000000 * Complex.normSq (ev (yy α) D) := by
  rw [yy, normSq_ev]
  have A := mig_le (rng_spec h0 h1 h2 (evens D)).1 (rng_spec h0 h1 h2 (evens D)).2
  have B := mig_le (rng_spec h0 h1 h2 (odds D)).1 (rng_spec h0 h1 h2 (odds D)).2
  have A0 : (0 : ℝ) ≤ (mig (rng s0 s1 (evens D)) : ℝ) := by exact_mod_cast mig_nonneg _
  have B0 : (0 : ℝ) ≤ (mig (rng s0 s1 (odds D)) : ℝ) := by exact_mod_cast mig_nonneg _
  simp only [nlow]; push_cast
  set a := (mig (rng s0 s1 (evens D)) : ℝ)
  set b := (mig (rng s0 s1 (odds D)) : ℝ)
  set u := evr (-(hh α ^ 2)) (evens D)
  set v := evr (-(hh α ^ 2)) (odds D)
  have hQ : ((Q : ℤ) : ℝ) = 1000000 := by norm_num [Q]
  rw [hQ]
  have A2 : a * a ≤ (1099511627776 * u) ^ 2 := by rw [← sq_abs (1099511627776 * u)]; nlinarith
  have B2 : b * b ≤ (1099511627776 * v) ^ 2 := by rw [← sq_abs (1099511627776 * v)]; nlinarith
  rw [div_le_iff₀ (by norm_num)] at h1
  have C : b * b * s0 ≤ (1099511627776 * v) ^ 2 * (hh α ^ 2 * 1000000) :=
    mul_le_mul B2 h1 h0 (by positivity)
  nlinarith

lemma disc_sep {α : ℝ} {N i j n : ℕ} {R : ℝ} {G d e f : ℂ} (hG : G ≠ 0) (_ : 0 ≤ R)
    (hD : SS α N i - SS α N j = G * d) (hE : EE α N i = G * e) (hF : EE α N j = G * f)
    (hef : Complex.normSq f = Complex.normSq e) (h : (2 * R) ^ 2 * Complex.normSq e < Complex.normSq d)
    {z : ℂ} {i' j' : ℕ} (_ : z ∈ edge α n i') (_ : z ∈ edge α n j')
    (b1 : ‖2 * z - SS α N i‖ ≤ R * ‖EE α N i‖) (b2 : ‖2 * z - SS α N j‖ ≤ R * ‖EE α N j‖) : False := by
  have hf : ‖f‖ = ‖e‖ := by rw [Complex.norm_def, Complex.norm_def, hef]
  have : ‖G * d‖ ≤ 2 * R * ‖G * e‖ := by
    rw [← hD]
    calc ‖SS α N i - SS α N j‖ ≤ ‖SS α N i - 2 * z‖ + ‖2 * z - SS α N j‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ R * ‖G * e‖ + R * ‖G * f‖ := by rw [norm_sub_rev, ← hE, ← hF]; exact add_le_add b1 b2
      _ = _ := by rw [norm_mul, norm_mul, hf]; ring
  rw [norm_mul, norm_mul] at this
  have hGp : 0 < ‖G‖ := norm_pos_iff.2 hG
  have h3 : ‖d‖ ≤ 2 * R * ‖e‖ := by
    refine le_of_mul_le_mul_left ?_ hGp; linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  have := pow_le_pow_left₀ (norm_nonneg d) h3 2
  nlinarith

lemma cross_sep {α : ℝ} {s0 s1 : ℤ} (h0 : (0 : ℝ) < s0) (h1 : (s0 : ℝ) / 1000000 ≤ hh α ^ 2)
    (h2 : hh α ^ 2 ≤ s1 / 1000000) {D E F : List ℤ} (h : crossOK s0 s1 D E F = true) {t u : ℝ} (ht : |t| ≤ 1)
    (hd : ev (yy α) D = u * ev (yy α) F + t * ev (yy α) E) : False := by
  simp only [crossOK, decide_eq_true_eq] at h
  have key : ∀ A B : List ℤ, ((starRingEnd ℂ) (ev (yy α) A) * ev (yy α) B).im =
      hh α * evr (-(hh α ^ 2)) (odds (lmul (lconj A) B)) := by
    intro A B; rw [← im_ev, ev_mul, ev_conj, yy, star_ev]
  have k1 := key F D
  have k2 := key F E
  have hx : hh α ≠ 0 := by
    intro h; rw [h] at h1
    have : (0 : ℝ) < s0 / 1000000 := by positivity
    norm_num at h1; linarith
  have e1 : ((starRingEnd ℂ) (ev (yy α) F) * ev (yy α) D).im = t * ((starRingEnd ℂ) (ev (yy α) F) * ev (yy α) E).im := by
    have : (starRingEnd ℂ) (ev (yy α) F) * ev (yy α) D = ((u * Complex.normSq (ev (yy α) F) : ℝ) : ℂ) +
        (t : ℂ) * ((starRingEnd ℂ) (ev (yy α) F) * ev (yy α) E) := by
      rw [hd]; push_cast [Complex.normSq_eq_conj_mul_self]; ring
    rw [this, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul]; ring
  rw [k1, k2] at e1
  have e2 : evr (-(hh α ^ 2)) (odds (lmul (lconj F) D)) = t * evr (-(hh α ^ 2)) (odds (lmul (lconj F) E)) :=
    mul_left_cancel₀ hx (by linarith)
  have A := mig_le (rng_spec h0.le h1 h2 (odds (lmul (lconj F) D))).1 (rng_spec h0.le h1 h2 (odds (lmul (lconj F) D))).2
  have B := le_mag (rng_spec h0.le h1 h2 (odds (lmul (lconj F) E))).1 (rng_spec h0.le h1 h2 (odds (lmul (lconj F) E))).2
  have C : (mag (rng s0 s1 (odds (lmul (lconj F) E))) : ℝ) < mig (rng s0 s1 (odds (lmul (lconj F) D))) := by
    exact_mod_cast h
  rw [e2] at A
  rw [abs_mul] at A B
  rw [abs_mul] at A
  have := abs_nonneg (evr (-(hh α ^ 2)) (odds (lmul (lconj F) E)))
  have a0 : (0 : ℝ) < |1099511627776| := by norm_num
  nlinarith [mul_nonneg a0.le this, mul_le_mul_of_nonneg_right ht (mul_nonneg a0.le this)]

/-- `s0, s1, ρ` describe an interval containing `(2h)²` and an upper bound for the ratio of the legs. -/
structure Good (α : ℝ) (s0 s1 ρ : ℤ) : Prop where
  h0 : (0 : ℝ) ≤ s0
  h1 : (s0 : ℝ) / 1000000 ≤ hh α ^ 2
  h2 : hh α ^ 2 ≤ s1 / 1000000
  r1 : 1000000 ≤ 2 * ρ
  r2 : ρ < 1000000
  r3 : 1000000 * (1000000 + s1) ≤ 4 * ρ ^ 2

lemma good_sqrt {α : ℝ} {s0 s1 ρ : ℤ} (g : Good α s0 s1 ρ) : √(1 + hh α ^ 2) / 2 ≤ ρ / 1000000 := by
  have hρ : (0 : ℝ) ≤ ρ := by
    have := g.r1; have : 0 ≤ ρ := by omega
    exact_mod_cast this
  have h3 : (1000000 : ℝ) * (1000000 + s1) ≤ 4 * ρ ^ 2 := by exact_mod_cast g.r3
  have h2 := g.h2
  rw [le_div_iff₀ (by norm_num)] at h2
  rw [div_le_iff₀ (by norm_num)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_pow, le_div_iff₀ (by norm_num)]
  nlinarith

lemma scaled {α : ℝ} {s0 s1 ρ : ℤ} (g : Good α s0 s1 ρ) (m : ℕ) (D : List ℤ) (A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A * (4 * (Q + s1) ^ m * (M * M * Q)) < B * (nlow s0 s1 D * Q ^ m)) :
    (A : ℝ) * (4 * (1 + hh α ^ 2) ^ m) < B * Complex.normSq (ev (yy α) D) := by
  have h' : (A : ℝ) * (4 * (1000000 + s1) ^ m * (1099511627776 * 1099511627776 * 1000000)) <
      B * (nlow s0 s1 D * 1000000 ^ m) := by
    have : A * (4 * (1000000 + s1) ^ m * (1099511627776 * 1099511627776 * 1000000)) <
      B * (nlow s0 s1 D * 1000000 ^ m) := h
    exact_mod_cast this
  have n1 := nlow_spec g.h0 g.h1 g.h2 D
  have h2 := g.h2
  rw [le_div_iff₀ (by norm_num)] at h2
  have p1 : (1000000 * (1 + hh α ^ 2)) ^ m ≤ ((1000000 : ℝ) + s1) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) m
  rw [mul_pow] at p1
  have hA' : (0 : ℝ) ≤ A := by exact_mod_cast hA
  have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have hQ : (0 : ℝ) < 1000000 ^ m := by positivity
  have c1 := mul_le_mul_of_nonneg_left p1 hA'
  have c2 := mul_le_mul_of_nonneg_left n1 (mul_nonneg hB' hQ.le)
  have : (1099511627776 ^ 2 * 1000000 * 1000000 ^ m : ℝ) * (A * (4 * (1 + hh α ^ 2) ^ m)) <
      (1099511627776 ^ 2 * 1000000 * 1000000 ^ m : ℝ) * (B * Complex.normSq (ev (yy α) D)) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this (by positivity)

lemma check_sound {α : ℝ} {s0 s1 ρ : ℤ} (g : Good α s0 s1 ρ) :
    ∀ f m D E F p q, check s0 s1 ρ f m D E F p q = true → ∀ N i j, State α N i j m D E F p q →
      ∀ n i' j', i' / 2 ^ n = i → j' / 2 ^ n = j → ∀ z, z ∈ edge α (N + n) i' → z ∈ edge α (N + n) j' → False
  | 0, m, D, E, F, p, q, h => by simp [check] at h
  | f + 1, m, D, E, F, p, q, h => by
      intro N i j st n i' j' hi hj z hz hz'
      have hc := st.child
      obtain ⟨G, hG, hD, hE, hF, nE, nF, hp, hq⟩ := st
      have hρ1 : (1000000 : ℝ) ≤ 2 * ρ := by exact_mod_cast g.r1
      have hρ2 : (ρ : ℝ) < 1000000 := by exact_mod_cast g.r2
      have hρ0 : 0 ≤ ρ := by have := g.r1; omega
      rw [check] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨hs, ⟨⟨c1, c2⟩, c3⟩, c4⟩
      · -- disjoint discs
        have h := scaled g m D (ρ * ρ) ((Q - ρ) * (Q - ρ)) (by positivity) (mul_self_nonneg _) h
        have hQ : ((Q : ℤ) : ℝ) = 1000000 := by norm_num [Q]
        push_cast [hQ] at h
        have hpos : (0 : ℝ) < 1000000 - ρ := by linarith
        set R : ℝ := ρ / (1000000 - ρ) with hRdef
        have hR1 : 1 ≤ R := by rw [hRdef, le_div_iff₀ hpos]; linarith
        have hR2 : √(1 + hh α ^ 2) / 2 * (1 + R) ≤ R := by
          have e : R = ρ / 1000000 * (1 + R) := by rw [hRdef]; field_simp; ring
          calc _ ≤ (ρ : ℝ) / 1000000 * (1 + R) := mul_le_mul_of_nonneg_right (good_sqrt g) (by linarith)
            _ = R := e.symm
        refine disc_sep hG (by linarith) hD hE hF (nF.trans nE.symm) ?_ hz hz'
          (ball α R hR1 hR2 n N i i' hi z hz) (ball α R hR1 hR2 n N j j' hj z hz')
        rw [nE]
        have e2 : (2 * R) ^ 2 * (1 + hh α ^ 2) ^ m = ρ * ρ * (4 * (1 + hh α ^ 2) ^ m) / ((1000000 - ρ) * (1000000 - ρ)) := by
          rw [hRdef]; field_simp; ring
        rw [e2, div_lt_iff₀ (by positivity)]; linarith
      · cases n with
        | succ n =>
          rw [show N + (n + 1) = (N + 1) + n by ring] at hz hz'
          have ci : (i' / 2 ^ n) / 2 = i := by rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hi
          have cj : (j' / 2 ^ n) / 2 = j := by rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hj
          obtain ⟨s1, s2, s3, s4⟩ := hc
          have di : i' / 2 ^ n = 2 * i ∨ i' / 2 ^ n = 2 * i + 1 := by omega
          have dj : j' / 2 ^ n = 2 * j ∨ j' / 2 ^ n = 2 * j + 1 := by omega
          rcases di with di | di <;> rcases dj with dj | dj
          · exact check_sound g f _ _ _ _ _ _ c1 _ _ _ s1 n i' j' di dj z hz hz'
          · exact check_sound g f _ _ _ _ _ _ c2 _ _ _ s2 n i' j' di dj z hz hz'
          · exact check_sound g f _ _ _ _ _ _ c3 _ _ _ s3 n i' j' di dj z hz hz'
          · exact check_sound g f _ _ _ _ _ _ c4 _ _ _ s4 n i' j' di dj z hz hz'
        | zero =>
          simp at hi hj; subst hi hj
          simp only [add_zero] at hz hz'
          obtain ⟨t, ht, e1⟩ := mem_edge hz
          obtain ⟨u, hu, e2⟩ := mem_edge hz'
          rcases hs with h | ⟨h0, h⟩
          · have h := scaled g m D 1 1 (by norm_num) (by norm_num) (by rw [one_mul, one_mul]; exact h)
            push_cast at h
            refine disc_sep (R := 1) hG (by norm_num) hD hE hF (nF.trans nE.symm) ?_ hz hz' ?_ ?_
            · rw [nE]; linarith
            · rw [e1, add_sub_cancel_left, norm_mul, Complex.norm_real]
              exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
            · rw [e2, add_sub_cancel_left, norm_mul, Complex.norm_real]
              exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
          · have h0' : (0 : ℝ) < s0 := by exact_mod_cast h0
            have hd : ev (yy α) D = u * ev (yy α) F - t * ev (yy α) E := by
              refine mul_left_cancel₀ hG ?_
              rw [← hD, mul_sub, mul_left_comm, ← hF, mul_left_comm, ← hE]
              linear_combination e2 - e1
            rcases h with h | h
            · exact cross_sep h0' g.h1 g.h2 h (t := -t) (u := u) (by rwa [abs_neg]) (by rw [hd]; push_cast; ring)
            · exact cross_sep h0' g.h1 g.h2 h (t := u) (u := -t) hu (by rw [hd]; push_cast; ring)

/-- consecutive edges -/
lemma adj (α : ℝ) : ∀ N i, i + 1 < 2 ^ N → ∃ G : ℂ, G ≠ 0 ∧ ∃ t : Bool,
    EE α N i = G * (1 + (sg t : ℂ) * yy α) ∧ EE α N (i + 1) = G * (1 - (sg t : ℂ) * yy α)
  | 0, i, h => by simp at h
  | N + 1, i, h => by
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
      · refine ⟨EE α N k / 2, div_ne_zero (E_ne α N k) two_ne_zero, od k, ?_, ?_⟩
        · rw [E_even]; ring
        · rw [E_odd]; ring
      · obtain ⟨G, hG, t, h1, h2⟩ := adj α N k (by rw [pow_succ] at h; omega)
        have e : (sg (od (k + 1)) : ℂ) = -(sg (od k) : ℂ) := by
          rw [sg_cast, sg_cast]; unfold od
          rcases Nat.mod_two_eq_zero_or_one k with h | h
          · have : (k + 1) % 2 = 1 := by omega
            simp [h, this]
          · have : (k + 1) % 2 = 0 := by omega
            simp [h, this]
        refine ⟨G * (1 - (sg (od k) : ℂ) * yy α) / 2, ?_, t, ?_, ?_⟩
        · refine div_ne_zero (mul_ne_zero hG ?_) two_ne_zero
          have := one_ne α (-sg (od k)) (by rcases sg_cases (od k) with h | h <;> simp [h])
          rw [sub_eq_add_neg, ← neg_mul]; exact_mod_cast this
        · rw [E_odd, h1]; ring
        · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, E_even, h2, e]; ring

lemma adj_state (α : ℝ) (N i : ℕ) (h : i + 1 < 2 ^ N) :
    ∃ t : Bool, State α N i (i + 1) 1 [-2] [1, sg t] [1, -sg t] (od i) (!(od i)) := by
  obtain ⟨G, hG, t, h1, h2⟩ := adj α N i h
  have a1 := sg_cases t
  have a1' : -sg t = 1 ∨ -sg t = -1 := by rcases a1 with h | h <;> simp [h]
  have e : ∀ k : ℤ, ev (yy α) [1, k] = 1 + k * yy α := by intro k; simp [ev]; ring
  refine ⟨t, G, hG, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · have : SS α N i - SS α N (i + 1) = -(EE α N i + EE α N (i + 1)) := by simp only [SS, EE]; ring
    rw [this, h1, h2]; simp [ev]; ring
  · rw [e, h1]
  · rw [e, h2]; push_cast; ring
  · rw [e, normSq_one α _ a1, pow_one]
  · rw [e, normSq_one α _ a1', pow_one]
  · unfold od
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have : (i + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (i + 1) % 2 = 0 := by omega
      simp [h, this]

/-- two non-consecutive edges descend from halves of two consecutive ones -/
lemma ancestor : ∀ N i j, i < j → j < 2 ^ N → i + 1 < j → ∃ N' n i0 j0, N = (N' + 1) + n ∧ i / 2 ^ n = i0 ∧
    j / 2 ^ n = j0 ∧ i0 / 2 + 1 = j0 / 2 ∧ i0 + 1 < j0 ∧ j0 / 2 < 2 ^ N'
  | 0, i, j, h, h', _ => by simp at h'; omega
  | N + 1, i, j, h, h', h2 => by
      have hj : j / 2 < 2 ^ N := by rw [pow_succ] at h'; omega
      by_cases c : i / 2 + 1 = j / 2
      · exact ⟨N, 0, i, j, by ring, by simp, by simp, c, h2, hj⟩
      · obtain ⟨N', n, i0, j0, e, e1, e2, e3⟩ := ancestor N (i / 2) (j / 2) (by omega) hj (by omega)
        refine ⟨N', n + 1, i0, j0, by omega, ?_, ?_, e3⟩
        · rw [pow_succ', ← Nat.div_div_eq_div_mul, e1]
        · rw [pow_succ', ← Nat.div_div_eq_div_mul, e2]

lemma nonadj {α : ℝ} {s0 s1 ρ : ℤ} (g : Good α s0 s1 ρ) (hr : allRoots s0 s1 ρ = true) (N i j : ℕ)
    (hj : j < 2 ^ N) (hij : i + 1 < j) (z : ℂ) (hz : z ∈ edge α N i) (hz' : z ∈ edge α N j) : False := by
  obtain ⟨N', n, i0, j0, rfl, e1, e2, e3, e4, e5⟩ := ancestor N i j (by omega) hj hij
  obtain ⟨t, st⟩ := adj_state α N' (i0 / 2) (by omega)
  have hroot : root s0 s1 ρ (od (i0 / 2)) t = true := by
    simp only [allRoots, Bool.and_eq_true] at hr
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hr
    cases od (i0 / 2) <;> cases t <;> assumption
  obtain ⟨st1, st2, -, st4⟩ := st.child
  simp only [root, Bool.and_eq_true] at hroot
  obtain ⟨⟨c1, c2⟩, c4⟩ := hroot
  have di : i0 = 2 * (i0 / 2) ∨ i0 = 2 * (i0 / 2) + 1 := by omega
  have dj : j0 = 2 * (i0 / 2 + 1) ∨ j0 = 2 * (i0 / 2 + 1) + 1 := by omega
  rcases di with di | di <;> rcases dj with dj | dj
  · exact check_sound g _ _ _ _ _ _ _ c1 _ _ _ st1 n i j (e1.trans di) (e2.trans dj) z hz hz'
  · exact check_sound g _ _ _ _ _ _ _ c2 _ _ _ st2 n i j (e1.trans di) (e2.trans dj) z hz hz'
  · omega
  · exact check_sound g _ _ _ _ _ _ _ c4 _ _ _ st4 n i j (e1.trans di) (e2.trans dj) z hz hz'

lemma adj_inter (α : ℝ) (N i : ℕ) (h : i + 1 < 2 ^ N) :
    edge α N i ∩ edge α N (i + 1) = {vertex α N (i + 1)} := by
  obtain ⟨G, hG, t, h1, h2⟩ := adj α N i h
  apply Set.Subset.antisymm
  · rintro z ⟨⟨a, b, ha, hb, hab, e1⟩, ⟨c, d, hc, hd, hcd, e2⟩⟩
    have e3 : (a : ℂ) * EE α N i + d * EE α N (i + 1) = 0 := by
      have b1 : (b : ℂ) = 1 - a := by rw [eq_sub_iff_add_eq', ← Complex.ofReal_add, hab, Complex.ofReal_one]
      have c1 : (c : ℂ) = 1 - d := by rw [eq_sub_iff_add_eq, ← Complex.ofReal_add, hcd, Complex.ofReal_one]
      simp only [Complex.real_smul] at e1 e2
      rw [b1] at e1; rw [c1] at e2
      simp only [EE]; linear_combination e2 - e1
    rw [h1, h2] at e3
    have e4 : ((a + d : ℝ) : ℂ) + (((a - d) * sg t * hh α : ℝ) : ℂ) * Complex.I = 0 := by
      refine mul_left_cancel₀ hG ?_
      rw [mul_zero, ← e3, yy]; push_cast; ring
    have e5 : a + d = 0 := by have := congrArg Complex.re e4; simpa using this
    have a0 : a = 0 := by linarith
    have b1 : b = 1 := by linarith
    rw [Set.mem_singleton_iff, ← e1, a0, b1]; simp
  · rintro z rfl
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

lemma hh_bound {α : ℝ} (h1 : 96 * Real.pi / 180 ≤ α) (h2 : α ≤ Real.pi) : 0 ≤ hh α ∧ hh α ≤ 9005 / 10000 := by
  have hp := Real.pi_gt_d6
  have hp4 := Real.pi_lt_four
  constructor
  · exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  · have t1 : hh α ≤ Real.tan (Real.pi / 4 - Real.pi / 60) := by
      unfold hh
      apply Real.strictMonoOn_tan.monotoneOn
      · constructor <;> linarith
      · constructor <;> linarith
      · linarith
    have t2 : Real.pi / 60 ≤ Real.tan (Real.pi / 60) := (Real.lt_tan (by positivity) (by linarith)).le
    refine t1.trans ?_
    set T := Real.tan (Real.pi / 60)
    have hT : 0.05235 < T := by norm_num at hp ⊢; linarith
    have e : Real.tan (Real.pi / 4 - Real.pi / 60) = (1 - T) / (1 + T) := by
      have c1 : Real.cos (Real.pi / 60) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
      have hs : Real.sin (Real.pi / 60) = T * Real.cos (Real.pi / 60) := (Real.tan_mul_cos c1).symm
      have s2 : √2 ≠ 0 := by positivity
      rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, hs]
      have : (1 + T) ≠ 0 := by positivity
      field_simp
    rw [e, div_le_iff₀ (by linarith)]
    norm_num at hp; linarith

end DragonAux

open DragonAux OMA.S_arxiv_2601_00727_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_00727_c2.main := by
  intro α h1 h2 n i j hij hj
  obtain ⟨b0, b1⟩ := hh_bound h1 h2
  split_ifs with h
  · subst h; exact adj_inter α n i hj
  · refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
    have hlt : i + 1 < j := by omega
    have sq : hh α ^ 2 ≤ 810901 / 1000000 := by nlinarith
    rcases le_total (hh α ^ 2) (532763 / 1000000) with c | c
    · refine nonadj (s0 := 0) (s1 := 532763) (ρ := 619041) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ run1 n i j hj hlt z hz.1 hz.2
      · norm_num
      · norm_num; positivity
      · push_cast; exact c
      · norm_num
      · norm_num
      · norm_num
    · refine nonadj (s0 := 532763) (s1 := 810901) (ρ := 672849) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ run2 n i j hj hlt z hz.1 hz.2
      · norm_num
      · push_cast; exact c
      · push_cast; exact sq
      · norm_num
      · norm_num
      · norm_num

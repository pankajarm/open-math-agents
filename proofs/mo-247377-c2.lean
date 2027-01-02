import OMAStatements.S_mo_247377_c2
import Mathlib

namespace P247377
open Ordinal Order OMA.S_mo_247377_c2

lemma limForm {l : Ordinal.{0}} (h : l = 0 ∨ IsSuccLimit l) : ω * (l / ω) = l := by
  rcases h with rfl | h
  · simp
  · obtain ⟨c, hc⟩ := (Ordinal.isSuccLimit_iff_omega0_dvd.1 h).2
    rw [hc, Ordinal.mul_div_cancel _ omega0_ne_zero]

lemma limMul {q : Ordinal.{0}} (h : q ≠ 0) : IsSuccLimit (ω * q) :=
  isSuccLimit_mul_left isSuccLimit_omega0 (pos_iff_ne_zero.2 h)

lemma divA (q : Ordinal.{0}) (n : ℕ) : (ω * q + n) / ω = q := by
  rw [Ordinal.mul_add_div _ omega0_ne_zero, Ordinal.div_eq_zero_of_lt (natCast_lt_omega0 n), add_zero]

lemma modA (q : Ordinal.{0}) (n : ℕ) : (ω * q + n) % ω = n := by
  rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (natCast_lt_omega0 n)]

lemma form (b : Ordinal.{0}) : ∃ (q : Ordinal.{0}) (n : ℕ), b = ω * q + n := by
  obtain ⟨n, hn⟩ := lt_omega0.1 (Ordinal.mod_lt b omega0_ne_zero)
  exact ⟨b / ω, n, by rw [← hn, Ordinal.div_add_mod]⟩

section
open Classical
noncomputable def T (s : Ordinal.{0} → ℕ → Ordinal.{0}) (b : Ordinal.{0}) (x : ℕ) : Ordinal.{0} :=
  if h : ∃ a, b = ω * (a + 1) then ω * h.choose + x else ω * s (b / ω) x
end

lemma T_succ (s) (a : Ordinal.{0}) (x : ℕ) : T s (ω * (a + 1)) x = ω * a + x := by
  have h : ∃ a', ω * (a + 1) = ω * (a' + 1) := ⟨a, rfl⟩
  unfold T
  rw [dif_pos h]
  have h2 := h.choose_spec
  have h3 := mul_left_cancel₀ omega0_ne_zero h2
  have h4 : a = h.choose := by simpa using h3
  rw [← h4]

lemma T_lim (s) (l : Ordinal.{0}) (hl : IsSuccLimit l) (x : ℕ) : T s (ω * l) x = ω * s l x := by
  have h : ¬ ∃ a', ω * l = ω * (a' + 1) := by
    rintro ⟨a, ha⟩
    have h3 := mul_left_cancel₀ omega0_ne_zero ha
    rw [h3] at hl
    exact Order.not_isSuccLimit_succ a (by simpa using hl)
  unfold T
  rw [dif_neg h, Ordinal.mul_div_cancel _ omega0_ne_zero]

lemma ltSucc (a : Ordinal.{0}) (x : ℕ) : ω * a + x < ω * (a + 1) := by
  rw [mul_add, mul_one]; exact (add_lt_add_iff_left _).2 (natCast_lt_omega0 x)

lemma T_below {s} (hs : Below s) : Below (T s) := by
  intro l hl x
  have e := limForm (Or.inr hl)
  rw [← e] at hl ⊢
  generalize l / ω = q at *
  rcases Ordinal.zero_or_succ_or_isSuccLimit q with rfl | ⟨a, rfl⟩ | hq
  · simp at hl
  · simpa [T_succ] using ltSucc a x
  · rw [T_lim s q hq]
    exact mul_lt_mul_of_pos_left (hs q hq x) omega0_pos

lemma T_cof {s} (hs : Cofinal s) : Cofinal (T s) := by
  intro l hl b hb
  have e := limForm (Or.inr hl)
  rw [← e] at hl hb ⊢
  generalize l / ω = q at *
  obtain ⟨r, n, rfl⟩ := form b
  rcases Ordinal.zero_or_succ_or_isSuccLimit q with rfl | ⟨a, rfl⟩ | hq
  · simp at hl
  · refine ⟨n + 1, ?_⟩
    have h1 : ω * r < ω * (a + 1) := lt_of_le_of_lt le_self_add (by simpa using hb)
    have h2 : r < a + 1 := lt_of_mul_lt_mul_left h1 zero_le
    have h3 : r ≤ a := by simpa using Order.lt_succ_iff.1 (by simpa using h2)
    have h4 : T s (ω * (a + 1)) (n + 1) = ω * a + ((n + 1 : ℕ) : Ordinal) := T_succ s a (n + 1)
    have h5 : ω * r + n < ω * a + ((n + 1 : ℕ) : Ordinal) :=
      lt_of_le_of_lt (add_le_add_left (mul_le_mul_right h3 ω) _) ((add_lt_add_iff_left _).2 (by exact_mod_cast Nat.lt_succ_self n))
    simpa [h4] using h5
  · have h1 : ω * r < ω * q := lt_of_le_of_lt le_self_add hb
    have h2 : r < q := lt_of_mul_lt_mul_left h1 zero_le
    obtain ⟨x, hx⟩ := hs q hq r h2
    refine ⟨x, ?_⟩
    rw [T_lim s q hq]
    refine lt_of_lt_of_le (ltSucc r n) (mul_le_mul_right ?_ ω)
    simpa using Order.succ_le_of_lt hx

section
open Classical
noncomputable def G (s : Ordinal.{0} → ℕ → Ordinal.{0}) (k : (ℕ → ℕ) → ℕ → ℕ) (a : Ordinal.{0}) : ℕ → ℕ :=
  Ordinal.limitRecOn a (fun x => x + 1) (fun _ g => k g)
    (fun l _ g x => if h : s l x < l then g (s l x) h x else 0)
end

lemma G0 (s k) : G s k 0 = fun x => x + 1 := by unfold G; rw [limitRecOn_zero]
lemma G1 (s k a) : G s k (a + 1) = k (G s k a) := by unfold G; rw [limitRecOn_add_one]
lemma G2 {s} (hs : Below s) (k l) (hl : IsSuccLimit l) (x : ℕ) : G s k l x = G s k (s l x) x := by
  conv_lhs => unfold G
  rw [limitRecOn_limit _ _ _ _ hl, dif_pos (hs l hl x)]
  rfl

lemma fastU {s} (hs : Below s) {F F'} (h : IsFast s F) (h' : IsFast s F') : F = F' := by
  funext a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl | ⟨b, rfl⟩ | hq
    · funext x; rw [h.1, h'.1]
    · funext x
      have hb := ih b (by simp)
      have e1 := h.2.1 b x
      have e2 := h'.2.1 b x
      rw [hb] at e1
      simpa using e1.trans e2.symm
    · funext x
      rw [h.2.2 a hq, h'.2.2 a hq, ih _ (hs a hq x)]

lemma medU {t} (ht : Below t) {f f'} (h : IsMedium t f) (h' : IsMedium t f') : f = f' := by
  funext a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨q, n, rfl⟩ := form a
    have hq : ω * q = 0 ∨ IsSuccLimit (ω * q) := by
      by_cases h0 : q = 0
      · left; simp [h0]
      · right; exact limMul h0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, add_zero] at ih ⊢
      rcases hq with hq | hq
      · rw [hq]; funext x; rw [h.1, h'.1]
      · funext x; rw [h.2.1 _ hq, h'.2.1 _ hq, ih _ (ht _ hq x)]
    · funext x
      rw [h.2.2 _ hq n hn, h'.2.2 _ hq n hn, ih (ω * q) ?_]
      exact lt_add_of_pos_right _ (by exact_mod_cast hn)

def it (g : ℕ → ℕ) (n : ℕ) : ℕ → ℕ := if n = 0 then g else g^[n]

noncomputable def M (s : Ordinal.{0} → ℕ → Ordinal.{0}) (b : Ordinal.{0}) : ℕ → ℕ :=
  it (G s (fun g x => it g x x) (b / ω)) (Cardinal.toNat (b % ω).card)

lemma M_form (s q) (n : ℕ) : M s (ω * q + n) = it (G s (fun g x => it g x x) q) n := by
  unfold M; rw [divA, modA]; simp

lemma M_mul (s q) : M s (ω * q) = G s (fun g x => it g x x) q := by
  have := M_form s q 0
  simpa [it] using this

lemma M_med {s} (hs : Below s) : IsMedium (T s) (M s) := by
  refine ⟨fun x => ?_, fun l hl x => ?_, fun l hl n hn x => ?_⟩
  · have := M_mul s 0
    rw [mul_zero] at this
    rw [this, G0]
  · have e := limForm (Or.inr hl)
    rw [← e] at hl ⊢
    generalize l / ω = q at *
    rcases Ordinal.zero_or_succ_or_isSuccLimit q with rfl | ⟨a, rfl⟩ | hq
    · simp at hl
    · have := M_mul s (a + 1)
      have h2 := T_succ s a x
      have h3 := M_form s a x
      have : M s (ω * (a + 1)) x = M s (T s (ω * (a + 1)) x) x := by rw [this, h2, h3, G1]
      simpa using this
    · rw [T_lim s q hq, M_mul, M_mul, G2 hs _ _ hq]
  · rw [← limForm hl, M_form, M_mul]
    simp [it, Nat.pos_iff_ne_zero.1 hn]

lemma fastE {s} (hs : Below s) : IsFast s (G s (fun g x => g^[x] x)) :=
  ⟨fun x => by rw [G0], fun a x => by rw [G1], fun l hl x => G2 hs _ l hl x⟩

lemma iter_ge {g : ℕ → ℕ} (hg : ∀ x, 1 ≤ x → x ≤ g x) (n x : ℕ) (hx : 1 ≤ x) : x ≤ g^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hg _ (hx.trans ih))

lemma fast_ge {s} (hs : Below s) {F} (h : IsFast s F) (a : Ordinal.{0}) : ∀ x, 1 ≤ x → x ≤ F a x := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro x hx
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl | ⟨b, rfl⟩ | hq
    · rw [h.1]; omega
    · have := iter_ge (ih b (by simp)) x x hx
      rw [← h.2.1] at this
      simpa using this
    · rw [h.2.2 a hq]; exact ih _ (hs a hq x) x hx

lemma iter_eq {g g' : ℕ → ℕ} (hg : ∀ x, 1 ≤ x → x ≤ g x) (e : ∀ x, 1 ≤ x → g' x = g x) (n x : ℕ) (hx : 1 ≤ x) :
    g'^[n] x = g^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, e _ (hx.trans (iter_ge hg n x hx))]

lemma key {s} (hs : Below s) {F f} (h : IsFast s F) (h' : IsMedium (T s) f) (a : Ordinal.{0}) :
    ∀ x, 1 ≤ x → f (ω * a) x = F a x := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro x hx
    rcases Ordinal.zero_or_succ_or_isSuccLimit a with rfl | ⟨b, rfl⟩ | hq
    · rw [mul_zero, h.1, h'.1]
    · have hl : IsSuccLimit (ω * (b + 1)) := limMul (by simp)
      have e1 := h'.2.1 _ hl x
      rw [T_succ] at e1
      have hb : ω * b = 0 ∨ IsSuccLimit (ω * b) := by
        by_cases h0 : b = 0
        · left; simp [h0]
        · right; exact limMul h0
      rw [h'.2.2 _ hb x hx, iter_eq (fast_ge hs h b) (ih b (by simp)) x x hx, ← h.2.1] at e1
      simpa using e1
    · rw [h'.2.1 _ (limMul hq.ne_bot) x, T_lim s a hq, h.2.2 a hq, ih _ (hs a hq x) x hx]

lemma sol : type_of% @OMA.S_mo_247377_c2.main := by
  intro s hs
  refine ⟨T s, T_below hs, T_cof, T_succ s, T_lim s, ⟨_, fastE hs, fun F h => fastU hs h (fastE hs)⟩,
    ⟨_, M_med hs, fun f h => medU (T_below hs) h (M_med hs)⟩, fun F f h h' => ⟨fun a x hx => ⟨key hs h h' a x hx, ?_⟩, ?_, ?_, ?_⟩⟩
  · intro n hn
    have hb : ω * a = 0 ∨ IsSuccLimit (ω * a) := by
      by_cases h0 : a = 0
      · left; simp [h0]
      · right; exact limMul h0
    rw [h'.2.2 _ hb n hn, iter_eq (fast_ge hs h a) (key hs h h' a) n x hx]
  · intro x hx
    have e : ω * ω ^ ω = ω ^ (ω : Ordinal.{0}) := by
      have := Ordinal.opow_one_add ω (ω : Ordinal.{0})
      rw [one_add_omega0] at this
      exact this.symm
    have := key hs h h' (ω ^ ω) x hx
    rwa [e] at this
  · have e1 := h'.2.1 ω isSuccLimit_omega0 0
    have e2 := T_succ s 0 0
    simp only [zero_add, mul_one, mul_zero, Nat.cast_zero, add_zero] at e2
    rw [e1, e2, h'.1]
  · have := h.2.1 0 0
    simpa using this

end P247377

theorem OMA.solution : type_of% @OMA.S_mo_247377_c2.main := P247377.sol

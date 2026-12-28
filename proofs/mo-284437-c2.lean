import OMAStatements.S_mo_284437_c2
import Mathlib.Tactic

namespace MO284437D

open Filter Topology unitInterval

noncomputable def rho (a b : ℝ) : ℝ := min a b / max a b

lemma rho_of_le {a b : ℝ} (h : a ≤ b) : rho a b = a / b := by
  rw [rho, min_eq_left h, max_eq_right h]

lemma rho_comm (a b : ℝ) : rho a b = rho b a := by
  rw [rho, rho, min_comm, max_comm]

lemma rho_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ rho a b :=
  div_nonneg (le_min ha.le hb.le) (le_max_of_le_left ha.le)

lemma rho_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : rho a b ≤ 1 :=
  div_le_one_of_le₀ min_le_max (le_max_of_le_left ha.le)

lemma rho_self {a : ℝ} (ha : 0 < a) : rho a a = 1 := by
  rw [rho_of_le le_rfl, div_self ha.ne']

lemma rho_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : rho a b = 1) : a = b := by
  rcases le_total a b with h1 | h1
  · rw [rho_of_le h1, div_eq_one_iff_eq hb.ne'] at h
    exact h
  · rw [rho_comm, rho_of_le h1, div_eq_one_iff_eq ha.ne'] at h
    exact h.symm

lemma rho_shift_aux {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hst : s ≤ t)
    (h : a ≤ b) : rho (a + s) (b + s) ≤ rho (a + t) (b + t) := by
  rw [rho_of_le (by linarith), rho_of_le (by linarith),
    div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 h)]

lemma rho_shift {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (hst : s ≤ t) :
    rho (a + s) (b + s) ≤ rho (a + t) (b + t) := by
  rcases le_total a b with h | h
  · exact rho_shift_aux ha hb hs hst h
  · rw [rho_comm (a + s), rho_comm (a + t)]
    exact rho_shift_aux hb ha hs hst h

lemma rho_tri_aux {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hac : a ≤ c) :
    rho a b * rho b c ≤ rho a c := by
  rw [rho_of_le hac]
  rcases le_total b a with h1 | h1
  · rw [rho_comm a b, rho_of_le h1, rho_of_le (h1.trans hac), div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul h1 h1 hb.le ha.le, mul_pos ha hc]
  · rcases le_total b c with h2 | h2
    · rw [rho_of_le h1, rho_of_le h2, div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [rho_of_le h1, rho_comm b c, rho_of_le h2, div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul h2 h2 hc.le hb.le, mul_pos ha hc,
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h2 hc.le hb.le) ha.le]

lemma rho_tri {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    rho a b * rho b c ≤ rho a c := by
  rcases le_total a c with h | h
  · exact rho_tri_aux ha hb hc h
  · rw [rho_comm a c, rho_comm a b, rho_comm b c, mul_comm]
    exact rho_tri_aux hc hb ha h

lemma rho_lower {a b l : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hl : 0 ≤ l) :
    1 - (a + b) / (l + 1) ≤ rho (a + l) (b + l) := by
  have key : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → a ≤ b →
      1 - (a + b) / (l + 1) ≤ (a + l) / (b + l) := by
    intro a b ha hb hab
    have h1 : (a + l) / (b + l) = 1 - (b - a) / (b + l) := by
      field_simp
      ring
    have h2 : (b - a) / (b + l) ≤ (a + b) / (l + 1) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  rcases le_total a b with h | h
  · rw [rho_of_le (by linarith)]
    exact key a b ha hb h
  · rw [rho_comm, rho_of_le (by linarith), add_comm a b]
    exact key b a hb ha h

noncomputable def L (x : ℝ) : ℕ := Nat.clog 2 ⌈x⌉₊

lemma L_one : L 1 = 0 := by simp [L]

lemma L_mono {x y : ℝ} (h : x ≤ y) : L x ≤ L y :=
  Nat.clog_mono_right 2 (Nat.ceil_mono h)

lemma L_half (x : ℝ) : L x ≤ L (x / 2) + 1 := by
  unfold L
  apply Nat.clog_le_of_le_pow
  have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) ⌈x / 2⌉₊
  have h2 : ⌈x⌉₊ ≤ 2 * ⌈x / 2⌉₊ := by
    apply Nat.ceil_le.2
    push_cast
    have := Nat.le_ceil (x / 2)
    linarith
  rw [pow_succ]
  omega

lemma L_tendsto : Tendsto (fun x : ℝ => (L x : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun b => ?_)
  filter_upwards [eventually_gt_atTop ((2 : ℝ) ^ b)] with x hx
  apply le_of_lt
  rw [L, Nat.lt_clog_iff_pow_lt (by norm_num)]
  apply Nat.lt_ceil.2
  push_cast
  exact hx

noncomputable def Fv (p q : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else rho ((p : ℝ) + 1 + L x) ((q : ℝ) + 1 + L x)

lemma Fv_nonpos (p q : ℕ) {x : ℝ} (h : x ≤ 0) : Fv p q x = 0 := by
  rw [Fv, if_pos h]

lemma Fv_pos (p q : ℕ) {x : ℝ} (h : 0 < x) :
    Fv p q x = rho ((p : ℝ) + 1 + L x) ((q : ℝ) + 1 + L x) := by
  rw [Fv, if_neg (not_le.2 h)]

lemma Fv_mem (p q : ℕ) (x : ℝ) : Fv p q x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases le_or_gt x 0 with h | h
  · rw [Fv_nonpos p q h]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [Fv_pos p q h]
    exact ⟨rho_nonneg (by positivity) (by positivity), rho_le_one (by positivity) (by positivity)⟩

lemma Fv_mono (p q : ℕ) : Monotone (Fv p q) := by
  intro x y hxy
  rcases le_or_gt x 0 with h | h
  · rw [Fv_nonpos p q h]
    exact (Fv_mem p q y).1
  · rw [Fv_pos p q h, Fv_pos p q (lt_of_lt_of_le h hxy)]
    exact rho_shift (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast L_mono hxy)

lemma Fv_one (p q : ℕ) : Fv p q 1 = rho ((p : ℝ) + 1) ((q : ℝ) + 1) := by
  rw [Fv_pos p q one_pos, L_one]
  simp

lemma Fv_self (p : ℕ) {x : ℝ} (h : 0 < x) : Fv p p x = 1 := by
  rw [Fv_pos p p h]
  exact rho_self (by positivity)

lemma Fv_comm (p q : ℕ) (x : ℝ) : Fv p q x = Fv q p x := by
  unfold Fv
  rw [rho_comm]

lemma Fv_tri (p q r : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Fv p q x * Fv q r y ≤ Fv p r (x + y) := by
  rcases hx.eq_or_lt with h | h
  · rw [Fv_nonpos p q h.ge, zero_mul]
    exact (Fv_mem p r _).1
  rcases hy.eq_or_lt with h' | h'
  · rw [Fv_nonpos q r h'.ge, mul_zero]
    exact (Fv_mem p r _).1
  have hxy : 0 < x + y := by linarith
  have e1 : Fv p q x ≤ rho ((p : ℝ) + 1 + L (x + y)) ((q : ℝ) + 1 + L (x + y)) := by
    rw [← Fv_pos p q hxy]
    exact Fv_mono p q (by linarith)
  have e2 : Fv q r y ≤ rho ((q : ℝ) + 1 + L (x + y)) ((r : ℝ) + 1 + L (x + y)) := by
    rw [← Fv_pos q r hxy]
    exact Fv_mono q r (by linarith)
  rw [Fv_pos p r hxy]
  refine le_trans (mul_le_mul e1 e2 (Fv_mem q r y).1 (rho_nonneg (by positivity) (by positivity))) ?_
  exact rho_tri (by positivity) (by positivity) (by positivity)

lemma Fv_contr (p q : ℕ) {x : ℝ} (hx : 0 < x) :
    Fv p q x ≤ Fv (p + 1) (q + 1) (1 / 2 * x) := by
  have hx2 : 0 < 1 / 2 * x := by positivity
  rw [Fv_pos p q hx, Fv_pos _ _ hx2]
  have hL : (L x : ℝ) ≤ (L (1 / 2 * x) : ℝ) + 1 := by
    have := L_half x
    rw [show x / 2 = 1 / 2 * x by ring] at this
    exact_mod_cast this
  have := rho_shift (a := (p : ℝ) + 1) (b := (q : ℝ) + 1) (by positivity) (by positivity)
    (Nat.cast_nonneg (L x)) hL
  refine le_trans this (le_of_eq ?_)
  push_cast
  congr 1 <;> ring

lemma Fv_leftcont (p q : ℕ) (x : ℝ) : ∀ᶠ y in 𝓝[<] x, Fv p q y = Fv p q x := by
  rcases le_or_gt x 0 with h | h
  · refine eventually_nhdsWithin_of_forall fun y hy => ?_
    rw [Fv_nonpos p q h, Fv_nonpos p q (le_of_lt (lt_of_lt_of_le hy h))]
  · have hc : ⌈x⌉₊ ≠ 0 := (Nat.ceil_pos.2 h).ne'
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc
    have hnx : (n : ℝ) < x := Nat.lt_ceil.1 (by omega)
    filter_upwards [Ioo_mem_nhdsLT hnx] with y hy
    have hy0 : 0 < y := lt_of_le_of_lt (Nat.cast_nonneg n) hy.1
    have hceil : ⌈y⌉₊ = ⌈x⌉₊ := by
      apply le_antisymm (Nat.ceil_mono hy.2.le)
      have : n < ⌈y⌉₊ := Nat.lt_ceil.2 hy.1
      omega
    rw [Fv_pos p q hy0, Fv_pos p q h, L, L, hceil]

lemma Fv_atTop (p q : ℕ) : Tendsto (Fv p q) atTop (𝓝 1) := by
  have hg : Tendsto (fun x : ℝ => 1 - ((p : ℝ) + 1 + ((q : ℝ) + 1)) / ((L x : ℝ) + 1))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => (L x : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ L_tendsto
    have h2 := (tendsto_const_nhds (x := (p : ℝ) + 1 + ((q : ℝ) + 1))).div_atTop h1
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Fv_pos p q hx]
    exact rho_lower (by linarith [Nat.cast_nonneg (α := ℝ) p])
      (by linarith [Nat.cast_nonneg (α := ℝ) q]) (Nat.cast_nonneg _)
  · exact Eventually.of_forall fun x => (Fv_mem p q x).2

lemma Fv_atBot (p q : ℕ) : Tendsto (Fv p q) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  rw [Fv_nonpos p q hx]

lemma bound1 (a b : ℕ) (h : rho ((a : ℝ) + 1) ((b : ℝ) + 1) > 1 / 2) : b ≤ 2 * a + 1 := by
  by_contra hcon
  have hb : 2 * a + 2 ≤ b := by omega
  have hb' : (2 : ℝ) * a + 2 ≤ b := by exact_mod_cast hb
  have hab : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  rw [rho_of_le hab, gt_iff_lt, lt_div_iff₀ (by positivity)] at h
  linarith

lemma bound2_aux (a b B : ℕ) (hb : b ≤ B) (hab : a < b)
    (h : rho ((a : ℝ) + 1) ((b : ℝ) + 1) > 1 - 1 / ((B : ℝ) + 3)) : False := by
  have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have hb' : (b : ℝ) ≤ B := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  rw [rho_of_le (by linarith)] at h
  have h1 : ((a : ℝ) + 1) / ((b : ℝ) + 1) ≤ 1 - 1 / ((b : ℝ) + 1) := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 - 1 / ((b : ℝ) + 1)) * ((b : ℝ) + 1) = b := by
      field_simp
      ring
    rw [this]
    exact hab'
  have h2 : 1 / ((B : ℝ) + 3) ≤ 1 / ((b : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

lemma bound2 (a b B : ℕ) (ha : a ≤ B) (hb : b ≤ B)
    (h : rho ((a : ℝ) + 1) ((b : ℝ) + 1) > 1 - 1 / ((B : ℝ) + 3)) : a = b := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact (bound2_aux a b B hb h1 h).elim
  · exact h1
  · rw [rho_comm] at h
    exact (bound2_aux b a B ha h1 h).elim

noncomputable def F (p q : ℕ) (x : ℝ) : I := ⟨Fv p q x, Fv_mem p q x⟩

lemma F_val (p q : ℕ) (x : ℝ) : ((F p q x : I) : ℝ) = Fv p q x := rfl

lemma F_menger : OMA.S_mo_284437_c2.IsMenger F (fun a b : I => a * b) := by
  refine ⟨⟨fun a b => mul_comm a b, ?_, fun a b c => (mul_assoc a b c).symm, fun a => mul_one a⟩,
    fun p q => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a b c d h1 h2
    apply Subtype.coe_le_coe.1
    show (a : ℝ) * b ≤ c * d
    exact mul_le_mul h1 h2 b.2.1 c.2.1
  · intro x y hxy
    exact Subtype.coe_le_coe.1 (Fv_mono p q hxy)
  · intro x
    refine Tendsto.congr' (EventuallyEq.symm ?_) tendsto_const_nhds
    filter_upwards [Fv_leftcont p q x] with y hy
    exact Subtype.ext hy
  · exact tendsto_subtype_rng.2 (Fv_atBot p q)
  · exact tendsto_subtype_rng.2 (Fv_atTop p q)
  · intro p q
    exact Subtype.ext (Fv_nonpos p q le_rfl)
  · intro p q
    constructor
    · intro h
      have h1 : Fv p q 1 = 1 := congrArg Subtype.val (h 1 one_pos)
      rw [Fv_one] at h1
      have := rho_eq_one (by positivity) (by positivity) h1
      exact_mod_cast add_right_cancel this
    · rintro rfl x hx
      exact Subtype.ext (Fv_self p hx)
  · intro p q
    funext x
    exact Subtype.ext (Fv_comm p q x)
  · intro p q r x y hx hy
    apply Subtype.coe_le_coe.1
    exact Fv_tri p q r hx hy

lemma F_complete : OMA.S_mo_284437_c2.IsComplete F := by
  intro u hu
  obtain ⟨M, hM⟩ := hu 1 one_pos (1 / 2) (by norm_num)
  have hB : ∀ m ≥ M, u m ≤ 2 * u M + 1 := by
    intro m hm
    have := hM M le_rfl m hm
    rw [F_val, Fv_one] at this
    exact bound1 _ _ (by linarith)
  obtain ⟨M', hM'⟩ := hu 1 one_pos (1 / (((2 * u M + 1 : ℕ) : ℝ) + 3)) (by positivity)
  have hconst : ∀ n ≥ max M M', u n = u (max M M') := by
    intro n hn
    have := hM' n (le_trans (le_max_right _ _) hn) (max M M') (le_max_right _ _)
    rw [F_val, Fv_one] at this
    exact bound2 _ _ _ (hB n (le_trans (le_max_left _ _) hn)) (hB _ (le_max_left _ _)) this
  refine ⟨u (max M M'), fun ε hε lam hlam => ⟨max M M', fun n hn => ?_⟩⟩
  rw [hconst n hn, F_val, Fv_self _ hε]
  linarith

lemma F_contr : OMA.S_mo_284437_c2.IsContraction F Nat.succ := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun p q x hx => ?_⟩
  apply Subtype.coe_le_coe.1
  exact Fv_contr p q hx

end MO284437D

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284437_c2.main) := by
  intro h
  obtain ⟨p, hp, _⟩ := h ℕ ⟨0⟩ (fun a b => a * b) MO284437D.F Nat.succ
    (continuous_fst.mul continuous_snd) MO284437D.F_menger MO284437D.F_complete
    MO284437D.F_contr
  exact Nat.succ_ne_self p hp

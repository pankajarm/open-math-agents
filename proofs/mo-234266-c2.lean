import OMAStatements.S_mo_234266_c2

/-!
# Proof of `mo-234266-c2`

Credit: @pankajarm (the witness in conjunct (i) builds on `proofs/mo-234266.lean` by
@marcusbuffett, PR #76783).

Proves all four conjuncts of `OMA.S_mo_234266_c2.main`:
- Conjunct (i): explicit minimal witness `a = [0, 1, 0, 1, 0]`, `c = [1, 0, 0, 1]`,
  `b = [0, 1, 0, 1, 0, 0, 1]`, `t = 2`, `s = 2`.
- Conjunct (ii): Fine–Wilf's periodicity theorem applied to `rep a t` (which has both period
  `a.length` and period `b.length`) forces `t * a.length < a.length + b.length - gcd(|a|, |b|)`
  whenever `a` is minimal for `rep a t` and `c` is not a power of `a`.
- Conjunct (iii): when `c.length < a.length`, combining the Fine–Wilf bound with
  `s * b.length = t * a.length + c.length` forces `t = 2` and `s = 2`, and characterizes
  `rep a 2 ++ c = rep b 2` exactly in terms of `HasPeriod a (b.length - a.length)` and explicit
  formulas for `b` and `c`.
- Conjunct (iv): since `d = b.length - a.length = 1` would force `a` to be a unary power,
  minimality gives `2 ≤ d`, whence `4 ≤ c.length`, `5 ≤ a.length`, and `7 ≤ b.length`.
-/

open OMA.S_mo_234266_c2

@[simp] private theorem rep_zero {α : Type} (w : List α) : rep w 0 = [] := rfl

private theorem rep_succ {α : Type} (w : List α) (t : ℕ) : rep w (t + 1) = w ++ rep w t := by
  simp [rep, List.replicate_succ]

private theorem rep_two {α : Type} (w : List α) : rep w 2 = w ++ w := by
  simp [rep]

@[simp] private theorem rep_length {α : Type} (w : List α) (t : ℕ) :
    (rep w t).length = t * w.length := by
  simp [rep, List.length_flatten, List.map_replicate, List.sum_replicate]

private theorem rep_add {α : Type} (w : List α) (t₁ t₂ : ℕ) :
    rep w (t₁ + t₂) = rep w t₁ ++ rep w t₂ := by
  induction t₁ with
  | zero => simp
  | succ t₁ ih =>
    rw [Nat.succ_add, rep_succ, rep_succ, ih, List.append_assoc]

private theorem rep_mul {α : Type} (w : List α) (k t : ℕ) :
    rep (rep w k) t = rep w (k * t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [rep_succ, ih, Nat.mul_succ, Nat.add_comm, rep_add]

private theorem getElem_rep {α : Type} (w : List α) (t i : ℕ) (hw : 0 < w.length)
    (hi : i < (rep w t).length) :
    (rep w t)[i]'hi = w[i % w.length]'(Nat.mod_lt i hw) := by
  induction t generalizing i with
  | zero =>
    simp at hi
  | succ t ih =>
    have hrep : rep w (t + 1) = w ++ rep w t := rep_succ w t
    have hi' : i < (w ++ rep w t).length := by rwa [← hrep]
    have hget : (rep w (t + 1))[i]'hi = (w ++ rep w t)[i]'hi' := by
      congr 1
    rw [hget, List.getElem_append]
    split_ifs with hlt
    · congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · have hi2 : i - w.length < (rep w t).length := by
        simp only [List.length_append] at hi'
        omega
      rw [ih (i - w.length) hi2]
      congr 1
      have hsub : (i - w.length) + w.length = i := by omega
      conv_rhs => rw [← hsub]
      rw [Nat.add_mod_right]

private theorem hasPeriod_rep {α : Type} (w : List α) (t : ℕ) :
    HasPeriod (rep w t) w.length := by
  intro i hi
  by_cases hw : w.length = 0
  · simp [hw] at hi
  · have hwpos : 0 < w.length := Nat.pos_of_ne_zero hw
    rw [getElem_rep w t i hwpos (by omega), getElem_rep w t (i + w.length) hwpos hi]
    congr 1
    exact (Nat.add_mod_right i w.length).symm

private theorem hasPeriod_of_append {α : Type} (u c v : List α) (d : ℕ)
    (h : u ++ c = v) (hv : HasPeriod v d) : HasPeriod u d := by
  intro i hi
  have hi1 : i < v.length := by
    rw [← h, List.length_append]
    omega
  have hi2 : i + d < v.length := by
    rw [← h, List.length_append]
    omega
  have h1 : u[i]'(by omega) = v[i]'hi1 := by
    have h' : (u ++ c)[i]'(by rwa [h]) = v[i]'hi1 := by congr 1
    rw [← h', List.getElem_append_left (by omega)]
  have h2 : u[i + d]'hi = v[i + d]'hi2 := by
    have h' : (u ++ c)[i + d]'(by rwa [h]) = v[i + d]'hi2 := by congr 1
    rw [← h', List.getElem_append_left hi]
  rw [h1, h2]
  exact hv i hi2

private theorem hasPeriod_mul {α : Type} (u : List α) (d : ℕ) (hper : HasPeriod u d) :
    ∀ k i (hi : i + k * d < u.length), u[i]'(by omega) = u[i + k * d]'hi := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simp
  | succ k ih =>
    intro i hi
    have hi1 : i + k * d < u.length := by
      rw [Nat.succ_mul] at hi
      omega
    have hstep := hper (i + k * d) (by rw [Nat.succ_mul] at hi; omega)
    have heq : i + k * d + d = i + (k + 1) * d := by rw [Nat.succ_mul]; omega
    rw [ih i hi1, hstep]
    congr 1

private theorem hasPeriod_drop {α : Type} (u : List α) (p d : ℕ) (hper : HasPeriod u d) :
    HasPeriod (u.drop p) d := by
  intro i hi
  rw [List.length_drop] at hi
  rw [List.getElem_drop, List.getElem_drop]
  have h := hper (p + i) (by omega)
  convert h using 2
  omega

private theorem gcd_sub_self_right_eq (p q : ℕ) (h : p ≤ q) :
    Nat.gcd p (q - p) = Nat.gcd p q := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left p (q - p)) ?_
    have h1 := Nat.dvd_add (Nat.gcd_dvd_left p (q - p)) (Nat.gcd_dvd_right p (q - p))
    rwa [Nat.add_sub_of_le h] at h1
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left p q)
      (Nat.dvd_sub (Nat.gcd_dvd_right p q) (Nat.gcd_dvd_left p q))

private theorem fine_wilf_aux {α : Type} :
    ∀ n (u : List α) (p q : ℕ), p + q = n → 0 < p → 0 < q →
      HasPeriod u p → HasPeriod u q →
      p + q - Nat.gcd p q ≤ u.length →
      HasPeriod u (Nat.gcd p q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u p q hsum hp hq hper_p hper_q hlen
    have hstep : ∀ {a b : ℕ}, a + b = n → 0 < a → a < b →
        HasPeriod u a → HasPeriod u b → a + b - Nat.gcd a b ≤ u.length →
        HasPeriod u (Nat.gcd a b) := by
      intro a b hab ha hab_lt hper_a hper_b hlen_ab
      set b' := b - a
      have hb' : 0 < b' := by omega
      have hgcd : Nat.gcd a b' = Nat.gcd a b := gcd_sub_self_right_eq a b (le_of_lt hab_lt)
      have hdrop_a : HasPeriod (u.drop a) a := hasPeriod_drop u a a hper_a
      have hdrop_b' : HasPeriod (u.drop a) b' := by
        intro i hi
        rw [List.length_drop] at hi
        rw [List.getElem_drop, List.getElem_drop]
        have hib : i + b < u.length := by omega
        have ha_eq : u[i]'(by omega) = u[i + a]'(by omega) := hper_a i (by omega)
        have hb_eq : u[i]'(by omega) = u[i + b]'hib := hper_b i hib
        have hidx1 : a + i = i + a := by omega
        have hidx2 : a + (i + b') = i + b := by omega
        calc
          u[a + i]'(by omega) = u[i + a]'(by omega) := by congr 1
          _ = u[i]'(by omega) := ha_eq.symm
          _ = u[i + b]'hib := hb_eq
          _ = u[a + (i + b')]'(by omega) := by congr 1; exact hidx2.symm
      have hlen' : a + b' - Nat.gcd a b' ≤ (u.drop a).length := by
        rw [List.length_drop, hgcd]
        omega
      have hdrop_g : HasPeriod (u.drop a) (Nat.gcd a b) := by
        rw [← hgcd]
        exact ih (a + b') (by omega) (u.drop a) a b' rfl ha hb' hdrop_a hdrop_b' hlen'
      set g := Nat.gcd a b
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
      have hg_dvd_b' : g ∣ b' := by
        rw [← hgcd]
        exact Nat.gcd_dvd_right a b'
      have hg_le_b' : g ≤ b' := Nat.le_of_dvd hb' hg_dvd_b'
      have h2a : 2 * a ≤ u.length := by omega
      intro i hi
      by_cases hia : a ≤ i
      · have hi' : (i - a) + g < (u.drop a).length := by
          rw [List.length_drop]
          omega
        have h := hdrop_g (i - a) hi'
        rw [List.getElem_drop, List.getElem_drop] at h
        convert h using 2 <;> omega
      · have hia_lt : i + a < u.length := by omega
        have ha_eq : u[i]'(by omega) = u[i + a]'hia_lt := hper_a i hia_lt
        by_cases higa : a ≤ i + g
        · obtain ⟨m, hm⟩ := Nat.gcd_dvd_left a b
          have hm1 : 1 ≤ m := by
            by_contra h0
            have : m = 0 := by omega
            subst this
            omega
          have hmg : m * g = a := by rw [Nat.mul_comm, ← hm]
          have hmul : (m - 1) * g + g = a := by
            rw [← hmg]
            cases m with
            | zero => omega
            | succ m => rw [Nat.add_sub_cancel, Nat.succ_mul]
          have hdrop_mul := hasPeriod_mul (u.drop a) g hdrop_g (m - 1) (i + g - a) (by
            rw [List.length_drop]
            omega)
          rw [List.getElem_drop, List.getElem_drop] at hdrop_mul
          have h1 : a + (i + g - a) = i + g := by omega
          have h2 : a + (i + g - a + (m - 1) * g) = i + a := by omega
          rw [ha_eq]
          calc
            u[i + a]'hia_lt = u[a + (i + g - a + (m - 1) * g)]'(by omega) := by congr 1; exact h2.symm
            _ = u[a + (i + g - a)]'(by omega) := hdrop_mul.symm
            _ = u[i + g]'hi := by congr 1
        · have hig_lt : (i + g) + a < u.length := by omega
          have h1 : u[i + g]'hi = u[(i + g) + a]'hig_lt := hper_a (i + g) hig_lt
          have hdrop_step := hdrop_g i (by rw [List.length_drop]; omega)
          rw [List.getElem_drop, List.getElem_drop] at hdrop_step
          rw [ha_eq, h1]
          calc
            u[i + a]'hia_lt = u[a + i]'(by omega) := by congr 1; omega
            _ = u[a + (i + g)]'(by omega) := hdrop_step
            _ = u[(i + g) + a]'hig_lt := by congr 1; omega
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact hstep hsum hp hpq hper_p hper_q hlen
    · simpa [Nat.gcd_self] using hper_p
    · rw [Nat.gcd_comm]
      have hlen' : q + p - Nat.gcd q p ≤ u.length := by
        rw [Nat.gcd_comm, Nat.add_comm]
        exact hlen
      exact hstep (by omega) hq hqp hper_q hper_p hlen'

private theorem fine_wilf {α : Type} (u : List α) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hper_p : HasPeriod u p) (hper_q : HasPeriod u q)
    (hlen : p + q - Nat.gcd p q ≤ u.length) :
    HasPeriod u (Nat.gcd p q) :=
  fine_wilf_aux (p + q) u p q rfl hp hq hper_p hper_q hlen

private theorem eq_rep_take_of_hasPeriod_dvd {α : Type} (u : List α) (g : ℕ)
    (hg : 0 < g) (hdvd : g ∣ u.length) (hper : HasPeriod u g) :
    u = rep (u.take g) (u.length / g) := by
  by_cases hu : u.length = 0
  · have hu' : u = [] := List.eq_nil_of_length_eq_zero hu
    subst hu'
    simp
  · have hgu : g ≤ u.length := Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hdvd
    have htake_len : (u.take g).length = g := by simp [hgu]
    apply List.ext_getElem
    · rw [rep_length, htake_len, Nat.div_mul_cancel hdvd]
    · intro i hi1 hi2
      rw [getElem_rep (u.take g) (u.length / g) i (by omega) hi2]
      rw [List.getElem_take]
      have hmul := hasPeriod_mul u g hper (i / g) (i % g) (by
        have hdiv : i % g + g * (i / g) = i := Nat.mod_add_div i g
        rw [Nat.mul_comm] at hdiv
        omega)
      have hidx : i % g + i / g * g = i := by
        have hdiv : i % g + g * (i / g) = i := Nat.mod_add_div i g
        rw [Nat.mul_comm] at hdiv
        exact hdiv
      have hmod_eq : i % (u.take g).length = i % g := by rw [htake_len]
      calc
        u[i]'hi1 = u[i % g + i / g * g]'(by omega) := by congr 1; exact hidx.symm
        _ = u[i % g]'(by omega) := hmul.symm
        _ = u[i % (u.take g).length]'(by omega) := by congr 1; exact hmod_eq.symm

/-- Part (ii): general Fine–Wilf necessary conditions for any nontrivial extension. -/
private theorem part2 {α : Type} (a c b : List α) (t s : ℕ)
    (ha : a ≠ []) (hb : b ≠ []) (ht : 1 < t) (hs : 1 < s)
    (hmin : ∀ (w : List α) (r : ℕ), rep w r = rep a t → a.length ≤ w.length)
    (hc_nontriv : ∀ v : ℕ, c ≠ rep a v)
    (heq : rep a t ++ c = rep b s) :
    t * a.length < a.length + b.length - Nat.gcd a.length b.length ∧
    a.length < b.length ∧
    t * a.length < 2 * b.length := by
  have hapos : 0 < a.length := List.length_pos_iff.mpr ha
  have hbpos : 0 < b.length := List.length_pos_iff.mpr hb
  have hgpos : 0 < Nat.gcd a.length b.length := Nat.gcd_pos_of_pos_left b.length hapos
  have hfw : t * a.length < a.length + b.length - Nat.gcd a.length b.length := by
    by_contra hge
    push Not at hge
    have hper_a : HasPeriod (rep a t) a.length := hasPeriod_rep a t
    have hper_b : HasPeriod (rep a t) b.length :=
      hasPeriod_of_append (rep a t) c (rep b s) b.length heq (hasPeriod_rep b s)
    have hlen : a.length + b.length - Nat.gcd a.length b.length ≤ (rep a t).length := by
      rw [rep_length]
      exact hge
    have hper_g : HasPeriod (rep a t) (Nat.gcd a.length b.length) :=
      fine_wilf (rep a t) a.length b.length hapos hbpos hper_a hper_b hlen
    set g := Nat.gcd a.length b.length
    have hg_dvd_a : g ∣ a.length := Nat.gcd_dvd_left a.length b.length
    have hg_dvd_len : g ∣ (rep a t).length := by
      rw [rep_length]
      exact dvd_mul_of_dvd_right hg_dvd_a t
    have hrep_g := eq_rep_take_of_hasPeriod_dvd (rep a t) g hgpos hg_dvd_len hper_g
    have hle_take : a.length ≤ ((rep a t).take g).length :=
      hmin ((rep a t).take g) ((rep a t).length / g) hrep_g.symm
    have hg_le_a : g ≤ a.length := Nat.le_of_dvd hapos hg_dvd_a
    have htake_le : ((rep a t).take g).length ≤ g := List.length_take_le g (rep a t)
    have hga : g = a.length := by omega
    have ha_dvd_b : a.length ∣ b.length := by
      rw [← hga]
      exact Nat.gcd_dvd_right a.length b.length
    have hb_le : b.length ≤ t * a.length := by omega
    obtain ⟨k, hk⟩ := ha_dvd_b
    have hkt : k ≤ t := by
      have : a.length * k ≤ t * a.length := by rw [← hk]; exact hb_le
      nlinarith
    have hb_eq : b = rep a k := by
      apply List.ext_getElem
      · rw [rep_length, hk, Nat.mul_comm]
      · intro i hi1 hi2
        have hi_repb : i < (rep b s).length := by
          rw [rep_length]
          nlinarith
        have hi_repa : i < (rep a t).length := by
          rw [rep_length]
          omega
        have h1 : b[i]'hi1 = (rep b s)[i]'hi_repb := by
          rw [getElem_rep b s i hbpos hi_repb]
          congr 1
          exact (Nat.mod_eq_of_lt hi1).symm
        have h2 : (rep b s)[i]'hi_repb = (rep a t)[i]'hi_repa := by
          have h' : (rep a t ++ c)[i]'(by rwa [heq]) = (rep b s)[i]'hi_repb := by congr 1
          rw [← h', List.getElem_append_left hi_repa]
        rw [h1, h2, getElem_rep a t i hapos hi_repa, getElem_rep a k i hapos hi2]
    have hrep_eq : rep a t ++ c = rep a (k * s) := by
      rw [heq, hb_eq, rep_mul]
    have hlen_eq : t * a.length + c.length = (k * s) * a.length := by
      have := congrArg List.length hrep_eq
      simpa [List.length_append, rep_length] using this
    have htks : t ≤ k * s := by nlinarith
    have hsplit : rep a (k * s) = rep a t ++ rep a (k * s - t) := by
      rw [← rep_add, Nat.add_sub_of_le htks]
    rw [hsplit] at hrep_eq
    exact hc_nontriv (k * s - t) (List.append_cancel_left hrep_eq)
  refine ⟨hfw, ?_, ?_⟩
  · have h2a : 2 * a.length ≤ t * a.length := Nat.mul_le_mul_right a.length ht
    omega
  · have h2a : 2 * a.length ≤ t * a.length := Nat.mul_le_mul_right a.length ht
    omega

private theorem take_append_eq_append_drop {α : Type} (a : List α) (d : ℕ)
    (hd : d ≤ a.length) (hper : HasPeriod a d) :
    a.take d ++ a = a ++ a.drop (a.length - d) := by
  apply List.ext_getElem
  · simp [hd]
    omega
  · intro i hi1 hi2
    have hlen1 : (a.take d).length = d := by simp [hd]
    rw [List.getElem_append, List.getElem_append]
    split_ifs with h1 h2 h2
    · rw [List.getElem_take]
    · omega
    · have hi_d : i - (a.take d).length + d = i := by omega
      have h := hper (i - (a.take d).length) (by omega)
      convert h using 2
      exact hi_d.symm
    · rw [List.getElem_drop]
      congr 1
      omega

/-- Part (iii): exact characterization when `c.length < a.length`. -/
private theorem part3 {α : Type} (a c b : List α) (t s : ℕ)
    (ha : a ≠ []) (hb : b ≠ []) (ht : 1 < t) (hs : 1 < s)
    (hmin : ∀ (w : List α) (r : ℕ), rep w r = rep a t → a.length ≤ w.length)
    (hc_ne : c ≠ []) (hc_lt : c.length < a.length) (hc_nontriv : ∀ v : ℕ, c ≠ rep a v) :
    rep a t ++ c = rep b s ↔
      t = 2 ∧ s = 2 ∧
      0 < b.length - a.length ∧ 2 * (b.length - a.length) < a.length ∧
      HasPeriod a (b.length - a.length) ∧
      b = a ++ a.take (b.length - a.length) ∧
      c = a.drop (a.length - (b.length - a.length)) ++ a.take (b.length - a.length) := by
  have hapos : 0 < a.length := List.length_pos_iff.mpr ha
  have hcpos : 0 < c.length := List.length_pos_iff.mpr hc_ne
  constructor
  · intro heq
    have h2 := part2 a c b t s ha hb ht hs hmin hc_nontriv heq
    have hgpos : 0 < Nat.gcd a.length b.length :=
      Nat.gcd_pos_of_pos_left b.length hapos
    have hlen_eq : t * a.length + c.length = s * b.length := by
      have := congrArg List.length heq
      simpa [List.length_append, rep_length] using this
    have hfw : t * a.length + 1 ≤ a.length + b.length - 1 := by omega
    have hb_lb : (t - 1) * a.length + 1 ≤ b.length := by
      have : (t - 1) * a.length + a.length = t * a.length := by
        cases t with
        | zero => omega
        | succ t => rw [Nat.add_sub_cancel, Nat.succ_mul]
      omega
    have hsb_lt : s * b.length < (t + 1) * a.length := by
      rw [Nat.succ_mul]
      omega
    have hmul_lb : s * ((t - 1) * a.length + 1) < (t + 1) * a.length :=
      lt_of_le_of_lt (Nat.mul_le_mul_left s hb_lb) hsb_lt
    have ht2 : t = 2 := by
      by_contra hne
      have ht3 : 3 ≤ t := by omega
      have h1 : 2 * ((t - 1) * a.length + 1) ≤ s * ((t - 1) * a.length + 1) :=
        Nat.mul_le_mul_right _ hs
      have h2' : (t + 1) * a.length ≤ 2 * ((t - 1) * a.length) := by
        have h3 : t + 1 ≤ 2 * (t - 1) := by omega
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right a.length h3
      omega
    subst ht2
    have hs2 : s = 2 := by
      by_contra hne
      have hs3 : 3 ≤ s := by omega
      have h1 : 3 * (a.length + 1) ≤ s * ((2 - 1) * a.length + 1) := by
        have : (2 - 1) * a.length + 1 = a.length + 1 := by omega
        rw [this]
        exact Nat.mul_le_mul_right _ hs3
      omega
    subst hs2
    set d := b.length - a.length
    have hd_pos : 0 < d := by omega
    have h2d_eq : 2 * d = c.length := by omega
    have h2d_lt : 2 * d < a.length := by omega
    rw [rep_two, rep_two] at heq
    have hb_eq : b = a ++ a.take d := by
      apply List.ext_getElem
      · simp [show d ≤ a.length by omega]
        omega
      · intro i hi1 hi2
        have hi_bb : i < (b ++ b).length := by rw [List.length_append]; omega
        have hi_aa : i < (a ++ a).length := by rw [List.length_append]; omega
        have h1 : b[i]'hi1 = (b ++ b)[i]'hi_bb := (List.getElem_append_left hi1).symm
        have h2' : (b ++ b)[i]'hi_bb = (a ++ a)[i]'hi_aa := by
          have h' : (a ++ a ++ c)[i]'(by rwa [heq]) = (b ++ b)[i]'hi_bb := by congr 1
          rw [← h', List.getElem_append_left hi_aa]
        rw [h1, h2', List.getElem_append, List.getElem_append]
        split_ifs with hlt
        · rfl
        · rw [List.getElem_take]
    have hcancel : a ++ c = a.take d ++ a ++ a.take d := by
      have h1 : a ++ (a ++ c) = a ++ (a.take d ++ a ++ a.take d) := by
        calc
          a ++ (a ++ c) = a ++ a ++ c := (List.append_assoc a a c).symm
          _ = b ++ b := heq
          _ = (a ++ a.take d) ++ (a ++ a.take d) := by rw [hb_eq]
          _ = a ++ (a.take d ++ a ++ a.take d) := by simp [List.append_assoc]
      exact List.append_cancel_left h1
    have hper_a : HasPeriod a d := by
      intro i hi
      have htd : (a.take d).length = d := by simp [show d ≤ a.length by omega]
      have h1 : (a ++ c)[i + d]'(by rw [List.length_append]; omega) = a[i + d]'hi :=
        List.getElem_append_left hi
      have hi_rhs : i + d < (a.take d ++ a ++ a.take d).length := by
        rw [← hcancel, List.length_append]; omega
      have h2' : (a.take d ++ a ++ a.take d)[i + d]'hi_rhs = a[i]'(by omega) := by
        rw [List.getElem_append_left (by rw [List.length_append, htd]; omega)]
        rw [List.getElem_append_right (by omega)]
        congr 1
        omega
      have h3 : (a ++ c)[i + d]'(by rw [List.length_append]; omega) =
          (a.take d ++ a ++ a.take d)[i + d]'hi_rhs := by congr 1
      rw [← h2', ← h3, h1]
    have hc_eq : c = a.drop (a.length - d) ++ a.take d := by
      have hswap := take_append_eq_append_drop a d (by omega) hper_a
      rw [hswap, List.append_assoc] at hcancel
      exact List.append_cancel_left hcancel
    exact ⟨rfl, rfl, hd_pos, h2d_lt, hper_a, hb_eq, hc_eq⟩
  · rintro ⟨rfl, rfl, hd_pos, h2d_lt, hper_a, hb_eq, hc_eq⟩
    set d := b.length - a.length
    have hswap := take_append_eq_append_drop a d (by omega) hper_a
    rw [rep_two, rep_two, hb_eq, hc_eq]
    calc
      a ++ a ++ (a.drop (a.length - d) ++ a.take d)
          = a ++ (a ++ a.drop (a.length - d)) ++ a.take d := by simp [List.append_assoc]
      _ = a ++ (a.take d ++ a) ++ a.take d := by rw [hswap]
      _ = a ++ a.take d ++ (a ++ a.take d) := by simp [List.append_assoc]

/-- Part (iv): sharp minimum lengths when `c.length < a.length`. -/
private theorem part4 {α : Type} (a c b : List α) (t s : ℕ)
    (ha : a ≠ []) (hb : b ≠ []) (ht : 1 < t) (hs : 1 < s)
    (hmin : ∀ (w : List α) (r : ℕ), rep w r = rep a t → a.length ≤ w.length)
    (hc_ne : c ≠ []) (hc_lt : c.length < a.length) (hc_nontriv : ∀ v : ℕ, c ≠ rep a v)
    (heq : rep a t ++ c = rep b s) :
    4 ≤ c.length ∧ 5 ≤ a.length ∧ 7 ≤ b.length := by
  obtain ⟨rfl, rfl, hd_pos, h2d_lt, hper_a, hb_eq, hc_eq⟩ :=
    (part3 a c b t s ha hb ht hs hmin hc_ne hc_lt hc_nontriv).mp heq
  set d := b.length - a.length
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    rw [hd1] at hper_a
    have hrep1 := eq_rep_take_of_hasPeriod_dvd a 1 (by omega) (one_dvd a.length) hper_a
    have hrep2 : rep (a.take 1) (a.length / 1 * 2) = rep a 2 := by
      rw [← rep_mul, ← hrep1]
    have hle := hmin (a.take 1) (a.length / 1 * 2) hrep2
    have htl : (a.take 1).length ≤ 1 := List.length_take_le 1 a
    omega
  have hc_len : c.length = 2 * d := by
    rw [hc_eq, List.length_append, List.length_drop, List.length_take]
    omega
  have hb_len : b.length = a.length + d := by
    rw [hb_eq, List.length_append, List.length_take]
    omega
  omega

/-- Part (i): exact statement of `mo-234266` via the minimal 5-letter witness. -/
private theorem part1 :
    ∃ (a c b : List ℕ) (t s : ℕ),
      1 < a.length ∧ 1 < t ∧
      (∀ (w : List ℕ) (r : ℕ), rep w r = rep a t → a.length ≤ w.length) ∧
      c ≠ [] ∧ c.length < a.length ∧ (∀ v : ℕ, c ≠ rep a v) ∧
      1 < b.length ∧ 1 < s ∧ (∀ x ∈ b, x ∈ a) ∧
      rep a t ++ c = rep b s := by
  refine ⟨[0, 1, 0, 1, 0], [1, 0, 0, 1], [0, 1, 0, 1, 0, 0, 1], 2, 2,
    by decide, by decide, ?_, by decide, by decide, ?_, by decide, by decide, by decide, by decide⟩
  · intro w r h
    have hlen : r * w.length = 10 := by simpa using congrArg List.length h
    by_contra! hshort
    change w.length < 5 at hshort
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hlen : r ≠ 0)
    have hw : w = (rep [0, 1, 0, 1, 0] 2).take w.length := by
      rw [← h]
      simp [rep, List.replicate_succ]
    interval_cases w.length <;> try omega
    · have hr : r = 9 := by omega
      subst r
      rw [hw] at h
      exact absurd h (by decide)
    · have hr : r = 4 := by omega
      subst r
      rw [hw] at h
      exact absurd h (by decide)
  · intro v h
    have hl : 4 = v * 5 := by simpa using congrArg List.length h
    omega

theorem OMA.solution : type_of% @OMA.S_mo_234266_c2.main :=
  ⟨part1, part2, part3, part4⟩

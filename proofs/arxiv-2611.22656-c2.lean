import OMAStatements.S_arxiv_2611_22656_c2
import Mathlib

/-!
Proof of `OMA.S_arxiv_2611_22656_c2.main` by `@pankajarm`.

Part 1 adapts the proof of the Erdős/Cilleruelo-Ruzsa lower bound and Golomb-to-real inclusion from
the upstream proof of `arxiv-2611.22656` by `@marcusbuffett` (PR #55499), as shortened on upstream
main by `@oneski` (PR #213105).

Part 2 proves the headline Singer-ruler chamber uniqueness conjecture of Esther Notik
(arXiv:2611.22656, Section 7) for every cyclic perfect difference set cut at a largest cyclic gap
(gapwise dominance and unique shortest point in its chamber, following H. Ma and W. Zhang,
doi:10.5281/zenodo.24446067, and S. Levinstein, doi:10.5281/zenodo.24536094), together with a
complete proof of Singer's theorem (existence of a cyclic perfect difference set of size `q + 1`
modulo `q^2 + q + 1` for every prime power `q`), preservation under coprime dilations, existence of
largest-gap cuts, and the resulting quadratic upper bounds on `G_Z(n)`.

Part 3 proves Propositions 1 and 2 of arXiv:2611.22656 via exact dual certificates: a non-integral
unique chamber optimum at `n = 7` (length `42`) and a non-largest-gap cut of a Singer cyclic
perfect difference set modulo `133 = 11^2 + 11 + 1` (`n = 12`, length `132`) whose chamber's unique
shortest point is half-integral and strictly shorter (length `121`).

Part 4 proves exact agreement `G_R(n) = G_Z(n)` for `2 ≤ n ≤ 7` (`1, 3, 6, 11, 17, 25`) via the
packing lower bound (`n ≤ 4`) and a verified exact-integer branch-and-bound dual certificate checker
(`n = 5, 6, 7`).
-/

open OMA.S_arxiv_2611_22656_c2
open Finset

namespace OMA_arxiv_2611_22656_c2_Proof

/-! ## Part 1. Parent theorem (Erdős/Cilleruelo-Ruzsa lower bound and integer-to-real inclusion) -/

private lemma sum_ge_of_sep {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (S : Finset ι)
    (h1 : ∀ a ∈ S, 1 ≤ f a) (h2 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ |f a - f b|) :
    (S.card : ℝ) * (S.card + 1) / 2 ≤ ∑ a ∈ S, f a := by
  have key : ∀ T : Finset ι, T ⊆ S → (T.card : ℝ) * (T.card + 1) / 2 ≤ ∑ a ∈ T, f a ∧
      (T.Nonempty → ∃ b ∈ T, (T.card : ℝ) ≤ f b) := by
    intro T
    induction T using Finset.induction_on_max_value f with
    | empty => intro _; simp
    | insert a s ha hmax ih =>
      intro hsub
      have hs : s ⊆ S := (Finset.subset_insert a s).trans hsub
      have haS : a ∈ S := hsub (Finset.mem_insert_self a s)
      obtain ⟨ih1, ih2⟩ := ih hs
      have hcard : ((insert a s).card : ℝ) = s.card + 1 := by
        rw [Finset.card_insert_of_notMem ha]; push_cast; ring
      have hfa : (s.card : ℝ) + 1 ≤ f a := by
        rcases s.eq_empty_or_nonempty with he | hne
        · subst he; simpa using h1 a haS
        · obtain ⟨b, hb, hbv⟩ := ih2 hne
          have hab : a ≠ b := fun h => ha (h ▸ hb)
          have h3 := h2 a haS b (hs hb) hab
          have hle := hmax b hb
          rw [abs_of_nonneg (by linarith)] at h3
          linarith
      refine ⟨?_, fun _ => ⟨a, Finset.mem_insert_self a s, by rw [hcard]; exact hfa⟩⟩
      rw [Finset.sum_insert ha, hcard]
      nlinarith
  exact (key S le_rfl).1

private lemma window_sum {n : ℕ} {x : ℕ → ℝ} (h : IsRealRuler n x) (k : ℕ) (hk : k + 1 < n) :
    ∑ i ∈ range (n - (k + 1)), (x (i + (k + 1)) - x i) ≤ (k + 1) * (x (n - 1) - x 0) := by
  have tele : ∀ i, x (i + (k + 1)) - x i = ∑ j ∈ range (k + 1), (x (i + j + 1) - x (i + j)) := by
    intro i
    have := Finset.sum_range_sub (fun j => x (i + j)) (k + 1)
    simp only [add_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_assoc]
  simp_rw [tele]
  rw [Finset.sum_comm]
  have inner : ∀ j ∈ range (k + 1),
      ∑ i ∈ range (n - (k + 1)), (x (i + j + 1) - x (i + j)) ≤ x (n - 1) - x 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e : ∑ i ∈ range (n - (k + 1)), (x (i + j + 1) - x (i + j))
        = x (n - (k + 1) + j) - x j := by
      have := Finset.sum_range_sub (fun i => x (i + j)) (n - (k + 1))
      simp only [zero_add] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; ring
    rw [e]
    have h1 : x (n - (k + 1) + j) ≤ x (n - 1) := by
      rcases (show n - (k + 1) + j ≤ n - 1 by omega).lt_or_eq with h' | h'
      · linarith [h.1 _ _ h' (by omega)]
      · rw [h']
    have h2 : x 0 ≤ x j := by
      rcases j.eq_zero_or_pos with rfl | h'
      · rfl
      · linarith [h.1 0 j h' (by omega)]
    linarith
  calc ∑ j ∈ range (k + 1), ∑ i ∈ range (n - (k + 1)), (x (i + j + 1) - x (i + j))
      ≤ ∑ j ∈ range (k + 1), (x (n - 1) - x 0) := Finset.sum_le_sum inner
    _ = (k + 1) * (x (n - 1) - x 0) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

private lemma gs (m : ℕ) (a b : ℝ) :
    ∑ k ∈ range m, (a + (k + 1) * b) = m * a + m * (m + 1) / 2 * b := by
  induction m with
  | zero => simp
  | succ k ih => simp [sum_range_succ, ih]; ring

private theorem lower_bound (n : ℕ) (x : ℕ → ℝ) (h : IsRealRuler n x) :
    (n : ℝ) * (Real.sqrt n - 1) ^ 2 ≤ x (n - 1) - x 0 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp
    · simp
  set m := Nat.sqrt n with hm
  have hm1 : 1 ≤ m := by rw [hm, Nat.le_sqrt]; omega
  have hmn : m < n := Nat.sqrt_lt_self (by omega)
  set L := x (n - 1) - x 0 with hL
  let P : Finset (Σ _ : ℕ, ℕ) := (range m).sigma (fun k => range (n - (k + 1)))
  let f : (Σ _ : ℕ, ℕ) → ℝ := fun p => x (p.2 + (p.1 + 1)) - x p.2
  have hmemP : ∀ p ∈ P, p.1 < m ∧ p.2 + (p.1 + 1) < n := by
    intro p hp
    simp only [P, Finset.mem_sigma, Finset.mem_range] at hp
    omega
  have hf1 : ∀ p ∈ P, 1 ≤ f p := by
    intro p hp
    have := hmemP p hp
    exact h.1 _ _ (by omega) this.2
  have hf2 : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ |f p - f q| := by
    intro p hp q hq hpq
    have hp' := hmemP p hp
    have hq' := hmemP q hq
    refine h.2 _ _ _ _ (by omega) hp'.2 (by omega) hq'.2 ?_
    intro he
    apply hpq
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp only [Prod.mk.injEq] at he
    have e2 : p2 = q2 := he.1
    have e1 : p1 = q1 := by omega
    subst e1 e2; rfl
  have hcardP : (P.card : ℝ) = m * n - m * (m + 1) / 2 := by
    trans ∑ k ∈ range m, ((n : ℝ) + (k + 1) * -1)
    · push_cast [P, card_sigma, card_range]
      exact sum_congr rfl fun k hk => by rw [Nat.cast_sub (by simp at hk; omega)]; push_cast; ring
    · rw [gs]; ring
  have hsumP : ∑ p ∈ P, f p ≤ m * (m + 1) / 2 * L := by
    simp only [P, f, Finset.sum_sigma]
    calc _ ≤ ∑ k ∈ range m, (0 + ((k : ℝ) + 1) * L) := sum_le_sum fun k hk => by
          simp at hk; simpa using window_sum h k (by omega)
      _ = _ := by rw [gs]; ring
  have hlow := sum_ge_of_sep f P hf1 hf2
  rw [hcardP] at hlow
  set s := Real.sqrt n with hs
  have hs2 : s ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hms : (m : ℝ) ≤ s := Real.nat_sqrt_le_real_sqrt
  have hsm : s < m + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hu : 0 ≤ 1 - (m + 1 - s) ^ 2 := by nlinarith
  have hid : (m * n - m * (m + 1) / 2) * (m * n - m * (m + 1) / 2 + 1) - m * (m + 1) * (n * (s - 1) ^ 2)
      = m * (s ^ 2 * (1 - (m + 1 - s) ^ 2) + (m + 1) * (m + 2) * (m - 1) / 4) := by
    rw [← hs2]; ring
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < m * (m + 1))
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg s)) hu,
    mul_nonneg (by positivity : (0 : ℝ) ≤ m * (m + 1) * (m + 2)) (sub_nonneg.2 hm1')]

private theorem golomb_real (n : ℕ) (a : ℕ → ℤ) (h : IsGolombRuler n a) :
    IsRealRuler n (fun i => (a i : ℝ)) := by
  refine ⟨fun i j hij hj => ?_, fun i j k l hij hj hkl hl hne => ?_⟩
  · have := h.1 i j hij hj
    dsimp only
    norm_cast
    omega
  · have := h.2 i j k l hij hj hkl hl
    dsimp only
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 fun e => hne (by rw [(this e).1, (this e).2]))

/-! ## Part 2. Cyclic perfect difference sets, Singer's theorem, and chamber uniqueness -/

private lemma cyclic_cut_bounds {N n : ℕ} {D : Finset (ZMod N)} {a : ℕ → ℤ}
    (hcut : IsCyclicCut N n D a) {i : ℕ} (hi : i < n) :
    0 ≤ a i ∧ a i ≤ a (n - 1) ∧ a i < N := by
  obtain ⟨ha0, hinc, hlt, _⟩ := hcut
  have h1 : 0 ≤ a i := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · omega
    · linarith [hinc 0 i hpos hi]
  have h2 : a i ≤ a (n - 1) := by
    rcases eq_or_lt_of_le (show i ≤ n - 1 by omega) with rfl | hlt'
    · exact le_rfl
    · exact le_of_lt (hinc i (n - 1) hlt' (by omega))
  exact ⟨h1, h2, lt_of_le_of_lt h2 hlt⟩

private lemma int_cast_zmod_eq_iff {N : ℕ} {x y : ℤ}
    (hx0 : 0 ≤ x) (hxN : x < N) (hy0 : 0 ≤ y) (hyN : y < N) :
    (x : ZMod N) = (y : ZMod N) ↔ x = y := by
  constructor
  · intro h
    have hdvd : (N : ℤ) ∣ x - y := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [h]
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  · intro h; rw [h]

private lemma cyclic_cut_golomb {N n : ℕ} {D : Finset (ZMod N)} {a : ℕ → ℤ}
    (_hN : 2 ≤ N) (_hn : 2 ≤ n) (hD : IsCyclicPerfectDiffSet N D) (hcut : IsCyclicCut N n D a) :
    IsGolombRuler n a := by
  refine ⟨hcut.2.1, fun i j k l hij hj hkl hl heq => ?_⟩
  obtain ⟨s, hs⟩ := hcut.2.2.2
  have hi := cyclic_cut_bounds hcut (by omega : i < n)
  have hj' := cyclic_cut_bounds hcut hj
  have hk := cyclic_cut_bounds hcut (by omega : k < n)
  have hl' := cyclic_cut_bounds hcut hl
  have hdiff_pos : 0 < a j - a i := sub_pos.mpr (hcut.2.1 i j hij hj)
  have hdiff_lt : a j - a i < N := by omega
  have hd_ne : ((a j - a i : ℤ) : ZMod N) ≠ 0 := by
    intro h0
    have := (int_cast_zmod_eq_iff (le_of_lt hdiff_pos) hdiff_lt le_rfl (by omega)).mp
      (by simpa using h0)
    omega
  have hmem : ∀ m (hm : m < n), (a m : ZMod N) + s ∈ D := by
    intro m hm
    rw [← hs]
    exact Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩
  obtain ⟨p, _, hp_uniq⟩ := hD ((a j - a i : ℤ) : ZMod N) hd_ne
  have h1 : (((a j : ZMod N) + s), ((a i : ZMod N) + s)) = p := by
    apply hp_uniq
    refine ⟨hmem j hj, hmem i (by omega), ?_⟩
    push_cast; ring
  have h2 : (((a l : ZMod N) + s), ((a k : ZMod N) + s)) = p := by
    apply hp_uniq
    refine ⟨hmem l hl, hmem k (by omega), ?_⟩
    dsimp only
    rw [heq]
    push_cast; ring
  have h12 := h1.trans h2.symm
  have hjl : (a j : ZMod N) = (a l : ZMod N) := by
    have := congrArg Prod.fst h12
    dsimp only at this
    exact add_right_cancel this
  have hik : (a i : ZMod N) = (a k : ZMod N) := by
    have := congrArg Prod.snd h12
    dsimp only at this
    exact add_right_cancel this
  have hajl : a j = a l :=
    (int_cast_zmod_eq_iff hj'.1 hj'.2.2 hl'.1 hl'.2.2).mp hjl
  have haik : a i = a k :=
    (int_cast_zmod_eq_iff hi.1 hi.2.2 hk.1 hk.2.2).mp hik
  have hmono_inj : ∀ u v, u < n → v < n → a u = a v → u = v := by
    intro u v hu hv huv
    rcases lt_trichotomy u v with h | h | h
    · linarith [hcut.2.1 u v h hv]
    · exact h
    · linarith [hcut.2.1 v u h hu]
  exact ⟨hmono_inj i k (by omega) (by omega) haik, hmono_inj j l hj hl hajl⟩

private lemma cyclic_perfect_largest_gap_dominates {N n : ℕ} {D : Finset (ZMod N)} {a : ℕ → ℤ}
    (hN : 2 ≤ N) (hn : 2 ≤ n) (hD : IsCyclicPerfectDiffSet N D) (hcut : IsLargestGapCut N n D a) :
    IsGolombRuler n a ∧
    (∀ x : ℕ → ℝ, InChamberOf n (fun i => (a i : ℝ)) x →
      ∀ i, i + 1 < n → (a (i + 1) - a i : ℝ) ≤ x (i + 1) - x i) ∧
    IsUniqueShortestInChamber n (fun i => (a i : ℝ)) := by
  have hgol : IsGolombRuler n a := cyclic_cut_golomb hN hn hD hcut.1
  set G : ℤ := (N : ℤ) - a (n - 1) with hGdef
  have hG_pos : 1 ≤ G := by have := hcut.1.2.2.1; omega
  have hA : ∀ r : ℤ, 1 ≤ r → r < G → ∃ u v, u < v ∧ v < n ∧ a v - a u = r := by
    intro r hr1 hrG
    obtain ⟨s, hs⟩ := hcut.1.2.2.2
    have hGN : G ≤ N := by
      have := (cyclic_cut_bounds hcut.1 (by omega : n - 1 < n)).1
      omega
    have hr_ne : (r : ZMod N) ≠ 0 := by
      intro h0
      have h0' : (r : ZMod N) = ((0 : ℤ) : ZMod N) := by simpa using h0
      have := (int_cast_zmod_eq_iff (by omega) (by omega) le_rfl (by omega)).mp h0'
      omega
    obtain ⟨⟨p1, p2⟩, ⟨hp1, hp2, hsub⟩, _⟩ := hD (r : ZMod N) hr_ne
    rw [← hs] at hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨v, _, hv⟩
    rcases Finset.mem_image.mp hp2 with ⟨u, _, hu⟩
    have hmod : ((a v.1 - a u.1 - r : ℤ) : ZMod N) = 0 := by
      have hsub' : ((a v.1 : ZMod N) + s) - ((a u.1 : ZMod N) + s) = (r : ZMod N) := by
        rw [hv, hu]; exact hsub
      push_cast
      linear_combination hsub'
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
    rcases hmod with ⟨k, hk⟩
    have hv_b := cyclic_cut_bounds hcut.1 v.2
    have hu_b := cyclic_cut_bounds hcut.1 u.2
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    have heq : a v.1 - a u.1 = r := by omega
    have huv : u.1 < v.1 := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with h | h
      · rw [h] at heq; omega
      · linarith [hcut.1.2.1 v.1 u.1 h u.2]
    exact ⟨u.1, v.1, huv, v.2, heq⟩
  have hdom : ∀ x : ℕ → ℝ, InChamberOf n (fun i => (a i : ℝ)) x →
      ∀ i, i + 1 < n → (a (i + 1) - a i : ℝ) ≤ x (i + 1) - x i := by
    intro x hx
    have hstep : ∀ r : ℕ, 1 ≤ r → (r : ℤ) ≤ G →
        ∀ i j, i < j → j < n → a j - a i = (r : ℤ) → (r : ℝ) ≤ x j - x i := by
      intro r
      induction r with
      | zero => intro h0; omega
      | succ m ih =>
        intro _ hmG i j hij hj haij
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simpa using hx.1.1 i j hij hj
        · obtain ⟨u, v, huv, hv, havu⟩ := hA (m : ℤ) (by omega) (by omega)
          have hih := ih hmpos (by omega) u v huv hv havu
          have hlt_a : (a v : ℝ) - (a u : ℝ) < (a j : ℝ) - (a i : ℝ) := by
            have : (a v : ℝ) - (a u : ℝ) = (m : ℝ) := by exact_mod_cast havu
            have : (a j : ℝ) - (a i : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast haij
            push_cast at *
            linarith
          have hlt_x : x v - x u < x j - x i := hx.2 u v i j huv hv hij hj hlt_a
          have hne : (u, v) ≠ (i, j) := by
            intro he
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
            omega
          have hsep := hx.1.2 u v i j huv hv hij hj hne
          rw [abs_of_neg (by linarith)] at hsep
          push_cast
          linarith
    intro i hi
    have hpos : 1 ≤ a (i + 1) - a i := by
      have := hcut.1.2.1 i (i + 1) (by omega) hi
      omega
    have hleG : a (i + 1) - a i ≤ G := hcut.2 i hi
    set r := (a (i + 1) - a i).toNat with hrdef
    have hr_eq : (r : ℤ) = a (i + 1) - a i := Int.toNat_of_nonneg (by omega)
    have hres := hstep r (by omega) (by omega) i (i + 1) (by omega) hi hr_eq.symm
    have hcast : (r : ℝ) = (a (i + 1) - a i : ℝ) := by exact_mod_cast hr_eq
    linarith
  refine ⟨hgol, hdom, golomb_real n a hgol, fun x hx => ?_⟩
  have htele : ∀ f : ℕ → ℝ, ∑ i ∈ range (n - 1), (f (i + 1) - f i) = f (n - 1) - f 0 := by
    intro f
    exact Finset.sum_range_sub f (n - 1)
  have hle : (a (n - 1) : ℝ) - (a 0 : ℝ) ≤ x (n - 1) - x 0 := by
    rw [← htele (fun i => (a i : ℝ)), ← htele x]
    exact Finset.sum_le_sum fun i hi => by
      rw [Finset.mem_range] at hi
      simpa using hdom x hx i (by omega)
  refine ⟨hle, fun heq i hi => ?_⟩
  have hsum0 : ∑ j ∈ range (n - 1), ((x (j + 1) - x j) - ((a (j + 1) : ℝ) - (a j : ℝ))) = 0 := by
    rw [Finset.sum_sub_distrib, htele x, htele (fun j => (a j : ℝ)), heq, sub_self]
  have hgap_eq : ∀ j ∈ range (n - 1), x (j + 1) - x j = (a (j + 1) : ℝ) - (a j : ℝ) := by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => by
      rw [Finset.mem_range] at hj
      have := hdom x hx j (by omega)
      linarith)).mp hsum0
    intro j hj
    linarith [hzero j hj]
  induction i with
  | zero => simp
  | succ m ih =>
    have hm : m < n := by omega
    have h1 := ih hm
    have h2 := hgap_eq m (Finset.mem_range.mpr (by omega))
    linarith

private lemma coprime_dilation_diff_set {N : ℕ} {D : Finset (ZMod N)} {t : ZMod N}
    (hD : IsCyclicPerfectDiffSet N D) (ht : IsUnit t) :
    (D.image (fun x => t * x)).card = D.card ∧
    IsCyclicPerfectDiffSet N (D.image (fun x => t * x)) := by
  obtain ⟨u, rfl⟩ := ht
  have hinj : Function.Injective (fun x : ZMod N => (u : ZMod N) * x) := by
    intro x y hxy
    have := congrArg (fun z => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * z) hxy
    simpa [mul_assoc] using this
  refine ⟨Finset.card_image_of_injective D hinj, fun d hd => ?_⟩
  have hd' : ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * d ≠ 0 := by
    intro h0
    apply hd
    have := congrArg (fun z => (u : ZMod N) * z) h0
    simpa [mul_assoc] using this
  obtain ⟨⟨p1, p2⟩, ⟨hp1, hp2, hsub⟩, huniq⟩ := hD _ hd'
  refine ⟨((u : ZMod N) * p1, (u : ZMod N) * p2),
    ⟨Finset.mem_image_of_mem _ hp1, Finset.mem_image_of_mem _ hp2, ?_⟩, ?_⟩
  · calc (u : ZMod N) * p1 - (u : ZMod N) * p2
        = (u : ZMod N) * (p1 - p2) := by ring
      _ = (u : ZMod N) * (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * d) := by rw [hsub]
      _ = d := by simp [← mul_assoc]
  · rintro ⟨q1, q2⟩ ⟨hq1, hq2, hqsub⟩
    rcases Finset.mem_image.mp hq1 with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_image.mp hq2 with ⟨a2, ha2, rfl⟩
    have hsub' : a1 - a2 = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * d := by
      have := congrArg (fun z => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * z) hqsub
      simpa [mul_sub, mul_assoc] using this
    have heq := huniq (a1, a2) ⟨ha1, ha2, hsub'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rfl

private lemma exists_largest_gap_cut {N : ℕ} {D : Finset (ZMod N)} (hN : 2 ≤ N) (hD : 2 ≤ D.card) :
    ∃ a : ℕ → ℤ, IsLargestGapCut N D.card D a := by
  have : NeZero N := ⟨by omega⟩
  set n := D.card with hndef
  set S : Finset ℕ := D.image ZMod.val with hSdef
  have hScard : S.card = n := Finset.card_image_of_injective D (ZMod.val_injective N)
  let e : Fin n ↪o ℕ := S.orderEmbOfFin hScard
  have he_mem : ∀ i : Fin n, e i ∈ S := fun i => Finset.orderEmbOfFin_mem S hScard i
  have he_lt : ∀ i : Fin n, e i < N := by
    intro i
    rcases Finset.mem_image.mp (he_mem i) with ⟨z, _, hz⟩
    rw [← hz]; exact z.val_lt
  have he_mono : ∀ i j : Fin n, i < j → e i < e j := fun i j hij => e.strictMono hij
  have hn0 : 0 < n := by omega
  let gap : Fin n → ℕ := fun k =>
    if h : k.1 + 1 < n then e ⟨k.1 + 1, h⟩ - e k
    else N + e ⟨0, hn0⟩ - e ⟨n - 1, by omega⟩
  obtain ⟨k0, _, hk0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) gap
    ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  let st : Fin n := ⟨(k0.1 + 1) % n, Nat.mod_lt _ hn0⟩
  let idx : ℕ → Fin n := fun i => ⟨(st.1 + i) % n, Nat.mod_lt _ hn0⟩
  let a : ℕ → ℤ := fun i =>
    if e st ≤ e (idx i) then (e (idx i) : ℤ) - (e st : ℤ)
    else (N : ℤ) + (e (idx i) : ℤ) - (e st : ℤ)
  have ha0 : a 0 = 0 := by
    simp only [a, idx, add_zero, Nat.mod_eq_of_lt st.2, le_refl, ↓reduceIte, sub_self]
  have hstep_gap : ∀ i : ℕ, i + 1 < n →
      a (i + 1) - a i = (gap (idx i) : ℤ) := by
    intro i hi
    have hst_lt : st.1 < n := st.2
    have hcase : (st.1 + i < n ∧ st.1 + (i + 1) < n) ∨
        (st.1 + i = n - 1 ∧ st.1 + (i + 1) = n) ∨
        (n ≤ st.1 + i ∧ st.1 + (i + 1) < st.1 + n) := by omega
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi_idx : (idx i).1 = st.1 + i := Nat.mod_eq_of_lt h1
      have hi1_idx : (idx (i + 1)).1 = st.1 + i + 1 := Nat.mod_eq_of_lt h2
      have hge1 : st ≤ idx i := by rw [Fin.le_iff_val_le_val]; omega
      have hge2 : st ≤ idx (i + 1) := by rw [Fin.le_iff_val_le_val]; omega
      have hlt12 : idx i < idx (i + 1) := by rw [Fin.lt_def]; omega
      have he1 : e st ≤ e (idx i) := e.monotone hge1
      have he2 : e st ≤ e (idx (i + 1)) := e.monotone hge2
      have he12 : e (idx i) ≤ e (idx (i + 1)) := e.monotone (le_of_lt hlt12)
      have hnext : (⟨(idx i).1 + 1, by omega⟩ : Fin n) = idx (i + 1) := by
        ext; dsimp only; omega
      have hgap_eq : gap (idx i) = e (idx (i + 1)) - e (idx i) := by
        simp only [gap]
        rw [dif_pos (by omega : (idx i).1 + 1 < n), hnext]
      simp only [a, he1, he2, ↓reduceIte, hgap_eq]
      omega
    · have hi_idx : idx i = ⟨n - 1, by omega⟩ := by
        ext; dsimp only [idx]; rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hi1_idx : idx (i + 1) = ⟨0, hn0⟩ := by ext; simp [idx, h2]
      have hst_pos : 0 < st.1 := by omega
      have hge1 : st ≤ ⟨n - 1, by omega⟩ := by rw [Fin.le_iff_val_le_val]; dsimp only; omega
      have hlt2 : (⟨0, hn0⟩ : Fin n) < st := by rw [Fin.lt_def]; dsimp only; omega
      have he1 : e st ≤ e ⟨n - 1, by omega⟩ := e.monotone hge1
      have he2 : ¬ e st ≤ e ⟨0, hn0⟩ := not_le.mpr (he_mono _ _ hlt2)
      have hgap_eq : gap ⟨n - 1, by omega⟩ = N + e ⟨0, hn0⟩ - e ⟨n - 1, by omega⟩ := by
        simp only [gap]
        rw [dif_neg (by omega)]
      have hleN : e ⟨n - 1, by omega⟩ < N := he_lt _
      simp only [a, hi_idx, hi1_idx, he1, he2, ↓reduceIte, hgap_eq]
      omega
    · have hi_idx : (idx i).1 = st.1 + i - n := by
        simp only [idx]
        rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      have hi1_idx : (idx (i + 1)).1 = st.1 + i + 1 - n := by
        simp only [idx]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hlt1 : idx i < st := by rw [Fin.lt_def]; omega
      have hlt2 : idx (i + 1) < st := by rw [Fin.lt_def]; omega
      have hlt12 : idx i < idx (i + 1) := by rw [Fin.lt_def]; omega
      have he1 : ¬ e st ≤ e (idx i) := not_le.mpr (he_mono _ _ hlt1)
      have he2 : ¬ e st ≤ e (idx (i + 1)) := not_le.mpr (he_mono _ _ hlt2)
      have he12 : e (idx i) ≤ e (idx (i + 1)) := e.monotone (le_of_lt hlt12)
      have hnext : (⟨(idx i).1 + 1, by omega⟩ : Fin n) = idx (i + 1) := by
        ext; dsimp only; omega
      have hgap_eq : gap (idx i) = e (idx (i + 1)) - e (idx i) := by
        simp only [gap]
        rw [dif_pos (by omega : (idx i).1 + 1 < n), hnext]
      simp only [a, he1, he2, ↓reduceIte, hgap_eq]
      omega
  have hgap_pos : ∀ k : Fin n, 0 < gap k := by
    intro k
    simp only [gap]
    split_ifs with h
    · have := he_mono k ⟨k.1 + 1, h⟩ (by rw [Fin.lt_def]; simp)
      omega
    · have := he_lt ⟨n - 1, by omega⟩
      omega
  have hinc : ∀ i j, i < j → j < n → a i < a j := by
    intro i j hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    induction d with
    | zero =>
      simp only [add_zero]
      have := hstep_gap i hj
      have := hgap_pos (idx i)
      omega
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := hstep_gap (i + 1 + m) (by omega)
      have h3 := hgap_pos (idx (i + 1 + m))
      have h4 : i + (m + 1) + 1 = i + 1 + m + 1 := by omega
      have h5 : i + m + 1 = i + 1 + m := by omega
      rw [h4]; rw [h5] at h1
      omega
  have hwrap : (N : ℤ) - a (n - 1) = (gap k0 : ℤ) := by
    have hlast : idx (n - 1) = k0 := by
      ext
      dsimp only [idx, st]
      have : ((k0.1 + 1) % n + (n - 1)) % n = (k0.1 + 1 + (n - 1)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [this, show k0.1 + 1 + (n - 1) = k0.1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt k0.2]
    rcases (show k0.1 + 1 < n ∨ k0.1 = n - 1 by omega) with hklt | hkeq
    · have hst_eq : st = ⟨k0.1 + 1, hklt⟩ := by ext; simp [st, Nat.mod_eq_of_lt hklt]
      have hlt_ks : k0 < st := by rw [Fin.lt_def, hst_eq]; simp
      have hnot : ¬ e st ≤ e k0 := not_le.mpr (he_mono _ _ hlt_ks)
      have hle_ek : e k0 ≤ e st := le_of_lt (he_mono _ _ hlt_ks)
      have hgap0 : gap k0 = e st - e k0 := by
        simp only [gap, dif_pos hklt, hst_eq]
      simp only [a, hlast, hnot, ↓reduceIte, hgap0]
      omega
    · have hk0_eq : k0 = ⟨n - 1, by omega⟩ := by ext; exact hkeq
      have hst_eq : st = ⟨0, hn0⟩ := by
        ext; simp [st, hkeq, show n - 1 + 1 = n by omega]
      have hge : st ≤ k0 := by rw [Fin.le_iff_val_le_val, hst_eq, hk0_eq]; omega
      have hege : e st ≤ e k0 := e.monotone hge
      have hgap0 : gap k0 = N + e st - e k0 := by
        simp only [gap, hk0_eq, dif_neg (by omega : ¬ n - 1 + 1 < n), hst_eq]
      have hltN : e k0 < N := he_lt k0
      simp only [a, hlast, hege, ↓reduceIte, hgap0]
      omega
  have hlast_lt : a (n - 1) < N := by
    have := hgap_pos k0
    omega
  have himg : Finset.image (fun i : Fin n => (a i : ZMod N) + (e st : ZMod N)) Finset.univ = D := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      have hcast : (a i.1 : ZMod N) + (e st : ZMod N) = (e (idx i.1) : ZMod N) := by
        simp only [a]
        split_ifs <;> push_cast <;> simp
      rw [hcast]
      rcases Finset.mem_image.mp (he_mem (idx i.1)) with ⟨w, hw, hwe⟩
      rw [← hwe, ZMod.natCast_zmod_val]
      exact hw
    · intro hz
      have hval_mem : z.val ∈ S := Finset.mem_image_of_mem _ hz
      have hrange : z.val ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hval_mem
      rcases hrange with ⟨j, hj⟩
      let i : Fin n := ⟨(j.1 + n - st.1) % n, Nat.mod_lt _ hn0⟩
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      have haddmod : ∀ x y : ℕ, (x + y % n) % n = (x + y) % n := fun x y => by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hidx_i : idx i.1 = j := by
        apply Fin.ext
        change (st.1 + (j.1 + n - st.1) % n) % n = j.1
        rw [haddmod, show st.1 + (j.1 + n - st.1) = j.1 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.2]
      have hcast : (a i.1 : ZMod N) + (e st : ZMod N) = (e (idx i.1) : ZMod N) := by
        simp only [a]
        split_ifs <;> push_cast <;> simp
      rw [hcast, hidx_i, hj, ZMod.natCast_zmod_val]
  exact ⟨a, ⟨⟨ha0, hinc, hlast_lt, (e st : ZMod N), himg⟩, fun i hi => by
    rw [hstep_gap i hi, hwrap]
    exact_mod_cast hk0_max (idx i) (Finset.mem_univ _)⟩⟩

/-! ## Singer's Theorem -/

private lemma singer_diff_set_of_fields (F K : Type*) [Field F] [Field K]
    [Fintype F] [Fintype K] [Algebra F K] (p k q : ℕ) [Fact p.Prime] [CharP F p]
    (hpk : p ^ k = q) (hq2 : 2 ≤ q) (hcardF : Fintype.card F = q)
    (hcardK : Fintype.card K = q ^ 3) :
    let N := q ^ 2 + q + 1
    ∃ D : Finset (ZMod N), D.card = q + 1 ∧ IsCyclicPerfectDiffSet N D := by
  classical
  intro N
  have hN_pos : 0 < N := by positivity
  have : NeZero N := ⟨by omega⟩
  have hq3_ge : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
  have hq3_gt1 : 1 < q ^ 3 := by
    have : q ≤ q ^ 3 := le_self_pow₀ (by omega) (by omega)
    omega
  have hfactor : q ^ 3 - 1 = (q - 1) * N := by
    zify [show 1 ≤ q by omega, hq3_ge]
    have hNcast : (N : ℤ) = (q : ℤ) ^ 2 + q + 1 := by dsimp only [N]; push_cast; ring
    rw [hNcast]; ring
  have hfinrank : Module.finrank F K = 3 := by
    have hpow := Module.card_eq_pow_finrank (K := F) (V := K)
    rw [hcardF, hcardK] at hpow
    exact Nat.pow_right_injective hq2 hpow.symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcardKu : Nat.card Kˣ = q ^ 3 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardK]
  have hordg : orderOf g = q ^ 3 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardKu]
  have hmem_F_iff : ∀ x : K, (∃ c : F, algebraMap F K c = x) ↔ x ^ q = x := by
    let S_F : Finset K := Finset.univ.image (algebraMap F K)
    let S_rt : Finset K := Finset.univ.filter (fun x : K => x ^ q = x)
    have hsub : S_F ⊆ S_rt := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← map_pow, ← hcardF, FiniteField.pow_card]
    have hcardSF : S_F.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ, hcardF]
    have hcardSrt : S_rt.card ≤ q := by
      let poly : Polynomial K := Polynomial.X ^ q - Polynomial.X
      have h1ltq : 1 < q := by omega
      have hdeg : poly.natDegree = q := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [h1ltq]
      have hne : poly ≠ 0 := by
        intro h0; rw [h0] at hdeg; simp at hdeg; omega
      have hsub_roots : S_rt.val ⊆ poly.roots := by
        intro x hx
        rw [Finset.mem_val, Finset.mem_filter] at hx
        rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        simp [poly, hx.2]
      calc S_rt.card = S_rt.val.card := rfl
        _ ≤ poly.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset S_rt.nodup).mpr hsub_roots)
        _ ≤ poly.natDegree := Polynomial.card_roots' poly
        _ = q := hdeg
    have hSeq : S_F = S_rt := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x
    have : x ∈ S_F ↔ x ∈ S_rt := by rw [hSeq]
    simpa [S_F, S_rt] using this
  have hgpow_F_iff : ∀ a : ℕ, (∃ c : F, algebraMap F K c = ((g ^ a : Kˣ) : K)) ↔ N ∣ a := by
    intro a
    rw [hmem_F_iff]
    constructor
    · intro h
      have h1 : (g ^ a : Kˣ) ^ (q - 1) = 1 := by
        apply Units.ext
        have hmul : ((g ^ a : Kˣ) : K) ^ (q - 1) * ((g ^ a : Kˣ) : K) = 1 * ((g ^ a : Kˣ) : K) := by
          rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), h]
        exact mul_right_cancel₀ (Units.ne_zero _) hmul
      rw [← pow_mul] at h1
      have hdvd : orderOf g ∣ a * (q - 1) := orderOf_dvd_of_pow_eq_one h1
      rw [hordg, hfactor] at hdvd
      exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < q - 1)).mp (by rwa [mul_comm] at hdvd)
    · rintro ⟨m, rfl⟩
      have h1 : g ^ (N * m * (q - 1)) = 1 := by
        rw [show N * m * (q - 1) = (q ^ 3 - 1) * m by rw [hfactor]; ring,
          pow_mul, ← hordg, pow_orderOf_eq_one, one_pow]
      have h2 : ((g ^ (N * m) : Kˣ) : K) ^ (q - 1) = 1 := by
        have : (g ^ (N * m) : Kˣ) ^ (q - 1) = 1 := by rw [← pow_mul]; exact h1
        exact congrArg Units.val this
      calc ((g ^ (N * m) : Kˣ) : K) ^ q
          = ((g ^ (N * m) : Kˣ) : K) ^ (q - 1) * ((g ^ (N * m) : Kˣ) : K) := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
        _ = ((g ^ (N * m) : Kˣ) : K) := by rw [h2, one_mul]
  let b := Module.finBasisOfFinrankEq F K hfinrank
  let H : Submodule F K := LinearMap.ker (b.coord 0)
  have hH_finrank : Module.finrank F ↥H = 2 := by
    have hsurj : Function.Surjective (b.coord 0) := by
      intro c; exact ⟨c • b 0, by simp⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (b.coord 0)
    have htop : Module.finrank F ↥(LinearMap.range (b.coord 0)) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    change Module.finrank F ↥(LinearMap.range (b.coord 0)) + Module.finrank F ↥H =
      Module.finrank F K at hrn
    omega
  let D : Finset (ZMod N) := Finset.univ.filter (fun r : ZMod N => ((g ^ r.val : Kˣ) : K) ∈ H)
  have hdecomp : ∀ x : K, x ≠ 0 → ∃! p : ZMod N × Fˣ,
      (p.2 : F) • ((g ^ p.1.val : Kˣ) : K) = x := by
    intro x hx
    let ux : Kˣ := Units.mk0 x hx
    obtain ⟨m, hm⟩ := hg ux
    have hgm : g ^ m = ux := hm
    have hord_pos : 0 < q ^ 3 - 1 := by omega
    let M : ℤ := ((q ^ 3 - 1 : ℕ) : ℤ)
    have hM_ne : M ≠ 0 := by positivity
    let m' : ℕ := (m % M).toNat
    have hm'_eq : g ^ m' = ux := by
      have hmod_nonneg : 0 ≤ m % M := Int.emod_nonneg m hM_ne
      have h1 : g ^ (m % M) = g ^ m := by
        have hdiv := Int.emod_add_mul_ediv m M
        conv_rhs => rw [← hdiv]
        rw [zpow_add, zpow_mul]
        have hpow1 : g ^ M = 1 := by
          dsimp only [M]
          rw [zpow_natCast, ← hordg, pow_orderOf_eq_one]
        rw [hpow1, one_zpow, mul_one]
      rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg, h1, hgm]
    let r : ZMod N := (m' : ZMod N)
    have hrval : r.val = m' % N := by simp [r, ZMod.val_natCast]
    obtain ⟨c, hc⟩ := (hgpow_F_iff (N * (m' / N))).mpr (dvd_mul_right N _)
    have hc0 : c ≠ 0 := by
      intro h0; rw [h0, map_zero] at hc; exact Units.ne_zero _ hc.symm
    let uc : Fˣ := Units.mk0 c hc0
    have hmul_m' : ((g ^ (N * (m' / N)) : Kˣ) : K) * ((g ^ (m' % N) : Kˣ) : K) =
        ((g ^ m' : Kˣ) : K) := by
      rw [← Units.val_mul, ← pow_add, Nat.div_add_mod]
    refine ⟨(r, uc), ?_, ?_⟩
    · dsimp only
      rw [Algebra.smul_def, Units.val_mk0, hc, hrval, hmul_m', hm'_eq]; rfl
    · rintro ⟨r2, uc2⟩ h2
      dsimp only at h2
      have heq1 : (uc2 : F) • ((g ^ r2.val : Kˣ) : K) = (uc : F) • ((g ^ r.val : Kˣ) : K) := by
        rw [h2, Algebra.smul_def, Units.val_mk0, hc, hrval, hmul_m', hm'_eq]; rfl
      have hratio : ((g ^ (r2.val + (N - r.val)) : Kˣ) : K) ∈ Set.range (algebraMap F K) := by
        obtain ⟨cN, hcN⟩ := (hgpow_F_iff N).mpr dvd_rfl
        refine ⟨(uc : F) * (uc2⁻¹ : Fˣ) * cN, ?_⟩
        rw [map_mul, map_mul, hcN]
        have h1' : (algebraMap F K (uc2 : F)) * ((g ^ r2.val : Kˣ) : K) =
            (algebraMap F K (uc : F)) * ((g ^ r.val : Kˣ) : K) := by
          simpa [Algebra.smul_def] using heq1
        have hinv : algebraMap F K (uc2⁻¹ : Fˣ) * algebraMap F K (uc2 : F) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        have hrle : r.val ≤ N := le_of_lt r.val_lt
        have hpowN : ((g ^ r.val : Kˣ) : K) * ((g ^ (N - r.val) : Kˣ) : K) = ((g ^ N : Kˣ) : K) := by
          rw [← Units.val_mul, ← pow_add, Nat.add_sub_cancel' hrle]
        have hmul1 : ((g ^ r2.val : Kˣ) : K) =
            algebraMap F K (uc : F) * algebraMap F K (uc2⁻¹ : Fˣ) * ((g ^ r.val : Kˣ) : K) := by
          calc ((g ^ r2.val : Kˣ) : K)
              = (algebraMap F K (uc2⁻¹ : Fˣ) * algebraMap F K (uc2 : F)) * ((g ^ r2.val : Kˣ) : K) := by
                  rw [hinv, one_mul]
            _ = algebraMap F K (uc2⁻¹ : Fˣ) * ((algebraMap F K (uc2 : F)) * ((g ^ r2.val : Kˣ) : K)) := by
                  ring
            _ = algebraMap F K (uc2⁻¹ : Fˣ) * ((algebraMap F K (uc : F)) * ((g ^ r.val : Kˣ) : K)) := by
                  rw [h1']
            _ = algebraMap F K (uc : F) * algebraMap F K (uc2⁻¹ : Fˣ) * ((g ^ r.val : Kˣ) : K) := by
                  ring
        calc algebraMap F K (uc : F) * algebraMap F K (uc2⁻¹ : Fˣ) * ((g ^ N : Kˣ) : K)
            = algebraMap F K (uc : F) * algebraMap F K (uc2⁻¹ : Fˣ) *
                (((g ^ r.val : Kˣ) : K) * ((g ^ (N - r.val) : Kˣ) : K)) := by rw [← hpowN]
          _ = (algebraMap F K (uc : F) * algebraMap F K (uc2⁻¹ : Fˣ) * ((g ^ r.val : Kˣ) : K)) *
                ((g ^ (N - r.val) : Kˣ) : K) := by ring
          _ = ((g ^ r2.val : Kˣ) : K) * ((g ^ (N - r.val) : Kˣ) : K) := by rw [← hmul1]
          _ = ((g ^ (r2.val + (N - r.val)) : Kˣ) : K) := by rw [← Units.val_mul, ← pow_add]
      have hdvd : N ∣ r2.val + (N - r.val) := (hgpow_F_iff _).mp hratio
      have hr2_eq : r2 = r := by
        have hlt1 : r2.val < N := r2.val_lt
        have hlt2 : r.val < N := r.val_lt
        rcases hdvd with ⟨t, ht⟩
        have hpos : 0 < r2.val + (N - r.val) := by omega
        have hlt2N : r2.val + (N - r.val) < 2 * N := by omega
        have ht1 : t = 1 := by nlinarith
        rw [ht1, mul_one] at ht
        exact ZMod.val_injective N (by omega)
      subst hr2_eq
      have huc : uc2 = uc := by
        apply Units.ext
        rw [Algebra.smul_def, Algebra.smul_def] at heq1
        exact (algebraMap F K).injective (mul_right_cancel₀ (Units.ne_zero _) heq1)
      subst huc; rfl
  have hD_card : D.card = q + 1 := by
    let Hnz : Finset K := Finset.univ.filter (fun x : K => x ∈ H ∧ x ≠ 0)
    have hHnz_card : Hnz.card = q ^ 2 - 1 := by
      have hHcard : Fintype.card H = q ^ 2 := by
        have h := Module.card_eq_pow_finrank (K := F) (V := H)
        rw [hcardF, hH_finrank] at h
        exact h
      have hsub_eq : (Finset.univ.filter (fun x : K => x ∈ H)).card = q ^ 2 := by
        rw [← hHcard, Fintype.card_subtype]
      have h0mem : (0 : K) ∈ Finset.univ.filter (fun x : K => x ∈ H) := by simp
      have hHnz_eq : Hnz = (Finset.univ.filter (fun x : K => x ∈ H)).erase 0 := by
        ext x; simp [Hnz, and_comm]
      rw [hHnz_eq, Finset.card_erase_of_mem h0mem, hsub_eq]
    have hbij : (D ×ˢ (Finset.univ : Finset Fˣ)).card = Hnz.card := by
      refine Finset.card_bij (fun p _ => (p.2 : F) • ((g ^ p.1.val : Kˣ) : K)) ?_ ?_ ?_
      · rintro ⟨r, uc⟩ hp
        rw [Finset.mem_product] at hp
        have hr : ((g ^ r.val : Kˣ) : K) ∈ H := (Finset.mem_filter.mp hp.1).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, H.smul_mem (uc : F) hr, ?_⟩
        rw [Algebra.smul_def]
        exact mul_ne_zero (by simp [Units.ne_zero]) (Units.ne_zero _)
      · rintro ⟨r1, uc1⟩ _ ⟨r2, uc2⟩ _ heq
        have hne : (uc1 : F) • ((g ^ r1.val : Kˣ) : K) ≠ 0 := by
          rw [Algebra.smul_def]
          exact mul_ne_zero (by simp [Units.ne_zero]) (Units.ne_zero _)
        obtain ⟨p, _, huniq⟩ := hdecomp _ hne
        exact (huniq (r1, uc1) rfl).trans (huniq (r2, uc2) heq.symm).symm
      · intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨⟨r, uc⟩, hval, _⟩ := hdecomp x hx.2.2
        refine ⟨(r, uc), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_univ _⟩, hval⟩
        have h1 : (uc : F) • ((g ^ r.val : Kˣ) : K) ∈ H := hval.symm ▸ hx.2.1
        have h2 := H.smul_mem ((uc⁻¹ : Fˣ) : F) h1
        simpa [smul_smul] using h2
    have hcardFu : (Finset.univ : Finset Fˣ).card = q - 1 := by
      rw [Finset.card_univ, Fintype.card_units, hcardF]
    rw [Finset.card_product, hcardFu, hHnz_card] at hbij
    have hq2_eq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      have hq2_ge : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
      zify [show 1 ≤ q by omega, hq2_ge]; ring
    rw [hq2_eq] at hbij
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q - 1) hbij
  refine ⟨D, hD_card, fun d hd => ?_⟩
  let α : K := ((g ^ d.val : Kˣ) : K)
  have hα_ne : α ≠ 0 := Units.ne_zero _
  have hα_notF : ¬ ∃ c : F, algebraMap F K c = α := by
    rw [hgpow_F_iff]
    intro hdvd
    apply hd
    have hlt : d.val < N := d.val_lt
    have h0 : d.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact ZMod.val_injective N (by simp [h0])
  let H' : Submodule F K := H.map (LinearMap.mulLeft F α)
  have hH'_finrank : Module.finrank F ↥H' = 2 := by
    have hinj : Function.Injective (LinearMap.mulLeft F α) := fun x y hxy =>
      mul_left_cancel₀ hα_ne hxy
    have heqv : H ≃ₗ[F] H' := Submodule.equivMapOfInjective (LinearMap.mulLeft F α) hinj H
    rw [← heqv.finrank_eq, hH_finrank]
  have hH_ne : H' ≠ H := by
    intro heq
    have hH_nt : ∃ h ∈ H, h ≠ 0 := by
      by_contra hall
      push Not at hall
      have hbot : H = ⊥ := by
        ext x; simp only [Submodule.mem_bot]
        exact ⟨hall x, fun hx => hx ▸ H.zero_mem⟩
      rw [hbot, finrank_bot] at hH_finrank
      omega
    obtain ⟨h, hhH, hh0⟩ := hH_nt
    have h1H : α * h ∈ H := by
      have : α * h ∈ H' := ⟨h, hhH, rfl⟩
      rwa [heq] at this
    have h2H : α ^ 2 * h ∈ H := by
      have : α * (α * h) ∈ H' := ⟨α * h, h1H, rfl⟩
      rw [heq] at this
      simpa [sq, mul_assoc] using this
    let v : Fin 3 → H := fun i => match i with
      | ⟨0, _⟩ => ⟨h, hhH⟩
      | ⟨1, _⟩ => ⟨α * h, h1H⟩
      | ⟨2, _⟩ => ⟨α ^ 2 * h, h2H⟩
    have hdep : ¬ LinearIndependent F v := by
      intro hind
      have hle := hind.fintype_card_le_finrank
      rw [Fintype.card_fin, hH_finrank] at hle
      omega
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨c, hc_sum, i0, hi0⟩ := hdep
    have hlin_val : (algebraMap F K (c 0) + algebraMap F K (c 1) * α +
        algebraMap F K (c 2) * α ^ 2) * h = 0 := by
      have hv0 := congrArg Subtype.val hc_sum
      simp only [Fin.sum_univ_three, Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero,
        Algebra.smul_def] at hv0
      change algebraMap F K (c 0) * h + algebraMap F K (c 1) * (α * h) +
        algebraMap F K (c 2) * (α ^ 2 * h) = 0 at hv0
      linear_combination hv0
    have hquad : algebraMap F K (c 0) + algebraMap F K (c 1) * α +
        algebraMap F K (c 2) * α ^ 2 = 0 :=
      mul_right_cancel₀ hh0 (by simpa using hlin_val)
    by_cases hc2 : c 2 = 0
    · rw [hc2, map_zero, zero_mul, add_zero] at hquad
      by_cases hc1 : c 1 = 0
      · rw [hc1, map_zero, zero_mul, add_zero] at hquad
        have hc0 : c 0 = 0 := (algebraMap F K).injective (by simpa using hquad)
        fin_cases i0 <;> contradiction
      · apply hα_notF
        refine ⟨-(c 0) / (c 1), ?_⟩
        have hc1K : algebraMap F K (c 1) ≠ 0 := by simp [hc1]
        rw [map_div₀, map_neg, div_eq_iff hc1K]
        linear_combination -hquad
    · let u : F := c 1 / c 2
      let w0 : F := c 0 / c 2
      have hc2K : algebraMap F K (c 2) ≠ 0 := by simp [hc2]
      have hmonic : α ^ 2 + algebraMap F K u * α + algebraMap F K w0 = 0 := by
        apply mul_left_cancel₀ hc2K
        simp only [u, w0, map_div₀, mul_add, mul_zero]
        have h1 : algebraMap F K (c 2) * (algebraMap F K (c 1) / algebraMap F K (c 2) * α) =
            algebraMap F K (c 1) * α := by field_simp
        have h2 : algebraMap F K (c 2) * (algebraMap F K (c 0) / algebraMap F K (c 2)) =
            algebraMap F K (c 0) := by field_simp
        rw [h1, h2]
        linear_combination hquad
      have : CharP K p := CharP.mk (fun n => by
        rw [← map_natCast (algebraMap F K), ← map_zero (algebraMap F K),
          (algebraMap F K).injective.eq_iff, CharP.cast_eq_zero_iff F p])
      have hadd_pow : ∀ x y : K, (x + y) ^ q = x ^ q + y ^ q := by
        rw [← hpk]; intro x y; exact add_pow_char_pow (p := p) x y k
      have hroot_step : ∀ x : K, x ^ 2 + algebraMap F K u * x + algebraMap F K w0 = 0 →
          (x ^ q) ^ 2 + algebraMap F K u * (x ^ q) + algebraMap F K w0 = 0 := by
        intro x hx
        have hpow := congrArg (fun z : K => z ^ q) hx
        rw [zero_pow (by omega), hadd_pow, hadd_pow, mul_pow,
          (hmem_F_iff _).mp ⟨u, rfl⟩, (hmem_F_iff _).mp ⟨w0, rfl⟩] at hpow
        simpa [← pow_mul, mul_comm 2 q] using hpow
      have hrt1 : (α ^ q) ^ 2 + algebraMap F K u * (α ^ q) + algebraMap F K w0 = 0 :=
        hroot_step α hmonic
      have hrt2 : (α ^ (q ^ 2)) ^ 2 + algebraMap F K u * (α ^ (q ^ 2)) + algebraMap F K w0 = 0 := by
        simpa [sq, pow_mul] using hroot_step (α ^ q) hrt1
      have hne_q : α ^ q ≠ α := fun h => hα_notF ((hmem_F_iff α).mpr h)
      have hsum1 : α ^ q + α = -algebraMap F K u := by
        have hdiff : (α ^ q - α) * (α ^ q + α + algebraMap F K u) = 0 := by
          linear_combination hrt1 - hmonic
        have := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne_q)
        linear_combination this
      have hne_q2 : α ^ (q ^ 2) ≠ α ^ q := by
        intro he
        have hsub0 : (α ^ q - α) ^ q = 0 := by
          have : (α ^ q + (-α)) ^ q = (α ^ q) ^ q + (-α) ^ q := hadd_pow _ _
          have hpow2 : (α ^ q) ^ q = α ^ (q ^ 2) := by rw [← pow_mul, sq]
          have hneg : (-α) ^ q = -(α ^ q) := by
            have h0 : (α + (-α)) ^ q = 0 := by rw [add_neg_cancel, zero_pow (by omega)]
            rw [hadd_pow] at h0
            linear_combination h0
          rw [sub_eq_add_neg, this, hpow2, hneg, he, add_neg_cancel]
        exact hne_q (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub0))
      have hsum2 : α ^ (q ^ 2) + α ^ q = -algebraMap F K u := by
        have hdiff : (α ^ (q ^ 2) - α ^ q) * (α ^ (q ^ 2) + α ^ q + algebraMap F K u) = 0 := by
          linear_combination hrt2 - hrt1
        have := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne_q2)
        linear_combination this
      have hα_q2 : α ^ (q ^ 2) = α := by linear_combination hsum2 - hsum1
      have h1 : (g ^ d.val : Kˣ) ^ (q ^ 2 - 1) = 1 := by
        apply Units.ext
        have hq2_ge : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
        have hmul : α ^ (q ^ 2 - 1) * α = 1 * α := by
          rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq2_ge, hα_q2]
        exact mul_right_cancel₀ hα_ne hmul
      rw [← pow_mul] at h1
      have hdvd : orderOf g ∣ d.val * (q ^ 2 - 1) := orderOf_dvd_of_pow_eq_one h1
      rw [hordg, hfactor] at hdvd
      have hq2_fac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
        have hq2_ge : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
        zify [show 1 ≤ q by omega, hq2_ge]; ring
      rw [hq2_fac, show d.val * ((q - 1) * (q + 1)) = (q - 1) * (d.val * (q + 1)) by ring] at hdvd
      have hdvdN : N ∣ d.val * (q + 1) := (Nat.mul_dvd_mul_iff_left (by omega : 0 < q - 1)).mp hdvd
      have hcop : Nat.Coprime N (q + 1) := by
        have hNeq : N = 1 + q * (q + 1) := by dsimp only [N]; ring
        rw [hNeq, Nat.coprime_add_mul_right_left]
        exact Nat.coprime_one_left (q + 1)
      have hdvd_d : N ∣ d.val := hcop.dvd_of_dvd_mul_right hdvdN
      have h0 : d.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_d d.val_lt
      exact hd (ZMod.val_injective N (by simp [h0]))
  have hsup_top : H ⊔ H' = ⊤ := by
    have hlt : Module.finrank F ↥H < Module.finrank F ↥(H ⊔ H') := by
      apply Submodule.finrank_lt_finrank_of_lt
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      have hle : H' ≤ H := le_sup_right.trans heq.symm.le
      exact hH_ne (Submodule.eq_of_le_of_finrank_eq hle (by rw [hH'_finrank, hH_finrank]))
    have hle3 : Module.finrank F ↥(H ⊔ H') ≤ 3 := by
      rw [← hfinrank]; exact Submodule.finrank_le (H ⊔ H')
    exact Submodule.eq_top_of_finrank_eq (by rw [hfinrank]; omega)
  have hinf_rank : Module.finrank F ↥(H ⊓ H') = 1 := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq H H'
    rw [hsup_top, finrank_top, hfinrank, hH_finrank, hH'_finrank] at hgr
    omega
  have hv_ex : ∃ v ∈ H ⊓ H', v ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : H ⊓ H' = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨hall x, fun hx => hx ▸ (H ⊓ H').zero_mem⟩
    rw [hbot, finrank_bot] at hinf_rank
    omega
  obtain ⟨v, hv_inf, hv0⟩ := hv_ex
  have hspan : ∀ w ∈ H ⊓ H', ∃ c : F, c • v = w := by
    have hv_sub : Submodule.span F {v} = H ⊓ H' := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact hv_inf
      · rw [finrank_span_singleton hv0, hinf_rank]
    intro w hw
    rw [← hv_sub, Submodule.mem_span_singleton] at hw
    exact hw
  obtain ⟨⟨a1, uc⟩, hv_eq, _⟩ := hdecomp v hv0
  let a2 : ZMod N := a1 - d
  have ha1_mem : a1 ∈ D := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : (uc : F) • ((g ^ a1.val : Kˣ) : K) ∈ H := hv_eq.symm ▸ hv_inf.1
    have h2 := H.smul_mem ((uc⁻¹ : Fˣ) : F) h1
    simpa [smul_smul] using h2
  have ha2_mem : a2 ∈ D := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hv_inf.2 with ⟨w, hwH, hw_eq⟩
    have hmod_eq : (a2.val + d.val) % N = a1.val := by
      rw [← ZMod.val_add]; simp [a2]
    have hdiv_eq : a2.val + d.val = a1.val + N * ((a2.val + d.val) / N) := by
      rw [← hmod_eq]; exact (Nat.mod_add_div _ N).symm
    obtain ⟨c1, hc1⟩ := (hgpow_F_iff (N * ((a2.val + d.val) / N))).mpr (dvd_mul_right N _)
    have hpow_rel : α * ((g ^ a2.val : Kˣ) : K) = c1 • ((g ^ a1.val : Kˣ) : K) := by
      dsimp only [α]
      rw [← Units.val_mul, ← pow_add, add_comm, hdiv_eq, pow_add, Units.val_mul,
        Algebra.smul_def, hc1, mul_comm]
    have hw_val : α * (((uc⁻¹ : Fˣ) : F) • w) = ((g ^ a1.val : Kˣ) : K) := by
      have h1 : (uc : F) • ((g ^ a1.val : Kˣ) : K) = α * w := by
        rw [hv_eq]; exact hw_eq.symm
      have h2 := congrArg (fun z : K => ((uc⁻¹ : Fˣ) : F) • z) h1
      rw [smul_smul, Units.inv_mul, one_smul] at h2
      rw [Algebra.smul_def] at h2 ⊢
      linear_combination -h2
    have hmul_eq : α * ((g ^ a2.val : Kˣ) : K) = α * (c1 • (((uc⁻¹ : Fˣ) : F) • w)) := by
      rw [hpow_rel, ← hw_val, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]; ring
    have ha2_eq : ((g ^ a2.val : Kˣ) : K) = c1 • (((uc⁻¹ : Fˣ) : F) • w) :=
      mul_left_cancel₀ hα_ne hmul_eq
    rw [ha2_eq]
    exact H.smul_mem c1 (H.smul_mem _ hwH)
  refine ⟨(a1, a2), ⟨ha1_mem, ha2_mem, by simp [a2]⟩, ?_⟩
  rintro ⟨b1, b2⟩ ⟨hb1, hb2, hsub⟩
  have hb1H : ((g ^ b1.val : Kˣ) : K) ∈ H := (Finset.mem_filter.mp hb1).2
  have hb2H : ((g ^ b2.val : Kˣ) : K) ∈ H := (Finset.mem_filter.mp hb2).2
  have hb1H' : ((g ^ b1.val : Kˣ) : K) ∈ H' := by
    have hmod_eq : (b2.val + d.val) % N = b1.val := by
      rw [← ZMod.val_add]; simp [← hsub]
    have hdiv_eq : b2.val + d.val = b1.val + N * ((b2.val + d.val) / N) := by
      rw [← hmod_eq]; exact (Nat.mod_add_div _ N).symm
    obtain ⟨c1, hc1⟩ := (hgpow_F_iff (N * ((b2.val + d.val) / N))).mpr (dvd_mul_right N _)
    have hc10 : c1 ≠ 0 := by intro h0; rw [h0, map_zero] at hc1; exact Units.ne_zero _ hc1.symm
    refine ⟨c1⁻¹ • ((g ^ b2.val : Kˣ) : K), H.smul_mem c1⁻¹ hb2H, ?_⟩
    change α * (c1⁻¹ • ((g ^ b2.val : Kˣ) : K)) = ((g ^ b1.val : Kˣ) : K)
    have hprod : α * ((g ^ b2.val : Kˣ) : K) = c1 • ((g ^ b1.val : Kˣ) : K) := by
      dsimp only [α]
      rw [← Units.val_mul, ← pow_add, add_comm, hdiv_eq, pow_add, Units.val_mul,
        Algebra.smul_def, hc1, mul_comm]
    rw [Algebra.smul_def, show α * (algebraMap F K c1⁻¹ * ((g ^ b2.val : Kˣ) : K)) =
      algebraMap F K c1⁻¹ * (α * ((g ^ b2.val : Kˣ) : K)) by ring,
      hprod, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc10, map_one, one_mul]
  obtain ⟨c, hc⟩ := hspan ((g ^ b1.val : Kˣ) : K) ⟨hb1H, hb1H'⟩
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc; exact Units.ne_zero _ hc.symm
  let ucc : Fˣ := Units.mk0 (c * (uc : F)) (mul_ne_zero hc0 (Units.ne_zero uc))
  have heq_b1 : (ucc : F) • ((g ^ a1.val : Kˣ) : K) = ((g ^ b1.val : Kˣ) : K) := by
    rw [← hc, ← hv_eq, smul_smul]; rfl
  obtain ⟨_, _, huniq_b1⟩ := hdecomp ((g ^ b1.val : Kˣ) : K) (Units.ne_zero _)
  have h1 := huniq_b1 (a1, ucc) heq_b1
  have h2 := huniq_b1 (b1, 1) (by simp)
  have hb1_eq : b1 = a1 := (congrArg Prod.fst (h2.trans h1.symm))
  have hb2_eq : b2 = a2 := by
    dsimp only [a2]; rw [← hb1_eq, ← hsub]; ring
  rw [hb1_eq, hb2_eq]

private lemma singer_diff_set (q : ℕ) (hq : IsPrimePow q) :
    let N := q ^ 2 + q + 1
    ∃ D : Finset (ZMod N), D.card = q + 1 ∧ IsCyclicPerfectDiffSet N D := by
  classical
  have hq2 : 2 ≤ q := hq.two_le
  obtain ⟨p, k, hp_nat, hk_pos, hpk⟩ := hq
  have : Fact p.Prime := ⟨hp_nat.nat_prime⟩
  let F := GaloisField p k
  let f : Polynomial F := Polynomial.X ^ (q ^ 3) - Polynomial.X
  let K := f.SplittingField
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype K := Fintype.ofEquiv (Fin (Module.finrank F K) → F)
    (Module.finBasis F K).equivFun.symm.toEquiv
  have hcardF : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk_pos.ne', hpk]
  have hcharK : CharP K p := CharP.mk (fun n => by
    rw [← map_natCast (algebraMap F K), ← map_zero (algebraMap F K),
      (algebraMap F K).injective.eq_iff, CharP.cast_eq_zero_iff F p])
  -- Every element of K satisfies x^(q^3) = x
  have hq3_gt1 : 1 < q ^ 3 := by
    have : q ≤ q ^ 3 := le_self_pow₀ (by omega) (by omega); omega
  have hadd_q3 : ∀ x y : K, (x + y) ^ (q ^ 3) = x ^ (q ^ 3) + y ^ (q ^ 3) := by
    have hp3k : p ^ (3 * k) = q ^ 3 := by rw [show 3 * k = k * 3 by ring, pow_mul, hpk]
    rw [← hp3k]; intro x y; exact add_pow_char_pow (p := p) x y (3 * k)
  have hall_root : ∀ x : K, x ^ (q ^ 3) = x := by
    let S : Subalgebra F K :=
      { carrier := {x : K | x ^ (q ^ 3) = x}
        mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_pow, ha, hb]
        one_mem' := by simp
        add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [hadd_q3, ha, hb]
        zero_mem' := by simp [zero_pow (by omega : q ^ 3 ≠ 0)]
        algebraMap_mem' := fun c => by
          simp only [Set.mem_ofPred_eq, ← map_pow]
          congr 1
          have hc : c ^ q = c := by rw [← hcardF]; exact FiniteField.pow_card c
          calc c ^ (q ^ 3) = ((c ^ q) ^ q) ^ q := by rw [← pow_mul, ← pow_mul]; ring_nf
            _ = c := by rw [hc, hc, hc] }
    have hroots_sub : f.rootSet K ⊆ S := by
      intro x hx
      rw [Polynomial.mem_rootSet] at hx
      have h0 : Polynomial.aeval x f = 0 := hx.2
      simp only [f, map_sub, map_pow, Polynomial.aeval_X] at h0
      exact sub_eq_zero.mp h0
    have htop : S = ⊤ := by
      rw [eq_top_iff, ← Polynomial.IsSplittingField.adjoin_rootSet K f]
      exact Algebra.adjoin_le hroots_sub
    intro x
    have hx : x ∈ S := by rw [htop]; trivial
    exact hx
  -- f is separable (derivative is -1), so f.map (algebraMap F K) has q^3 distinct roots = all of K
  have hcardK : Fintype.card K = q ^ 3 := by
    let fk : Polynomial K := f.map (algebraMap F K)
    have hfk_eq : fk = Polynomial.X ^ (q ^ 3) - Polynomial.X := by
      simp [fk, f]
    have hdeg : fk.natDegree = q ^ 3 := by
      rw [hfk_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq3_gt1]
    have hne : fk ≠ 0 := by intro h0; rw [h0] at hdeg; simp at hdeg; omega
    have hderiv : Polynomial.derivative fk = -1 := by
      rw [hfk_eq, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      have hq3_zero : ((q ^ 3 : ℕ) : K) = 0 := by
        have hp_dvd : p ∣ q ^ 3 := by
          rw [← hpk]; exact dvd_pow (dvd_pow_self p hk_pos.ne') (by omega)
        rcases hp_dvd with ⟨m, hm⟩
        rw [hm, Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul]
      simp [hq3_zero]
    have hsep : fk.Separable := by
      rw [Polynomial.Separable, hderiv]
      exact ⟨0, -1, by ring⟩
    have hnodup : fk.roots.Nodup := Polynomial.nodup_roots hsep
    have hsplits : fk.Splits := Polynomial.IsSplittingField.splits K f
    have hroots_card : fk.roots.card = q ^ 3 := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hdeg]
    have hroots_eq : fk.roots.toFinset = Finset.univ := by
      ext x
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, hfk_eq]
      simp [hall_root x]
    rw [← Finset.card_univ, ← hroots_eq, Multiset.toFinset_card_of_nodup hnodup, hroots_card]
  exact singer_diff_set_of_fields F K p k q hpk hq2 hcardF hcardK

private lemma upper_bound_prime_pow (n q : ℕ) (hn : 1 ≤ n) (hnq : n - 1 ≤ q) (hq : IsPrimePow q) :
    ∃ a : ℕ → ℤ, IsGolombRuler n a ∧ a (n - 1) - a 0 ≤ (q ^ 2 + q : ℤ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨fun _ => 0, ⟨fun i j hij hj => by omega, fun i j k l hij hj => by omega⟩, by positivity⟩
  · have hq2 : 2 ≤ q := hq.two_le
    obtain ⟨D, hDcard, hD⟩ := singer_diff_set q hq
    obtain ⟨a, ha⟩ := exists_largest_gap_cut (D := D) (by nlinarith : 2 ≤ q ^ 2 + q + 1) (by omega)
    rw [hDcard] at ha
    have hgol := cyclic_cut_golomb (by nlinarith) (by omega) hD ha.1
    refine ⟨a, ⟨fun i j hij hj => hgol.1 i j hij (by omega),
      fun i j k l hij hj hkl hl heq => hgol.2 i j k l hij (by omega) hkl (by omega) heq⟩, ?_⟩
    have hb := cyclic_cut_bounds ha.1 (by omega : n - 1 < q + 1)
    have ha0 := ha.1.1
    have hlt : a (n - 1) < (q ^ 2 + q + 1 : ℕ) := hb.2.2
    push_cast at hlt
    omega

private lemma upper_bound_quadratic (n : ℕ) (hn : 2 ≤ n) :
    ∃ a : ℕ → ℤ, IsGolombRuler n a ∧ a (n - 1) - a 0 ≤ (4 * n ^ 2 : ℤ) := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n - 1) (by omega)
  obtain ⟨a, hgol, hlen⟩ := upper_bound_prime_pow n p (by omega) (by omega) hp.isPrimePow
  refine ⟨a, hgol, le_trans hlen ?_⟩
  have hp_le : (p : ℤ) ≤ 2 * (n - 1 : ℤ) := by omega
  nlinarith

/-! ## Part 3. Non-integral unique chamber optima (Propositions 1 and 2) -/

private lemma max_ge_of_sep {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (S : Finset ι)
    (hne : S.Nonempty)
    (h1 : ∀ a ∈ S, 1 ≤ f a) (h2 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ |f a - f b|)
    (M : ℝ) (hM : ∀ a ∈ S, f a ≤ M) :
    (S.card : ℝ) ≤ M := by
  have key : ∀ T : Finset ι, T ⊆ S → T.Nonempty → ∃ b ∈ T, (T.card : ℝ) ≤ f b := by
    intro T
    induction T using Finset.induction_on_max_value f with
    | empty => intro _ hne; exact absurd hne Finset.not_nonempty_empty
    | insert a s ha hmax ih =>
      intro hsub _
      have hs : s ⊆ S := (Finset.subset_insert a s).trans hsub
      have haS : a ∈ S := hsub (Finset.mem_insert_self a s)
      have hcard : ((insert a s).card : ℝ) = s.card + 1 := by
        rw [Finset.card_insert_of_notMem ha]; push_cast; ring
      refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      rw [hcard]
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · simpa using h1 a haS
      · obtain ⟨b, hb, hbv⟩ := ih hs hsne
        have hab : a ≠ b := fun h => ha (h ▸ hb)
        have h3 := h2 a haS b (hs hb) hab
        have hle := hmax b hb
        rw [abs_of_nonneg (by linarith)] at h3
        linarith
  obtain ⟨b, hb, hbv⟩ := key S le_rfl hne
  exact le_trans hbv (hM b hb)

private def checkGolombList (xs : List ℤ) : Bool :=
  let n := xs.length
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      if i < j then
        decide (xs.getD i 0 < xs.getD j 0) &&
        (List.range n).all fun k =>
          (List.range n).all fun l =>
            if k < l then
              if xs.getD j 0 - xs.getD i 0 == xs.getD l 0 - xs.getD k 0 then
                decide (i = k ∧ j = l)
              else true
            else true
      else true

private lemma checkGolombList_sound (xs : List ℤ) (h : checkGolombList xs = true) :
    IsGolombRuler xs.length (fun i => xs.getD i 0) := by
  simp only [checkGolombList, List.all_eq_true, List.mem_range] at h
  refine ⟨fun i j hij hj => ?_, fun i j k l hij hj hkl hl heq => ?_⟩
  · have h1 := h i (by omega) j hj
    rw [if_pos hij] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1
  · have h1 := h i (by omega) j hj
    rw [if_pos hij] at h1
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h1
    have h2 := h1.2 k (by omega) l hl
    rw [if_pos hkl, if_pos (beq_iff_eq.mpr heq)] at h2
    exact decide_eq_true_eq.mp h2

private def checkHalfIntRuler (xs : List ℤ) : Bool :=
  let n := xs.length
  (List.range n).all fun i =>
    (List.range (n - i - 1)).all fun dj =>
      let j := i + 1 + dj
      decide ((2 : ℤ) ≤ xs.getD j 0 - xs.getD i 0) &&
      (List.range n).all fun k =>
        (List.range (n - k - 1)).all fun dl =>
          let l := k + 1 + dl
          if i == k && j == l then true
          else
            let d := (xs.getD j 0 - xs.getD i 0) - (xs.getD l 0 - xs.getD k 0)
            decide ((2 : ℤ) ≤ d ∨ d ≤ -2)

private lemma checkHalfIntRuler_sound (xs : List ℤ) (h : checkHalfIntRuler xs = true) :
    IsRealRuler xs.length (fun i => (xs.getD i 0 : ℝ) / 2) := by
  simp only [checkHalfIntRuler, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  refine ⟨fun i j hij hj => ?_, fun i j k l hij hj hkl hl hne => ?_⟩
  · have h1 := (h i (by omega) (j - i - 1) (by omega)).1
    have heq : i + 1 + (j - i - 1) = j := by omega
    rw [heq, decide_eq_true_eq] at h1
    have h1R : (2 : ℝ) ≤ (xs.getD j 0 : ℝ) - (xs.getD i 0 : ℝ) := by exact_mod_cast h1
    linarith
  · have h2 := (h i (by omega) (j - i - 1) (by omega)).2 k (by omega) (l - k - 1) (by omega)
    have heq1 : i + 1 + (j - i - 1) = j := by omega
    have heq2 : k + 1 + (l - k - 1) = l := by omega
    rw [heq1, heq2] at h2
    have hnot : ¬ ((i == k) = true ∧ (j == l) = true) := by
      rintro ⟨hik, hjl⟩
      exact hne (Prod.ext (beq_iff_eq.mp hik) (beq_iff_eq.mp hjl))
    rw [if_neg hnot, decide_eq_true_eq] at h2
    rcases h2 with hpos | hneg
    · have hR : (2 : ℝ) ≤ ((xs.getD j 0 : ℝ) - (xs.getD i 0 : ℝ)) -
          ((xs.getD l 0 : ℝ) - (xs.getD k 0 : ℝ)) := by exact_mod_cast hpos
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hR : ((xs.getD j 0 : ℝ) - (xs.getD i 0 : ℝ)) -
          ((xs.getD l 0 : ℝ) - (xs.getD k 0 : ℝ)) ≤ -2 := by exact_mod_cast hneg
      rw [abs_of_nonpos (by linarith)]; linarith

private def checkSameOrderInt (ys xs : List ℤ) : Bool :=
  let n := xs.length
  (List.range n).all fun i =>
    (List.range (n - i - 1)).all fun dj =>
      let j := i + 1 + dj
      (List.range n).all fun k =>
        (List.range (n - k - 1)).all fun dl =>
          let l := k + 1 + dl
          if ys.getD j 0 - ys.getD i 0 < ys.getD l 0 - ys.getD k 0 then
            decide (xs.getD j 0 - xs.getD i 0 < xs.getD l 0 - xs.getD k 0)
          else true

private lemma checkSameOrderInt_sound (ys xs : List ℤ) (h : checkSameOrderInt ys xs = true) :
    ∀ i j k l, i < j → j < xs.length → k < l → l < xs.length →
      (ys.getD j 0 : ℝ) - (ys.getD i 0 : ℝ) < (ys.getD l 0 : ℝ) - (ys.getD k 0 : ℝ) →
      (xs.getD j 0 : ℝ) / 2 - (xs.getD i 0 : ℝ) / 2 < (xs.getD l 0 : ℝ) / 2 - (xs.getD k 0 : ℝ) / 2 := by
  simp only [checkSameOrderInt, List.all_eq_true, List.mem_range] at h
  intro i j k l hij hj hkl hl hlt
  have h2 := h i (by omega) (j - i - 1) (by omega) k (by omega) (l - k - 1) (by omega)
  have heq1 : i + 1 + (j - i - 1) = j := by omega
  have heq2 : k + 1 + (l - k - 1) = l := by omega
  rw [heq1, heq2] at h2
  have hltZ : ys.getD j 0 - ys.getD i 0 < ys.getD l 0 - ys.getD k 0 := by exact_mod_cast hlt
  rw [if_pos hltZ, decide_eq_true_eq] at h2
  have h2R : (xs.getD j 0 : ℝ) - (xs.getD i 0 : ℝ) < (xs.getD l 0 : ℝ) - (xs.getD k 0 : ℝ) := by
    exact_mod_cast h2
  linarith

private lemma chamber_step {n : ℕ} {y x : ℕ → ℝ} (hx : InChamberOf n y x)
    {i j k l : ℕ} (hij : i < j) (hj : j < n) (hkl : k < l) (hl : l < n)
    (hlt : y j - y i < y l - y k) :
    1 ≤ (x l - x k) - (x j - x i) := by
  have hlt_x := hx.2 i j k l hij hj hkl hl hlt
  have hne : (i, j) ≠ (k, l) := by
    intro he; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; linarith
  have hsep := hx.1.2 i j k l hij hj hkl hl hne
  rw [abs_of_neg (by linarith)] at hsep
  linarith

private lemma inChamberOf_symm_iff {n : ℕ} {y z x : ℕ → ℝ}
    (hy : IsRealRuler n y) (hz : InChamberOf n y z) :
    InChamberOf n y x ↔ InChamberOf n z x := by
  constructor
  · intro hx
    refine ⟨hx.1, fun i j k l hij hj hkl hl hlt_z => ?_⟩
    have hne : (i, j) ≠ (k, l) := by
      intro he; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; linarith
    have hne_y : y j - y i ≠ y l - y k := by
      intro he
      have hsep := hy.2 i j k l hij hj hkl hl hne
      rw [he, sub_self, abs_zero] at hsep
      linarith
    rcases lt_or_gt_of_ne hne_y with hlt_y | hgt_y
    · exact hx.2 i j k l hij hj hkl hl hlt_y
    · have := hz.2 k l i j hkl hl hij hj hgt_y
      linarith
  · intro hx
    refine ⟨hx.1, fun i j k l hij hj hkl hl hlt_y => ?_⟩
    exact hx.2 i j k l hij hj hkl hl (hz.2 i j k l hij hj hkl hl hlt_y)

private def p7Two : List ℤ := [0, 18, 28, 33, 40, 64, 84]

private lemma p7Two_real_check : checkHalfIntRuler p7Two = true := by decide

private lemma prop1_seven_marks :
    ∃ P : ℕ → ℝ, (¬ ∀ i < 7, ∃ m : ℤ, P i = m) ∧ IsUniqueShortestInChamber 7 P := by
  let P : ℕ → ℝ := fun i => (p7Two.getD i 0 : ℝ) / 2
  have hreal : IsRealRuler 7 P := checkHalfIntRuler_sound p7Two p7Two_real_check
  have hnonint : ¬ ∀ i < 7, ∃ m : ℤ, P i = m := by
    intro hall
    obtain ⟨m, hm⟩ := hall 3 (by omega)
    have hP3 : P 3 = (33 : ℝ) / 2 := by simp [P, p7Two]
    rw [hP3] at hm
    have h2m : (2 * m : ℤ) = 33 := by
      have : ((2 * m : ℤ) : ℝ) = (33 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  refine ⟨P, hnonint, hreal, fun x hx => ?_⟩
  have hr1 : 1 ≤ (x 4 - x 3) - (x 3 - x 2) :=
    chamber_step hx (by omega) (by omega) (by omega) (by omega) (by simp [P, p7Two]; norm_num)
  have hr2 : 1 ≤ (x 4 - x 2) - (x 2 - x 1) :=
    chamber_step hx (by omega) (by omega) (by omega) (by omega) (by simp [P, p7Two]; norm_num)
  have hr3 : 1 ≤ (x 6 - x 5) - (x 1 - x 0) :=
    chamber_step hx (by omega) (by omega) (by omega) (by omega) (by simp [P, p7Two]; norm_num)
  have hr4 : 1 ≤ (x 4 - x 1) - (x 6 - x 5) :=
    chamber_step hx (by omega) (by omega) (by omega) (by omega) (by simp [P, p7Two]; norm_num)
  have hr5 : 1 ≤ (x 5 - x 4) - (x 4 - x 1) :=
    chamber_step hx (by omega) (by omega) (by omega) (by omega) (by simp [P, p7Two]; norm_num)
  have hr6 : 1 ≤ (x 3 - x 0) - (x 5 - x 3) :=
    chamber_step hx (by omega) (by omega) (by omega) (by omega) (by simp [P, p7Two]; norm_num)
  have hP0 : P 0 = 0 := by simp [P, p7Two]
  have hP6 : P 6 = 42 := by simp [P, p7Two]; norm_num
  have hlen : P 6 - P 0 ≤ x 6 - x 0 := by rw [hP6, hP0]; linarith
  refine ⟨hlen, fun heq i hi => ?_⟩
  rw [hP6, hP0] at heq
  interval_cases i <;> simp [P, p7Two] <;> linarith

private def x12List : List ℤ := [0, 4, 24, 27, 67, 77, 86, 88, 103, 119, 125, 132]
private def x12Nat : List ℕ := [0, 4, 24, 27, 67, 77, 86, 88, 103, 119, 125, 132]
private def p12Two : List ℤ := [0, 8, 44, 50, 123, 141, 157, 161, 188, 217, 228, 242]

private def checkPDS133 (xs : List ℕ) : Bool :=
  (List.range 133).all fun d =>
    if d == 0 then true
    else
      let pairs := xs.flatMap fun a =>
        xs.filterMap fun b => if (a + 133 - b) % 133 == d then some (a, b) else none
      pairs.length == 1

private lemma x12Nat_pds_check : checkPDS133 x12Nat = true := by decide
private lemma x12List_gol_check : checkGolombList x12List = true := by decide
private lemma p12Two_real_check : checkHalfIntRuler p12Two = true := by decide
private lemma p12Two_ord_check : checkSameOrderInt x12List p12Two = true := by decide

private lemma checkPDS133_sound (xs : List ℕ) (hlen : xs.length = 12)
    (hlt : ∀ a ∈ xs, a < 133) (hnodup : xs.Nodup) (hcheck : checkPDS133 xs = true) :
    let D : Finset (ZMod 133) := (xs.map (fun a : ℕ => (a : ZMod 133))).toFinset
    D.card = 12 ∧ IsCyclicPerfectDiffSet 133 D := by
  intro D
  have hmap_nodup : (xs.map (fun a : ℕ => (a : ZMod 133))).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup]
    intro a ha b hb hab
    have h1 := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (hlt a ha), ZMod.val_natCast_of_lt (hlt b hb)] at h1
    exact h1
  have hDcard : D.card = 12 := by
    rw [List.toFinset_card_of_nodup hmap_nodup, List.length_map, hlen]
  refine ⟨hDcard, fun d hd => ?_⟩
  have hd_val_ne : d.val ≠ 0 := by
    intro h0; exact hd (ZMod.val_injective 133 (by simpa using h0))
  simp only [checkPDS133, List.all_eq_true, List.mem_range] at hcheck
  have h1 := hcheck d.val d.val_lt
  have hne0 : (d.val == 0) = false := beq_false_of_ne hd_val_ne
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h1
  set L := xs.flatMap fun a =>
    xs.filterMap fun b => if (a + 133 - b) % 133 = d.val then some (a, b) else none with hLdef
  obtain ⟨⟨a0, b0⟩, hLeq⟩ := List.length_eq_one_iff.mp h1
  have hmem_iff : ∀ a b, (a, b) ∈ L ↔ a ∈ xs ∧ b ∈ xs ∧ (a + 133 - b) % 133 = d.val := by
    intro a b
    simp only [hLdef, List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro ⟨a', ha', b', hb', hif⟩
      split_ifs at hif with hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at hif
      obtain ⟨rfl, rfl⟩ := hif
      exact ⟨ha', hb', hcond⟩
    · rintro ⟨ha, hb, hcond⟩
      exact ⟨a, ha, b, hb, by rw [if_pos hcond]⟩
  have h133z : ((133 : ℕ) : ZMod 133) = 0 := by decide
  have hsub_iff : ∀ a ∈ xs, ∀ b ∈ xs,
      ((a : ZMod 133) - (b : ZMod 133) = d ↔ (a + 133 - b) % 133 = d.val) := by
    intro a ha b hb
    have hb_lt := hlt b hb
    have hcast_eq : ((a + 133 - b : ℕ) : ZMod 133) = (a : ZMod 133) - (b : ZMod 133) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, h133z, add_zero]
    constructor
    · intro h
      have h1 : ((a + 133 - b : ℕ) : ZMod 133) = d := by rw [hcast_eq, h]
      have h2 := congrArg ZMod.val h1
      rwa [ZMod.val_natCast] at h2
    · intro h
      apply ZMod.val_injective 133
      rw [← hcast_eq, ZMod.val_natCast, h]
  have hab0 : a0 ∈ xs ∧ b0 ∈ xs ∧ (a0 + 133 - b0) % 133 = d.val :=
    (hmem_iff a0 b0).mp (by rw [hLeq]; exact List.mem_singleton_self _)
  refine ⟨((a0 : ZMod 133), (b0 : ZMod 133)),
    ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hab0.1),
     List.mem_toFinset.mpr (List.mem_map_of_mem hab0.2.1),
     (hsub_iff a0 hab0.1 b0 hab0.2.1).mpr hab0.2.2⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
  rcases List.mem_map.mp (List.mem_toFinset.mp hu) with ⟨a, ha, rfl⟩
  rcases List.mem_map.mp (List.mem_toFinset.mp hv) with ⟨b, hb, rfl⟩
  have hcond := (hsub_iff a ha b hb).mp huv
  have hmem : (a, b) ∈ L := (hmem_iff a b).mpr ⟨ha, hb, hcond⟩
  rw [hLeq, List.mem_singleton] at hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
  rfl

private lemma prop2_twelve_marks :
    ∃ (D : Finset (ZMod 133)) (X : ℕ → ℤ) (P : ℕ → ℝ),
      IsCyclicPerfectDiffSet 133 D ∧
      D.card = 12 ∧
      IsCyclicCut 133 12 D X ∧
      ¬ IsLargestGapCut 133 12 D X ∧
      (¬ ∀ i < 12, ∃ m : ℤ, P i = m) ∧
      InChamberOf 12 (fun i => (X i : ℝ)) P ∧
      IsUniqueShortestInChamber 12 P ∧
      (∀ x : ℕ → ℝ, InChamberOf 12 (fun i => (X i : ℝ)) x →
        P 11 - P 0 ≤ x 11 - x 0 ∧
        (x 11 - x 0 = P 11 - P 0 → ∀ i < 12, x i - x 0 = P i - P 0)) ∧
      P 11 - P 0 < (X 11 - X 0 : ℝ) := by
  let X : ℕ → ℤ := fun i => x12List.getD i 0
  let P : ℕ → ℝ := fun i => (p12Two.getD i 0 : ℝ) / 2
  let D : Finset (ZMod 133) := (x12Nat.map (fun a : ℕ => (a : ZMod 133))).toFinset
  have hD_both := checkPDS133_sound x12Nat (by decide) (by decide) (by decide) x12Nat_pds_check
  have hD_card : D.card = 12 := hD_both.1
  have hD_pds : IsCyclicPerfectDiffSet 133 D := hD_both.2
  have hX_gol : IsGolombRuler 12 X := checkGolombList_sound x12List x12List_gol_check
  have hX_cut : IsCyclicCut 133 12 D X := by
    refine ⟨by simp [X, x12List], hX_gol.1, by simp [X, x12List], 0, ?_⟩
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, add_zero, D, List.mem_toFinset,
      List.mem_map]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨x12Nat.getD i.1 0, ?_, ?_⟩
      · fin_cases i <;> decide
      · fin_cases i <;> decide
    · rintro ⟨a, ha, rfl⟩
      simp only [x12Nat, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
      · exact ⟨⟨3, by omega⟩, rfl⟩
      · exact ⟨⟨4, by omega⟩, rfl⟩
      · exact ⟨⟨5, by omega⟩, rfl⟩
      · exact ⟨⟨6, by omega⟩, rfl⟩
      · exact ⟨⟨7, by omega⟩, rfl⟩
      · exact ⟨⟨8, by omega⟩, rfl⟩
      · exact ⟨⟨9, by omega⟩, rfl⟩
      · exact ⟨⟨10, by omega⟩, rfl⟩
      · exact ⟨⟨11, by omega⟩, rfl⟩
  have hX_not_largest : ¬ IsLargestGapCut 133 12 D X := by
    intro h
    have h1 := h.2 0 (by omega)
    simp [X, x12List] at h1
  have hP_real : IsRealRuler 12 P := checkHalfIntRuler_sound p12Two p12Two_real_check
  have hP_in_X : InChamberOf 12 (fun i => (X i : ℝ)) P :=
    ⟨hP_real, checkSameOrderInt_sound x12List p12Two p12Two_ord_check⟩
  have hP_nonint : ¬ ∀ i < 12, ∃ m : ℤ, P i = m := by
    intro hall
    obtain ⟨m, hm⟩ := hall 4 (by omega)
    have hP4 : P 4 = (123 : ℝ) / 2 := by simp [P, p12Two]
    rw [hP4] at hm
    have h2m : (2 * m : ℤ) = 123 := by
      have : ((2 * m : ℤ) : ℝ) = (123 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hX_real : IsRealRuler 12 (fun i => (X i : ℝ)) := golomb_real 12 X hX_gol
  have hmin_X : ∀ x : ℕ → ℝ, InChamberOf 12 (fun i => (X i : ℝ)) x →
      P 11 - P 0 ≤ x 11 - x 0 ∧
      (x 11 - x 0 = P 11 - P 0 → ∀ i < 12, x i - x 0 = P i - P 0) := by
    intro x hx
    have step : ∀ i j k l, i < j → j < 12 → k < l → l < 12 →
        X j - X i < X l - X k → 1 ≤ (x l - x k) - (x j - x i) := by
      intro i j k l hij hj hkl hl hlt
      exact chamber_step hx hij hj hkl hl (by exact_mod_cast hlt)
    have r0  : 1 ≤ (x 3  - x 2)  - (x 7  - x 6)  := step 6 7 2 3 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r1  : 1 ≤ (x 1  - x 0)  - (x 3  - x 2)  := step 2 3 0 1 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r2  : 1 ≤ (x 6  - x 5)  - (x 11 - x 10) := step 10 11 5 6 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r3  : 1 ≤ (x 5  - x 4)  - (x 6  - x 5)  := step 5 6 4 5 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r4  : 1 ≤ (x 7  - x 5)  - (x 5  - x 4)  := step 4 5 5 7 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r5  : 1 ≤ (x 8  - x 7)  - (x 11 - x 9)  := step 9 11 7 8 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r6  : 1 ≤ (x 9  - x 8)  - (x 8  - x 7)  := step 7 8 8 9 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r7  : 1 ≤ (x 8  - x 6)  - (x 9  - x 8)  := step 8 9 6 8 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r8  : 1 ≤ (x 2  - x 1)  - (x 6  - x 4)  := step 4 6 1 2 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r9  : 1 ≤ (x 7  - x 4)  - (x 2  - x 1)  := step 1 2 4 7 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r10 : 1 ≤ (x 10 - x 8)  - (x 7  - x 4)  := step 4 7 8 10 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r11 : 1 ≤ (x 3  - x 1)  - (x 10 - x 8)  := step 8 10 1 3 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r12 : 1 ≤ (x 2  - x 0)  - (x 3  - x 1)  := step 1 3 0 2 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r13 : 1 ≤ (x 9  - x 7)  - (x 11 - x 8)  := step 8 11 7 9 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r14 : 1 ≤ (x 10 - x 7)  - (x 8  - x 4)  := step 4 8 7 10 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r15 : 1 ≤ (x 4  - x 3)  - (x 10 - x 6)  := step 6 10 3 4 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r16 : 1 ≤ (x 11 - x 7)  - (x 4  - x 2)  := step 2 4 7 11 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r17 : 1 ≤ (x 10 - x 5)  - (x 11 - x 6)  := step 6 11 5 10 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r18 : 1 ≤ (x 6  - x 3)  - (x 10 - x 4)  := step 4 10 3 6 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r19 : 1 ≤ (x 6  - x 2)  - (x 7  - x 3)  := step 3 7 2 6 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r20 : 1 ≤ (x 4  - x 1)  - (x 6  - x 2)  := step 2 6 1 4 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r21 : 1 ≤ (x 7  - x 2)  - (x 4  - x 1)  := step 1 4 2 7 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r22 : 1 ≤ (x 11 - x 4)  - (x 7  - x 2)  := step 2 7 4 11 (by omega) (by omega) (by omega) (by omega) (by decide)
    have r23 : 1 ≤ (x 8  - x 1)  - (x 10 - x 3)  := step 3 10 1 8 (by omega) (by omega) (by omega) (by omega) (by decide)
    have hP0 : P 0 = 0 := by simp [P, p12Two]
    have hP11 : P 11 = 121 := by simp [P, p12Two]; norm_num
    have hcomb : 2 * (x 11 - x 0) =
        25 * ((x 3 - x 2) - (x 7 - x 6)) +
        1  * ((x 1 - x 0) - (x 3 - x 2)) +
        19 * ((x 6 - x 5) - (x 11 - x 10)) +
        11 * ((x 5 - x 4) - (x 6 - x 5)) +
        1  * ((x 7 - x 5) - (x 5 - x 4)) +
        1  * ((x 8 - x 7) - (x 11 - x 9)) +
        57 * ((x 9 - x 8) - (x 8 - x 7)) +
        59 * ((x 8 - x 6) - (x 9 - x 8)) +
        1  * ((x 2 - x 1) - (x 6 - x 4)) +
        1  * ((x 7 - x 4) - (x 2 - x 1)) +
        7  * ((x 10 - x 8) - (x 7 - x 4)) +
        1  * ((x 3 - x 1) - (x 10 - x 8)) +
        1  * ((x 2 - x 0) - (x 3 - x 1)) +
        1  * ((x 9 - x 7) - (x 11 - x 8)) +
        1  * ((x 10 - x 7) - (x 8 - x 4)) +
        25 * ((x 4 - x 3) - (x 10 - x 6)) +
        23 * ((x 11 - x 7) - (x 4 - x 2)) +
        1  * ((x 10 - x 5) - (x 11 - x 6)) +
        1  * ((x 6 - x 3) - (x 10 - x 4)) +
        1  * ((x 6 - x 2) - (x 7 - x 3)) +
        1  * ((x 4 - x 1) - (x 6 - x 2)) +
        1  * ((x 7 - x 2) - (x 4 - x 1)) +
        1  * ((x 11 - x 4) - (x 7 - x 2)) +
        1  * ((x 8 - x 1) - (x 10 - x 3)) := by ring
    have hlen : P 11 - P 0 ≤ x 11 - x 0 := by
      rw [hP11, hP0]
      linarith only [hcomb, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
        r16, r17, r18, r19, r20, r21, r22, r23]
    refine ⟨hlen, fun heq i hi => ?_⟩
    rw [hP11, hP0] at heq
    have hall0 : ∀ l : List (ℝ × ℝ), (∀ p ∈ l, 0 < p.1) → (∀ p ∈ l, 0 ≤ p.2) →
        (l.map (fun p => p.1 * p.2)).sum = 0 → ∀ p ∈ l, p.2 = 0 := by
      intro l hc hd hs
      induction l with
      | nil => intro _ hp; cases hp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons] at hs
        have htl_nn : 0 ≤ (tl.map (fun p => p.1 * p.2)).sum := by
          clear hs ih
          induction tl with
          | nil => simp
          | cons b tl' ih' =>
            simp only [List.map_cons, List.sum_cons]
            have h1 := mul_nonneg (le_of_lt (hc b (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
              (hd b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            have h2 := ih' (fun q hq => hc q (by
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq')))
              (fun q hq => hd q (by
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq')))
            linarith
        have ha_nn : 0 ≤ a.1 * a.2 :=
          mul_nonneg (le_of_lt (hc a (List.mem_cons_self ..))) (hd a (List.mem_cons_self ..))
        have ha0 : a.1 * a.2 = 0 := by linarith
        have htl0 : (tl.map (fun p => p.1 * p.2)).sum = 0 := by linarith
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hptl
        · exact (mul_eq_zero.mp ha0).resolve_left (ne_of_gt (hc p (List.mem_cons_self ..)))
        · exact ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))
            (fun q hq => hd q (List.mem_cons_of_mem _ hq)) htl0 p hptl
    let terms : List (ℝ × ℝ) := [
      (25, ((x 3 - x 2) - (x 7 - x 6)) - 1),
      (1,  ((x 1 - x 0) - (x 3 - x 2)) - 1),
      (19, ((x 6 - x 5) - (x 11 - x 10)) - 1),
      (11, ((x 5 - x 4) - (x 6 - x 5)) - 1),
      (1,  ((x 7 - x 5) - (x 5 - x 4)) - 1),
      (1,  ((x 8 - x 7) - (x 11 - x 9)) - 1),
      (57, ((x 9 - x 8) - (x 8 - x 7)) - 1),
      (59, ((x 8 - x 6) - (x 9 - x 8)) - 1),
      (1,  ((x 2 - x 1) - (x 6 - x 4)) - 1),
      (1,  ((x 7 - x 4) - (x 2 - x 1)) - 1),
      (7,  ((x 10 - x 8) - (x 7 - x 4)) - 1),
      (1,  ((x 3 - x 1) - (x 10 - x 8)) - 1),
      (1,  ((x 2 - x 0) - (x 3 - x 1)) - 1),
      (1,  ((x 9 - x 7) - (x 11 - x 8)) - 1),
      (1,  ((x 10 - x 7) - (x 8 - x 4)) - 1),
      (25, ((x 4 - x 3) - (x 10 - x 6)) - 1),
      (23, ((x 11 - x 7) - (x 4 - x 2)) - 1),
      (1,  ((x 10 - x 5) - (x 11 - x 6)) - 1),
      (1,  ((x 6 - x 3) - (x 10 - x 4)) - 1),
      (1,  ((x 6 - x 2) - (x 7 - x 3)) - 1),
      (1,  ((x 4 - x 1) - (x 6 - x 2)) - 1),
      (1,  ((x 7 - x 2) - (x 4 - x 1)) - 1),
      (1,  ((x 11 - x 4) - (x 7 - x 2)) - 1),
      (1,  ((x 8 - x 1) - (x 10 - x 3)) - 1)]
    have htsum : (terms.map (fun p => p.1 * p.2)).sum = 0 := by
      simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      linear_combination -hcomb + 2 * heq
    have ht0 : ∀ p ∈ terms, p.2 = 0 := hall0 terms
      (by intro p hp; simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by intro p hp; simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith)
      htsum
    have e0  : (x 3 - x 2) - (x 7 - x 6) = 1 := sub_eq_zero.mp (ht0 (25, _) (by simp [terms]))
    have e1  : (x 1 - x 0) - (x 3 - x 2) = 1 := sub_eq_zero.mp (ht0 (1, _) (by simp [terms]))
    have e2  : (x 6 - x 5) - (x 11 - x 10) = 1 := sub_eq_zero.mp (ht0 (19, _) (by simp [terms]))
    have e3  : (x 5 - x 4) - (x 6 - x 5) = 1 := sub_eq_zero.mp (ht0 (11, _) (by simp [terms]))
    have e4  : (x 7 - x 5) - (x 5 - x 4) = 1 := sub_eq_zero.mp (ht0 (1, _) (by simp [terms]))
    have e5  : (x 8 - x 7) - (x 11 - x 9) = 1 := sub_eq_zero.mp (ht0 (1, _) (by simp [terms]))
    have e6  : (x 9 - x 8) - (x 8 - x 7) = 1 := sub_eq_zero.mp (ht0 (57, _) (by simp [terms]))
    have e8  : (x 2 - x 1) - (x 6 - x 4) = 1 := sub_eq_zero.mp (ht0 (1, _) (by simp [terms]))
    have e10 : (x 10 - x 8) - (x 7 - x 4) = 1 := sub_eq_zero.mp (ht0 (7, _) (by simp [terms]))
    have e15 : (x 4 - x 3) - (x 10 - x 6) = 1 := sub_eq_zero.mp (ht0 (25, _) (by simp [terms]))
    have e16 : (x 11 - x 7) - (x 4 - x 2) = 1 := sub_eq_zero.mp (ht0 (23, _) (by simp [terms]))
    interval_cases i
    · simp [P, p12Two]
    · simp only [P, p12Two, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]; norm_num
      linear_combination e0 + e1 + e3 + e4
    · simp only [P, p12Two, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]; norm_num
      linear_combination 3 * e0 + e1 + 2 * e2 + 6 * e3 + 5 * e4 + e8 + 2 * e15 + 2 * e16
    · simp only [P, p12Two, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]; norm_num
      linear_combination 4 * e0 + e1 + 2 * e2 + 7 * e3 + 6 * e4 + e8 + 2 * e15 + 2 * e16
    · simp only [P, p12Two, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]; norm_num
      linear_combination (15 / 2 : ℝ) * e0 + e1 + 5 * e2 + 18 * e3 + (31 / 2 : ℝ) * e4 +
        (1 / 2 : ℝ) * e5 - (1 / 2 : ℝ) * e6 + e8 + (3 / 2 : ℝ) * e10 +
        (13 / 2 : ℝ) * e15 + (11 / 2 : ℝ) * e16
    · simp only [P, p12Two, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]; norm_num
      linear_combination (17 / 2 : ℝ) * e0 + e1 + 6 * e2 + 21 * e3 + (35 / 2 : ℝ) * e4 +
        (1 / 2 : ℝ) * e5 - (1 / 2 : ℝ) * e6 + e8 + (3 / 2 : ℝ) * e10 +
        (15 / 2 : ℝ) * e15 + (13 / 2 : ℝ) * e16
    · simp only [P, p12Two, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]; norm_num
      linear_combination (19 / 2 : ℝ) * e0 + e1 + 7 * e2 + 23 * e3 + (39 / 2 : ℝ) * e4 +
        (1 / 2 : ℝ) * e5 - (1 / 2 : ℝ) * e6 + e8 + (3 / 2 : ℝ) * e10 +
        (17 / 2 : ℝ) * e15 + (15 / 2 : ℝ) * e16
    · simp only [P, p12Two, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]; norm_num
      linear_combination (19 / 2 : ℝ) * e0 + e1 + 7 * e2 + 24 * e3 + (41 / 2 : ℝ) * e4 +
        (1 / 2 : ℝ) * e5 - (1 / 2 : ℝ) * e6 + e8 + (3 / 2 : ℝ) * e10 +
        (17 / 2 : ℝ) * e15 + (15 / 2 : ℝ) * e16
    · simp only [P, p12Two, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]; norm_num
      linear_combination 11 * e0 + e1 + 8 * e2 + 28 * e3 + 24 * e4 + e5 - e6 + e8 +
        2 * e10 + 10 * e15 + 9 * e16
    · simp only [P, p12Two, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]; norm_num
      linear_combination (25 / 2 : ℝ) * e0 + e1 + 9 * e2 + 32 * e3 + (55 / 2 : ℝ) * e4 +
        (3 / 2 : ℝ) * e5 - (1 / 2 : ℝ) * e6 + e8 + (5 / 2 : ℝ) * e10 +
        (23 / 2 : ℝ) * e15 + (21 / 2 : ℝ) * e16
    · simp only [P, p12Two, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]; norm_num
      linear_combination 13 * e0 + e1 + 10 * e2 + 34 * e3 + 29 * e4 + e5 - e6 + e8 +
        3 * e10 + 12 * e15 + 11 * e16
    · simp only [P, p12Two, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]; norm_num
      linear_combination 14 * e0 + e1 + 10 * e2 + 36 * e3 + 31 * e4 + e5 - e6 + e8 +
        3 * e10 + 13 * e15 + 12 * e16
  refine ⟨D, X, P, hD_pds, hD_card, hX_cut, hX_not_largest, hP_nonint, hP_in_X,
    ⟨hP_real, fun x hx => hmin_X x ((inChamberOf_symm_iff hX_real hP_in_X).mpr hx)⟩,
    hmin_X, ?_⟩
  simp [P, p12Two, X, x12List]; norm_num

/-! ## Part 4. Reflective branch-and-bound checker and exact optima for n = 2..7 -/

private inductive BRow
  | sub (i j : ℕ)
  | sym
  | pack (idx : ℕ)
  | br (depth : ℕ)

private inductive BTree
  | leaf (D : ℕ) (terms : List (BRow × ℕ))
  | branch (i1 j1 i2 j2 : ℕ) (left right : BTree)

private def subBound : ℕ → ℕ
  | 2 => 1
  | 3 => 3
  | 4 => 6
  | 5 => 11
  | 6 => 17
  | _ => 0

private def ivCoeff (i j t : ℕ) : ℤ :=
  if i ≤ t ∧ t < j then 1 else 0

private def rowCoeff (n : ℕ) (packs : Array (List (ℕ × ℕ)))
    (branches : List ((ℕ × ℕ) × (ℕ × ℕ))) (r : BRow) (t : ℕ) : ℤ :=
  match r with
  | .sub i j => ivCoeff i j t
  | .sym => ivCoeff (n - 2) (n - 1) t - ivCoeff 0 1 t
  | .pack idx => (packs.getD idx []).foldl (fun acc p => acc + ivCoeff p.1 p.2 t) 0
  | .br d =>
    match branches[d]? with
    | some ((i1, j1), (i2, j2)) => ivCoeff i1 j1 t - ivCoeff i2 j2 t
    | none => 0

private def rowRhs (packs : Array (List (ℕ × ℕ))) (r : BRow) : ℤ :=
  match r with
  | .sub i j => (subBound (j - i + 1) : ℤ)
  | .sym => 1
  | .pack idx =>
    let m := (packs.getD idx []).length
    ((m * (m + 1) / 2 : ℕ) : ℤ)
  | .br _ => 1

private def rowValid (n : ℕ) (packs : Array (List (ℕ × ℕ)))
    (branches : List ((ℕ × ℕ) × (ℕ × ℕ))) (r : BRow) : Bool :=
  match r with
  | .sub i j => decide (i < j ∧ j < n ∧ j - i + 1 < n)
  | .sym => decide (2 ≤ n)
  | .pack idx => decide (idx < packs.size)
  | .br d => decide (d < branches.length)

private def listNodup : List (ℕ × ℕ) → Bool
  | [] => true
  | a :: l => !(l.any (· == a)) && listNodup l

private def packValid (n : ℕ) (S : List (ℕ × ℕ)) : Bool :=
  S.all (fun p => decide (p.1 < p.2 ∧ p.2 < n)) && listNodup S

private def packsValid (n : ℕ) (packs : Array (List (ℕ × ℕ))) : Bool :=
  packs.toList.all (packValid n)

private def checkLeaf (n T : ℕ) (packs : Array (List (ℕ × ℕ)))
    (branches : List ((ℕ × ℕ) × (ℕ × ℕ))) (D : ℕ) (terms : List (BRow × ℕ)) : Bool :=
  decide (0 < D) &&
  terms.all (fun rm => rowValid n packs branches rm.1) &&
  (List.range (n - 1)).all (fun t =>
    terms.foldl (fun acc rm => acc + (rm.2 : ℤ) * rowCoeff n packs branches rm.1 t) 0 == (D : ℤ)) &&
  decide ((D : ℤ) * (T : ℤ) ≤ terms.foldl (fun acc rm => acc + (rm.2 : ℤ) * rowRhs packs rm.1) 0)

private def checkTree (n T : ℕ) (packs : Array (List (ℕ × ℕ)))
    (branches : List ((ℕ × ℕ) × (ℕ × ℕ))) : BTree → Bool
  | .leaf D terms => checkLeaf n T packs branches D terms
  | .branch i1 j1 i2 j2 left right =>
    decide (i1 < j1 ∧ j1 < n ∧ i2 < j2 ∧ j2 < n ∧ (i1, j1) ≠ (i2, j2)) &&
    checkTree n T packs (((i1, j1), (i2, j2)) :: branches) left &&
    checkTree n T packs (((i2, j2), (i1, j1)) :: branches) right

private lemma listNodup_sound (S : List (ℕ × ℕ)) (h : listNodup S = true) : S.Nodup := by
  induction S with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    simp only [listNodup, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hmem => h.1 a hmem rfl, ih h.2⟩

private lemma foldl_add_eq {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc a => acc + f a) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_mul (l : List ℝ) (c : ℝ) : l.sum * c = (l.map (· * c)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [add_mul, ih]

private lemma list_int_sum_cast {α : Type*} (l : List α) (f : α → ℤ) :
    ((l.map f).sum : ℝ) = (l.map (fun a => (f a : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]

private lemma sum_ivCoeff_gap {n i j : ℕ} (x : ℕ → ℝ) (hij : i < j) (hj : j < n) :
    ∑ t ∈ range (n - 1), (ivCoeff i j t : ℝ) * (x (t + 1) - x t) = x j - x i := by
  have hsub : Finset.Ico i j ⊆ range (n - 1) := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    rw [Finset.mem_range]
    omega
  have h1 : ∑ t ∈ range (n - 1), (ivCoeff i j t : ℝ) * (x (t + 1) - x t) =
      ∑ t ∈ Finset.Ico i j, (x (t + 1) - x t) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Ico] at ht
      simp [ivCoeff, ht.1, ht.2]
    · intro t _ hnot
      rw [Finset.mem_Ico] at hnot
      simp [ivCoeff, hnot]
  rw [h1]
  have htele := Finset.sum_range_sub (fun k => x (i + k)) (j - i)
  have h2 : ∑ t ∈ Finset.Ico i j, (x (t + 1) - x t) =
      ∑ k ∈ range (j - i), (x (i + (k + 1)) - x (i + k)) := by
    refine Finset.sum_nbij (fun t => t - i) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨i + k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro t ht; rw [Finset.mem_Ico] at ht
      have heq1 : i + (t - i) = t := by omega
      have heq2 : i + (t - i + 1) = t + 1 := by omega
      rw [heq1, heq2]
  rw [h2, htele, Nat.add_sub_cancel' (le_of_lt hij), add_zero]

private lemma row_sound {n : ℕ} {packs : Array (List (ℕ × ℕ))}
    {branches : List ((ℕ × ℕ) × (ℕ × ℕ))} {x : ℕ → ℝ}
    (hx : IsRealRuler n x)
    (hsub : ∀ m, m < n → ∀ y : ℕ → ℝ, IsRealRuler m y → (subBound m : ℝ) ≤ y (m - 1) - y 0)
    (hsym : 2 ≤ n → 1 ≤ (x (n - 1) - x (n - 2)) - (x 1 - x 0))
    (hpacks : packsValid n packs = true)
    (hbr : ∀ b ∈ branches, 1 ≤ (x b.1.2 - x b.1.1) - (x b.2.2 - x b.2.1) ∧
      b.1.1 < b.1.2 ∧ b.1.2 < n ∧ b.2.1 < b.2.2 ∧ b.2.2 < n)
    (r : BRow) (hr : rowValid n packs branches r = true) :
    (rowRhs packs r : ℝ) ≤ ∑ t ∈ range (n - 1), (rowCoeff n packs branches r t : ℝ) * (x (t + 1) - x t) := by
  cases r with
  | sub i j =>
    simp only [rowValid, decide_eq_true_eq] at hr
    obtain ⟨hij, hj, hmn⟩ := hr
    simp only [rowCoeff, rowRhs]
    rw [sum_ivCoeff_gap x hij hj]
    let y : ℕ → ℝ := fun u => x (i + u)
    have hy : IsRealRuler (j - i + 1) y := by
      refine ⟨fun a b hab hb => hx.1 (i + a) (i + b) (by omega) (by omega),
        fun a b c d hab hb hcd hd hne => hx.2 (i + a) (i + b) (i + c) (i + d)
          (by omega) (by omega) (by omega) (by omega) ?_⟩
      intro he; apply hne; obtain ⟨h1, h2⟩ := Prod.mk.inj he; ext <;> omega
    have hres := hsub (j - i + 1) hmn y hy
    simpa [y, Nat.add_sub_cancel' (le_of_lt hij)] using hres
  | sym =>
    simp only [rowValid, decide_eq_true_eq] at hr
    simp only [rowCoeff, rowRhs, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, Int.cast_one]
    rw [sum_ivCoeff_gap x (by omega) (by omega), sum_ivCoeff_gap x (by omega) (by omega)]
    exact hsym hr
  | pack idx =>
    simp only [rowValid, decide_eq_true_eq] at hr
    simp only [rowCoeff, rowRhs]
    set S : List (ℕ × ℕ) := packs.getD idx [] with hSdef
    have hS_in : S ∈ packs.toList := by
      rw [hSdef, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr]
      exact Array.getElem_mem_toList hr
    have hS_valid : packValid n S = true := by
      simp only [packsValid, List.all_eq_true] at hpacks
      exact hpacks S hS_in
    simp only [packValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hS_valid
    have hS_nodup : S.Nodup := listNodup_sound S hS_valid.2
    have hsum_eq : ∑ t ∈ range (n - 1),
        ((S.foldl (fun acc p => acc + ivCoeff p.1 p.2 t) 0 : ℤ) : ℝ) * (x (t + 1) - x t) =
        ∑ p ∈ S.toFinset, (x p.2 - x p.1) := by
      have hfold : ∀ t, ((S.foldl (fun acc p => acc + ivCoeff p.1 p.2 t) 0 : ℤ) : ℝ) =
          ∑ p ∈ S.toFinset, (ivCoeff p.1 p.2 t : ℝ) := by
        intro t
        rw [foldl_add_eq, zero_add, list_int_sum_cast, ← List.sum_toFinset _ hS_nodup]
      simp_rw [hfold, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpS : p ∈ S := List.mem_toFinset.mp hp
      have hp' := hS_valid.1 p hpS
      exact sum_ivCoeff_gap x hp'.1 hp'.2
    rw [hsum_eq]
    have hsep := sum_ge_of_sep (fun p : ℕ × ℕ => x p.2 - x p.1) S.toFinset
      (fun p hp => by have hp' := hS_valid.1 p (List.mem_toFinset.mp hp); exact hx.1 p.1 p.2 hp'.1 hp'.2)
      (fun p hp q hq hpq => by
        have hp' := hS_valid.1 p (List.mem_toFinset.mp hp)
        have hq' := hS_valid.1 q (List.mem_toFinset.mp hq)
        exact hx.2 p.1 p.2 q.1 q.2 hp'.1 hp'.2 hq'.1 hq'.2 hpq)
    have hcard : S.toFinset.card = S.length := List.toFinset_card_of_nodup hS_nodup
    rw [hcard] at hsep
    have heven : (2 : ℕ) ∣ S.length * (S.length + 1) := Nat.even_mul_succ_self S.length |>.two_dvd
    have hcast : ((S.length * (S.length + 1) / 2 : ℕ) : ℝ) = (S.length : ℝ) * (S.length + 1) / 2 := by
      have hmul : (S.length * (S.length + 1) / 2) * 2 = S.length * (S.length + 1) :=
        Nat.div_mul_cancel heven
      have hmulR : ((S.length * (S.length + 1) / 2 : ℕ) : ℝ) * 2 = (S.length : ℝ) * (S.length + 1) := by
        exact_mod_cast hmul
      linarith
    rw [Int.cast_natCast, hcast]
    exact hsep
  | br d =>
    simp only [rowValid, decide_eq_true_eq] at hr
    have hget : branches[d]? = some branches[d] := List.getElem?_eq_getElem hr
    simp only [rowCoeff, rowRhs, hget, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, Int.cast_one]
    have hb := hbr branches[d] (List.getElem_mem hr)
    rw [sum_ivCoeff_gap x hb.2.1 hb.2.2.1, sum_ivCoeff_gap x hb.2.2.2.1 hb.2.2.2.2]
    exact hb.1

private lemma checkTree_sound {n T : ℕ} {packs : Array (List (ℕ × ℕ))}
    {branches : List ((ℕ × ℕ) × (ℕ × ℕ))} {x : ℕ → ℝ} (tree : BTree)
    (hx : IsRealRuler n x)
    (hsub : ∀ m, m < n → ∀ y : ℕ → ℝ, IsRealRuler m y → (subBound m : ℝ) ≤ y (m - 1) - y 0)
    (hsym : 2 ≤ n → 1 ≤ (x (n - 1) - x (n - 2)) - (x 1 - x 0))
    (hpacks : packsValid n packs = true)
    (hbr : ∀ b ∈ branches, 1 ≤ (x b.1.2 - x b.1.1) - (x b.2.2 - x b.2.1) ∧
      b.1.1 < b.1.2 ∧ b.1.2 < n ∧ b.2.1 < b.2.2 ∧ b.2.2 < n)
    (hcheck : checkTree n T packs branches tree = true) :
    (T : ℝ) ≤ x (n - 1) - x 0 := by
  induction tree generalizing branches with
  | leaf D terms =>
    simp only [checkTree, checkLeaf, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq, beq_iff_eq] at hcheck
    obtain ⟨⟨⟨hDpos, hvalid⟩, hcoeff⟩, hrhs⟩ := hcheck
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
    have htele : x (n - 1) - x 0 = ∑ t ∈ range (n - 1), (x (t + 1) - x t) :=
      (Finset.sum_range_sub x (n - 1)).symm
    have hlhs : (D : ℝ) * (x (n - 1) - x 0) =
        (terms.map (fun rm => (rm.2 : ℝ) * ∑ t ∈ range (n - 1),
          (rowCoeff n packs branches rm.1 t : ℝ) * (x (t + 1) - x t))).sum := by
      rw [htele, Finset.mul_sum]
      have h1 : ∀ t ∈ range (n - 1), (D : ℝ) * (x (t + 1) - x t) =
          (terms.map (fun rm => (rm.2 : ℝ) * ((rowCoeff n packs branches rm.1 t : ℝ) * (x (t + 1) - x t)))).sum := by
        intro t ht
        rw [Finset.mem_range] at ht
        have hc := hcoeff t ht
        rw [foldl_add_eq, zero_add] at hc
        have hcR : (D : ℝ) = (terms.map (fun rm => (rm.2 : ℝ) * (rowCoeff n packs branches rm.1 t : ℝ))).sum := by
          have hc' : ((D : ℤ) : ℝ) = ((terms.map (fun rm => (rm.2 : ℤ) * rowCoeff n packs branches rm.1 t)).sum : ℝ) := by
            exact_mod_cast hc.symm
          rw [Int.cast_natCast, list_int_sum_cast] at hc'
          simpa only [Int.cast_mul, Int.cast_natCast] using hc'
        rw [hcR, list_sum_mul, List.map_map]
        congr 1
        refine List.map_congr_left fun rm _ => ?_
        dsimp only [Function.comp_apply]
        ring
      rw [Finset.sum_congr rfl h1]
      clear h1 hcoeff hrhs hvalid
      induction terms with
      | nil => simp
      | cons rm tl ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    have hge : (terms.map (fun rm => (rm.2 : ℝ) * (rowRhs packs rm.1 : ℝ))).sum ≤
        (terms.map (fun rm => (rm.2 : ℝ) * ∑ t ∈ range (n - 1),
          (rowCoeff n packs branches rm.1 t : ℝ) * (x (t + 1) - x t))).sum := by
      have hle_list : ∀ l : List (BRow × ℕ),
          (∀ rm ∈ l, rowValid n packs branches rm.1 = true) →
          (l.map (fun rm => (rm.2 : ℝ) * (rowRhs packs rm.1 : ℝ))).sum ≤
          (l.map (fun rm => (rm.2 : ℝ) * ∑ t ∈ range (n - 1),
            (rowCoeff n packs branches rm.1 t : ℝ) * (x (t + 1) - x t))).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons rm tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hhead := mul_le_mul_of_nonneg_left
            (row_sound hx hsub hsym hpacks hbr rm.1 (hl rm (List.mem_cons_self ..)))
            (Nat.cast_nonneg rm.2)
          have htail := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          linarith
      exact hle_list terms hvalid
    have hrhsR : (D : ℝ) * (T : ℝ) ≤ (terms.map (fun rm => (rm.2 : ℝ) * (rowRhs packs rm.1 : ℝ))).sum := by
      rw [foldl_add_eq, zero_add] at hrhs
      have h1 : ((D : ℤ) * (T : ℤ) : ℝ) ≤
          ((terms.map (fun rm => (rm.2 : ℤ) * rowRhs packs rm.1)).sum : ℝ) := by
        exact_mod_cast hrhs
      rw [list_int_sum_cast] at h1
      simpa only [Int.cast_mul, Int.cast_natCast] using h1
    nlinarith
  | branch i1 j1 i2 j2 left right ihL ihR =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨h1, h2, h3, h4, hne⟩, hL⟩, hR⟩ := hcheck
    have hsep := hx.2 i1 j1 i2 j2 h1 h2 h3 h4 hne
    rcases le_or_gt 0 ((x j1 - x i1) - (x j2 - x i2)) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hsep
      refine ihL (fun b hb => ?_) hL
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact ⟨hsep, h1, h2, h3, h4⟩
      · exact hbr b hmem
    · rw [abs_of_neg hneg] at hsep
      refine ihR (fun b hb => ?_) hR
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact ⟨by linarith, h3, h4, h1, h2⟩
      · exact hbr b hmem

private lemma ruler_mirror {n : ℕ} {x : ℕ → ℝ} (hx : IsRealRuler n x) :
    IsRealRuler n (fun i => x (n - 1) - x (n - 1 - i)) := by
  refine ⟨fun i j hij hj => ?_, fun i j k l hij hj hkl hl hne => ?_⟩
  · have h1 := hx.1 (n - 1 - j) (n - 1 - i) (by omega) (by omega)
    linarith
  · have h1 := hx.2 (n - 1 - j) (n - 1 - i) (n - 1 - l) (n - 1 - k)
      (by omega) (by omega) (by omega) (by omega) (by
        intro he; apply hne; obtain ⟨a, b⟩ := Prod.mk.inj he; ext <;> omega)
    have hdiff : ((x (n - 1) - x (n - 1 - j)) - (x (n - 1) - x (n - 1 - i))) -
        ((x (n - 1) - x (n - 1 - l)) - (x (n - 1) - x (n - 1 - k))) =
        (x (n - 1 - i) - x (n - 1 - j)) - (x (n - 1 - k) - x (n - 1 - l)) := by ring
    rw [hdiff]; exact h1

private lemma bnb_lower_bound {n T : ℕ} (hn : 3 ≤ n) (packs : Array (List (ℕ × ℕ))) (tree : BTree)
    (hsub : ∀ m, m < n → ∀ y : ℕ → ℝ, IsRealRuler m y → (subBound m : ℝ) ≤ y (m - 1) - y 0)
    (hpacks : packsValid n packs = true)
    (hcheck : checkTree n T packs [] tree = true) :
    ∀ x : ℕ → ℝ, IsRealRuler n x → (T : ℝ) ≤ x (n - 1) - x 0 := by
  intro x hx
  have hsep := hx.2 0 1 (n - 2) (n - 1) (by omega) (by omega) (by omega) (by omega) (by
    intro he; obtain ⟨a, _⟩ := Prod.mk.inj he; omega)
  rcases le_or_gt 0 ((x 1 - x 0) - (x (n - 1) - x (n - 2))) with hnn | hneg
  · rw [abs_of_nonneg hnn] at hsep
    let x' : ℕ → ℝ := fun i => x (n - 1) - x (n - 1 - i)
    have hx' : IsRealRuler n x' := ruler_mirror hx
    have hsym' : 2 ≤ n → 1 ≤ (x' (n - 1) - x' (n - 2)) - (x' 1 - x' 0) := by
      intro _
      have e1 : n - 1 - (n - 1) = 0 := by omega
      have e2 : n - 1 - (n - 2) = 1 := by omega
      have e3 : n - 1 - 1 = n - 2 := by omega
      have e4 : n - 1 - 0 = n - 1 := by omega
      simp only [x', e1, e2, e3, e4]
      linarith
    have hres := checkTree_sound tree hx' hsub hsym' hpacks (by simp) hcheck
    have e1 : n - 1 - (n - 1) = 0 := by omega
    have e4 : n - 1 - 0 = n - 1 := by omega
    simp only [x', e1, e4] at hres
    linarith
  · rw [abs_of_neg hneg] at hsep
    exact checkTree_sound tree hx hsub (fun _ => by linarith) hpacks (by simp) hcheck

private lemma lower_bound_packing (n : ℕ) (hn : 2 ≤ n) (x : ℕ → ℝ) (hx : IsRealRuler n x) :
    ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ x (n - 1) - x 0 := by
  let P : Finset (ℕ × ℕ) := (range n ×ˢ range n).filter (fun p => p.1 < p.2)
  have hPne : P.Nonempty := ⟨(0, 1), by simp [P]; omega⟩
  have hcardP : P.card = n * (n - 1) / 2 := by
    have hbi : P.card = n.choose 2 := by
      have h1 : P.card = ∑ j ∈ range n, j := by
        have hfib : P = (range n).biUnion (fun j => (range j).image (fun i => (i, j))) := by
          ext ⟨i, j⟩
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨_, hj⟩, hij⟩; exact ⟨j, hj, i, hij, rfl, rfl⟩
          · rintro ⟨j', hj', i', hi', rfl, rfl⟩; exact ⟨⟨by omega, hj'⟩, hi'⟩
        rw [hfib, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]
        · intro j1 _ j2 _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
          exact hne (Prod.mk.inj h2).2.symm
      rw [h1, Finset.sum_range_id, Nat.choose_two_right]
    rw [hbi, Nat.choose_two_right]
  have hmax := max_ge_of_sep (fun p : ℕ × ℕ => x p.2 - x p.1) P hPne
    (fun p hp => by
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact hx.1 p.1 p.2 hp.2 hp.1.2)
    (fun p hp q hq hpq => by
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hq
      exact hx.2 p.1 p.2 q.1 q.2 hp.2 hp.1.2 hq.2 hq.1.2 hpq)
    (x (n - 1) - x 0)
    (fun p hp => by
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have h1 : x 0 ≤ x p.1 := by
        rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
        · rw [h0]
        · linarith [hx.1 0 p.1 hpos (by omega)]
      have h2 : x p.2 ≤ x (n - 1) := by
        rcases eq_or_lt_of_le (show p.2 ≤ n - 1 by omega) with h | h
        · rw [h]
        · linarith [hx.1 p.2 (n - 1) h (by omega)]
      linarith)
  rw [hcardP] at hmax
  exact hmax

private def packs5 : Array (List (ℕ × ℕ)) := #[
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)],
  [(0, 1), (2, 3), (3, 4)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)],
  [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4)]
]

private def tree5 : BTree :=
  .branch 1 2 2 4 (.leaf 5 [(.sym, 1), (.pack 0, 1), (.pack 1, 4), (.br 0, 2)]) (.branch 0 2 2 3 (.branch 1 2 2 3 (.branch 0 2 2 4 (.leaf 3 [(.sym, 1), (.pack 0, 1), (.br 3, 2), (.br 0, 2)]) (.branch 2 3 3 4 (.leaf 1 [(.sub 0 1, 4), (.br 2, 4), (.br 1, 3), (.br 0, 2)]) (.leaf 7 [(.sub 0 1, 2), (.pack 2, 2), (.br 1, 1), (.br 0, 2)]))) (.leaf 3 [(.sym, 1), (.pack 0, 1), (.br 1, 2), (.br 0, 2)])) (.leaf 3 [(.sub 0 1, 1), (.sym, 1), (.pack 3, 2), (.br 0, 1)]))

private def packs6 : Array (List (ℕ × ℕ)) := #[
  [(0, 1), (2, 3), (3, 4), (4, 5)],
  [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)],
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)],
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)],
  [(0, 1), (2, 3), (4, 5)],
  [(0, 1), (0, 2), (1, 2), (2, 3), (4, 5)],
  [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5)],
  [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5)],
  [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5)]
]

private def tree6 : BTree :=
  .branch 1 2 2 3 (.branch 1 2 3 5 (.branch 0 2 2 4 (.branch 1 2 2 4 (.branch 2 3 4 5 (.leaf 4 [(.pack 0, 2), (.pack 1, 1), (.br 1, 2), (.br 0, 1)]) (.leaf 4 [(.sub 0 1, 1), (.pack 0, 1), (.pack 2, 1), (.br 3, 1), (.br 0, 1)])) (.leaf 1 [(.sym, 3), (.br 3, 2), (.br 2, 2), (.br 1, 4), (.br 0, 7)])) (.leaf 1 [(.sub 0 1, 7), (.sym, 3), (.br 2, 2), (.br 1, 2), (.br 0, 3)])) (.branch 0 2 3 5 (.branch 0 2 2 4 (.leaf 5 [(.sym, 1), (.pack 3, 1), (.br 2, 3), (.br 1, 2), (.br 0, 1)]) (.leaf 1 [(.sym, 3), (.br 3, 2), (.br 2, 5), (.br 1, 7), (.br 0, 3)])) (.branch 1 2 3 4 (.branch 2 3 3 4 (.branch 2 3 4 5 (.leaf 1 [(.sub 0 1, 5), (.br 5, 5), (.br 3, 4), (.br 1, 3), (.br 0, 3)]) (.leaf 28 [(.sub 0 1, 10), (.pack 4, 5), (.br 3, 2), (.br 1, 4), (.br 0, 11)])) (.branch 2 3 4 5 (.leaf 1 [(.sub 0 1, 5), (.br 3, 4), (.br 2, 5), (.br 1, 2), (.br 0, 3)]) (.leaf 4 [(.sub 0 1, 1), (.pack 5, 1), (.br 0, 1)]))) (.branch 0 2 3 4 (.leaf 11 [(.sym, 5), (.pack 6, 3), (.br 4, 1), (.br 1, 9), (.br 0, 7)]) (.branch 0 3 3 5 (.leaf 1 [(.sub 0 1, 6), (.sym, 4), (.br 5, 2), (.br 1, 4), (.br 0, 3)]) (.branch 1 3 3 4 (.leaf 7 [(.sub 0 1, 4), (.pack 6, 2), (.br 1, 3), (.br 0, 2)]) (.leaf 25 [(.sym, 5), (.pack 6, 6), (.pack 7, 4), (.pack 8, 4), (.br 0, 7)]))))))) (.branch 0 2 2 3 (.branch 1 2 3 4 (.branch 0 2 3 5 (.branch 2 3 3 5 (.leaf 7 [(.sym, 3), (.pack 9, 3), (.br 4, 3), (.br 3, 4), (.br 0, 2)]) (.leaf 16 [(.sym, 6), (.pack 3, 3), (.br 4, 12), (.br 1, 13), (.br 0, 14)])) (.leaf 16 [(.pack 3, 3), (.br 3, 12), (.br 2, 14), (.br 1, 6), (.br 0, 7)])) (.branch 2 3 3 4 (.leaf 16 [(.sym, 7), (.pack 3, 3), (.br 2, 14), (.br 1, 13), (.br 0, 12)]) (.leaf 11 [(.sym, 5), (.pack 6, 3), (.br 3, 8), (.br 2, 7), (.br 0, 2)]))) (.branch 1 2 3 4 (.branch 0 2 4 5 (.branch 1 2 4 5 (.leaf 7 [(.sub 0 1, 2), (.pack 10, 4), (.br 3, 3), (.br 2, 1), (.br 0, 1)]) (.leaf 7 [(.pack 10, 4), (.br 3, 3), (.br 2, 1), (.br 1, 2), (.br 0, 1)])) (.leaf 5 [(.sub 0 1, 1), (.pack 10, 1), (.pack 6, 1), (.br 0, 1)])) (.branch 1 2 4 5 (.branch 0 2 3 4 (.leaf 1 [(.sym, 4), (.br 3, 1), (.br 2, 7), (.br 1, 3), (.br 0, 6)]) (.branch 2 3 3 4 (.leaf 3 [(.pack 10, 1), (.pack 11, 1), (.br 1, 1), (.br 0, 1)]) (.leaf 4 [(.sub 0 1, 1), (.sym, 1), (.pack 11, 3), (.br 4, 2), (.br 0, 1)]))) (.branch 3 4 4 5 (.branch 0 2 3 4 (.leaf 1 [(.sym, 4), (.br 4, 1), (.br 2, 4), (.br 1, 7), (.br 0, 6)]) (.leaf 13 [(.sym, 1), (.pack 6, 2), (.pack 11, 5), (.br 2, 3), (.br 0, 2)])) (.leaf 5 [(.pack 10, 1), (.pack 6, 1), (.br 2, 1), (.br 0, 1)])))))

private def packs7 : Array (List (ℕ × ℕ)) := #[
  [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (4, 5), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (2, 3), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (2, 3), (4, 5), (5, 6)],
  [(0, 1), (4, 5)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (1, 2), (2, 3), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (3, 4)],
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (3, 5), (4, 5), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (5, 6)],
  [(0, 1), (1, 2), (3, 4), (5, 6)],
  [(0, 1), (3, 4), (5, 6)],
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (3, 4), (4, 5), (5, 6)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (2, 3), (3, 4), (4, 5), (5, 6)],
  [(0, 1), (2, 3)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (2, 3), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (5, 6)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6)],
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (4, 5), (4, 6), (5, 6)],
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6)]
]

private def tree7 : BTree :=
  .branch 2 3 4 5 (.branch 1 2 4 6 (.branch 0 2 3 4 (.branch 1 2 3 4 (.branch 2 3 4 6 (.branch 1 2 2 3 (.branch 0 2 3 5 (.branch 2 3 3 4 (.branch 3 4 4 6 (.leaf 3 [(.sym, 1), (.pack 0, 1), (.pack 1, 2), (.br 3, 1), (.br 1, 3), (.br 0, 3)]) (.branch 1 2 3 5 (.branch 0 2 3 6 (.leaf 14 [(.sub 0 1, 5), (.sym, 5), (.pack 2, 5), (.br 6, 4), (.br 2, 2), (.br 0, 4)]) (.branch 2 3 3 5 (.leaf 5 [(.sub 0 1, 1), (.pack 0, 1), (.pack 2, 1), (.br 7, 1), (.br 6, 1), (.br 0, 2)]) (.leaf 1 [(.sub 0 1, 5), (.br 7, 6), (.br 3, 3), (.br 2, 5), (.br 1, 4), (.br 0, 5)]))) (.leaf 1 [(.sym, 4), (.br 5, 6), (.br 4, 5), (.br 3, 5), (.br 1, 3), (.br 0, 9)]))) (.branch 1 2 3 5 (.leaf 4 [(.sub 4 5, 5), (.sym, 1), (.pack 3, 5), (.br 4, 7), (.br 1, 8), (.br 0, 4)]) (.leaf 1 [(.sym, 4), (.br 5, 5), (.br 4, 3), (.br 2, 5), (.br 1, 2), (.br 0, 9)]))) (.leaf 1 [(.sym, 1), (.pack 1, 3), (.br 2, 3), (.br 1, 2), (.br 0, 1)])) (.branch 0 2 2 3 (.leaf 5 [(.sym, 2), (.pack 0, 2), (.br 5, 3), (.br 3, 1), (.br 1, 6), (.br 0, 3)]) (.leaf 5 [(.sub 0 1, 6), (.sym, 2), (.pack 0, 2), (.br 5, 3), (.br 3, 1), (.br 0, 3)]))) (.branch 1 3 3 6 (.branch 2 3 3 4 (.branch 3 4 4 5 (.branch 1 2 3 5 (.branch 0 2 2 4 (.branch 0 2 3 6 (.leaf 17 [(.pack 4, 5), (.br 6, 9), (.br 4, 11), (.br 3, 10), (.br 0, 7)]) (.branch 1 2 2 4 (.leaf 17 [(.sub 0 1, 9), (.pack 4, 5), (.br 5, 11), (.br 4, 10), (.br 1, 2), (.br 0, 9)]) (.leaf 1 [(.br 10, 5), (.br 5, 3), (.br 2, 7), (.br 1, 6), (.br 0, 5)]))) (.branch 3 4 5 6 (.leaf 1 [(.sub 0 1, 5), (.br 6, 6), (.br 4, 3), (.br 2, 5), (.br 1, 4), (.br 0, 5)]) (.leaf 10 [(.sub 0 1, 5), (.br 9, 5), (.br 1, 1), (.br 0, 6), (.pack 4, 3)]))) (.leaf 1 [(.sub 0 1, 1), (.br 7, 5), (.br 4, 6), (.br 2, 7), (.br 1, 4), (.br 0, 4)])) (.branch 0 2 2 4 (.branch 1 2 2 4 (.branch 0 2 3 6 (.branch 1 2 3 6 (.leaf 17 [(.sub 0 1, 7), (.pack 4, 5), (.br 11, 11), (.br 7, 9), (.br 4, 1), (.br 0, 7)]) (.leaf 17 [(.pack 4, 5), (.br 11, 11), (.br 4, 1), (.br 2, 9), (.br 1, 7), (.br 0, 9)])) (.leaf 1 [(.sub 0 1, 7), (.br 10, 3), (.br 9, 5), (.br 3, 3), (.br 1, 2), (.br 0, 6)])) (.leaf 1 [(.sym, 3), (.br 8, 5), (.br 5, 3), (.br 2, 3), (.br 1, 4), (.br 0, 8)])) (.leaf 1 [(.sub 0 1, 8), (.sym, 3), (.br 7, 5), (.br 4, 3), (.br 1, 3), (.br 0, 4)]))) (.branch 3 4 4 6 (.branch 0 2 3 5 (.branch 4 5 5 6 (.leaf 1 [(.sym, 1), (.pack 5, 1), (.br 2, 1), (.br 1, 1), (.br 0, 1)]) (.branch 1 2 3 5 (.branch 0 2 2 4 (.branch 0 1 4 5 (.leaf 35 [(.sym, 4), (.pack 3, 1), (.pack 6, 7), (.br 8, 1), (.br 1, 7), (.br 0, 10)]) (.leaf 1 [(.pack 7, 2), (.br 5, 2), (.br 3, 1), (.br 1, 1), (.br 0, 2)])) (.leaf 1 [(.pack 8, 5), (.br 7, 3), (.br 4, 2), (.br 1, 5), (.br 0, 4)])) (.leaf 1 [(.br 6, 8), (.br 5, 9), (.br 3, 2), (.br 2, 1), (.br 1, 4), (.br 0, 9)]))) (.leaf 1 [(.sub 0 1, 9), (.sym, 4), (.br 4, 4), (.br 3, 5), (.br 1, 2), (.br 0, 4)])) (.branch 0 2 2 4 (.branch 1 2 2 4 (.branch 0 2 3 6 (.leaf 6 [(.pack 6, 1), (.pack 5, 1), (.br 10, 2), (.br 4, 3), (.br 3, 2), (.br 0, 2)]) (.branch 2 3 5 6 (.leaf 1 [(.sub 0 1, 7), (.br 11, 5), (.br 5, 2), (.br 2, 7), (.br 1, 6), (.br 0, 5)]) (.leaf 5 [(.sub 0 1, 2), (.pack 6, 1), (.br 11, 1), (.br 2, 1), (.br 0, 1)]))) (.leaf 1 [(.br 4, 5), (.br 3, 8), (.br 2, 6), (.br 1, 1), (.br 0, 5)])) (.leaf 1 [(.sub 0 1, 5), (.br 3, 5), (.br 2, 8), (.br 1, 6), (.br 0, 4)])))) (.branch 0 3 3 6 (.branch 3 4 4 6 (.branch 0 2 2 4 (.leaf 5 [(.pack 6, 1), (.br 8, 2), (.br 3, 1), (.br 0, 2)]) (.leaf 1 [(.br 5, 8), (.br 3, 8), (.br 2, 5), (.br 1, 2), (.br 0, 4)])) (.branch 1 2 3 5 (.leaf 35 [(.pack 9, 8), (.br 8, 4), (.br 3, 20), (.br 2, 11), (.br 1, 2), (.br 0, 12)]) (.leaf 1 [(.br 8, 4), (.br 7, 8), (.br 3, 4), (.br 2, 1), (.br 1, 6), (.br 0, 4)]))) (.branch 3 4 4 6 (.leaf 1 [(.pack 7, 2), (.br 4, 2), (.br 1, 1), (.br 0, 2)]) (.leaf 19 [(.sub 0 1, 16), (.pack 9, 4), (.br 7, 8), (.br 6, 12), (.br 1, 9), (.br 0, 10)]))))) (.branch 0 1 4 5 (.branch 0 2 3 5 (.leaf 5 [(.sub 4 5, 6), (.sym, 3), (.pack 9, 1), (.br 4, 1), (.br 2, 5), (.br 0, 5)]) (.leaf 1 [(.sym, 3), (.br 5, 1), (.br 4, 2), (.br 3, 8), (.br 1, 5), (.br 0, 9)])) (.leaf 1 [(.sym, 3), (.br 4, 1), (.br 3, 2), (.br 2, 8), (.br 1, 9), (.br 0, 4)]))) (.branch 0 3 3 5 (.branch 1 3 3 5 (.branch 0 1 4 5 (.leaf 1 [(.sub 4 5, 1), (.br 4, 1), (.br 3, 1), (.br 0, 1), (.pack 10, 1)]) (.leaf 1 [(.sub 0 1, 1), (.pack 1, 3), (.br 4, 2), (.br 3, 2), (.br 1, 1), (.br 0, 1)])) (.leaf 1 [(.br 3, 1), (.br 2, 1), (.br 1, 1), (.br 0, 1), (.pack 10, 1)])) (.leaf 1 [(.sub 0 1, 1), (.sym, 1), (.pack 7, 2), (.br 2, 2), (.br 0, 1)]))) (.branch 0 2 4 6 (.branch 1 2 2 3 (.branch 0 2 3 4 (.branch 3 4 4 6 (.branch 1 3 3 5 (.leaf 19 [(.pack 9, 4), (.br 5, 21), (.br 3, 9), (.br 2, 7), (.br 1, 14), (.br 0, 8)]) (.branch 0 1 2 3 (.leaf 13 [(.sym, 3), (.pack 9, 3), (.br 7, 3), (.br 6, 1), (.br 3, 2), (.br 0, 5)]) (.leaf 1 [(.sym, 3), (.br 6, 4), (.br 3, 8), (.br 2, 6), (.br 1, 3), (.br 0, 4)]))) (.branch 1 2 3 4 (.branch 2 3 3 4 (.branch 3 4 4 5 (.branch 1 3 3 6 (.leaf 19 [(.pack 9, 4), (.br 8, 23), (.br 7, 7), (.br 6, 10), (.br 1, 8), (.br 0, 9)]) (.leaf 19 [(.pack 9, 4), (.br 7, 7), (.br 6, 10), (.br 2, 23), (.br 1, 8), (.br 0, 14)])) (.branch 3 4 5 6 (.leaf 1 [(.br 9, 7), (.br 8, 6), (.br 7, 1), (.br 6, 6), (.br 1, 3), (.br 0, 4)]) (.branch 1 2 3 5 (.branch 1 2 2 4 (.leaf 20 [(.sub 3 4, 6), (.pack 11, 3), (.br 11, 6), (.br 10, 16), (.br 9, 8), (.br 0, 10)]) (.leaf 4 [(.br 10, 3), (.br 9, 2), (.br 8, 1), (.br 1, 2), (.br 0, 1), (.pack 12, 1)])) (.leaf 20 [(.pack 11, 3), (.br 10, 2), (.br 8, 8), (.br 7, 6), (.br 1, 16), (.br 0, 12)])))) (.branch 0 3 3 6 (.leaf 19 [(.pack 9, 4), (.br 8, 8), (.br 7, 14), (.br 2, 10), (.br 1, 16), (.br 0, 7)]) (.leaf 19 [(.pack 9, 4), (.br 8, 8), (.br 7, 14), (.br 6, 16), (.br 2, 10), (.br 0, 9)]))) (.branch 1 3 3 5 (.leaf 19 [(.pack 9, 4), (.br 5, 7), (.br 4, 9), (.br 2, 14), (.br 1, 21), (.br 0, 8)]) (.leaf 11 [(.pack 13, 2), (.br 7, 13), (.br 5, 5), (.br 4, 5), (.br 2, 10), (.br 0, 9)])))) (.branch 0 3 3 5 (.branch 0 1 4 5 (.branch 1 3 3 4 (.leaf 1 [(.sub 4 5, 6), (.br 6, 1), (.br 4, 3), (.br 3, 5), (.br 1, 6), (.br 0, 4)]) (.branch 0 1 2 3 (.leaf 1 [(.sub 4 5, 7), (.sym, 1), (.br 5, 2), (.br 4, 7), (.br 3, 6), (.br 0, 3)]) (.leaf 1 [(.sub 4 5, 6), (.br 7, 1), (.br 5, 3), (.br 3, 6), (.br 1, 7), (.br 0, 5)]))) (.leaf 1 [(.br 5, 7), (.br 4, 6), (.br 3, 3), (.br 2, 5), (.br 1, 4), (.br 0, 4)])) (.branch 1 3 3 4 (.leaf 1 [(.br 6, 5), (.br 5, 7), (.br 4, 6), (.br 3, 3), (.br 1, 5), (.br 0, 4)]) (.branch 0 1 4 5 (.branch 0 1 2 3 (.leaf 8 [(.sub 4 5, 1), (.pack 14, 1), (.pack 15, 3), (.br 8, 7), (.br 3, 5), (.br 0, 4)]) (.leaf 5 [(.pack 15, 3), (.br 7, 2), (.br 6, 3), (.br 3, 5), (.br 1, 5), (.br 0, 4)])) (.leaf 1 [(.sym, 3), (.br 7, 2), (.br 6, 7), (.br 5, 9), (.br 1, 1), (.br 0, 5)]))))) (.branch 1 2 3 4 (.branch 2 3 4 6 (.branch 0 2 2 3 (.leaf 5 [(.sym, 2), (.pack 0, 2), (.br 5, 3), (.br 2, 1), (.br 1, 6), (.br 0, 3)]) (.leaf 5 [(.sym, 2), (.pack 0, 2), (.br 5, 3), (.br 4, 6), (.br 2, 1), (.br 0, 3)])) (.branch 1 3 3 6 (.branch 3 4 4 5 (.leaf 17 [(.pack 12, 4), (.br 5, 9), (.br 4, 15), (.br 2, 25), (.br 1, 11), (.br 0, 8)]) (.leaf 17 [(.sym, 11), (.pack 12, 4), (.br 5, 20), (.br 4, 15), (.br 2, 14), (.br 0, 3)])) (.leaf 11 [(.sym, 4), (.pack 13, 2), (.br 4, 9), (.br 3, 9), (.br 2, 11), (.br 0, 10)]))) (.branch 2 3 3 4 (.branch 2 3 4 6 (.branch 0 2 2 3 (.leaf 2 [(.sym, 1), (.pack 16, 1), (.br 6, 1), (.br 1, 2), (.br 0, 1)]) (.leaf 2 [(.sym, 1), (.pack 16, 1), (.br 6, 1), (.br 5, 2), (.br 0, 1)])) (.leaf 19 [(.sym, 8), (.pack 9, 4), (.br 4, 15), (.br 2, 12), (.br 1, 13), (.br 0, 14)])) (.branch 0 2 3 4 (.branch 0 3 3 6 (.branch 2 3 4 6 (.leaf 1 [(.sub 4 5, 4), (.sym, 4), (.br 7, 4), (.br 3, 6), (.br 2, 5), (.br 0, 7)]) (.leaf 19 [(.sym, 8), (.pack 9, 4), (.br 5, 12), (.br 3, 14), (.br 1, 15), (.br 0, 14)])) (.leaf 19 [(.sym, 8), (.pack 9, 4), (.br 5, 14), (.br 4, 12), (.br 1, 14), (.br 0, 13)])) (.branch 0 1 4 5 (.branch 1 3 3 5 (.branch 2 3 4 6 (.branch 0 3 3 6 (.leaf 1 [(.sub 4 5, 4), (.sym, 4), (.br 9, 4), (.br 5, 6), (.br 4, 2), (.br 0, 7)]) (.leaf 19 [(.pack 16, 10), (.br 9, 2), (.br 3, 4), (.br 2, 6), (.br 1, 8), (.br 0, 5)])) (.leaf 1 [(.sub 4 5, 4), (.br 7, 6), (.br 6, 4), (.br 3, 5), (.br 1, 4), (.br 0, 7)])) (.branch 1 2 5 6 (.leaf 1 [(.sym, 5), (.br 8, 6), (.br 6, 2), (.br 2, 6), (.br 1, 1), (.br 0, 10)]) (.leaf 16 [(.sym, 1), (.pack 17, 7), (.br 7, 5), (.br 6, 2), (.br 3, 2), (.br 0, 6)]))) (.leaf 1 [(.sym, 4), (.br 6, 7), (.br 5, 10), (.br 4, 1), (.br 1, 1), (.br 0, 4)])))))) (.branch 0 2 2 3 (.branch 1 2 2 3 (.branch 2 3 5 6 (.branch 4 5 5 6 (.leaf 1 [(.sub 0 1, 4), (.br 6, 6), (.br 4, 4), (.br 2, 5), (.br 0, 3), (.pack 18, 1)]) (.leaf 1 [(.sub 0 1, 4), (.br 4, 4), (.br 2, 5), (.br 1, 6), (.br 0, 3), (.pack 18, 1)])) (.branch 0 2 3 4 (.branch 1 2 3 4 (.branch 3 4 5 6 (.leaf 1 [(.sub 0 1, 6), (.br 8, 4), (.br 6, 5), (.br 3, 3), (.br 1, 6), (.br 0, 7)]) (.branch 2 3 3 4 (.leaf 10 [(.sub 0 1, 3), (.pack 9, 1), (.pack 19, 1), (.br 4, 4), (.br 0, 2)]) (.leaf 22 [(.sub 0 1, 7), (.pack 9, 5), (.br 9, 3), (.br 2, 2), (.br 1, 7), (.br 0, 6)]))) (.branch 1 3 3 5 (.leaf 19 [(.pack 9, 4), (.br 6, 7), (.br 4, 9), (.br 2, 14), (.br 1, 21), (.br 0, 8)]) (.leaf 11 [(.pack 13, 2), (.br 8, 13), (.br 6, 5), (.br 4, 5), (.br 2, 10), (.br 0, 9)]))) (.branch 3 4 4 6 (.branch 1 2 5 6 (.leaf 1 [(.sub 0 1, 7), (.br 8, 4), (.br 6, 6), (.br 3, 3), (.br 1, 1), (.br 0, 7)]) (.leaf 13 [(.sub 0 1, 1), (.sub 4 5, 2), (.pack 14, 4), (.br 4, 3), (.br 1, 1), (.br 0, 6)])) (.branch 0 3 3 5 (.leaf 7 [(.sub 0 1, 5), (.pack 14, 2), (.br 4, 3), (.br 2, 6), (.br 1, 3), (.br 0, 2)]) (.leaf 7 [(.sub 0 1, 5), (.pack 14, 2), (.br 8, 6), (.br 4, 3), (.br 1, 3), (.br 0, 4)]))))) (.branch 0 2 3 4 (.branch 1 2 4 5 (.branch 2 3 3 4 (.branch 0 3 3 6 (.branch 3 4 4 5 (.branch 0 2 3 5 (.leaf 36 [(.pack 13, 7), (.br 8, 15), (.br 7, 20), (.br 6, 14), (.br 1, 4), (.br 0, 10)]) (.leaf 1 [(.br 8, 8), (.br 7, 6), (.br 2, 7), (.br 1, 4), (.br 0, 4)])) (.branch 1 3 3 6 (.branch 0 1 3 4 (.branch 0 2 2 4 (.leaf 16 [(.sub 3 4, 12), (.pack 13, 3), (.br 10, 7), (.br 8, 12), (.br 6, 6), (.br 0, 14)]) (.leaf 1 [(.br 10, 4), (.br 9, 9), (.br 2, 3), (.br 1, 3), (.br 0, 7)])) (.leaf 1 [(.br 9, 4), (.br 8, 9), (.br 7, 7), (.br 1, 3), (.br 0, 4)])) (.leaf 11 [(.pack 13, 2), (.br 7, 5), (.br 6, 9), (.br 4, 10), (.br 1, 6), (.br 0, 5)]))) (.branch 1 2 3 4 (.leaf 11 [(.pack 13, 2), (.br 6, 10), (.br 5, 14), (.br 3, 4), (.br 1, 5), (.br 0, 6)]) (.leaf 11 [(.pack 13, 2), (.br 6, 10), (.br 3, 4), (.br 2, 14), (.br 1, 5), (.br 0, 8)]))) (.leaf 11 [(.pack 13, 2), (.br 5, 5), (.br 3, 8), (.br 2, 10), (.br 1, 4), (.br 0, 9)])) (.branch 2 3 3 4 (.branch 1 3 3 5 (.branch 1 2 3 4 (.leaf 11 [(.sym, 5), (.pack 13, 2), (.br 9, 9), (.br 6, 10), (.br 3, 10), (.br 0, 1)]) (.leaf 11 [(.sym, 5), (.pack 13, 2), (.br 6, 10), (.br 3, 10), (.br 1, 9), (.br 0, 8)])) (.leaf 11 [(.sym, 5), (.pack 13, 2), (.br 8, 8), (.br 5, 10), (.br 1, 10), (.br 0, 9)])) (.leaf 11 [(.sym, 5), (.pack 13, 2), (.br 7, 8), (.br 2, 10), (.br 1, 9), (.br 0, 9)]))) (.branch 0 3 3 5 (.branch 3 4 4 6 (.leaf 3 [(.br 5, 3), (.br 4, 2), (.br 3, 1), (.br 1, 1), (.br 0, 2), (.pack 20, 1)]) (.branch 2 3 5 6 (.leaf 1 [(.br 5, 7), (.br 3, 10), (.br 2, 4), (.br 1, 5), (.br 0, 4)]) (.leaf 13 [(.pack 14, 4), (.br 5, 3), (.br 4, 4), (.br 3, 2), (.br 1, 1), (.br 0, 4)]))) (.branch 1 2 4 5 (.leaf 2 [(.pack 21, 1), (.br 4, 1), (.br 3, 2), (.br 1, 1), (.br 0, 1)]) (.leaf 5 [(.sym, 1), (.pack 22, 2), (.br 7, 5), (.br 4, 3), (.br 1, 3), (.br 0, 3)]))))) (.branch 1 2 4 5 (.branch 0 2 3 4 (.branch 1 2 3 4 (.branch 1 3 3 6 (.branch 2 3 4 6 (.branch 3 4 4 5 (.leaf 2 [(.sub 0 1, 1), (.pack 16, 1), (.br 7, 1), (.br 3, 1), (.br 1, 1), (.br 0, 1)]) (.branch 3 4 5 6 (.leaf 1 [(.sub 0 1, 7), (.br 8, 6), (.br 6, 7), (.br 2, 1), (.br 1, 3), (.br 0, 4)]) (.branch 0 2 3 5 (.leaf 19 [(.pack 2, 7), (.br 9, 3), (.br 3, 5), (.br 2, 1), (.br 0, 8)]) (.leaf 1 [(.sub 0 1, 7), (.br 7, 7), (.br 3, 1), (.br 2, 3), (.br 1, 2), (.br 0, 6)])))) (.branch 2 3 3 5 (.branch 1 2 5 6 (.branch 4 5 5 6 (.leaf 4 [(.sub 0 1, 9), (.pack 2, 1), (.br 8, 7), (.br 7, 9), (.br 3, 5), (.br 0, 4)]) (.leaf 4 [(.sub 0 1, 9), (.pack 2, 1), (.br 8, 7), (.br 3, 5), (.br 1, 9), (.br 0, 5)])) (.branch 0 2 5 6 (.branch 0 1 3 4 (.leaf 13 [(.pack 2, 3), (.pack 13, 1), (.br 9, 1), (.br 8, 4), (.br 2, 1), (.br 0, 5)]) (.leaf 1 [(.br 9, 2), (.br 5, 3), (.br 4, 4), (.br 2, 7), (.br 1, 7), (.br 0, 4)])) (.leaf 3 [(.sub 0 1, 1), (.pack 23, 2), (.br 4, 1), (.br 0, 2)]))) (.leaf 1 [(.sub 0 1, 7), (.br 6, 6), (.br 5, 4), (.br 2, 3), (.br 1, 4), (.br 0, 4)]))) (.branch 0 3 3 6 (.leaf 25 [(.pack 19, 4), (.br 5, 10), (.br 4, 8), (.br 2, 16), (.br 1, 32), (.br 0, 19)]) (.branch 3 4 4 5 (.leaf 25 [(.sub 0 1, 32), (.pack 19, 4), (.br 6, 10), (.br 3, 24), (.br 1, 13), (.br 0, 8)]) (.leaf 25 [(.sub 0 1, 32), (.pack 19, 4), (.br 6, 10), (.br 5, 24), (.br 1, 13), (.br 0, 16)])))) (.branch 2 3 4 6 (.leaf 2 [(.pack 16, 1), (.br 5, 1), (.br 3, 1), (.br 2, 1), (.br 1, 1), (.br 0, 1)]) (.branch 0 3 3 6 (.leaf 11 [(.pack 13, 2), (.br 5, 4), (.br 4, 4), (.br 2, 8), (.br 1, 14), (.br 0, 9)]) (.leaf 11 [(.pack 13, 2), (.br 5, 4), (.br 4, 4), (.br 3, 14), (.br 2, 8), (.br 0, 5)])))) (.branch 1 2 5 6 (.branch 2 3 3 4 (.branch 4 5 5 6 (.leaf 1 [(.sub 0 1, 8), (.br 6, 5), (.br 4, 8), (.br 3, 2), (.br 1, 1), (.br 0, 4)]) (.leaf 1 [(.sub 0 1, 8), (.br 6, 5), (.br 3, 2), (.br 2, 8), (.br 1, 1), (.br 0, 4)])) (.branch 1 3 3 5 (.leaf 1 [(.sub 0 1, 8), (.br 6, 5), (.br 5, 2), (.br 2, 4), (.br 1, 5), (.br 0, 4)]) (.leaf 8 [(.sub 0 1, 4), (.pack 24, 5), (.br 5, 6), (.br 4, 5), (.br 2, 2), (.br 0, 3)]))) (.branch 0 2 5 6 (.branch 2 3 3 4 (.leaf 2 [(.pack 16, 1), (.br 4, 1), (.br 3, 1), (.br 2, 1), (.br 1, 1), (.br 0, 1)]) (.branch 1 3 3 5 (.leaf 1 [(.br 7, 5), (.br 6, 2), (.br 3, 4), (.br 2, 8), (.br 1, 5), (.br 0, 4)]) (.leaf 12 [(.pack 17, 5), (.br 6, 4), (.br 5, 5), (.br 3, 8), (.br 2, 6), (.br 0, 2)]))) (.branch 3 4 5 6 (.branch 2 3 3 4 (.leaf 2 [(.sub 0 1, 1), (.pack 16, 1), (.br 5, 1), (.br 2, 1), (.br 1, 1), (.br 0, 1)]) (.branch 2 3 5 6 (.leaf 14 [(.sub 0 1, 6), (.pack 20, 5), (.br 6, 1), (.br 3, 7), (.br 1, 4), (.br 0, 3)]) (.leaf 14 [(.sub 0 1, 6), (.pack 20, 5), (.br 7, 7), (.br 6, 1), (.br 2, 4), (.br 0, 8)]))) (.branch 2 3 5 6 (.leaf 2 [(.sub 0 1, 1), (.pack 16, 1), (.br 5, 1), (.br 4, 1), (.br 1, 1), (.br 0, 1)]) (.leaf 14 [(.sub 0 1, 4), (.pack 14, 3), (.pack 9, 1), (.br 4, 2), (.br 1, 2), (.br 0, 3)])))))) (.branch 0 2 4 5 (.branch 1 2 5 6 (.branch 1 3 3 6 (.branch 0 1 3 4 (.branch 2 4 4 6 (.branch 0 2 3 5 (.leaf 1 [(.sub 3 4, 6), (.sym, 5), (.br 6, 8), (.br 4, 3), (.br 1, 1), (.br 0, 6)]) (.leaf 1 [(.sym, 5), (.br 5, 6), (.br 4, 3), (.br 2, 8), (.br 1, 1), (.br 0, 8)])) (.leaf 1 [(.sub 3 4, 8), (.br 6, 5), (.br 4, 3), (.br 3, 3), (.br 1, 3), (.br 0, 4)])) (.leaf 1 [(.sym, 4), (.br 4, 9), (.br 3, 7), (.br 2, 2), (.br 1, 1), (.br 0, 2)])) (.leaf 1 [(.sym, 4), (.br 4, 2), (.br 3, 7), (.br 2, 7), (.br 1, 4), (.br 0, 1)])) (.branch 4 5 5 6 (.branch 0 1 1 2 (.leaf 1 [(.sub 3 4, 1), (.sym, 8), (.br 5, 1), (.br 3, 6), (.br 1, 7), (.br 0, 4)]) (.leaf 1 [(.sub 3 4, 1), (.br 5, 1), (.br 3, 6), (.br 2, 8), (.br 1, 7), (.br 0, 4)])) (.branch 0 2 5 6 (.branch 0 2 3 4 (.branch 3 4 5 6 (.leaf 1 [(.sym, 5), (.br 7, 1), (.br 6, 5), (.br 3, 4), (.br 1, 7), (.br 0, 8)]) (.branch 3 4 4 5 (.leaf 6 [(.sym, 5), (.pack 13, 1), (.br 7, 7), (.br 3, 8), (.br 1, 6), (.br 0, 6)]) (.branch 1 2 3 4 (.leaf 27 [(.pack 13, 2), (.pack 25, 5), (.br 8, 14), (.br 5, 17), (.br 4, 11), (.br 0, 5)]) (.leaf 6 [(.sym, 5), (.pack 13, 1), (.br 5, 6), (.br 4, 8), (.br 1, 7), (.br 0, 7)])))) (.branch 2 3 3 4 (.leaf 12 [(.pack 17, 5), (.br 6, 5), (.br 3, 8), (.br 2, 6), (.br 1, 4), (.br 0, 2)]) (.leaf 12 [(.pack 17, 5), (.br 7, 4), (.br 6, 5), (.br 3, 8), (.br 2, 6), (.br 0, 2)]))) (.branch 0 2 3 4 (.branch 3 4 4 5 (.leaf 28 [(.pack 17, 7), (.pack 19, 2), (.br 6, 11), (.br 2, 8), (.br 1, 14), (.br 0, 14)]) (.leaf 7 [(.pack 19, 1), (.br 6, 2), (.br 5, 4), (.br 2, 3), (.br 0, 2), (.pack 26, 1)])) (.branch 3 4 5 6 (.leaf 8 [(.pack 17, 1), (.br 6, 3), (.br 5, 4), (.br 2, 4), (.br 0, 2), (.pack 20, 2)]) (.leaf 8 [(.pack 14, 1), (.pack 17, 2), (.br 6, 3), (.br 5, 4), (.br 1, 3), (.br 0, 2)])))))) (.branch 0 2 3 4 (.branch 1 2 3 4 (.branch 1 3 3 6 (.branch 2 3 4 6 (.leaf 3 [(.sub 0 1, 3), (.sym, 2), (.pack 27, 4), (.br 4, 6), (.br 2, 1), (.br 0, 3)]) (.branch 2 3 3 5 (.branch 0 1 3 4 (.leaf 1 [(.sub 3 4, 1), (.pack 28, 2), (.br 6, 2), (.br 3, 1), (.br 0, 1)]) (.leaf 1 [(.sub 0 1, 9), (.br 6, 2), (.br 3, 3), (.br 2, 4), (.br 1, 2), (.br 0, 6)])) (.leaf 1 [(.pack 29, 3), (.br 5, 2), (.br 2, 3), (.br 1, 1), (.br 0, 1)]))) (.branch 0 3 3 6 (.branch 0 1 3 4 (.branch 0 1 1 2 (.leaf 5 [(.sym, 1), (.pack 30, 1), (.br 4, 2), (.br 3, 1), (.br 0, 2)]) (.leaf 18 [(.pack 19, 3), (.pack 28, 1), (.br 11, 5), (.br 3, 8), (.br 1, 12), (.br 0, 7)])) (.leaf 1 [(.br 10, 2), (.br 5, 2), (.br 3, 4), (.br 2, 8), (.br 1, 7), (.br 0, 4)])) (.branch 1 2 5 6 (.leaf 1 [(.sub 0 1, 8), (.br 10, 6), (.br 5, 2), (.br 3, 4), (.br 1, 5), (.br 0, 4)]) (.branch 0 2 5 6 (.leaf 1 [(.br 11, 6), (.br 6, 2), (.br 4, 4), (.br 2, 5), (.br 1, 4), (.br 0, 8)]) (.branch 2 3 3 5 (.leaf 25 [(.sub 0 1, 16), (.pack 31, 2), (.pack 19, 4), (.br 5, 8), (.br 3, 11), (.br 0, 8)]) (.leaf 24 [(.sub 0 1, 17), (.pack 27, 1), (.pack 19, 4), (.br 5, 9), (.br 1, 11), (.br 0, 4)])))))) (.branch 0 3 3 6 (.leaf 1 [(.sym, 1), (.pack 31, 1), (.br 3, 1), (.br 1, 1), (.br 0, 1)]) (.branch 1 3 3 5 (.branch 0 2 5 6 (.leaf 1 [(.br 5, 2), (.br 4, 4), (.br 3, 6), (.br 2, 5), (.br 1, 6), (.br 0, 4)]) (.branch 0 1 1 2 (.leaf 19 [(.pack 31, 2), (.pack 32, 4), (.br 5, 4), (.br 3, 1), (.br 1, 4), (.br 0, 4)]) (.leaf 1 [(.br 6, 2), (.br 5, 9), (.br 4, 11), (.br 2, 1), (.br 1, 1), (.br 0, 5)]))) (.branch 3 4 5 6 (.leaf 1 [(.sym, 5), (.br 10, 6), (.br 5, 2), (.br 4, 8), (.br 1, 5), (.br 0, 4)]) (.leaf 36 [(.pack 27, 1), (.pack 32, 8), (.br 10, 12), (.br 4, 10), (.br 1, 16), (.br 0, 11)]))))) (.branch 0 3 3 5 (.branch 1 2 5 6 (.branch 1 3 3 5 (.leaf 1 [(.sub 0 1, 1), (.pack 31, 1), (.br 4, 1), (.br 3, 1), (.br 0, 1)]) (.leaf 1 [(.sym, 5), (.br 4, 2), (.br 3, 2), (.br 2, 10), (.br 1, 4), (.br 0, 9)])) (.branch 3 4 4 5 (.leaf 1 [(.pack 31, 1), (.br 4, 2), (.br 2, 1), (.br 0, 1)]) (.leaf 1 [(.pack 31, 1), (.br 3, 2), (.br 2, 1), (.br 0, 1)]))) (.branch 1 2 5 6 (.branch 2 3 3 4 (.leaf 1 [(.sub 0 1, 9), (.sym, 5), (.br 9, 2), (.br 2, 3), (.br 1, 4), (.br 0, 2)]) (.branch 3 4 4 6 (.leaf 4 [(.sub 0 1, 3), (.sym, 2), (.pack 22, 1), (.pack 24, 1), (.br 5, 2), (.br 0, 2)]) (.leaf 1 [(.sub 0 1, 4), (.br 10, 7), (.br 5, 3), (.br 2, 4), (.br 1, 6), (.br 0, 5)]))) (.branch 1 3 4 6 (.branch 0 2 5 6 (.leaf 1 [(.sym, 5), (.br 5, 2), (.br 3, 1), (.br 2, 7), (.br 1, 2), (.br 0, 9)]) (.leaf 13 [(.sub 0 1, 10), (.pack 22, 5), (.pack 31, 1), (.br 3, 7), (.br 1, 5), (.br 0, 7)])) (.branch 0 2 5 6 (.leaf 1 [(.sym, 5), (.br 10, 7), (.br 5, 2), (.br 3, 1), (.br 1, 5), (.br 0, 9)]) (.branch 0 3 4 6 (.leaf 13 [(.pack 22, 5), (.pack 31, 1), (.br 4, 7), (.br 2, 5), (.br 1, 7), (.br 0, 10)]) (.branch 3 4 5 6 (.leaf 5 [(.sub 0 1, 2), (.sub 0 2, 1), (.pack 22, 2), (.br 12, 3), (.br 1, 4), (.br 0, 3)]) (.leaf 7 [(.sub 0 1, 2), (.sub 0 2, 3), (.pack 14, 2), (.br 12, 3), (.br 5, 4), (.br 0, 3)]))))))))))))) (.branch 0 2 3 4 (.branch 0 3 3 5 (.branch 1 3 3 5 (.branch 0 3 3 6 (.branch 1 3 3 6 (.branch 0 2 3 5 (.branch 1 2 3 5 (.branch 0 2 3 6 (.branch 1 2 3 6 (.leaf 14 [(.sym, 4), (.pack 29, 3), (.pack 33, 11), (.pack 4, 2), (.br 9, 3), (.br 0, 10)]) (.leaf 12 [(.sym, 6), (.pack 6, 1), (.pack 11, 1), (.br 9, 2), (.br 1, 11), (.br 0, 9)])) (.branch 2 3 3 4 (.branch 3 4 5 6 (.leaf 1 [(.sub 0 1, 7), (.br 10, 2), (.br 3, 7), (.br 2, 6), (.br 1, 3), (.br 0, 5)]) (.branch 1 2 4 6 (.leaf 1 [(.sub 0 1, 7), (.br 11, 2), (.br 3, 6), (.br 2, 3), (.br 1, 2), (.br 0, 7)]) (.leaf 20 [(.sub 0 1, 2), (.pack 11, 3), (.br 11, 4), (.br 4, 10), (.br 0, 8), (.pack 18, 6)]))) (.branch 3 4 4 5 (.leaf 1 [(.sub 0 1, 7), (.br 10, 4), (.br 5, 5), (.br 3, 2), (.br 2, 6), (.br 0, 2)]) (.leaf 1 [(.sub 0 1, 7), (.br 5, 5), (.br 3, 2), (.br 2, 6), (.br 1, 4), (.br 0, 2)])))) (.branch 1 2 2 4 (.leaf 7 [(.sym, 4), (.pack 11, 1), (.br 3, 1), (.br 2, 7), (.br 1, 9), (.br 0, 2)]) (.leaf 1 [(.sub 3 4, 2), (.sym, 4), (.br 8, 9), (.br 3, 3), (.br 2, 5), (.br 0, 7)]))) (.branch 0 2 2 4 (.leaf 1 [(.sub 0 1, 3), (.sym, 2), (.pack 29, 2), (.br 2, 3), (.br 1, 4), (.br 0, 2)]) (.leaf 1 [(.sub 0 1, 3), (.sym, 2), (.pack 29, 2), (.br 7, 4), (.br 2, 3), (.br 0, 2)]))) (.branch 0 2 2 4 (.branch 0 2 3 5 (.branch 1 2 2 4 (.branch 2 3 5 6 (.leaf 1 [(.sub 3 4, 2), (.sym, 4), (.br 4, 6), (.br 2, 5), (.br 1, 2), (.br 0, 9)]) (.leaf 5 [(.pack 6, 1), (.br 5, 2), (.br 4, 1), (.br 0, 2)])) (.leaf 7 [(.sym, 4), (.pack 11, 1), (.br 8, 8), (.br 4, 1), (.br 1, 6), (.br 0, 6)])) (.branch 0 1 3 4 (.leaf 23 [(.sub 3 4, 7), (.sym, 8), (.pack 19, 4), (.br 3, 3), (.br 2, 2), (.br 0, 13)]) (.leaf 1 [(.sym, 4), (.br 4, 9), (.br 3, 6), (.br 2, 2), (.br 1, 4), (.br 0, 2)]))) (.branch 0 2 4 5 (.leaf 1 [(.sym, 4), (.br 7, 6), (.br 3, 7), (.br 2, 4), (.br 1, 4), (.br 0, 2)]) (.branch 0 2 2 3 (.leaf 1 [(.sym, 4), (.br 4, 7), (.br 3, 4), (.br 2, 4), (.br 1, 4), (.br 0, 6)]) (.leaf 1 [(.sub 3 4, 4), (.sym, 4), (.br 8, 4), (.br 4, 7), (.br 3, 4), (.br 0, 2)]))))) (.branch 1 2 4 6 (.branch 2 3 5 6 (.leaf 1 [(.sub 0 1, 8), (.br 6, 2), (.br 3, 6), (.br 2, 7), (.br 1, 2), (.br 0, 4)]) (.branch 0 2 3 5 (.branch 1 2 3 5 (.leaf 9 [(.sub 0 1, 4), (.pack 9, 2), (.pack 34, 2), (.br 4, 3), (.br 0, 4)]) (.leaf 9 [(.pack 9, 2), (.br 5, 2), (.br 4, 3), (.br 1, 6), (.br 0, 4)])) (.leaf 1 [(.sub 0 1, 8), (.br 7, 2), (.br 4, 6), (.br 2, 2), (.br 1, 3), (.br 0, 7)]))) (.branch 2 4 4 6 (.leaf 1 [(.sub 0 1, 4), (.br 6, 6), (.br 3, 6), (.br 2, 3), (.br 1, 2), (.br 0, 4)]) (.branch 3 4 5 6 (.branch 0 2 2 4 (.branch 0 2 4 6 (.leaf 1 [(.br 6, 6), (.br 5, 3), (.br 4, 6), (.br 3, 2), (.br 2, 6), (.br 0, 4)]) (.leaf 1 [(.sub 0 1, 6), (.br 6, 6), (.br 5, 3), (.br 2, 6), (.br 1, 2), (.br 0, 4)])) (.leaf 1 [(.sub 0 1, 6), (.br 5, 6), (.br 4, 3), (.br 2, 4), (.br 1, 6), (.br 0, 2)])) (.branch 1 3 4 6 (.branch 1 2 4 5 (.branch 2 3 5 6 (.leaf 1 [(.sub 0 1, 6), (.br 10, 2), (.br 6, 5), (.br 3, 4), (.br 1, 6), (.br 0, 8)]) (.branch 2 3 3 4 (.leaf 17 [(.sub 0 1, 6), (.pack 19, 3), (.br 11, 1), (.br 7, 1), (.br 1, 7), (.br 0, 5)]) (.leaf 32 [(.sub 0 1, 12), (.pack 11, 5), (.br 11, 4), (.br 4, 14), (.br 3, 2), (.br 0, 6)]))) (.leaf 1 [(.sub 0 1, 6), (.br 9, 2), (.br 5, 5), (.br 2, 4), (.br 1, 8), (.br 0, 2)])) (.branch 1 2 5 6 (.leaf 6 [(.pack 19, 1), (.pack 18, 2), (.br 6, 3), (.br 1, 4), (.br 0, 1)]) (.leaf 6 [(.pack 19, 1), (.pack 18, 2), (.br 9, 4), (.br 6, 3), (.br 0, 3)]))))))) (.branch 1 2 3 4 (.branch 1 2 4 5 (.branch 3 4 4 5 (.branch 0 2 2 4 (.branch 0 1 2 3 (.branch 0 2 3 5 (.leaf 6 [(.sub 2 3, 4), (.sym, 2), (.pack 35, 1), (.br 6, 5), (.br 5, 1), (.br 0, 5)]) (.leaf 1 [(.sym, 1), (.br 7, 6), (.br 5, 4), (.br 3, 2), (.br 1, 5), (.br 0, 9)])) (.leaf 1 [(.sym, 1), (.br 6, 6), (.br 5, 9), (.br 2, 2), (.br 1, 4), (.br 0, 8)])) (.leaf 1 [(.sym, 1), (.br 5, 6), (.br 4, 9), (.br 3, 8), (.br 1, 2), (.br 0, 4)])) (.branch 0 2 4 6 (.leaf 7 [(.sym, 5), (.pack 11, 1), (.br 5, 6), (.br 4, 7), (.br 1, 2), (.br 0, 2)]) (.leaf 7 [(.pack 11, 1), (.br 5, 6), (.br 4, 7), (.br 2, 5), (.br 1, 2), (.br 0, 3)]))) (.branch 2 3 3 4 (.branch 0 2 4 5 (.leaf 25 [(.sym, 13), (.pack 19, 4), (.br 4, 27), (.br 3, 6), (.br 1, 24), (.br 0, 22)]) (.branch 3 4 5 6 (.leaf 1 [(.sym, 5), (.br 6, 8), (.br 5, 7), (.br 4, 2), (.br 1, 2), (.br 0, 4)]) (.leaf 5 [(.pack 30, 1), (.br 6, 1), (.br 5, 2), (.br 0, 2)]))) (.leaf 25 [(.sym, 13), (.pack 19, 4), (.br 4, 22), (.br 2, 6), (.br 1, 27), (.br 0, 25)]))) (.leaf 11 [(.sym, 5), (.pack 13, 2), (.br 4, 11), (.br 2, 10), (.br 0, 9)]))) (.branch 1 2 3 4 (.branch 1 2 4 5 (.branch 3 4 4 5 (.branch 0 2 2 4 (.branch 0 1 2 3 (.branch 1 2 2 4 (.leaf 1 [(.sub 2 3, 10), (.pack 36, 1), (.br 6, 3), (.br 3, 2), (.br 1, 3), (.br 0, 4)]) (.leaf 1 [(.sym, 1), (.br 6, 3), (.br 5, 13), (.br 3, 2), (.br 1, 5), (.br 0, 9)])) (.leaf 1 [(.sub 0 1, 6), (.pack 36, 1), (.br 5, 3), (.br 2, 2), (.br 1, 4), (.br 0, 7)])) (.leaf 1 [(.sub 0 1, 6), (.pack 36, 1), (.br 4, 3), (.br 3, 7), (.br 1, 2), (.br 0, 3)])) (.branch 1 2 2 4 (.branch 2 4 4 5 (.leaf 1 [(.pack 36, 1), (.pack 34, 3), (.br 5, 3), (.br 2, 2), (.br 1, 4), (.br 0, 4)]) (.leaf 1 [(.sub 2 3, 2), (.pack 36, 1), (.pack 34, 3), (.br 5, 3), (.br 3, 4), (.br 0, 2)])) (.leaf 1 [(.sub 0 1, 3), (.pack 36, 1), (.br 4, 3), (.br 2, 7), (.br 1, 5), (.br 0, 3)]))) (.branch 0 2 4 5 (.branch 0 2 2 4 (.branch 2 4 4 5 (.leaf 1 [(.sym, 1), (.br 5, 3), (.br 4, 6), (.br 3, 7), (.br 1, 5), (.br 0, 9)]) (.leaf 20 [(.sym, 8), (.pack 11, 3), (.br 3, 14), (.br 2, 16), (.br 0, 4)])) (.leaf 1 [(.sym, 1), (.br 4, 3), (.br 3, 6), (.br 2, 7), (.br 1, 9), (.br 0, 4)])) (.branch 2 3 3 4 (.branch 1 2 2 3 (.branch 0 3 4 6 (.leaf 1 [(.sub 0 1, 7), (.sym, 5), (.br 6, 5), (.br 2, 4), (.br 1, 2), (.br 0, 4)]) (.branch 1 3 4 5 (.branch 3 4 5 6 (.leaf 1 [(.sub 0 1, 7), (.br 4, 4), (.br 3, 2), (.br 2, 6), (.br 1, 5), (.br 0, 5)]) (.leaf 23 [(.sub 0 1, 13), (.pack 19, 4), (.br 8, 6), (.br 3, 2), (.br 1, 3), (.br 0, 11)])) (.branch 0 3 4 5 (.leaf 6 [(.sym, 3), (.pack 19, 1), (.br 4, 1), (.br 3, 1), (.br 1, 6), (.br 0, 5)]) (.leaf 6 [(.sub 0 1, 3), (.sym, 1), (.pack 37, 5), (.br 4, 4), (.br 3, 2), (.br 0, 6)])))) (.branch 0 2 2 3 (.leaf 11 [(.sym, 5), (.pack 30, 2), (.br 6, 3), (.br 5, 4), (.br 1, 13), (.br 0, 11)]) (.leaf 1 [(.sub 0 1, 1), (.br 6, 1), (.br 5, 1), (.br 0, 1), (.pack 38, 1)]))) (.branch 0 3 4 6 (.leaf 1 [(.sub 0 1, 7), (.sym, 5), (.br 4, 2), (.br 2, 5), (.br 1, 3), (.br 0, 4)]) (.branch 1 3 4 5 (.branch 2 4 4 5 (.leaf 1 [(.sub 0 1, 7), (.br 6, 7), (.br 4, 5), (.br 3, 3), (.br 2, 1), (.br 0, 5)]) (.leaf 1 [(.sub 0 1, 7), (.br 4, 5), (.br 3, 3), (.br 2, 1), (.br 1, 7), (.br 0, 2)])) (.branch 0 3 4 5 (.leaf 6 [(.sym, 3), (.pack 19, 1), (.br 6, 1), (.br 1, 6), (.br 0, 5)]) (.leaf 5 [(.sub 0 1, 3), (.sym, 2), (.pack 36, 1), (.br 3, 1), (.br 0, 3), (.pack 39, 2)]))))))) (.branch 2 4 4 6 (.branch 1 3 4 6 (.branch 3 4 4 6 (.branch 1 2 4 6 (.leaf 1 [(.sym, 1), (.pack 7, 2), (.br 6, 1), (.br 5, 1), (.br 4, 1), (.br 0, 2)]) (.leaf 1 [(.sym, 3), (.br 6, 7), (.br 5, 3), (.br 2, 4), (.br 1, 5), (.br 0, 7)])) (.leaf 1 [(.sym, 3), (.br 5, 7), (.br 4, 3), (.br 3, 7), (.br 1, 4), (.br 0, 2)])) (.leaf 7 [(.sym, 3), (.pack 14, 2), (.br 4, 5), (.br 3, 1), (.br 1, 5), (.br 0, 5)])) (.branch 0 2 4 5 (.branch 0 1 2 3 (.branch 1 2 4 5 (.leaf 38 [(.pack 40, 9), (.pack 41, 3), (.br 4, 19), (.br 3, 14), (.br 1, 2), (.br 0, 6)]) (.leaf 38 [(.sym, 14), (.pack 40, 9), (.pack 41, 3), (.br 4, 5), (.br 1, 16), (.br 0, 8)])) (.branch 0 3 4 6 (.leaf 1 [(.sym, 3), (.br 5, 3), (.br 4, 5), (.br 3, 7), (.br 1, 2), (.br 0, 9)]) (.leaf 6 [(.pack 19, 1), (.br 6, 5), (.br 4, 4), (.br 2, 2), (.br 1, 2), (.br 0, 3)]))) (.branch 0 3 4 6 (.leaf 1 [(.sym, 5), (.br 4, 3), (.br 3, 5), (.br 2, 7), (.br 1, 2), (.br 0, 11)]) (.branch 1 3 4 5 (.leaf 4 [(.pack 42, 1), (.br 6, 3), (.br 4, 3), (.br 1, 2), (.br 0, 1)]) (.leaf 4 [(.sym, 2), (.pack 42, 1), (.br 6, 3), (.br 4, 3), (.br 0, 1)]))))))) (.branch 1 2 4 6 (.leaf 1 [(.sub 0 1, 1), (.sym, 1), (.pack 7, 2), (.br 2, 1), (.br 1, 1), (.br 0, 2)]) (.branch 0 2 4 6 (.branch 0 1 2 3 (.branch 4 5 5 6 (.leaf 25 [(.sym, 6), (.pack 40, 9), (.br 4, 7), (.br 3, 4), (.br 1, 11), (.br 0, 3)]) (.branch 0 1 4 5 (.leaf 29 [(.sym, 6), (.pack 14, 9), (.br 6, 7), (.br 5, 2), (.br 4, 5), (.br 0, 10)]) (.leaf 29 [(.pack 14, 9), (.br 5, 2), (.br 4, 5), (.br 2, 7), (.br 1, 6), (.br 0, 3)]))) (.leaf 1 [(.sym, 3), (.br 4, 3), (.br 3, 1), (.br 2, 7), (.br 1, 9), (.br 0, 4)])) (.branch 1 2 4 5 (.branch 3 4 4 6 (.branch 1 3 3 4 (.leaf 1 [(.sub 0 1, 7), (.br 6, 3), (.br 3, 6), (.br 2, 3), (.br 1, 5), (.br 0, 4)]) (.branch 0 3 3 4 (.leaf 1 [(.br 7, 3), (.br 4, 6), (.br 3, 3), (.br 2, 5), (.br 1, 3), (.br 0, 7)]) (.leaf 5 [(.sub 0 1, 2), (.pack 22, 1), (.pack 40, 1), (.br 4, 1), (.br 0, 2)]))) (.branch 1 3 4 6 (.leaf 1 [(.sub 0 1, 7), (.br 6, 3), (.br 5, 6), (.br 2, 3), (.br 1, 5), (.br 0, 4)]) (.branch 0 3 4 6 (.leaf 1 [(.br 7, 3), (.br 6, 6), (.br 3, 3), (.br 2, 5), (.br 1, 3), (.br 0, 7)]) (.leaf 6 [(.sub 0 1, 3), (.pack 40, 1), (.pack 14, 1), (.br 6, 1), (.br 3, 1), (.br 0, 2)])))) (.branch 2 3 3 4 (.branch 1 3 4 6 (.leaf 1 [(.sub 0 1, 9), (.sym, 5), (.br 6, 5), (.br 5, 3), (.br 1, 2), (.br 0, 4)]) (.branch 1 2 5 6 (.leaf 4 [(.sub 0 1, 1), (.pack 27, 5), (.br 6, 7), (.br 2, 8), (.br 1, 4), (.br 0, 5)]) (.branch 0 1 1 2 (.branch 0 2 5 6 (.leaf 1 [(.sym, 10), (.br 9, 1), (.br 8, 3), (.br 4, 2), (.br 1, 5), (.br 0, 9)]) (.leaf 11 [(.pack 27, 1), (.pack 42, 2), (.pack 43, 2), (.br 9, 3), (.br 1, 3), (.br 0, 4)])) (.branch 0 2 5 6 (.leaf 1 [(.br 9, 1), (.br 8, 3), (.br 4, 2), (.br 2, 10), (.br 1, 5), (.br 0, 9)]) (.branch 2 4 4 6 (.leaf 1 [(.sub 0 1, 10), (.br 10, 4), (.br 5, 2), (.br 2, 5), (.br 1, 4), (.br 0, 3)]) (.branch 3 4 5 6 (.leaf 4 [(.pack 27, 5), (.br 6, 8), (.br 2, 6), (.br 1, 4), (.br 0, 11)]) (.leaf 36 [(.sub 0 1, 16), (.pack 27, 1), (.pack 44, 8), (.br 11, 12), (.br 10, 14), (.br 0, 19)]))))))) (.branch 0 2 2 3 (.branch 0 2 4 5 (.branch 1 2 2 3 (.branch 1 3 3 4 (.leaf 1 [(.sym, 1), (.br 8, 5), (.br 5, 8), (.br 2, 7), (.br 1, 3), (.br 0, 4)]) (.leaf 5 [(.sym, 1), (.pack 22, 1), (.pack 40, 1), (.br 5, 1), (.br 0, 2)])) (.leaf 7 [(.sym, 3), (.pack 14, 2), (.br 8, 6), (.br 7, 1), (.br 1, 5), (.br 0, 5)])) (.branch 1 2 2 3 (.branch 3 4 4 5 (.branch 0 3 4 6 (.leaf 1 [(.sub 0 1, 8), (.sym, 5), (.br 3, 6), (.br 2, 3), (.br 1, 1), (.br 0, 4)]) (.leaf 14 [(.sub 0 1, 7), (.pack 40, 5), (.br 3, 4), (.br 2, 2), (.br 1, 4), (.br 0, 4)])) (.branch 1 3 4 5 (.leaf 1 [(.sub 0 1, 8), (.sym, 1), (.br 9, 6), (.br 2, 3), (.br 1, 5), (.br 0, 4)]) (.leaf 14 [(.sub 0 1, 7), (.sym, 4), (.pack 40, 5), (.br 9, 4), (.br 2, 2), (.br 0, 4)]))) (.branch 3 4 4 5 (.leaf 5 [(.sym, 1), (.pack 22, 2), (.br 3, 4), (.br 2, 4), (.br 1, 3), (.br 0, 3)]) (.leaf 3 [(.sym, 1), (.pack 40, 1), (.br 8, 2), (.br 3, 3), (.br 1, 2), (.br 0, 1)])))) (.branch 3 4 4 5 (.branch 1 3 4 6 (.leaf 1 [(.sub 0 1, 9), (.sym, 5), (.br 8, 6), (.br 2, 3), (.br 1, 1), (.br 0, 4)]) (.leaf 12 [(.sub 0 1, 3), (.pack 22, 5), (.br 8, 7), (.br 2, 6), (.br 1, 7), (.br 0, 2)])) (.branch 0 3 4 6 (.leaf 1 [(.sub 0 1, 5), (.sym, 5), (.br 3, 6), (.br 2, 3), (.br 1, 5), (.br 0, 4)]) (.branch 1 2 5 6 (.leaf 1 [(.sub 0 1, 10), (.sym, 5), (.br 4, 1), (.br 3, 3), (.br 1, 1), (.br 0, 5)]) (.leaf 2 [(.br 4, 2), (.br 3, 1), (.br 2, 1), (.br 0, 1), (.pack 45, 1)]))))))))))

private lemma exact_opt_2 : HasExactOptimum 2 1 :=
  ⟨fun x hx => by simpa using lower_bound_packing 2 (by omega) x hx,
   ⟨fun i => ([0, 1] : List ℤ).getD i 0, checkGolombList_sound [0, 1] (by decide), by decide⟩⟩

private lemma exact_opt_3 : HasExactOptimum 3 3 :=
  ⟨fun x hx => by simpa using lower_bound_packing 3 (by omega) x hx,
   ⟨fun i => ([0, 1, 3] : List ℤ).getD i 0, checkGolombList_sound [0, 1, 3] (by decide), by decide⟩⟩

private lemma exact_opt_4 : HasExactOptimum 4 6 :=
  ⟨fun x hx => by simpa using lower_bound_packing 4 (by omega) x hx,
   ⟨fun i => ([0, 1, 4, 6] : List ℤ).getD i 0, checkGolombList_sound [0, 1, 4, 6] (by decide), by decide⟩⟩

private lemma sub_le4 (m : ℕ) (hm : m < 5) (y : ℕ → ℝ) (hy : IsRealRuler m y) :
    (subBound m : ℝ) ≤ y (m - 1) - y 0 := by
  interval_cases m
  · simp [subBound]
  · simp [subBound]
  · simpa [subBound] using exact_opt_2.1 y hy
  · simpa [subBound] using exact_opt_3.1 y hy
  · simpa [subBound] using exact_opt_4.1 y hy

private lemma exact_opt_5 : HasExactOptimum 5 11 :=
  ⟨bnb_lower_bound (by omega) packs5 tree5 sub_le4 (by decide) (by decide),
   ⟨fun i => ([0, 1, 4, 9, 11] : List ℤ).getD i 0,
    checkGolombList_sound [0, 1, 4, 9, 11] (by decide), by decide⟩⟩

private lemma sub_le5 (m : ℕ) (hm : m < 6) (y : ℕ → ℝ) (hy : IsRealRuler m y) :
    (subBound m : ℝ) ≤ y (m - 1) - y 0 := by
  rcases Nat.lt_or_eq_of_le (show m ≤ 5 by omega) with h | rfl
  · exact sub_le4 m h y hy
  · simpa [subBound] using exact_opt_5.1 y hy

private lemma exact_opt_6 : HasExactOptimum 6 17 :=
  ⟨bnb_lower_bound (by omega) packs6 tree6 sub_le5 (by decide) (by decide),
   ⟨fun i => ([0, 1, 4, 10, 12, 17] : List ℤ).getD i 0,
    checkGolombList_sound [0, 1, 4, 10, 12, 17] (by decide), by decide⟩⟩

private lemma sub_le6 (m : ℕ) (hm : m < 7) (y : ℕ → ℝ) (hy : IsRealRuler m y) :
    (subBound m : ℝ) ≤ y (m - 1) - y 0 := by
  rcases Nat.lt_or_eq_of_le (show m ≤ 6 by omega) with h | rfl
  · exact sub_le5 m h y hy
  · simpa [subBound] using exact_opt_6.1 y hy

private lemma exact_opt_7 : HasExactOptimum 7 25 :=
  ⟨bnb_lower_bound (by omega) packs7 tree7 sub_le6 (by decide) (by decide),
   ⟨fun i => ([0, 1, 4, 10, 18, 23, 25] : List ℤ).getD i 0,
    checkGolombList_sound [0, 1, 4, 10, 18, 23, 25] (by decide), by decide⟩⟩

private lemma singer_all_prime_powers (q : ℕ) (hq : IsPrimePow q) :
    let N := q ^ 2 + q + 1
    ∃ D : Finset (ZMod N), D.card = q + 1 ∧ IsCyclicPerfectDiffSet N D ∧
      ∀ t : ZMod N, IsUnit t →
        let Dt := D.image (fun x => t * x)
        Dt.card = q + 1 ∧ IsCyclicPerfectDiffSet N Dt ∧
        (∃ a : ℕ → ℤ, IsLargestGapCut N (q + 1) Dt a) ∧
        (∀ a : ℕ → ℤ, IsLargestGapCut N (q + 1) Dt a →
          IsGolombRuler (q + 1) a ∧
          IsUniqueShortestInChamber (q + 1) (fun i => (a i : ℝ))) := by
  have hq2 : 2 ≤ q := hq.two_le
  obtain ⟨D, hDcard, hD⟩ := singer_diff_set q hq
  refine ⟨D, hDcard, hD, fun t ht => ?_⟩
  obtain ⟨hDtcard, hDt⟩ := coprime_dilation_diff_set hD ht
  rw [hDcard] at hDtcard
  refine ⟨hDtcard, hDt, ?_, fun a ha => ?_⟩
  · obtain ⟨a, ha⟩ := exists_largest_gap_cut (D := D.image (fun x => t * x))
      (by nlinarith) (by omega)
    rw [hDtcard] at ha
    exact ⟨a, ha⟩
  · have hres := cyclic_perfect_largest_gap_dominates (by nlinarith) (by omega) hDt ha
    exact ⟨hres.1, hres.2.2⟩

theorem main_proof : type_of% @OMA.S_arxiv_2611_22656_c2.main :=
  ⟨⟨lower_bound, golomb_real⟩,
   ⟨fun _ _ _ _ hN hn hD ha => cyclic_perfect_largest_gap_dominates hN hn hD ha,
    singer_all_prime_powers,
    upper_bound_prime_pow,
    upper_bound_quadratic⟩,
   ⟨prop1_seven_marks, prop2_twelve_marks⟩,
   ⟨exact_opt_2, exact_opt_3, exact_opt_4, exact_opt_5, exact_opt_6, exact_opt_7⟩⟩

end OMA_arxiv_2611_22656_c2_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_22656_c2.main :=
  OMA_arxiv_2611_22656_c2_Proof.main_proof

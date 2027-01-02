import OMAStatements.S_mo_385217_c2

/-!
# Proof of `mo-385217-c2` (Polynomials for the indicator function — complete edition)

Credit: @pankajarm; reusing the one-variable proof of @marcusbuffett (PR 81830), @BoBoat1
(PR 124120), and @QAQcao (PR 265418) for the first conjunct.
-/

open Polynomial OMA.S_mo_385217_c2

section Helpers

private lemma part1 :
    ∀ (q : ℕ), 0 < q → ∀ (s : ZMod q),
      ((∃ P : Polynomial (ZMod q), Represents P s) ↔ (q = 1 ∨ q.Prime)) ∧
      (q.Prime → ∀ P : Polynomial (ZMod q), Represents P s →
        q - 1 ≤ P.natDegree ∧ (P.natDegree < q → P = 1 - (X - C s) ^ (q - 1))) := by
  intro q hq s
  have fermat [hq' : Fact q.Prime] : Represents (1 - (X - C s) ^ (q - 1)) s := fun t => by
    simp only [eval_sub, eval_one, eval_pow, eval_X, eval_C]
    split_ifs with h
    · subst h; rw [sub_self, zero_pow (by have := hq'.out.two_le; omega), sub_zero]
    · rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h), sub_self]
  refine ⟨⟨fun ⟨P, hP⟩ => ?_, fun h => ?_⟩, fun hp P hP => ?_⟩
  · by_contra! h
    set p := q.minFac
    have hp := Nat.minFac_prime h.1
    have hlt : p < q := lt_of_le_of_ne (Nat.minFac_le hq) fun e => h.2 (e ▸ hp)
    have hne : (p : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => (Nat.le_of_dvd hp.pos hd).not_gt hlt
    have ⟨c, hc⟩ := sub_dvd_eval_sub (s + p) s P
    rw [hP (s + p), if_neg (by simpa), hP s, if_pos rfl, add_sub_cancel_left] at hc
    have := Fact.mk hp
    have h0 := congrArg (ZMod.castHom (Nat.minFac_dvd q) (ZMod p)) hc
    rw [zero_sub, map_neg, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
      neg_eq_zero] at h0
    exact one_ne_zero h0
  · rcases h with rfl | hp
    · exact ⟨1, fun t => by rw [if_pos (Subsingleton.elim t s), eval_one]⟩
    · have := Fact.mk hp; exact ⟨_, fermat⟩
  · have := Fact.mk hp
    have hP0 : P ≠ 0 := fun h => by simpa [h] using hP s
    refine ⟨?_, fun hd => eq_of_natDegree_lt_card_of_eval_eq P _ Function.injective_id
      (fun t => by rw [id, hP t, fermat t]) ?_⟩
    · have h := card_le_degree_of_subset_roots (p := P) (Z := Finset.univ.erase s) fun a ha => by
        rw [mem_roots hP0, IsRoot.def, hP a, if_neg (Finset.mem_erase.mp (Finset.mem_def.mp ha)).1]
      simpa [Finset.card_erase_of_mem] using h
    · rw [ZMod.card]
      exact max_lt hd <| (natDegree_sub_le _ _).trans_lt <| max_lt (by simp [hp.pos]) <|
        natDegree_pow_le.trans_lt (by rw [natDegree_X_sub_C, mul_one]; exact Nat.sub_lt hp.pos one_pos)

private def redExp (q k : ℕ) : ℕ :=
  if k = 0 then 0 else (k - 1) % (q - 1) + 1

private lemma redExp_zero (q : ℕ) : redExp q 0 = 0 := rfl

private lemma redExp_lt {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : redExp q k < q := by
  unfold redExp
  split_ifs with hk
  · omega
  · have hmod := Nat.mod_lt (k - 1) (by omega : 0 < q - 1)
    omega

private lemma redExp_le {q : ℕ} (_hq : 2 ≤ q) (k : ℕ) : redExp q k ≤ k := by
  unfold redExp
  split_ifs with hk
  · omega
  · have hmod := Nat.mod_le (k - 1) (q - 1)
    omega

private lemma redExp_eq_self {q k : ℕ} (hk : k < q) : redExp q k = k := by
  unfold redExp
  split_ifs with h0
  · exact h0.symm
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private lemma redExp_sub {q k : ℕ} (hq : 2 ≤ q) (hk : q ≤ k) :
    redExp q k = redExp q (k - (q - 1)) := by
  have hk0 : k ≠ 0 := by omega
  have hsub0 : k - (q - 1) ≠ 0 := by omega
  simp only [redExp, if_neg hk0, if_neg hsub0]
  have h1 : k - 1 = (k - (q - 1) - 1) + (q - 1) := by omega
  rw [h1, Nat.add_mod_right]

private noncomputable def Iq (d q : ℕ) : Ideal (MvPolynomial (Fin d) (ZMod q)) :=
  Ideal.span (Set.range fun i : Fin d => (MvPolynomial.X i) ^ q - MvPolynomial.X i)

private lemma X_pow_sub_redExp_mem {d q : ℕ} (hq : 2 ≤ q) (i : Fin d) :
    ∀ k : ℕ, (MvPolynomial.X i : MvPolynomial (Fin d) (ZMod q)) ^ k -
      (MvPolynomial.X i) ^ (redExp q k) ∈ Iq d q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hlt : k < q
    · rw [redExp_eq_self hlt, sub_self]
      exact (Iq d q).zero_mem
    · push Not at hlt
      have hk' : k - (q - 1) < k := by omega
      have hih := ih (k - (q - 1)) hk'
      rw [← redExp_sub hq hlt] at hih
      have hstep : (MvPolynomial.X i : MvPolynomial (Fin d) (ZMod q)) ^ k -
          (MvPolynomial.X i) ^ (k - (q - 1)) ∈ Iq d q := by
        have hgen : (MvPolynomial.X i : MvPolynomial (Fin d) (ZMod q)) ^ q -
            MvPolynomial.X i ∈ Iq d q :=
          Ideal.subset_span ⟨i, rfl⟩
        have heq : (MvPolynomial.X i : MvPolynomial (Fin d) (ZMod q)) ^ k -
            (MvPolynomial.X i) ^ (k - (q - 1)) =
            (MvPolynomial.X i) ^ (k - q) * ((MvPolynomial.X i) ^ q - MvPolynomial.X i) := by
          rw [mul_sub, ← pow_add, ← pow_succ]
          congr 1
          · congr 1; omega
          · congr 1; omega
        rw [heq]
        exact (Iq d q).mul_mem_left _ hgen
      have hadd := (Iq d q).add_mem hstep hih
      simpa [sub_add_sub_cancel] using hadd

private lemma prod_sub_prod_mem {R α : Type} [CommRing R] (I : Ideal R)
    (S : Finset α) (a b : α → R) (h : ∀ i ∈ S, a i - b i ∈ I) :
    ∏ i ∈ S, a i - ∏ i ∈ S, b i ∈ I := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have h1 : a j - b j ∈ I := h j (Finset.mem_insert_self j S)
    have h2 : ∏ i ∈ S, a i - ∏ i ∈ S, b i ∈ I :=
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have heq : a j * ∏ i ∈ S, a i - b j * ∏ i ∈ S, b i =
        (a j - b j) * ∏ i ∈ S, a i + b j * (∏ i ∈ S, a i - ∏ i ∈ S, b i) := by ring
    rw [heq]
    exact I.add_mem (I.mul_mem_right _ h1) (I.mul_mem_left _ h2)

private noncomputable def reduceMv {d : ℕ} (q : ℕ)
    (P : MvPolynomial (Fin d) (ZMod q)) : MvPolynomial (Fin d) (ZMod q) :=
  ∑ m ∈ P.support, MvPolynomial.monomial (m.mapRange (redExp q) (redExp_zero q)) (P.coeff m)

private lemma mem_support_reduceMv {d q : ℕ} {P : MvPolynomial (Fin d) (ZMod q)}
    {m' : Fin d →₀ ℕ} (hm' : m' ∈ (reduceMv q P).support) :
    ∃ m ∈ P.support, m' = m.mapRange (redExp q) (redExp_zero q) := by
  rw [MvPolynomial.mem_support_iff, reduceMv, MvPolynomial.coeff_sum] at hm'
  by_contra hall
  push Not at hall
  apply hm'
  apply Finset.sum_eq_zero
  intro m hm
  rw [MvPolynomial.coeff_monomial, if_neg (fun heq => hall m hm heq.symm)]

private lemma degreeOf_reduceMv_lt {d q : ℕ} (hq : 2 ≤ q)
    (P : MvPolynomial (Fin d) (ZMod q)) (i : Fin d) :
    MvPolynomial.degreeOf i (reduceMv q P) < q := by
  rw [MvPolynomial.degreeOf_lt_iff (by omega : 0 < q)]
  intro m' hm'
  obtain ⟨m, _, rfl⟩ := mem_support_reduceMv hm'
  rw [Finsupp.mapRange_apply]
  exact redExp_lt hq (m i)

private lemma totalDegree_reduceMv_le {d q : ℕ} (hq : 2 ≤ q)
    (P : MvPolynomial (Fin d) (ZMod q)) :
    (reduceMv q P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m' hm' => ?_
  obtain ⟨m, hm, rfl⟩ := mem_support_reduceMv hm'
  have hsum : (m.mapRange (redExp q) (redExp_zero q)).sum (fun _ e => e) ≤
      m.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finsupp.mapRange_apply]
    exact redExp_le hq (m i)
  exact hsum.trans (Finset.le_sup (f := fun s : Fin d →₀ ℕ => s.sum fun _ e => e) hm)

private lemma sub_reduceMv_mem {d q : ℕ} (hq : 2 ≤ q)
    (P : MvPolynomial (Fin d) (ZMod q)) :
    P - reduceMv q P ∈ Iq d q := by
  have hsum : P - reduceMv q P =
      ∑ m ∈ P.support,
        (MvPolynomial.monomial m (P.coeff m) -
          MvPolynomial.monomial (m.mapRange (redExp q) (redExp_zero q)) (P.coeff m)) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    exact MvPolynomial.as_sum P
  rw [hsum]
  refine (Iq d q).sum_mem fun m _ => ?_
  have hmon : ∀ s : Fin d →₀ ℕ,
      MvPolynomial.monomial s (P.coeff m) =
        MvPolynomial.C (P.coeff m) * ∏ i : Fin d, (MvPolynomial.X i) ^ (s i) := by
    intro s
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hmon m, hmon (m.mapRange (redExp q) (redExp_zero q)), ← mul_sub]
  refine (Iq d q).mul_mem_left _ ?_
  refine prod_sub_prod_mem (Iq d q) Finset.univ _ _ fun i _ => ?_
  rw [Finsupp.mapRange_apply]
  exact X_pow_sub_redExp_mem hq i (m i)

private lemma eval_eq_zero_of_mem_Iq {d q : ℕ} [Fact q.Prime]
    {H : MvPolynomial (Fin d) (ZMod q)} (hH : H ∈ Iq d q) (t : Fin d → ZMod q) :
    MvPolynomial.eval t H = 0 := by
  have hle : Iq d q ≤ RingHom.ker (MvPolynomial.eval t) := by
    rw [Iq, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, MvPolynomial.eval_X,
      ZMod.pow_card, sub_self]
  exact RingHom.mem_ker.mp (hle hH)

private lemma eq_zero_of_eval_eq_zero {q : ℕ} [hq : Fact q.Prime] :
    ∀ {d : ℕ} (R : MvPolynomial (Fin d) (ZMod q)),
      (∀ i : Fin d, MvPolynomial.degreeOf i R < q) →
      (∀ t : Fin d → ZMod q, MvPolynomial.eval t R = 0) →
      R = 0
  | 0, R, _, heval => by
    have h0 := heval Fin.elim0
    ext m
    have hm : m = 0 := Finsupp.ext fun i => Fin.elim0 i
    subst hm
    have hR : R = MvPolynomial.C (MvPolynomial.eval Fin.elim0 R) := by
      ext s
      have hs : s = 0 := Finsupp.ext fun i => Fin.elim0 i
      subst hs
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
      · simp
      · intro b _ hb
        exact False.elim (hb (Finsupp.ext fun i => Fin.elim0 i))
      · intro hn
        have : MvPolynomial.coeff 0 R = 0 := Finsupp.notMem_support_iff.mp hn
        simp [this]
    rw [hR, h0, map_zero]
  | d + 1, R, hdeg, heval => by
    let p : Polynomial (MvPolynomial (Fin d) (ZMod q)) :=
      MvPolynomial.finSuccEquiv (ZMod q) d R
    have hp_deg : p.natDegree < q := by
      dsimp only [p]
      rw [MvPolynomial.natDegree_finSuccEquiv]
      exact hdeg 0
    have hp_zero : p = 0 := by
      apply Polynomial.ext
      intro k
      rw [coeff_zero]
      apply eq_zero_of_eval_eq_zero (p.coeff k)
      · intro j
        rw [MvPolynomial.degreeOf_lt_iff hq.out.pos]
        intro m hm
        have hm' : m.cons k ∈ R.support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          rwa [← MvPolynomial.finSuccEquiv_coeff_coeff]
        have hlt := (MvPolynomial.degreeOf_lt_iff hq.out.pos).mp (hdeg j.succ) (m.cons k) hm'
        simpa [Finsupp.cons_succ] using hlt
      · intro t'
        let g : Polynomial (ZMod q) := p.map (MvPolynomial.eval t')
        have hg_deg : g.natDegree < q := natDegree_map_le.trans_lt hp_deg
        have hg_eval : ∀ a : ZMod q, g.eval a = 0 := by
          intro a
          have h1 := MvPolynomial.eval_eq_eval_mv_eval' (R := ZMod q) (n := d) t' a R
          simpa [g, p, heval (Fin.cons a t')] using h1.symm
        have hg0 : g = 0 :=
          eq_of_natDegree_lt_card_of_eval_eq g 0 Function.injective_id
            (fun a => by simp [hg_eval a])
            (by rw [ZMod.card, natDegree_zero]; exact max_lt hg_deg hq.out.pos)
        have hc := congrArg (fun f : Polynomial (ZMod q) => f.coeff k) hg0
        simpa [g] using hc
    exact (MvPolynomial.finSuccEquiv (ZMod q) d).injective (by simpa [p] using hp_zero)

private lemma linear_pow_support_and_top {d q : ℕ} (_hq : 2 ≤ q) (s : ZMod q) (i : Fin d) :
    (∀ m ∈ (((MvPolynomial.X i : MvPolynomial (Fin d) (ZMod q)) -
        MvPolynomial.C s) ^ (q - 1)).support,
      m i ≤ q - 1 ∧ ∀ j : Fin d, j ≠ i → m j = 0) ∧
    (((MvPolynomial.X i : MvPolynomial (Fin d) (ZMod q)) -
        MvPolynomial.C s) ^ (q - 1)).coeff (Finsupp.single i (q - 1)) = 1 := by
  have hgen : ∀ k : ℕ,
      (∀ m ∈ (((MvPolynomial.X i : MvPolynomial (Fin d) (ZMod q)) -
          MvPolynomial.C s) ^ k).support,
        m i ≤ k ∧ ∀ j : Fin d, j ≠ i → m j = 0) ∧
      (((MvPolynomial.X i : MvPolynomial (Fin d) (ZMod q)) -
          MvPolynomial.C s) ^ k).coeff (Finsupp.single i k) = 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun m hm => ?_, by simp⟩
      rw [pow_zero] at hm
      have h1 : m = 0 := by
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
        exact this
      subst h1
      simp
    | succ k ih =>
      rw [pow_succ]
      let P_k : MvPolynomial (Fin d) (ZMod q) := (MvPolynomial.X i - MvPolynomial.C s) ^ k
      have hlin_supp : ∀ m ∈ ((MvPolynomial.X i : MvPolynomial (Fin d) (ZMod q)) -
          MvPolynomial.C s).support,
          m = Finsupp.single i 1 ∨ m = 0 := by
        intro m hm
        rcases Finset.mem_union.mp (Finsupp.support_sub hm) with hX | hC
        · left
          exact Finset.mem_singleton.mp (Finsupp.support_single_subset hX)
        · right
          exact Finset.mem_singleton.mp (Finsupp.support_single_subset hC)
      constructor
      · intro m hm
        have hmul := MvPolynomial.support_mul P_k (MvPolynomial.X i - MvPolynomial.C s) hm
        rw [Finset.mem_add] at hmul
        obtain ⟨a, ha, b, hb, rfl⟩ := hmul
        obtain ⟨hai, ha0⟩ := ih.1 a ha
        rcases hlin_supp b hb with rfl | rfl
        · refine ⟨by simp; omega, fun j hj => by
            rw [Finsupp.add_apply, ha0 j hj, Finsupp.single_eq_of_ne hj, add_zero]⟩
        · refine ⟨by simp; omega, fun j hj => by simp [ha0 j hj]⟩
      · rw [MvPolynomial.coeff_mul]
        rw [Finset.sum_eq_single (Finsupp.single i k, Finsupp.single i 1)]
        · have hc1 : ((MvPolynomial.X i : MvPolynomial (Fin d) (ZMod q)) -
              MvPolynomial.C s).coeff (Finsupp.single i 1) = 1 := by
            rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
              if_pos rfl, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm, sub_zero]
          rw [ih.2, hc1, mul_one]
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          by_cases ha : a ∈ P_k.support
          · by_cases hb : b ∈ ((MvPolynomial.X i : MvPolynomial (Fin d) (ZMod q)) -
                MvPolynomial.C s).support
            · exfalso
              apply hne
              obtain ⟨hai, ha0⟩ := ih.1 a ha
              rcases hlin_supp b hb with rfl | rfl
              · have ha_eq : a = Finsupp.single i k := by
                  ext j
                  by_cases hji : j = i
                  · subst hji
                    have := congrArg (fun f : Fin d →₀ ℕ => f j) hab
                    simp at this ⊢
                    omega
                  · rw [ha0 j hji, Finsupp.single_eq_of_ne hji]
                rw [ha_eq]
              · have := congrArg (fun f : Fin d →₀ ℕ => f i) hab
                simp at this
                omega
            · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
          · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]
        · intro hnot
          exfalso
          apply hnot
          rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.single_add]
  exact hgen (q - 1)

private lemma prod_linear_pow_support_and_top {d q : ℕ} (hq : 2 ≤ q) (s : ZMod q)
    (S : Finset (Fin d)) :
    (∀ m ∈ (∏ i ∈ S, ((MvPolynomial.X i : MvPolynomial (Fin d) (ZMod q)) -
        MvPolynomial.C s) ^ (q - 1)).support,
      (∀ i ∈ S, m i ≤ q - 1) ∧ (∀ i ∉ S, m i = 0)) ∧
    (∏ i ∈ S, ((MvPolynomial.X i : MvPolynomial (Fin d) (ZMod q)) -
        MvPolynomial.C s) ^ (q - 1)).coeff (∑ i ∈ S, Finsupp.single i (q - 1)) = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun m hm => ?_, by simp⟩
    rw [Finset.prod_empty] at hm
    have h1 : m = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
    subst h1
    simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    let Qj : MvPolynomial (Fin d) (ZMod q) := (MvPolynomial.X j - MvPolynomial.C s) ^ (q - 1)
    let QS : MvPolynomial (Fin d) (ZMod q) :=
      ∏ i ∈ S, (MvPolynomial.X i - MvPolynomial.C s) ^ (q - 1)
    obtain ⟨hQj_supp, hQj_top⟩ := linear_pow_support_and_top (d := d) hq s j
    constructor
    · intro m hm
      have hmul := MvPolynomial.support_mul Qj QS hm
      rw [Finset.mem_add] at hmul
      obtain ⟨a, ha, b, hb, rfl⟩ := hmul
      obtain ⟨haj, ha0⟩ := hQj_supp a ha
      obtain ⟨hbS, hb0⟩ := ih.1 b hb
      constructor
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · simp [hb0 i hj, haj]
        · have hij : i ≠ j := fun h => hj (h ▸ hiS)
          simp [ha0 i hij, hbS i hiS]
      · intro i hi
        have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self j S)
        have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
        simp [ha0 i hij, hb0 i hiS]
    · rw [MvPolynomial.coeff_mul]
      rw [Finset.sum_eq_single (Finsupp.single j (q - 1), ∑ i ∈ S, Finsupp.single i (q - 1))]
      · rw [hQj_top, ih.2, mul_one]
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        by_cases ha : a ∈ Qj.support
        · by_cases hb : b ∈ QS.support
          · exfalso
            apply hne
            obtain ⟨haj, ha0⟩ := hQj_supp a ha
            obtain ⟨hbS, hb0⟩ := ih.1 b hb
            have ha_eq : a = Finsupp.single j (q - 1) := by
              ext i
              by_cases hij : i = j
              · subst hij
                have hval := congrArg (fun f : Fin d →₀ ℕ => f i) hab
                have hS0 : (∑ k ∈ S, Finsupp.single k (q - 1)) i = 0 := by
                  rw [Finsupp.finsetSum_apply]
                  apply Finset.sum_eq_zero
                  intro k hk
                  exact Finsupp.single_eq_of_ne (fun h => hj (h ▸ hk))
                dsimp only at hval
                rw [Finsupp.add_apply, Finsupp.add_apply, hb0 i hj, add_zero,
                  Finsupp.single_eq_same, hS0, add_zero] at hval
                rw [hval, Finsupp.single_eq_same]
              · rw [ha0 i hij, Finsupp.single_eq_of_ne hij]
            subst ha_eq
            have hb_eq : b = ∑ i ∈ S, Finsupp.single i (q - 1) := add_left_cancel hab
            rw [hb_eq]
          · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal]

private lemma part2 :
    ∀ (d q : ℕ), 0 < d → 0 < q → ∀ (s : ZMod q),
      ((∃ P : MvPolynomial (Fin d) (ZMod q), RepresentsMv P s) ↔ (q = 1 ∨ q.Prime)) ∧
      (q.Prime →
        let P₀ : MvPolynomial (Fin d) (ZMod q) :=
          1 - ∏ i : Fin d, (MvPolynomial.X i - MvPolynomial.C s) ^ (q - 1)
        let Iq_id : Ideal (MvPolynomial (Fin d) (ZMod q)) :=
          Ideal.span (Set.range fun i : Fin d => (MvPolynomial.X i) ^ q - MvPolynomial.X i)
        RepresentsMv P₀ s ∧
        (∀ i : Fin d, MvPolynomial.degreeOf i P₀ < q) ∧
        (∀ P : MvPolynomial (Fin d) (ZMod q), RepresentsMv P s →
          (P - P₀ ∈ Iq_id) ∧
          (∀ i : Fin d, q - 1 ≤ MvPolynomial.degreeOf i P) ∧
          (d * (q - 1) ≤ P.totalDegree) ∧
          ((∀ i : Fin d, MvPolynomial.degreeOf i P < q) → P = P₀)) ∧
        (∀ P : MvPolynomial (Fin d) (ZMod q), P - P₀ ∈ Iq_id → RepresentsMv P s)) := by
  intro d q hd hq s
  have hP0_rep : ∀ [hq' : Fact q.Prime],
      RepresentsMv (1 - ∏ i : Fin d, (MvPolynomial.X i - MvPolynomial.C s) ^ (q - 1)) s := by
    intro hq' t
    simp only [map_sub, map_one, map_prod, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      have hprod0 : ∏ j : Fin d, (t j - s) ^ (q - 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [hi, sub_self, zero_pow (by have := hq'.out.two_le; omega)])
      rw [hprod0, sub_zero]
    · push Not at h
      have hprod1 : ∏ j : Fin d, (t j - s) ^ (q - 1) = 1 :=
        Finset.prod_eq_one fun j _ => ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr (h j))
      rw [hprod1, sub_self]
  constructor
  · constructor
    · rintro ⟨P, hP⟩
      let Q : Polynomial (ZMod q) := MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) P
      have hQ : Represents Q s := by
        intro t
        have hev : Q.eval t = MvPolynomial.eval (fun _ : Fin d => t) P := by
          simp only [Q, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', eval_finsetSum,
            eval_mul, eval_C, eval_prod, eval_pow, eval_X]
        rw [hev, hP (fun _ => t)]
        have hiff : (∃ _ : Fin d, t = s) ↔ t = s :=
          ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, hd⟩, h⟩⟩
        simp [hiff]
      exact (part1 q hq s).1.mp ⟨Q, hQ⟩
    · rintro (rfl | hp)
      · refine ⟨1, fun t => ?_⟩
        have hex : ∃ i : Fin d, t i = s := ⟨⟨0, hd⟩, Subsingleton.elim _ _⟩
        rw [if_pos hex, map_one]
      · have := Fact.mk hp
        exact ⟨_, hP0_rep⟩
  · intro hp
    have := Fact.mk hp
    have hq2 : 2 ≤ q := hp.two_le
    let P₀ : MvPolynomial (Fin d) (ZMod q) :=
      1 - ∏ i : Fin d, (MvPolynomial.X i - MvPolynomial.C s) ^ (q - 1)
    obtain ⟨hprod_supp, hprod_top⟩ := prod_linear_pow_support_and_top (d := d) hq2 s Finset.univ
    let mTop : Fin d →₀ ℕ := ∑ i : Fin d, Finsupp.single i (q - 1)
    have hmTop_apply : ∀ i : Fin d, mTop i = q - 1 := by
      intro i
      dsimp only [mTop]
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · rw [Finsupp.single_eq_same]
      · intro j _ hji
        exact Finsupp.single_eq_of_ne (Ne.symm hji)
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    have hmTop_ne0 : mTop ≠ 0 := by
      intro h0
      have := congrArg (fun f : Fin d →₀ ℕ => f ⟨0, hd⟩) h0
      rw [hmTop_apply ⟨0, hd⟩, Finsupp.zero_apply] at this
      omega
    have hP0_top_coeff : P₀.coeff mTop = -1 := by
      dsimp only [P₀]
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, if_neg hmTop_ne0.symm, hprod_top, zero_sub]
    have hP0_top_mem : mTop ∈ P₀.support := by
      rw [MvPolynomial.mem_support_iff, hP0_top_coeff]
      exact neg_ne_zero.mpr one_ne_zero
    have hP0_deg : ∀ i : Fin d, MvPolynomial.degreeOf i P₀ < q := by
      intro i
      rw [MvPolynomial.degreeOf_lt_iff hp.pos]
      intro m hm
      rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h1 | h2
      · have hm0 : m = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
        subst hm0
        simp [hp.pos]
      · have hle := (hprod_supp m h2).1 i (Finset.mem_univ i)
        omega
    have hP0_tot : d * (q - 1) ≤ P₀.totalDegree := by
      have hle := Finset.le_sup (f := fun s : Fin d →₀ ℕ => s.sum fun _ e => e) hP0_top_mem
      have hsum : mTop.sum (fun _ e => e) = d * (q - 1) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp [hmTop_apply]
      simpa [MvPolynomial.totalDegree, hsum] using hle
    refine ⟨hP0_rep, hP0_deg, fun P hP => ?_, fun P hmem => ?_⟩
    · have hev_sub : ∀ t : Fin d → ZMod q, MvPolynomial.eval t (P - P₀) = 0 := by
        intro t
        rw [map_sub, hP t, hP0_rep t, sub_self]
      have hred_eq : reduceMv q P = P₀ := by
        have hdiff_ev : ∀ t : Fin d → ZMod q, MvPolynomial.eval t (reduceMv q P - P₀) = 0 := by
          intro t
          have hsub_ev : MvPolynomial.eval t (P - reduceMv q P) = 0 :=
            eval_eq_zero_of_mem_Iq (sub_reduceMv_mem hq2 P) t
          rw [map_sub] at hsub_ev ⊢
          rw [← sub_eq_zero.mp hsub_ev, hP t, hP0_rep t, sub_self]
        have hdiff_deg : ∀ i : Fin d, MvPolynomial.degreeOf i (reduceMv q P - P₀) < q := by
          intro i
          rw [MvPolynomial.degreeOf_lt_iff hp.pos]
          intro m hm
          rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h1 | h2
          · exact (MvPolynomial.degreeOf_lt_iff hp.pos).mp (degreeOf_reduceMv_lt hq2 P i) m h1
          · exact (MvPolynomial.degreeOf_lt_iff hp.pos).mp (hP0_deg i) m h2
        exact sub_eq_zero.mp (eq_zero_of_eval_eq_zero (reduceMv q P - P₀) hdiff_deg hdiff_ev)
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hmem : P - reduceMv q P ∈ Iq d q := sub_reduceMv_mem hq2 P
        rwa [hred_eq] at hmem
      · intro i
        have hmTop_red : mTop ∈ (reduceMv q P).support := hred_eq.symm ▸ hP0_top_mem
        obtain ⟨m, hmP, hm_eq⟩ := mem_support_reduceMv hmTop_red
        have hred_i : redExp q (m i) = q - 1 := by
          have := congrArg (fun f : Fin d →₀ ℕ => f i) hm_eq
          rw [hmTop_apply i, Finsupp.mapRange_apply] at this
          exact this.symm
        have hle1 : q - 1 ≤ m i := hred_i ▸ redExp_le hq2 (m i)
        have hle2 : m i ≤ MvPolynomial.degreeOf i P := by
          by_contra hlt
          push Not at hlt
          have hpos : 0 < m i := by omega
          exact absurd ((MvPolynomial.degreeOf_lt_iff hpos).mp hlt m hmP) (lt_irrefl _)
        exact hle1.trans hle2
      · calc
          d * (q - 1) ≤ P₀.totalDegree := hP0_tot
          _ = (reduceMv q P).totalDegree := by rw [hred_eq]
          _ ≤ P.totalDegree := totalDegree_reduceMv_le hq2 P
      · intro hP_deg
        have hdiff_deg : ∀ i : Fin d, MvPolynomial.degreeOf i (P - P₀) < q := by
          intro i
          rw [MvPolynomial.degreeOf_lt_iff hp.pos]
          intro m hm
          rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h1 | h2
          · exact (MvPolynomial.degreeOf_lt_iff hp.pos).mp (hP_deg i) m h1
          · exact (MvPolynomial.degreeOf_lt_iff hp.pos).mp (hP0_deg i) m h2
        exact sub_eq_zero.mp (eq_zero_of_eval_eq_zero (P - P₀) hdiff_deg hev_sub)
    · intro t
      have h0 : MvPolynomial.eval t (P - P₀) = 0 := eval_eq_zero_of_mem_Iq hmem t
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, hP0_rep t]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_385217_c2.main :=
  ⟨part1, part2⟩

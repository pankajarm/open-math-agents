import OMAStatements.S_arxiv_2101_08090_c2
import Mathlib

namespace WildAux
open OMA.S_arxiv_2101_08090_c2 IsLocalRing Polynomial

section ring
variable {R : Type} [CommRing R]

/-- the system: `b = (u^p - a^(p-1) u)^N`, `a + a^M = (v^p - b^(p-1) v)^N`. -/
def Sys (p N M : ℕ) (u v a b : R) : Prop :=
  b = (u ^ p - a ^ (p - 1) * u) ^ N ∧ a + a ^ M = (v ^ p - b ^ (p - 1) * v) ^ N

lemma sys_unique [IsLocalRing R] {p N M : ℕ} (hM : 2 ≤ M) {u v a b a' b' : R}
    (hu : u ∈ maximalIdeal R) (ha : a ∈ maximalIdeal R) (ha' : a' ∈ maximalIdeal R)
    (h : Sys p N M u v a b) (h' : Sys p N M u v a' b') : a = a' ∧ b = b' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  obtain ⟨c1, e1⟩ := sub_dvd_pow_sub_pow a a' (p - 1)
  obtain ⟨c2, e2⟩ := sub_dvd_pow_sub_pow (u ^ p - a ^ (p - 1) * u) (u ^ p - a' ^ (p - 1) * u) N
  obtain ⟨c3, e3⟩ := sub_dvd_pow_sub_pow b b' (p - 1)
  obtain ⟨c4, e4⟩ := sub_dvd_pow_sub_pow (v ^ p - b ^ (p - 1) * v) (v ^ p - b' ^ (p - 1) * v) N
  have hb : b - b' = (a - a') * (-(u * c1 * c2)) := by
    rw [h1, h1', e2]; linear_combination (-u * c2) * e1
  have hM' : ∃ c ∈ maximalIdeal R, a ^ M - a' ^ M = (a - a') * c := by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow a a' (m + 1)
    refine ⟨a * c + a' ^ (m + 1), Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha)
      (Ideal.pow_mem_of_mem _ ha' _ (by omega)), ?_⟩
    linear_combination a * hc
  obtain ⟨c5, hc5, e5⟩ := hM'
  have key : (a - a') * (1 + (c5 - u * (c1 * c2 * c3 * v * c4))) = 0 := by
    have : (a + a ^ M) - (a' + a' ^ M) = (b - b') * (-(c3 * v * c4)) := by
      rw [h2, h2', e4]; linear_combination (-v * c4) * e3
    rw [hb] at this
    linear_combination this - e5
  have hun : IsUnit (1 + (c5 - u * (c1 * c2 * c3 * v * c4))) := by
    by_contra hn
    have h1 : (1 + (c5 - u * (c1 * c2 * c3 * v * c4))) ∈ maximalIdeal R := hn
    have h2 : (c5 - u * (c1 * c2 * c3 * v * c4)) ∈ maximalIdeal R :=
      Ideal.sub_mem _ hc5 (Ideal.mul_mem_right _ _ hu)
    exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal R).ne_top
      ((Ideal.add_mem_iff_left _ h2).1 h1)
  have h0 : a - a' = 0 := (hun.mul_left_eq_zero).1 key
  refine ⟨sub_eq_zero.1 h0, sub_eq_zero.1 ?_⟩
  rw [hb, h0, zero_mul]

lemma sys_exists {I : Ideal R} [HenselianRing R I] {p N M : ℕ} (hp : 2 ≤ p) (hN : 1 ≤ N)
    (hM : M = p * N * (p * N)) {u v : R}
    (hv : v ∈ I) : ∃ a b : R, a ∈ I ∧ Sys p N M u v a b := by
  have hpN : 2 ≤ p * N := by nlinarith
  have hM4 : 4 ≤ M := by rw [hM]; nlinarith
  set G : R[X] := (C u ^ p - X ^ (p - 1) * C u) ^ N with hG
  set H : R[X] := (C v ^ p - G ^ (p - 1) * C v) ^ N with hH
  have dG : G.natDegree ≤ N * (p - 1) := by
    refine natDegree_pow_le_of_le _ ?_
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [← C_pow, natDegree_C]; omega
    · refine (natDegree_mul_C_le _ _).trans (natDegree_X_pow_le _)
  have dH : H.natDegree ≤ N * ((p - 1) * (N * (p - 1))) := by
    refine natDegree_pow_le_of_le _ ?_
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [← C_pow, natDegree_C]; omega
    · exact (natDegree_mul_C_le _ _).trans (natDegree_pow_le_of_le _ dG)
  have dlt : N * ((p - 1) * (N * (p - 1))) < M := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [hM]; simp only [Nat.add_sub_cancel]; nlinarith [Nat.mul_le_mul hN hN, Nat.zero_le (q*(N*N))]
  have hmon : (X ^ M + (X - H) : R[X]).Monic := by
    refine monic_X_pow_add ?_
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt degree_X_le ?_
      exact_mod_cast (by omega : 1 < M)
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      exact_mod_cast lt_of_le_of_lt dH dlt
  have hv0 : Ideal.Quotient.mk I v = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hv
  have mapH : H.map (Ideal.Quotient.mk I) = 0 := by
    simp [hH, hv0, show p ≠ 0 by omega, show N ≠ 0 by omega]
  obtain ⟨a, ha, ha0⟩ := HenselianRing.is_henselian (I := I) _ hmon 0 (by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_map_apply]
    simp [mapH, show M ≠ 0 by omega]) (by
    rw [← eval_map_apply, ← derivative_map]
    simp [mapH, derivative_X_pow, show M - 1 ≠ 0 by omega])
  refine ⟨a, (u ^ p - a ^ (p - 1) * u) ^ N, by simpa using ha0, rfl, ?_⟩
  have := ha
  simp only [IsRoot.def, hH, hG, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at this
  linear_combination this

end ring

section series
variable {k : Type} [Field k]

lemma mem_max_iff (f : A k) : f ∈ maximalIdeal (A k) ↔ MvPowerSeries.constantCoeff f = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

lemma X_mem (i : Fin 2) : (MvPowerSeries.X i : A k) ∈ maximalIdeal (A k) := by
  rw [mem_max_iff]; simp

lemma decomp (f : A k) (hf : f ∈ maximalIdeal (A k)) :
    ∃ g h : A k, f = MvPowerSeries.X 0 * g + MvPowerSeries.X 1 * h := by
  classical
  rw [mem_max_iff] at hf
  let g0 : A k := fun m => if m 0 = 0 then MvPowerSeries.coeff m f else 0
  have cg : ∀ m, MvPowerSeries.coeff m g0 = if m 0 = 0 then MvPowerSeries.coeff m f else 0 := fun m => rfl
  obtain ⟨g, hg⟩ : (MvPowerSeries.X 0 : A k) ∣ f - g0 := by
    rw [MvPowerSeries.X_dvd_iff]
    intro m hm
    rw [map_sub, cg, if_pos hm, sub_self]
  obtain ⟨h, hh⟩ : (MvPowerSeries.X 1 : A k) ∣ g0 := by
    rw [MvPowerSeries.X_dvd_iff]
    intro m hm
    rw [cg]
    split_ifs with h0
    · have : m = 0 := by ext i; fin_cases i <;> simp [h0, hm]
      rw [this, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    · rfl
  exact ⟨g, h, by rw [← hg, ← hh]; ring⟩

lemma max_eq : maximalIdeal (A k) = Ideal.span (Set.range MvPowerSeries.X) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨g, h, rfl⟩ := decomp f hf
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩))
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact X_mem i

instance : IsAdicComplete (maximalIdeal (A k)) (A k) := by
  rw [max_eq]; infer_instance

lemma max_fg : (maximalIdeal (A k)).FG := by
  rw [max_eq]; exact Submodule.fg_span (Set.finite_range _)

lemma eq_zero_of_mem_pow {f : A k} (h : ∀ n, f ∈ maximalIdeal (A k) ^ n) : f = 0 := by
  refine IsHausdorff.haus (I := maximalIdeal (A k)) inferInstance f fun n => ?_
  rw [SModEq.zero]; simpa using h n

/-- the substitution data `X + i c` -/
noncomputable def w (c : Fin 2 → A k) (i : ℕ) : Fin 2 → A k := fun j => MvPowerSeries.X j + (i : A k) * c j

lemma w_subst {c : Fin 2 → A k} (hc : ∀ j, c j ∈ maximalIdeal (A k)) (i : ℕ) :
    MvPowerSeries.HasSubst (w c i) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro j
  rw [← mem_max_iff]
  exact Ideal.add_mem _ (X_mem j) (Ideal.mul_mem_left _ _ (hc j))

noncomputable def s {c : Fin 2 → A k} (hc : ∀ j, c j ∈ maximalIdeal (A k)) : A k →ₐ[k] A k :=
  MvPowerSeries.substAlgHom (w_subst hc 1)

lemma s_X {c : Fin 2 → A k} (hc : ∀ j, c j ∈ maximalIdeal (A k)) (j : Fin 2) :
    s hc (MvPowerSeries.X j) = MvPowerSeries.X j + c j := by
  rw [s, MvPowerSeries.substAlgHom_X]; simp [w]

lemma s_pow {c : Fin 2 → A k} (hc : ∀ j, c j ∈ maximalIdeal (A k)) (hinv : ∀ j, s hc (c j) = c j)
    (i : ℕ) (f : A k) : (s hc ^ i) f = MvPowerSeries.subst (w c i) f := by
  induction i generalizing f with
  | zero =>
    have : w c 0 = MvPowerSeries.X := by ext1 j; simp [w]
    rw [this, MvPowerSeries.subst_self]; simp
  | succ i ih =>
    rw [pow_succ', AlgHom.mul_apply, ih]
    have h1 : ∀ g, s hc g = MvPowerSeries.subst (w c 1) g := fun g => by
      rw [s, MvPowerSeries.coe_substAlgHom]
    rw [h1, MvPowerSeries.subst_comp_subst_apply (w_subst hc i) (w_subst hc 1)]
    congr 1
    ext1 j
    rw [← h1, w, map_add, map_mul, map_natCast, hinv, s_X, w]
    push_cast; ring

lemma s_mem {c : Fin 2 → A k} (hc : ∀ j, c j ∈ maximalIdeal (A k)) {f : A k}
    (hf : f ∈ maximalIdeal (A k)) : s hc f ∈ maximalIdeal (A k) := by
  obtain ⟨g, h, rfl⟩ := decomp f hf
  rw [map_add, map_mul, map_mul, s_X, s_X]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.add_mem _ (X_mem _) (hc _)))
    (Ideal.mul_mem_right _ _ (Ideal.add_mem _ (X_mem _) (hc _)))

lemma s_sub_mem {c : Fin 2 → A k} (hc : ∀ j, c j ∈ maximalIdeal (A k)) {I : Ideal (A k)}
    (hI : ∀ j, c j ∈ I) {m : ℕ} (hm : maximalIdeal (A k) ^ m ≤ I) (f : A k) : s hc f - f ∈ I := by
  have key : ∀ n, ∀ f : A k, s hc f - f ∈ I ⊔ maximalIdeal (A k) ^ n := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      obtain ⟨g, h, e⟩ := decomp (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) (by
        rw [mem_max_iff]; simp)
      have e' : f = algebraMap k (A k) (MvPowerSeries.constantCoeff f) +
          (MvPowerSeries.X 0 * g + MvPowerSeries.X 1 * h) := by
        rw [← e]; simp [MvPowerSeries.algebraMap_apply]
      have st : ∀ (j : Fin 2) (g : A k), MvPowerSeries.X j * (s hc g - g) ∈
          I ⊔ maximalIdeal (A k) ^ (n + 1) := by
        intro j g
        obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (ih g)
        rw [← hxy, mul_add]
        refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hx)) (Ideal.mem_sup_right ?_)
        rw [pow_succ']; exact Ideal.mul_mem_mul (X_mem j) hy
      have : s hc f - f = (c 0 * s hc g + c 1 * s hc h) +
          (MvPowerSeries.X 0 * (s hc g - g) + MvPowerSeries.X 1 * (s hc h - h)) := by
        conv_lhs => rw [e']
        rw [map_add, AlgHom.commutes, map_add, map_mul, map_mul, s_X, s_X]; ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hI 0))
        (Ideal.mul_mem_right _ _ (hI 1)))) (Ideal.add_mem _ (st 0 g) (st 1 h))
  have := key m f
  rwa [sup_eq_left.2 hm] at this

lemma exists_sigma (p : ℕ) [hp : Fact p.Prime] [CharP k p] (N : ℕ) (hN : 1 ≤ N) :
    ∃ σ : A k ≃ₐ[k] A k, IsWildAtOrigin p σ ∧ fixedIdeal σ ≤ maximalIdeal (A k) ^ N := by
  have hp2 := hp.out.two_le
  have : CharP (A k) p := charP_of_injective_algebraMap (algebraMap k (A k)).injective p
  set u : A k := MvPowerSeries.X 0
  set v : A k := MvPowerSeries.X 1
  have hu : u ∈ maximalIdeal (A k) := X_mem 0
  have hv : v ∈ maximalIdeal (A k) := X_mem 1
  obtain ⟨a, b, ha, hs⟩ := sys_exists (I := maximalIdeal (A k)) (u := u) hp2 hN rfl hv
  have hM : 2 ≤ p * N * (p * N) := by
    have h2 : 2 * 1 ≤ p * N := Nat.mul_le_mul hp2 hN
    nlinarith
  have hbN : b ∈ maximalIdeal (A k) ^ N := by
    rw [hs.1]
    exact Ideal.pow_mem_pow (Ideal.sub_mem _ (Ideal.pow_mem_of_mem _ hu _ (by omega))
      (Ideal.mul_mem_left _ _ hu)) _
  have hb : b ∈ maximalIdeal (A k) := Ideal.pow_le_self (by omega) hbN
  have haN : a ∈ maximalIdeal (A k) ^ N := by
    have h1 : a + a ^ (p * N * (p * N)) ∈ maximalIdeal (A k) ^ N := by
      rw [hs.2]
      exact Ideal.pow_mem_pow (Ideal.sub_mem _ (Ideal.pow_mem_of_mem _ hv _ (by omega))
        (Ideal.mul_mem_left _ _ hv)) _
    refine (Ideal.add_mem_iff_left _ ?_).1 h1
    exact Ideal.pow_le_pow_right (by
      have h2 : 1 * 1 ≤ p * N := Nat.mul_le_mul (by omega) hN
      have h3 : 1 * N ≤ p * N := Nat.mul_le_mul_right _ (by omega)
      nlinarith) (Ideal.pow_mem_pow ha _)
  let c : Fin 2 → A k := ![a, b]
  have hc : ∀ j, c j ∈ maximalIdeal (A k) := by intro j; fin_cases j <;> simpa [c]
  have su : s hc u = u + a := s_X hc 0
  have sv : s hc v = v + b := s_X hc 1
  have inv : a = s hc a ∧ b = s hc b := by
    refine sys_unique (p := p) (N := N) hM (u := u + a) (v := v + b) (Ideal.add_mem _ hu ha) ha
      (s_mem hc ha) ?_ ?_
    · have art : ∀ x y : A k, (x + y) ^ p - y ^ (p - 1) * (x + y) = x ^ p - y ^ (p - 1) * x := by
        intro x y
        rw [add_pow_char]
        have : y ^ p = y ^ (p - 1) * y := by rw [← pow_succ]; congr 1; omega
        rw [this]; ring
      exact ⟨by rw [art]; exact hs.1, by rw [art]; exact hs.2⟩
    · rw [← su, ← sv]
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [hs.1]
        simp
      · have := congrArg (s hc) hs.2
        simpa using this
  have hinv : ∀ j, s hc (c j) = c j := by
    intro j; fin_cases j
    · exact inv.1.symm
    · exact inv.2.symm
  have hsp : s hc ^ p = 1 := by
    ext1 f
    rw [s_pow hc hinv]
    have : w c p = MvPowerSeries.X := by ext1 j; simp [w]
    rw [this, MvPowerSeries.subst_self]; simp
  let σ : A k ≃ₐ[k] A k := AlgEquiv.ofAlgHom (s hc) (s hc ^ (p - 1))
    (by
      change s hc * s hc ^ (p - 1) = 1
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hsp])
    (by
      change s hc ^ (p - 1) * s hc = 1
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hsp])
  have σs : ∀ f, σ f = s hc f := fun f => rfl
  have σpow : ∀ (i : ℕ) f, (σ ^ i) f = (s hc ^ i) f := by
    intro i
    induction i with
    | zero => intro f; simp
    | succ i ih => intro f; rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgHom.mul_apply, ih, σs]
  have hσp : σ ^ p = 1 := by ext1 f; rw [σpow, hsp]; simp
  have hσ1 : σ ≠ 1 := by
    intro h
    have e1 : σ u = u := by rw [h]; rfl
    have e2 : σ v = v := by rw [h]; rfl
    rw [σs, su] at e1
    rw [σs, sv] at e2
    have a0 : a = 0 := by simpa using e1
    have b0 : b = 0 := by simpa using e2
    have h1 := hs.2
    have hv0 : v ≠ 0 := by
      intro h0
      have := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)) h0
      simp [v, MvPowerSeries.coeff_X] at this
    rw [a0, b0, zero_pow (by omega : p * N * (p * N) ≠ 0), zero_pow (by omega : p - 1 ≠ 0), zero_mul,
      sub_zero, add_zero] at h1
    exact pow_ne_zero _ (pow_ne_zero _ hv0) h1.symm
  have hord : orderOf σ = p := orderOf_eq_prime hσp hσ1
  have hab : ∀ j, c j ∈ Ideal.span {a, b} := by
    intro j; fin_cases j
    · exact Ideal.subset_span (by simp [c])
    · exact Ideal.subset_span (by simp [c])
  have hale : Ideal.span {a, b} ≤ maximalIdeal (A k) ^ N := by
    rw [Ideal.span_le]; rintro x (rfl | rfl)
    · exact haN
    · exact hbN
  have haI : a ∈ Ideal.span {a, b} := hab 0
  have hbI : b ∈ Ideal.span {a, b} := hab 1
  have hrad : (Ideal.span {a, b}).radical = maximalIdeal (A k) := by
    apply le_antisymm
    · refine (Ideal.radical_mono (hale.trans (Ideal.pow_le_self (by omega)))).trans ?_
      rw [(maximalIdeal.isMaximal (A k)).isPrime.radical]
    · have red : ∀ x y z : A k, y ∈ Ideal.span {a, b} → (x ^ p - y ^ (p - 1) * x) ^ N = z →
          z ∈ Ideal.span {a, b} → x ∈ (Ideal.span {a, b}).radical := by
        intro x y z hy hz hz'
        have h1 : x ^ p - y ^ (p - 1) * x ∈ (Ideal.span {a, b}).radical := ⟨N, by rw [hz]; exact hz'⟩
        have h2 : x ^ p ∈ (Ideal.span {a, b}).radical := by
          have h3 : y ^ (p - 1) * x ∈ (Ideal.span {a, b}).radical :=
            Ideal.le_radical (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hy _ (by omega)))
          simpa using Ideal.add_mem _ h1 h3
        exact (Ideal.radical_isRadical _) ⟨p, h2⟩
      rw [max_eq, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact red _ a b haI hs.1.symm hbI
      · exact red _ b _ hbI hs.2.symm (Ideal.add_mem _ haI (Ideal.pow_mem_of_mem _ haI _ (by omega)))
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad.ge max_fg
  have hI : fixedIdeal σ = Ideal.span {a, b} := by
    apply le_antisymm
    · rw [fixedIdeal, Ideal.span_le]
      rintro x ⟨g, hg, f, rfl⟩
      have hfin : IsOfFinOrder σ := isOfFinOrder_iff_pow_eq_one.2 ⟨p, by omega, hσp⟩
      obtain ⟨i, rfl⟩ := (hfin.mem_powers_iff_mem_zpowers.2 hg)
      show (σ ^ i) f - f ∈ Ideal.span {a, b}
      induction i generalizing f with
      | zero => simp
      | succ i ih =>
        have : (σ ^ (i + 1)) f - f = ((σ ^ i) (s hc f) - s hc f) + (s hc f - f) := by
          rw [pow_succ, AlgEquiv.mul_apply, σs]; ring
        rw [this]
        exact Ideal.add_mem _ (ih _ (pow_mem (Subgroup.mem_zpowers σ) i)) (s_sub_mem hc hab hm f)
    · rw [Ideal.span_le]; rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨σ, Subgroup.mem_zpowers σ, u, by rw [σs, su]; ring⟩
      · exact Ideal.subset_span ⟨σ, Subgroup.mem_zpowers σ, v, by rw [σs, sv]; ring⟩
  exact ⟨σ, ⟨hord, by rw [hI, hrad]⟩, by rw [hI]; exact hale⟩

lemma equiv_mem (φ : A k ≃ₐ[k] A k) {f : A k} (hf : f ∈ maximalIdeal (A k)) : φ f ∈ maximalIdeal (A k) := by
  rw [mem_maximalIdeal, mem_nonunits_iff] at hf ⊢
  rwa [MulEquiv.isUnit_map]

lemma conj_le {σ τ : A k ≃ₐ[k] A k} (h : IsConj σ τ) {n : ℕ}
    (hσ : fixedIdeal σ ≤ maximalIdeal (A k) ^ n) : fixedIdeal τ ≤ maximalIdeal (A k) ^ n := by
  obtain ⟨φ, rfl⟩ := isConj_iff.1 h
  rw [fixedIdeal, Ideal.span_le]
  rintro x ⟨g, hg, f, rfl⟩
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  have h1 : (σ ^ i) (φ⁻¹ f) - φ⁻¹ f ∈ maximalIdeal (A k) ^ n :=
    hσ (Ideal.subset_span ⟨σ ^ i, Subgroup.zpow_mem_zpowers σ i, _, rfl⟩)
  have h2 : ((φ * σ * φ⁻¹) ^ i) f - f = φ ((σ ^ i) (φ⁻¹ f) - φ⁻¹ f) := by
    rw [conj_zpow, map_sub, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply φ φ⁻¹ f]
    simp
  show ((φ * σ * φ⁻¹) ^ i) f - f ∈ _
  rw [h2]
  have h3 : (maximalIdeal (A k) ^ n).map (φ : A k →+* A k) ≤ maximalIdeal (A k) ^ n := by
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ n
    rw [Ideal.map_le_iff_le_comap]
    intro y hy; exact equiv_mem φ hy
  exact h3 (Ideal.mem_map_of_mem (φ : A k →+* A k) h1)

lemma bounded {σ : A k ≃ₐ[k] A k} (h : σ ≠ 1) : ∃ n, ¬ fixedIdeal σ ≤ maximalIdeal (A k) ^ n := by
  by_contra! hn
  apply h
  ext1 f
  have := eq_zero_of_mem_pow (f := σ f - f) fun n =>
    hn n (Ideal.subset_span ⟨σ, Subgroup.mem_zpowers σ, f, rfl⟩)
  simpa using sub_eq_zero.1 this

lemma infinite_classes (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    {c : ConjClasses (A k ≃ₐ[k] A k) | ∃ σ, IsWildAtOrigin p σ ∧ ConjClasses.mk σ = c}.Infinite := by
  intro hfin
  have h1 : ∀ c ∈ {c : ConjClasses (A k ≃ₐ[k] A k) | ∃ σ, IsWildAtOrigin p σ ∧ ConjClasses.mk σ = c},
      ∃ n, ∀ τ, ConjClasses.mk τ = c → ¬ fixedIdeal τ ≤ maximalIdeal (A k) ^ n := by
    rintro _ ⟨σ, hσ, rfl⟩
    have : σ ≠ 1 := by
      rintro rfl
      have := hσ.1
      rw [orderOf_one] at this
      exact hp.out.one_lt.ne this
    obtain ⟨n, hn⟩ := bounded this
    exact ⟨n, fun τ hτ h => hn (conj_le (ConjClasses.mk_eq_mk_iff_isConj.1 hτ) h)⟩
  choose! n hn using h1
  obtain ⟨M, hM⟩ := (hfin.image n).bddAbove
  obtain ⟨σ, hσ, hle⟩ := exists_sigma (k := k) p (M + 1) (by omega)
  have hmem : ConjClasses.mk σ ∈
      {c : ConjClasses (A k ≃ₐ[k] A k) | ∃ σ, IsWildAtOrigin p σ ∧ ConjClasses.mk σ = c} := ⟨σ, hσ, rfl⟩
  have := hM ⟨_, hmem, rfl⟩
  exact hn _ hmem σ rfl (hle.trans (Ideal.pow_le_pow_right (by omega)))

end series
end WildAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08090_c2.main := by
  intro p _ k _ _
  refine ⟨fun N => ?_, WildAux.infinite_classes p⟩
  obtain ⟨σ, h1, h2⟩ := WildAux.exists_sigma (k := k) p (N + 1) (by omega)
  exact ⟨σ, h1, h2.trans (Ideal.pow_le_pow_right (by omega))⟩

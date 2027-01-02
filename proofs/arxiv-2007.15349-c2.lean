import OMAStatements.S_arxiv_2007_15349_c2
import Mathlib

/-!
Proof for the constant term and for small rank. The constant terms of the signed polynomials invert the zeta function, so they are
Möbius values, whose sign is found from Weisner's theorem. In rank 3 the linear coefficient is counted by cover relations.
-/

namespace InvKL

open OMA.S_arxiv_2007_15349_c2 Polynomial Finset

abbrev mob {L : Type} [Lattice L] [LocallyFiniteOrder L] [DecidableEq L] (x y : L) : ℤ := IncidenceAlgebra.mu ℤ x y

section Rank
variable {L : Type} [Lattice L] [BoundedOrder L] [GradeMinOrder ℕ L]

lemma cov_grade {y z : L} (h : y ⋖ z) : grade ℕ z = grade ℕ y + 1 := (Nat.covBy_iff_add_one_eq.1 (h.grade ℕ)).symm
lemma cov_iff {y z : L} : y ⋖ z ↔ y ≤ z ∧ grade ℕ z = grade ℕ y + 1 := by
  refine ⟨fun h => ⟨h.le, cov_grade h⟩, fun h => covBy_iff_lt_covBy_grade.2 ⟨?_, Nat.covBy_iff_add_one_eq.2 h.2.symm⟩⟩
  refine lt_of_le_of_ne h.1 fun e => ?_
  have := h.2
  rw [e] at this; omega
lemma grade_zero : grade ℕ (⊥ : L) = 0 := grade_bot
lemma grade_lt {y z : L} (h : y < z) : grade ℕ y < grade ℕ z := grade_strictMono h
lemma grade_le' {y z : L} (h : y ≤ z) : grade ℕ y ≤ grade ℕ z := grade_mono h
lemma eq_of_grade {y z : L} (h : y ≤ z) (h' : grade ℕ z ≤ grade ℕ y) : y = z := by
  by_contra hne
  have := grade_lt (lt_of_le_of_ne h hne); omega
lemma atom_iff {p : L} : IsAtom p ↔ grade ℕ p = 1 := by
  rw [← bot_covBy_iff, cov_iff, grade_zero]; simp
lemma coatom_iff {p : L} {n : ℕ} (hn : grade ℕ (⊤ : L) = n + 1) : IsCoatom p ↔ grade ℕ p = n := by
  rw [← covBy_top_iff, cov_iff, hn]; simp [eq_comm]
lemma bot_iff {p : L} : p = ⊥ ↔ grade ℕ p = 0 :=
  ⟨fun h => h ▸ grade_zero, fun h => (eq_of_grade bot_le (by omega)).symm⟩
end Rank

section Moebius
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] [LocallyFiniteOrder L] [DecidableEq L] [GradeMinOrder ℕ L]

lemma weisner {x a : L} (hxa : x < a) : ∀ w, a ≤ w → ∑ y ∈ (Icc x w).filter (fun y => y ⊔ a = w), mob x y = 0 := by
  intro w
  induction w using WellFoundedLT.induction with
  | ind w ih =>
    intro haw
    have h1 : ∑ y ∈ Icc x w, mob x y = 0 := by
      rw [IncidenceAlgebra.sum_Icc_mu_right, if_neg (hxa.trans_le haw).ne]
    rw [← sum_fiberwise_of_maps_to (s := Icc x w) (t := Icc a w) (g := fun y => y ⊔ a)
      (fun y hy => mem_Icc.2 ⟨le_sup_right, sup_le (mem_Icc.1 hy).2 haw⟩)] at h1
    rw [sum_eq_single_of_mem w (mem_Icc.2 ⟨haw, le_rfl⟩)] at h1
    · exact h1
    · intro v hv hvw
      obtain ⟨hv1, hv2⟩ := mem_Icc.1 hv
      rw [← ih v (lt_of_le_of_ne hv2 hvw) hv1]
      refine sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨⟨h, h' ▸ le_sup_left⟩, h'⟩
      · rintro ⟨⟨h, h''⟩, h'⟩; exact ⟨⟨h, h''.trans hv2⟩, h'⟩

variable [IsAtomistic L] [IsUpperModularLattice L]

lemma cov_sup {x a y : L} (h : x ⋖ a) (hx : x ≤ y) (ha : ¬ a ≤ y) : y ⋖ y ⊔ a := by
  rw [sup_comm]
  refine IsUpperModularLattice.covBy_sup_of_inf_covBy ?_
  rcases h.eq_or_eq (le_inf h.le hx) inf_le_left with e | e
  · rw [e]; exact h
  · exact absurd (inf_eq_left.1 e) ha

lemma cov_atom {p y : L} (hp : IsAtom p) (h : ¬ p ≤ y) : y ⋖ y ⊔ p := cov_sup hp.bot_covBy bot_le h

/-- A relative complement of a cover of `x` in `[x, z]`. -/
lemma exists_compl {x a z : L} (h : x ⋖ a) (haz : a ≤ z) : ∃ y, x ≤ y ∧ y ⊔ a = z ∧ ¬ a ≤ y := by
  classical
  obtain ⟨y, hy, hmax⟩ := (univ.filter fun y => x ≤ y ∧ y ≤ z ∧ ¬ a ≤ y).exists_maximal
    ⟨x, by simpa using ⟨h.le.trans haz, h.lt.not_ge⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hy hmax
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨y, h1, le_antisymm (sup_le h2 haz) ?_, h3⟩
  refine le_iff_atom_le_imp.2 fun p hp hpz => ?_
  by_contra hpy
  have hpy' : ¬ p ≤ y := fun h => hpy (h.trans le_sup_left)
  have c := cov_atom hp hpy'
  have hay : a ≤ y ⊔ p := by
    by_contra hcon
    have := hmax ⟨h1.trans le_sup_left, sup_le h2 hpz, hcon⟩ c.le
    exact c.lt.not_ge this
  have e : y ⊔ a = y ⊔ p := by
    rcases c.eq_or_eq (le_sup_left : y ≤ y ⊔ a) (sup_le le_sup_left hay) with e | e
    · exact absurd (sup_eq_left.1 e) h3
    · exact e
  exact hpy (e ▸ le_sup_right)

lemma mu_sign (x : L) : ∀ z, x ≤ z → 0 < (-1 : ℤ) ^ rk x z * mob x z := by
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro hxz
    rcases hxz.eq_or_lt with rfl | hlt
    · simp [rk]
    have : IsStronglyAtomic L := Lattice.isStronglyAtomic
    obtain ⟨a, hxa, haz⟩ := exists_covBy_le_of_lt hlt
    have hw := weisner hxa.lt z haz
    set F := (Icc x z).filter (fun y => y ⊔ a = z) with hF
    have hzF : z ∈ F := by simp [hF, hxz, haz]
    rw [← add_sum_erase F _ hzF] at hw
    have hmem : ∀ y ∈ F.erase z, x ≤ y ∧ y < z ∧ rk x z = rk x y + 1 := by
      intro y hy
      obtain ⟨hyz, hy⟩ := mem_erase.1 hy
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      obtain ⟨hy3, hy4⟩ := mem_Icc.1 hy1
      have hay : ¬ a ≤ y := fun h => hyz (by rw [← hy2, sup_eq_left.2 h])
      have c := cov_sup hxa hy3 hay
      rw [hy2] at c
      have g1 := cov_grade c
      have g2 := grade_le' hy3
      exact ⟨hy3, c.lt, by unfold rk; omega⟩
    have e : (-1 : ℤ) ^ rk x z * mob x z = ∑ y ∈ F.erase z, (-1 : ℤ) ^ rk x y * mob x y := by
      have : mob x z = -∑ y ∈ F.erase z, mob x y := by linarith
      rw [this, mul_neg, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun y hy => ?_
      rw [(hmem y hy).2.2, pow_succ]; ring
    rw [e]
    obtain ⟨y, hy1, hy2, hy3⟩ := exists_compl hxa haz
    refine sum_pos (fun y hy => ih y (hmem y hy).2.1 (hmem y hy).1) ⟨y, mem_erase.2 ⟨?_, ?_⟩⟩
    · rintro rfl; exact hy3 haz
    · simp [hF, hy1, hy2, hy2 ▸ (le_sup_left : y ≤ y ⊔ a)]
end Moebius

section Coeff
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] [LocallyFiniteOrder L] [DecidableEq L] [GradeMinOrder ℕ L]

lemma neg_one_pow_C (n : ℕ) : ((-1 : ℤ[X]) ^ n) = C ((-1 : ℤ) ^ n) := by simp

lemma rc0 {y z : L} (h : y ≤ z) : (revChar y z).coeff 0 = 1 := by
  rw [revChar, finsetSum_coeff, sum_eq_single_of_mem y (mem_Icc.2 ⟨le_rfl, h⟩)]
  · simp [rk]
  · intro u hu huy
    have := grade_lt (lt_of_le_of_ne (mem_Icc.1 hu).1 huy.symm)
    rw [coeff_C_mul, coeff_X_pow, if_neg (by unfold rk; omega), mul_zero]

open Classical in
lemma rc1 (y : L) : (revChar y ⊤).coeff 1 = -∑ u : L, if y ⋖ u then 1 else 0 := by
  rw [revChar, finsetSum_coeff, ← sum_neg_distrib]
  refine sum_subset_zero_on_sdiff (subset_univ _) (fun u hu => ?_) fun u hu => ?_
  · have : ¬ y ⋖ u := fun h => (mem_sdiff.1 hu).2 (mem_Icc.2 ⟨h.le, le_top⟩)
    simp [this]
  · have hyu := (mem_Icc.1 hu).1
    have hg := grade_le' hyu
    rw [coeff_C_mul, coeff_X_pow]
    by_cases h : y ⋖ u
    · have := cov_grade h
      rw [if_pos (by unfold rk; omega), if_pos h, mul_one, IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne h.ne]
      have : Ico y u = {y} := by
        ext v; simp only [mem_Ico, mem_singleton]
        refine ⟨fun hv => ?_, fun hv => by rw [hv]; exact ⟨le_rfl, h.lt⟩⟩
        by_contra hne
        exact h.2 (lt_of_le_of_ne hv.1 (Ne.symm hne)) hv.2
      rw [this]; simp
    · have : ¬ 1 = rk y u := fun e => h (cov_iff.2 ⟨hyu, by unfold rk at e; omega⟩)
      simp [this, h]

variable {Q : L → L → ℤ[X]}

lemma coeff_zero_eq (hQ : IsInverseKL Q) (x : L) : ∀ z, x ≤ z → (-1 : ℤ) ^ rk x z * (Q x z).coeff 0 = mob x z := by
  have key : ∀ z, x ≤ z → ∑ y ∈ Icc x z, (-1 : ℤ) ^ rk x y * (Q x y).coeff 0 = if x = z then 1 else 0 := by
    intro z hz
    have h := congrArg (fun p => coeff p 0) (hQ.kernel x z hz)
    simp only [finsetSum_coeff, neg_one_pow_C, mul_assoc, coeff_C_mul] at h
    simp only [mul_coeff_zero, coeff_reflect] at h
    rw [sum_congr rfl fun y hy => by rw [rc0 (mem_Icc.1 hy).2, mul_one]] at h
    rw [← h]
    split_ifs with e
    · subst e; simp [rk, hQ.diag]
    · have hd := hQ.deg x z (lt_of_le_of_ne hz e)
      rw [revAt_le (Nat.zero_le _), Nat.sub_zero, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro hz
    have h1 := key z hz
    have h2 := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) x z
    rw [← h2] at h1
    rw [← sum_erase_add _ _ (mem_Icc.2 ⟨hz, le_rfl⟩), ← sum_erase_add (Icc x z) _ (mem_Icc.2 ⟨hz, le_rfl⟩)] at h1
    rw [sum_congr rfl fun y hy => ih y (lt_of_le_of_ne (mem_Icc.1 (mem_of_mem_erase hy)).2 (ne_of_mem_erase hy))
      (mem_Icc.1 (mem_of_mem_erase hy)).1] at h1
    linarith

lemma natDeg (hQ : IsInverseKL Q) (y : L) : 2 * (Q ⊥ y).natDegree ≤ grade ℕ y - 1 := by
  rcases (bot_le : ⊥ ≤ y).eq_or_lt with rfl | h
  · simp [hQ.diag]
  · have := hQ.deg _ _ h
    unfold rk at this; rw [grade_zero] at this; omega

open Classical in
/-- The linear coefficient in rank 3. -/
lemma coeff_one (hQ : IsInverseKL Q) (h3 : grade ℕ (⊤ : L) = 3) : (Q ⊥ ⊤).coeff 1 =
    ((univ.filter fun h : L => grade ℕ h = 2).card : ℤ) - (univ.filter fun h : L => grade ℕ h = 1).card := by
  have rk0 : ∀ y : L, rk ⊥ y = grade ℕ y := fun y => by unfold rk; rw [grade_zero, Nat.sub_zero]
  have top_iff : ∀ u : L, grade ℕ u = 3 ↔ u = ⊤ := fun u =>
    ⟨fun h => eq_of_grade le_top (by omega), fun h => h ▸ h3⟩
  have gle : ∀ u : L, grade ℕ u ≤ 3 := fun u => h3 ▸ grade_le' le_top
  have h := congrArg (fun p => coeff p 1) (hQ.kernel ⊥ ⊤ bot_le)
  have hd := natDeg hQ (⊤ : L)
  simp only [finsetSum_coeff, neg_one_pow_C, mul_assoc, coeff_C_mul] at h
  simp only [mul_coeff_one, coeff_reflect] at h
  rw [rk0, h3, revAt_le (by norm_num), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero] at h
  have huniv : Icc (⊥ : L) ⊤ = univ := by ext; simp
  rw [huniv] at h
  have e1 : ∀ y : L, (-1 : ℤ) ^ rk ⊥ y * ((Q ⊥ y).coeff 0 * (revChar y ⊤).coeff 1 + (Q ⊥ y).coeff 1 * (revChar y ⊤).coeff 0) =
      -(∑ u : L, if y ⋖ u then mob ⊥ y else 0) + if y = ⊤ then -(Q ⊥ ⊤).coeff 1 else 0 := by
    intro y
    rw [rc0 le_top, mul_one, mul_add, ← mul_assoc, coeff_zero_eq hQ ⊥ y bot_le, rc1, mul_neg, mul_sum]
    congr 1
    · congr 1; exact sum_congr rfl fun u _ => by split_ifs <;> simp
    · split_ifs with hy
      · subst hy; rw [rk0, h3]; norm_num
      · have := natDeg hQ y
        have h4 : grade ℕ y ≠ 3 := fun e => hy ((top_iff y).1 e)
        have := gle y
        rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [sum_congr rfl fun y _ => e1 y, sum_add_distrib, sum_neg_distrib, sum_comm] at h
  simp only [sum_ite_eq', mem_univ, if_true] at h
  have e2 : ∀ u : L, (∑ y : L, if y ⋖ u then mob ⊥ y else 0) = (if grade ℕ u = 1 then 1 else 0) +
      (if grade ℕ u = 2 then (-1 - mob ⊥ u) else 0) + if u = ⊤ then ∑ y : L, (if grade ℕ y = 2 then mob ⊥ y else 0) else 0 := by
    intro u
    have hu := gle u
    have cases : grade ℕ u = 0 ∨ grade ℕ u = 1 ∨ grade ℕ u = 2 ∨ grade ℕ u = 3 := by omega
    rcases cases with hu | hu | hu | hu
    · have hne : u ≠ ⊤ := fun e => by rw [e, h3] at hu; omega
      rw [sum_eq_zero fun y _ => if_neg fun c => by have := cov_grade c; omega]
      simp [hu, hne]
    · have hne : u ≠ ⊤ := fun e => by rw [e, h3] at hu; omega
      rw [sum_eq_single (⊥ : L)]
      · simp [hu, hne, atom_iff]
      · intro y _ hy
        refine if_neg fun c => hy (bot_iff.2 ?_)
        have := cov_grade c; omega
      · simp
    · have hne : u ≠ ⊤ := fun e => by rw [e, h3] at hu; omega
      have hb : (⊥ : L) ≠ u := fun e => by rw [← e, grade_zero] at hu; omega
      have s := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) (⊥ : L) u
      rw [if_neg hb] at s
      have s' : ∑ y ∈ Icc (⊥ : L) u, mob ⊥ y = ∑ y : L, ((if y = ⊥ then 1 else 0) + (if y ⋖ u then mob ⊥ y else 0) +
          if y = u then mob ⊥ u else 0) := by
        refine sum_subset_zero_on_sdiff (subset_univ _) (fun y hy => ?_) fun y hy => ?_
        · have hyu : ¬ y ≤ u := fun h => (mem_sdiff.1 hy).2 (mem_Icc.2 ⟨bot_le, h⟩)
          have a1 : y ≠ ⊥ := fun e => hyu (e ▸ bot_le)
          have a2 : ¬ y ⋖ u := fun e => hyu e.le
          have a3 : y ≠ u := fun e => hyu e.le
          simp [a1, a2, a3]
        · have hyu := (mem_Icc.1 hy).2
          have g := grade_le' hyu
          by_cases a1 : y = ⊥
          · have a2 : ¬ (⊥ : L) ⋖ u := fun c => by have := cov_grade c; rw [grade_zero] at this; omega
            subst a1
            rw [if_pos rfl, if_neg a2, if_neg hb]; simp
          · by_cases a3 : y = u
            · subst a3; simp [a1]
            · have a2 : y ⋖ u := cov_iff.2 ⟨hyu, by
                have := grade_lt (lt_of_le_of_ne hyu a3)
                have : grade ℕ y ≠ 0 := fun e => a1 (bot_iff.2 e)
                omega⟩
              simp [a1, a2, a3]
      rw [s', sum_add_distrib, sum_add_distrib] at s
      simp only [sum_ite_eq', mem_univ, if_true] at s
      simp only [hu, hne, if_true, if_false]
      norm_num
      linarith
    · have ht := (top_iff u).1 hu
      subst ht
      simp only [hu, if_true]
      norm_num
      refine sum_congr rfl fun y _ => ?_
      have : y ⋖ ⊤ ↔ grade ℕ y = 2 := by rw [covBy_top_iff]; exact coatom_iff h3
      simp only [← covBy_top_iff, this]
  rw [sum_congr rfl fun u _ => e2 u, sum_add_distrib, sum_add_distrib] at h
  simp only [sum_ite_eq', mem_univ, if_true] at h
  have e3 : ∑ u : L, (if grade ℕ u = 2 then (-1 - mob ⊥ u) else 0) =
      -((univ.filter fun h : L => grade ℕ h = 2).card : ℤ) - ∑ y : L, (if grade ℕ y = 2 then mob ⊥ y else 0) := by
    rw [card_filter, Nat.cast_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => by split_ifs <;> simp
  have e4 : ∑ u : L, (if grade ℕ u = 1 then (1 : ℤ) else 0) = (univ.filter fun h : L => grade ℕ h = 1).card := by
    rw [card_filter, Nat.cast_sum]; exact sum_congr rfl fun u _ => by split_ifs <;> simp
  rw [e3, e4] at h
  linarith
end Coeff

section Points
variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] [LocallyFiniteOrder L] [DecidableEq L] [GradeMinOrder ℕ L]
  [IsAtomistic L] [IsUpperModularLattice L]

/-- Points and hyperplanes in rank 3. -/
lemma points_le (h3 : grade ℕ (⊤ : L) = 3) : Nat.card {p : L // IsAtom p} ≤ Nat.card {h : L // IsCoatom h} := by
  classical
  have g : ∀ h : L, IsCoatom h ↔ grade ℕ h = 2 := fun h => coatom_iff h3
  letI : Membership {p : L // IsAtom p} {h : L // IsCoatom h} := ⟨fun h p => p.1 ≤ h.1⟩
  have join : ∀ p q : {p : L // IsAtom p}, p ≠ q → grade ℕ (p.1 ⊔ q.1) = 2 := fun p q hpq => by
    have hn : ¬ q.1 ≤ p.1 := fun h => hpq (Subtype.ext ((p.2.le_iff_eq q.2.1).1 h).symm)
    rw [cov_grade (cov_atom q.2 hn), atom_iff.1 p.2]
  letI : Configuration.HasLines {p : L // IsAtom p} {h : L // IsCoatom h} :=
    { exists_point := fun l => by
        by_contra hcon
        push Not at hcon
        exact l.2.1 (top_le_iff.1 (le_iff_atom_le_imp.2 fun p hp _ => hcon ⟨p, hp⟩))
      exists_line := fun p => by
        obtain ⟨y, -, hy, hn⟩ := exists_compl (z := (⊤ : L)) p.2.bot_covBy le_top
        exact ⟨⟨y, covBy_top_iff.1 (hy ▸ cov_atom p.2 hn)⟩, hn⟩
      eq_or_eq := fun {p q l m} h1 h2 h3' h4 => by
        by_cases hpq : p = q
        · exact Or.inl hpq
        refine Or.inr (Subtype.ext ?_)
        have j := join p q hpq
        have a := eq_of_grade (sup_le h1 h2 : p.1 ⊔ q.1 ≤ l.1) (by rw [(g _).1 l.2, j])
        have b := eq_of_grade (sup_le h3' h4 : p.1 ⊔ q.1 ≤ m.1) (by rw [(g _).1 m.2, j])
        rw [← a, ← b]
      mkLine := fun {p q} h => ⟨p.1 ⊔ q.1, (g _).2 (join p q h)⟩
      mkLine_ax := fun {p q} _ => ⟨(le_sup_left : p.1 ≤ p.1 ⊔ q.1), (le_sup_right : q.1 ≤ p.1 ⊔ q.1)⟩ }
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Configuration.HasLines.card_le _ _
end Points

end InvKL

open InvKL OMA.S_arxiv_2007_15349_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15349_c2.main := by
  classical
  intro L _ _ _ _ _ _ _ _ Q hQ q
  have h0 := coeff_zero_eq hQ ⊥ ⊤ bot_le
  have hs := mu_sign (⊥ : L) ⊤ bot_le
  have hd := natDeg hQ (⊤ : L)
  have hq : ∀ i, (Q ⊥ ⊤).natDegree < i → q i = 0 := fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt hi
  have e0 : q 0 = (-1) ^ rk (⊥ : L) ⊤ * mob (⊥ : L) ⊤ := by
    rw [← h0, ← mul_assoc, ← mul_pow]; simp [q]
  have pos : 0 < q 0 := e0 ▸ hs
  have formula : grade ℕ (⊤ : L) = 3 → q 1 = (Nat.card {h : L // IsCoatom h} : ℤ) - Nat.card {p : L // IsAtom p} := by
    intro h3
    have a : Nat.card {h : L // IsCoatom h} = (Finset.univ.filter fun h : L => grade ℕ h = 2).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact coatom_iff h3
    have b : Nat.card {p : L // IsAtom p} = (Finset.univ.filter fun h : L => grade ℕ h = 1).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact atom_iff
    rw [a, b]; exact coeff_one hQ h3
  refine ⟨⟨?_, pos⟩, fun h3 i => ?_, formula, fun h4 => ⟨fun i => ?_, fun i j k hij hjk _ hk => ?_⟩⟩
  · rw [← abs_of_pos pos, e0, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · rcases i with _ | _ | i
    · exact pos.le
    · rcases h3.eq_or_lt with h | h
      · show 0 ≤ q 1
        rw [formula h, sub_nonneg]; exact_mod_cast points_le h
      · exact (hq _ (by omega)).ge
    · exact (hq _ (by omega)).ge
  · rw [hq (i + 2) (by omega), mul_zero]; positivity
  · exact absurd (hq k (by omega)) hk

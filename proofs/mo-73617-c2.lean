import OMAStatements.S_mo_73617_c2
import Mathlib

namespace P73617
open Polynomial OMA.S_mo_73617_c2

variable {F R : Type} [Field F] [CharZero F] [CommRing R] [Nontrivial R] [Algebra F R] {d : Derivation F R R}

lemma ld_add (p q : R[X]) : derivLog d (p + q) = derivLog d p + derivLog d q := by
  simp only [derivLog, map_add]; ring

lemma ld_zero : derivLog d (0 : R[X]) = 0 := by simp [derivLog]

lemma ld_sum {ι : Type} (s : Finset ι) (f : ι → R[X]) : derivLog d (∑ i ∈ s, f i) = ∑ i ∈ s, derivLog d (f i) := by
  simp only [derivLog, map_sum, Finset.sum_add_distrib]

lemma ld_mul (p q : R[X]) : derivLog d (p * q) = derivLog d p * q + p * derivLog d q := by
  simp only [derivLog, Derivation.leibniz, derivative_mul, smul_eq_mul, map_add, map_smul]; ring

lemma ld_C (r : R) : derivLog d (C r) = C (d r) := by
  simp [derivLog]

lemma ld_X : derivLog d (X : R[X]) = 1 := by
  simp [derivLog]

lemma ld_smul (c : F) (p : R[X]) : derivLog d (c • p) = c • derivLog d p := by
  have hc : ∀ q : R[X], c • q = C (algebraMap F R c) * q := fun q => by
    rw [Algebra.smul_def, Polynomial.algebraMap_apply]
  rw [hc, hc, ld_mul, ld_C, Derivation.map_algebraMap]; simp

lemma ld_coeff (p : R[X]) (k : ℕ) : (derivLog d p).coeff k = d (p.coeff k) + p.coeff (k + 1) * (k + 1) := by
  simp only [derivLog, coeff_add, coeff_derivative]; rfl

lemma ld_Xpow (k : ℕ) : derivLog d ((X : R[X]) ^ (k + 1)) = (k + 1 : R[X]) * X ^ k := by
  induction k with
  | zero => simp [ld_X]
  | succ k ih => rw [pow_succ, ld_mul, ih, ld_X]; push_cast; ring

lemma ld_shift (p : R[X]) : derivLog d (p.comp (X + 1)) = (derivLog d p).comp (X + 1) := by
  have h1 : derivLog d ((X : R[X]) + 1) = 1 := by
    have := ld_C (d := d) (1 : R)
    simp only [map_one, Derivation.map_one_eq_zero, map_zero] at this
    rw [ld_add, ld_X, this, add_zero]
  induction p using Polynomial.induction_on with
  | C a => simp [ld_C]
  | add p q hp hq => rw [add_comp, ld_add, ld_add, add_comp, hp, hq]
  | monomial k a h =>
    have e : C a * (X : R[X]) ^ (k + 1) = (C a * X ^ k) * X := by ring
    have m := fun p q : R[X] => mul_comp p q (X + 1)
    generalize C a * (X : R[X]) ^ k = b at *
    rw [e, m, ld_mul, ld_mul, add_comp, m, m, h, X_comp, h1, ld_X, one_comp]

omit [Nontrivial R] in
lemma castU (k : ℕ) : algebraMap F R ((k : F) + 1)⁻¹ * ((k : R) + 1) = 1 := by
  have h : ((k : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have : algebraMap F R (((k : F) + 1)⁻¹ * ((k : F) + 1)) = 1 := by rw [inv_mul_cancel₀ h, map_one]
  simpa using this

lemma ld_surj (h : HasResidue d) (p : R[X]) : ∃ q, derivLog d q = p := by
  have key : ∀ (k : ℕ) (r : R), ∃ q, derivLog d q = C r * X ^ k := by
    intro k
    induction k with
    | zero =>
      intro r
      obtain ⟨c, ⟨s, hs⟩, -⟩ := h.2 r
      refine ⟨C s + C (algebraMap F R c) * X, ?_⟩
      rw [ld_add, ld_C, ld_mul, ld_C, ld_X, hs]; simp [add_comm]
    | succ k ih =>
      intro r
      obtain ⟨c, ⟨s, hs⟩, -⟩ := h.2 r
      obtain ⟨q, hq⟩ := ih (s * (k + 1))
      have hu := congrArg (C : R → R[X]) (castU (F := F) (R := R) (k + 1))
      simp only [map_mul, map_add, map_one, map_natCast, Nat.cast_add, Nat.cast_one] at hu
      refine ⟨C s * X ^ (k + 1) + C (algebraMap F R c) * (C (algebraMap F R (((k + 1 : ℕ) : F) + 1)⁻¹) * X ^ (k + 1 + 1)) - q, ?_⟩
      have hn : ∀ p q : R[X], derivLog d (p - q) = derivLog d p - derivLog d q := by
        intro p q; simp only [derivLog, map_sub]; ring
      rw [hn, ld_add, ld_mul, ld_mul, ld_mul, ld_C, ld_C, ld_C, ld_Xpow, ld_Xpow, hq, hs]
      simp only [Derivation.map_algebraMap, map_zero, map_add, map_mul, map_one, map_natCast, Nat.cast_add, Nat.cast_one] at hu ⊢
      linear_combination (C (algebraMap F R c) * X ^ (k + 1)) * hu
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [ld_add, ha, hb]⟩
  | monomial k a => rw [← C_mul_X_pow_eq_monomial]; exact key k a

lemma ld_ker (h : HasResidue d) (p : R[X]) (hp : derivLog d p = 0) : ∃ c : F, p = C (algebraMap F R c) := by
  have hc : ∀ k, d (p.coeff k) + p.coeff (k + 1) * (k + 1) = 0 := fun k => by rw [← ld_coeff, hp, coeff_zero]
  have hdeg : p.natDegree = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have h1 := hc (k + 1)
    rw [coeff_eq_zero_of_natDegree_lt (n := k + 1 + 1) (by omega), zero_mul, add_zero] at h1
    obtain ⟨c, hcc⟩ := h.1 _ h1
    have h2 := hc k
    have h3 : c * ((k : F) + 1) = 0 := by
      refine (h.2 0).unique ⟨-(-(p.coeff k)), ?_⟩ ⟨0, by simp⟩
      rw [hcc] at h2
      simp only [neg_neg, map_mul, map_add, map_natCast, map_one]
      rw [← h2]; ring
    have h4 : c = 0 := (mul_eq_zero.1 h3).resolve_right (by exact_mod_cast Nat.succ_ne_zero k)
    rw [h4, map_zero] at hcc
    have : p.leadingCoeff = 0 := by rw [leadingCoeff, hk]; exact hcc
    rw [leadingCoeff_eq_zero.1 this] at hne
    simp at hne
  rw [eq_C_of_natDegree_eq_zero hdeg] at hp ⊢
  rw [ld_C] at hp
  obtain ⟨c, hc⟩ := h.1 _ (C_eq_zero.1 hp)
  exact ⟨c, by rw [hc]⟩

lemma sum_cp {ι : Type} (s : Finset ι) (f : ι → R[X]) (q : R[X]) : (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  simpa using map_sum (compRingHom q) f s

lemma shift_fix (F : Type) {R : Type} [Field F] [CharZero F] [CommRing R] [Algebra F R] (p : R[X]) (hp : p.comp (X + 1) = p) : p.natDegree = 0 := by
  by_contra hne
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have h1 : (taylor 1 p).coeff k = p.coeff k := by rw [taylor_apply, map_one, hp]
  have hd : (hasseDeriv k p).natDegree ≤ 1 := (natDegree_hasseDeriv_le p k).trans (by omega)
  rw [taylor_coeff, eval_eq_sum_range' (n := 2) (by omega)] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_coeff, one_pow, mul_one, zero_add,
    Nat.choose_self, Nat.cast_one, one_mul, add_eq_left] at h1
  rw [add_comm 1 k, Nat.choose_succ_self_right] at h1
  have h2 : p.coeff (k + 1) = 0 := by
    have := castU (F := F) (R := R) k
    push_cast at h1
    calc p.coeff (k + 1) = (algebraMap F R ((k : F) + 1)⁻¹ * ((k : R) + 1)) * p.coeff (k + 1) := by rw [this, one_mul]
      _ = 0 := by rw [mul_assoc, h1, mul_zero]
  have : p.leadingCoeff = 0 := by rw [leadingCoeff, hk]; exact h2
  rw [leadingCoeff_eq_zero.1 this] at hne
  simp at hne

lemma mem_sol {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {y : Fin n → R[X]} :
    y ∈ solutions d A ↔ ∀ i, derivLog d (y i) = ∑ j, C (A i j) * y j := Iff.rfl

lemma mono_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {y : Fin n → R[X]} (hy : y ∈ solutions d A) :
    monodromy F n y ∈ solutions d A := by
  intro i
  have := hy i
  change derivLog d ((y i).comp (X + 1)) = ∑ j, C (A i j) * (y j).comp (X + 1)
  rw [ld_shift, this, sum_cp]
  simp

/-- A full system of solutions. -/
def Good (d : Derivation F R R) {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (u : Fin n → Fin n → R[X]) : Prop :=
  (∀ j, u j ∈ solutions d A) ∧ (∀ y ∈ solutions d A, ∃ c : Fin n → F, y = ∑ j, c j • u j) ∧
    (∀ w : Fin n → R[X], ∃ s : Fin n → R[X], w = ∑ j, s j • u j) ∧
    ∀ c : Fin n → F, ∑ j, c j • u j = 0 → c = 0

lemma C_smul (c : F) (i : R[X]) : C (algebraMap F R c) * i = c • i := by
  rw [Algebra.smul_def, Polynomial.algebraMap_apply]

lemma tri (h : HasResidue d) (n : ℕ) : ∀ (A : Matrix (Fin n) (Fin n) R), (∀ i j, j ≤ i → A i j = 0) →
    (∃ u, Good d A u) ∧ ∀ y ∈ solutions d A, ((monodromy F n - 1) ^ n) y = 0 := by
  induction n with
  | zero =>
    intro A _
    exact ⟨⟨fun j => 0, fun j => j.elim0, fun y _ => ⟨0, Subsingleton.elim _ _⟩, fun w => ⟨0, Subsingleton.elim _ _⟩,
      fun c _ => Subsingleton.elim _ _⟩, fun y _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    intro A hA
    set B : Matrix (Fin n) (Fin n) R := fun i j => A i.succ j.succ with hB
    obtain ⟨⟨v, hv1, hv2, hv3, hv4⟩, hT⟩ := ih B (fun i j hij => hA _ _ (Fin.succ_le_succ_iff.2 hij))
    have tail : ∀ y ∈ solutions d A, (fun i => y (Fin.succ i)) ∈ solutions d B := by
      intro y hy i
      have := hy i.succ
      rw [Fin.sum_univ_succ, hA _ _ (Fin.zero_le _)] at this
      simpa using this
    have e0 : ∀ c : F, (Fin.cons (C (algebraMap F R c)) 0 : Fin (n + 1) → R[X]) ∈ solutions d A := by
      intro c i
      rw [Fin.sum_univ_succ, hA _ _ (Fin.zero_le _)]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [ld_C]
      · simp [ld_zero]
    have hk : ∀ y ∈ solutions d A, (∀ i : Fin n, y i.succ = 0) → ∃ c : F, y = Fin.cons (C (algebraMap F R c)) 0 := by
      intro y hy h0
      have := hy 0
      rw [Fin.sum_univ_succ, hA _ _ le_rfl] at this
      simp only [h0, map_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at this
      obtain ⟨c, hc⟩ := ld_ker h _ this
      refine ⟨c, ?_⟩
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [hc]
      · simp [h0]
    constructor
    · choose z hz using fun j => ld_surj h (∑ k, C (A 0 (Fin.succ k)) * v j k)
      set u : Fin (n + 1) → Fin (n + 1) → R[X] :=
        Fin.cons (Fin.cons 1 0) (fun j => Fin.cons (z j) (v j)) with hu
      have hu1 : ∀ j, u j ∈ solutions d A := by
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · have := e0 1
          simpa [hu] using this
        · intro i
          rw [Fin.sum_univ_succ, hA _ _ (Fin.zero_le _)]
          refine Fin.cases ?_ (fun i => ?_) i
          · simp [hu, hz]
          · have := hv1 j i
            simpa [hu, hB] using this
      have sumtail : ∀ (s : Fin (n + 1) → R[X]) (i : Fin n), (∑ j, s j • u j) i.succ = ∑ j : Fin n, s j.succ * v j i := by
        intro s i
        simp [Fin.sum_univ_succ, hu, Finset.sum_apply]
      have sumhead : ∀ (s : Fin (n + 1) → R[X]), (∑ j, s j • u j) 0 = s 0 + ∑ j : Fin n, s j.succ * z j := by
        intro s
        simp [Fin.sum_univ_succ, hu, Finset.sum_apply]
      have conv : ∀ c : Fin (n + 1) → F, ∑ j, c j • u j = ∑ j, (C (algebraMap F R (c j))) • u j := by
        intro c
        refine Finset.sum_congr rfl fun j _ => ?_
        funext i
        simp [C_smul]
      refine ⟨u, hu1, ?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨c, hc⟩ := hv2 _ (tail y hy)
        have hm : y - ∑ j, (Fin.cons 0 c : Fin (n + 1) → F) j • u j ∈ solutions d A :=
          sub_mem hy (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu1 j))
        obtain ⟨a, ha⟩ := hk _ hm (fun i => by
          rw [conv, Pi.sub_apply, sumtail]
          have := congrFun hc i
          simp only [Finset.sum_apply, Pi.smul_apply] at this
          simp [this, C_smul])
        refine ⟨Fin.cons a c, ?_⟩
        rw [sub_eq_iff_eq_add] at ha
        rw [ha, conv, conv]
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [Pi.add_apply, sumhead, sumhead]; simp
        · rw [Pi.add_apply, sumtail, sumtail]; simp
      · intro w
        obtain ⟨s, hs⟩ := hv3 (fun i => w i.succ)
        refine ⟨Fin.cons (w 0 - ∑ j, s j * z j) s, ?_⟩
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [sumhead]; simp
        · rw [sumtail]
          have := congrFun hs i
          simpa using this
      · intro c hc
        rw [conv] at hc
        have h1 := hv4 (fun j => c j.succ) (by
          funext i
          have := congrFun hc i.succ
          rw [sumtail] at this
          simpa [C_smul] using this)
        have h2 := congrFun hc 0
        rw [sumhead] at h2
        have h3 : ∀ j : Fin n, c j.succ = 0 := fun j => congrFun h1 j
        simp only [h3, map_zero, zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply] at h2
        funext i
        refine Fin.cases ?_ (fun i => h3 i) i
        exact (algebraMap F R).injective (by simpa using C_eq_zero.1 h2)
    · intro y hy
      have hcomm : ∀ (k : ℕ) (y : Fin (n + 1) → R[X]) (i : Fin n),
          (((monodromy F (n + 1) - 1) ^ k) y) i.succ = (((monodromy F n - 1) ^ k) (fun i => y i.succ)) i := by
        intro k
        induction k with
        | zero => intro y i; simp
        | succ k ihk =>
          intro y i
          rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ihk]
          rfl
      have hmem : ∀ (k : ℕ), ((monodromy F (n + 1) - 1) ^ k) y ∈ solutions d A := by
        intro k
        induction k with
        | zero => simpa using hy
        | succ k ihk =>
          rw [pow_succ', Module.End.mul_apply]
          exact sub_mem (mono_mem ihk) ihk
      obtain ⟨c, hc⟩ := hk _ (hmem n) (fun i => by rw [hcomm, hT _ (tail y hy)]; rfl)
      rw [pow_succ', Module.End.mul_apply, hc]
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [monodromy]
      · simp [monodromy]

/-- Multiplication by a matrix over R. -/
noncomputable def mv {n : ℕ} (P : Matrix (Fin n) (Fin n) R) (y : Fin n → R[X]) : Fin n → R[X] :=
  (P.map C).mulVec y

lemma mv_mul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) R) (y) : mv P (mv Q y) = mv (P * Q) y := by
  simp [mv, Matrix.mulVec_mulVec, Matrix.map_mul]

lemma mv_one {n : ℕ} (y : Fin n → R[X]) : mv (1 : Matrix (Fin n) (Fin n) R) y = y := by
  simp [mv]

lemma mv_sum {n : ℕ} (P : Matrix (Fin n) (Fin n) R) (s : Fin n → R[X]) (u : Fin n → Fin n → R[X]) :
    mv P (∑ j, s j • u j) = ∑ j, s j • mv P (u j) := by
  simp [mv, Matrix.mulVec_sum, Matrix.mulVec_smul]

lemma mv_sumF {n : ℕ} (P : Matrix (Fin n) (Fin n) R) (s : Fin n → F) (u : Fin n → Fin n → R[X]) :
    mv P (∑ j, s j • u j) = ∑ j, s j • mv P (u j) := by
  simp [mv, Matrix.mulVec_sum, Matrix.mulVec_smul]

lemma mono_mv {n : ℕ} (P : Matrix (Fin n) (Fin n) R) (y : Fin n → R[X]) :
    monodromy F n (mv P y) = mv P (monodromy F n y) := by
  funext i
  simp [monodromy, mv, Matrix.mulVec, dotProduct, sum_cp]

lemma ld_mv {n : ℕ} (P : Matrix (Fin n) (Fin n) R) (y : Fin n → R[X]) :
    (fun i => derivLog d (mv P y i)) = mv (P.map d) y + mv P (fun i => derivLog d (y i)) := by
  funext i
  simp [mv, Matrix.mulVec, dotProduct, ld_sum, ld_mul, ld_C, Finset.sum_add_distrib]

lemma mem_sol' {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {y : Fin n → R[X]} :
    y ∈ solutions d A ↔ (fun i => derivLog d (y i)) = mv A y := by
  rw [mem_sol, funext_iff]; rfl

lemma mv_add {n : ℕ} (P Q : Matrix (Fin n) (Fin n) R) (y) : mv (P + Q) y = mv P y + mv Q y := by
  unfold mv
  rw [Matrix.map_add _ (fun _ _ => C_add), Matrix.add_mulVec]

lemma transfer {n : ℕ} {A P Q B : Matrix (Fin n) (Fin n) R} (hQ : Q * P = 1) (hAB : A * P = P * B + P.map d)
    (y : Fin n → R[X]) : mv P y ∈ solutions d A ↔ y ∈ solutions d B := by
  rw [mem_sol', mem_sol', ld_mv, mv_mul, hAB, mv_add, ← mv_mul, add_comm, add_left_inj]
  constructor
  · intro h
    have := congrArg (mv Q) h
    rwa [mv_mul, mv_mul, hQ, mv_one, mv_one] at this
  · intro h; rw [h]

lemma full (h : HasResidue d) {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : IsUnipotent d A) :
    (∃ u, Good d A u) ∧ ∀ y ∈ solutions d A, ((monodromy F n - 1) ^ n) y = 0 := by
  obtain ⟨P, B, hP, hB, hAB⟩ := hA
  obtain ⟨Pu, rfl⟩ := hP
  generalize hQ' : ((Pu⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) = Q
  have hQ : Q * (Pu : Matrix (Fin n) (Fin n) R) = 1 := by rw [← hQ']; simp
  have hQ2 : (Pu : Matrix (Fin n) (Fin n) R) * Q = 1 := by rw [← hQ']; simp
  generalize (Pu : Matrix (Fin n) (Fin n) R) = P at *
  rw [sub_eq_iff_eq_add] at hAB
  have tr := transfer hQ hAB
  have e : ∀ y, mv P (mv Q y) = y := fun y => by rw [mv_mul, hQ2, mv_one]
  obtain ⟨⟨u, h1, h2, h3, h4⟩, h5⟩ := tri h n B hB
  refine ⟨⟨fun j => mv P (u j), fun j => (tr _).2 (h1 j), fun y hy => ?_, fun w => ?_, fun c hc => ?_⟩, fun y hy => ?_⟩
  · rw [← e y] at hy
    obtain ⟨c, hc⟩ := h2 _ ((tr _).1 hy)
    exact ⟨c, by rw [← mv_sumF, ← hc, e]⟩
  · obtain ⟨s, hs⟩ := h3 (mv Q w)
    exact ⟨s, by rw [← mv_sum, ← hs, e]⟩
  · apply h4
    have := congrArg (mv Q) hc
    rw [← mv_sumF, mv_mul, hQ, mv_one] at this
    rw [this]; simp [mv]
  · have hc : ∀ (k : ℕ) (z : Fin n → R[X]), ((monodromy F n - 1) ^ k) (mv P z) = mv P (((monodromy F n - 1) ^ k) z) := by
      intro k
      induction k with
      | zero => intro z; simp
      | succ k ihk =>
        intro z
        rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ihk]
        congr 1
        simp only [LinearMap.sub_apply, Module.End.one_apply, mono_mv]
        simp [mv, Matrix.mulVec_sub]
    rw [← e y] at hy ⊢
    rw [hc, h5 _ ((tr _).1 hy)]
    simp [mv]

lemma sol : type_of% @OMA.S_mo_73617_c2.main := by
  intro F R _ _ _ _ _ d h n A hA
  obtain ⟨⟨u, h1, h2, h3, h4⟩, h5⟩ := full h hA
  refine ⟨⟨?_, ?_⟩, fun y hy => ⟨mono_mem hy, h5 y hy⟩, ?_, ?_⟩
  · have hs : solutions d A = Submodule.span F (Set.range u) := by
      apply le_antisymm
      · intro y hy
        obtain ⟨c, rfl⟩ := h2 y hy
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact h1 j
    rw [hs, finrank_span_eq_card (Fintype.linearIndependent_iff.2 fun c hc i => congrFun (h4 c hc) i), Fintype.card_fin]
  · rw [eq_top_iff]
    intro w _
    obtain ⟨s, rfl⟩ := h3 w
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (h1 j))
  · intro hf
    have hdeg : ∀ j i, u j i = C ((u j i).coeff 0) := fun j i =>
      eq_C_of_natDegree_eq_zero (shift_fix F _ (congrFun (hf _ (h1 j)) i))
    refine ⟨Matrix.of fun i j => (u j i).coeff 0, ?_, ?_⟩
    · choose s hs using fun k : Fin n => h3 (Pi.single k 1)
      have : (Matrix.of fun i j => (u j i).coeff 0) * (Matrix.of fun j k => (s k j).coeff 0) = (1 : Matrix (Fin n) (Fin n) R) := by
        ext i k
        have := congrArg (fun p => coeff p 0) (congrFun (hs k) i)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finset_sum_coeff, mul_coeff_zero] at this
        rw [Matrix.mul_apply, Matrix.one_apply]
        simp only [Matrix.of_apply, mul_comm ((u _ i).coeff 0)]
        rw [← this, Pi.single_apply]
        split_ifs <;> simp
      exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse this)
    · ext i j
      have : (derivLog d (u j i)).coeff 0 = (∑ k, C (A i k) * u j k).coeff 0 := congrArg (fun p => coeff p 0) (h1 j i)
      rw [hdeg j i, ld_C, coeff_C_zero, finset_sum_coeff] at this
      simpa [Matrix.mul_apply] using this
  · rintro ⟨U, ⟨Uu, rfl⟩, hU⟩ y hy
    have hQ : ((Uu⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) * (Uu : Matrix (Fin n) (Fin n) R) = 1 := by simp
    have hQ2 : (Uu : Matrix (Fin n) (Fin n) R) * ((Uu⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) = 1 := by simp
    generalize ((Uu⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) = Q at *
    generalize (Uu : Matrix (Fin n) (Fin n) R) = P at *
    have tr := transfer (d := d) (A := A) (P := P) (Q := Q) (B := 0) hQ (by rw [hU]; simp)
    have e : mv P (mv Q y) = y := by rw [mv_mul, hQ2, mv_one]
    rw [← e] at hy ⊢
    have h0 := (tr _).1 hy
    rw [mono_mv]
    congr 1
    funext i
    have := h0 i
    simp only [Matrix.zero_apply, map_zero, zero_mul, Finset.sum_const_zero] at this
    obtain ⟨c, hc⟩ := ld_ker h _ this
    simp [monodromy, hc]

end P73617

theorem OMA.solution : type_of% @OMA.S_mo_73617_c2.main := P73617.sol

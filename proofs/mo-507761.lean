import OMAStatements.S_mo_507761
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_507761 Polynomial

namespace OMA.X211c

theorem negS_eq {R : Type*} [CommRing R] (p : R[X]) :
    negSubst p = Polynomial.eval₂RingHom C (-X) p := rfl

theorem sqS_eq {R : Type*} [CommRing R] (p : R[X]) :
    sqSubst p = expand R 2 p := rfl

theorem negS_coeff {R : Type*} [CommRing R] (p : R[X]) (n : ℕ) :
    (negSubst p).coeff n = (-1) ^ n * p.coeff n := by
  change (p.comp (-X)).coeff n = _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial m a =>
    have hX : (-X : R[X]) ^ m = C ((-1) ^ m) * X ^ m := by
      rw [neg_pow, C_pow, C_neg, C_1]
    rw [monomial_comp, hX, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1; ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring

theorem two_mul_eq_zero {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {x : k} (h : -x = x) : x = 0 := by
  have : (2 : k) * x = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' h2
  · exact h'

theorem even_iff {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (p : k[X]) :
    negSubst p = p ↔ ∃ q, p = sqSubst q := by
  constructor
  · intro h
    refine ⟨contract 2 p, ?_⟩
    rw [sqS_eq]
    ext n
    rw [coeff_expand (by norm_num), coeff_contract (by norm_num)]
    split_ifs with hd
    · rw [Nat.div_mul_cancel hd]
    · have hn := congrArg (fun q => q.coeff n) h
      simp only [negS_coeff] at hn
      have hodd : Odd n := Nat.odd_iff.mpr (by omega)
      rw [hodd.neg_one_pow, neg_one_mul] at hn
      exact two_mul_eq_zero h2 hn
  · rintro ⟨q, rfl⟩
    ext n
    rw [negS_coeff, sqS_eq, coeff_expand (by norm_num)]
    split_ifs with hd
    · rw [(even_iff_two_dvd.mpr hd).neg_one_pow, one_mul]
    · rw [mul_zero]

theorem odd_iff {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (p : k[X]) :
    negSubst p = -p ↔ ∃ q, p = X * sqSubst q := by
  constructor
  · intro h
    have hc : ∀ n, Even n → p.coeff n = 0 := by
      intro n hn
      have := congrArg (fun q => q.coeff n) h
      simp only [negS_coeff, hn.neg_one_pow, one_mul, coeff_neg] at this
      exact two_mul_eq_zero h2 this.symm
    refine ⟨contract 2 (divX p), ?_⟩
    rw [sqS_eq]
    ext n
    rcases n with _ | n
    · simp [hc 0 ⟨0, rfl⟩]
    · rw [coeff_X_mul, coeff_expand (by norm_num), coeff_contract (by norm_num), coeff_divX]
      split_ifs with hd
      · rw [Nat.div_mul_cancel hd]
      · exact hc _ (by rw [Nat.even_add_one, even_iff_two_dvd]; exact hd)
  · rintro ⟨q, rfl⟩
    have he : negSubst (sqSubst q) = sqSubst q := (even_iff h2 _).mpr ⟨q, rfl⟩
    rw [negS_eq, map_mul]
    change negSubst X * negSubst (sqSubst q) = _
    rw [he, show negSubst (X : k[X]) = -X from eval₂_X _ _]
    ring

theorem exists_map_iff {R : Type*} (f : R → R) (M : Matrix (Fin 2) (Fin 2) R) :
    (∃ N : Matrix (Fin 2) (Fin 2) R, M = N.map f) ↔ ∀ i j, ∃ q, M i j = f q := by
  constructor
  · rintro ⟨N, rfl⟩ i j
    exact ⟨N i j, rfl⟩
  · intro h
    choose N hN using h
    exact ⟨Matrix.of N, by ext i j; exact hN i j⟩

theorem inv_eq {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R[X]) :
    invMatrix M = (Polynomial.eval₂RingHom C (-X)).mapMatrix M := rfl

theorem const_eq {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    constMat M = (C : R →+* R[X]).mapMatrix M := rfl

theorem eval_eq {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R[X]) :
    evalZero M = (Polynomial.evalRingHom 0).mapMatrix M := rfl

theorem inv_const {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    invMatrix (constMat A) = constMat A := by
  ext i j
  simp [invMatrix, constMat, negSubst]

theorem evalZero_inv {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R[X]) :
    evalZero (invMatrix M) = evalZero M := by
  ext i j
  have : negSubst (M i j) = (M i j).comp (-X) := rfl
  simp [evalZero, invMatrix, this, eval_comp]

end OMA.X211c

open OMA.X211c

theorem OMA.x211c_part2 {R : Type*} [CommRing R] (J : Matrix (Fin 2) (Fin 2) R) (hJ : J * J = 1) :
      IsEquivGauge J 1 ∧
      (∀ g1 g2, IsEquivGauge J g1 → IsEquivGauge J g2 → IsEquivGauge J (g1 * g2)) ∧
      (∀ g M, IsEquivGauge J g → IsEquivMap J M → IsEquivMap J (g * M)) ∧
      (∀ P P' : Matrix (Fin 2) (Fin 2) R, P * P' = 1 → P' * P = 1 →
        (∀ g, IsEquivGauge J g →
          IsEquivGauge (P' * J * P) (constMat P' * g * constMat P)) ∧
        (∀ M, IsEquivMap J M →
          IsEquivMap (P' * J * P) (constMat P' * M))) := by
  have hJJ : constMat J * constMat J = 1 := by rw [const_eq, ← map_mul, hJ, map_one]
  have hinvmul : ∀ A B : Matrix (Fin 2) (Fin 2) R[X], invMatrix (A * B) = invMatrix A * invMatrix B := by
    intro A B; simp only [inv_eq, map_mul]
  have hcm : ∀ A B : Matrix (Fin 2) (Fin 2) R, constMat (A * B) = constMat A * constMat B := by
    intro A B; simp only [const_eq, map_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsEquivGauge
    rw [inv_eq, map_one, mul_one, hJJ]
  · intro g1 g2 h1 h2
    unfold IsEquivGauge at *
    rw [hinvmul, h1, h2]
    calc constMat J * g1 * constMat J * (constMat J * g2 * constMat J)
        = constMat J * g1 * (constMat J * constMat J) * g2 * constMat J := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  · intro g M h1 h2
    unfold IsEquivGauge IsEquivMap at *
    rw [hinvmul, h1, h2]
    calc constMat J * g * constMat J * (constMat J * M)
        = constMat J * g * (constMat J * constMat J) * M := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  · intro P P' hPP' hP'P
    have hc1 : constMat P * constMat P' = 1 := by rw [← hcm, hPP', const_eq, map_one]
    refine ⟨fun g hg => ?_, fun M hM => ?_⟩
    · unfold IsEquivGauge at *
      rw [hinvmul, hinvmul, inv_const, inv_const, hg, hcm, hcm]
      calc constMat P' * (constMat J * g * constMat J) * constMat P
          = constMat P' * constMat J * (constMat P * constMat P') * g *
            (constMat P * constMat P') * constMat J * constMat P := by
            rw [hc1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    · unfold IsEquivMap at *
      rw [hinvmul, inv_const, hM, hcm, hcm]
      calc constMat P' * (constMat J * M)
          = constMat P' * constMat J * (constMat P * constMat P') * M := by
            rw [hc1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]

theorem OMA.x211c_entry {R : Type*} [CommRing R] (J : Matrix (Fin 2) (Fin 2) R)
    (M : Matrix (Fin 2) (Fin 2) R[X]) :
    IsEquivMap J M ↔ ∀ i j, negSubst (M i j) = (constMat J * M) i j := by
  unfold IsEquivMap
  rw [← Matrix.ext_iff]
  rfl

theorem OMA.x211c_gentry {R : Type*} [CommRing R] (J : Matrix (Fin 2) (Fin 2) R)
    (M : Matrix (Fin 2) (Fin 2) R[X]) :
    IsEquivGauge J M ↔ ∀ i j, negSubst (M i j) = (constMat J * M * constMat J) i j := by
  unfold IsEquivGauge
  rw [← Matrix.ext_iff]
  rfl

theorem OMA.x211c_c1 {R : Type*} [CommRing R] : constMat (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  rw [const_eq, map_one]

theorem OMA.x211c_cm1 {R : Type*} [CommRing R] :
    constMat (-1 : Matrix (Fin 2) (Fin 2) R) = -1 := by
  rw [const_eq, map_neg, map_one]

theorem OMA.x211c_cd {R : Type*} [CommRing R] :
    constMat (diagMix R) = Matrix.diagonal ![1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [constMat, diagMix]

theorem OMA.x211c_part3 {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
      (∀ M : Matrix (Fin 2) (Fin 2) (Polynomial k),
        IsEquivMap (1 : Matrix (Fin 2) (Fin 2) k) M ↔
          ∃ N : Matrix (Fin 2) (Fin 2) (Polynomial k), M = N.map sqSubst) ∧
      (∀ g : Matrix (Fin 2) (Fin 2) (Polynomial k),
        IsEquivGauge (1 : Matrix (Fin 2) (Fin 2) k) g ↔
          ∃ h : Matrix (Fin 2) (Fin 2) (Polynomial k), g = h.map sqSubst) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) (Polynomial k),
        IsEquivMap (-1 : Matrix (Fin 2) (Fin 2) k) M ↔
          ∃ N : Matrix (Fin 2) (Fin 2) (Polynomial k),
            M = N.map (fun p => Polynomial.X * sqSubst p)) ∧
      (∀ g : Matrix (Fin 2) (Fin 2) (Polynomial k),
        IsEquivGauge (-1 : Matrix (Fin 2) (Fin 2) k) g ↔
          ∃ h : Matrix (Fin 2) (Fin 2) (Polynomial k), g = h.map sqSubst) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) (Polynomial k),
        IsEquivMap (diagMix k) M ↔
          ∃ N : Matrix (Fin 2) (Fin 2) (Polynomial k),
            (∀ j, M 0 j = sqSubst (N 0 j)) ∧
            (∀ j, M 1 j = Polynomial.X * sqSubst (N 1 j))) ∧
      (∀ g : Matrix (Fin 2) (Fin 2) (Polynomial k),
        IsEquivGauge (diagMix k) g ↔
          ∃ h : Matrix (Fin 2) (Fin 2) (Polynomial k),
            g 0 0 = sqSubst (h 0 0) ∧
            g 1 1 = sqSubst (h 1 1) ∧
            g 0 1 = Polynomial.X * sqSubst (h 0 1) ∧
            g 1 0 = Polynomial.X * sqSubst (h 1 0)) := by
  refine ⟨fun M => ?_, fun M => ?_, fun M => ?_, fun M => ?_, fun M => ?_, fun M => ?_⟩
  · rw [OMA.x211c_entry, OMA.x211c_c1, exists_map_iff]
    simp only [Matrix.one_mul]
    exact forall_congr' fun i => forall_congr' fun j => even_iff h2 _
  · rw [OMA.x211c_gentry, OMA.x211c_c1, exists_map_iff]
    simp only [Matrix.one_mul, Matrix.mul_one]
    exact forall_congr' fun i => forall_congr' fun j => even_iff h2 _
  · rw [OMA.x211c_entry, OMA.x211c_cm1, exists_map_iff]
    simp only [neg_mul, Matrix.one_mul, Matrix.neg_apply]
    exact forall_congr' fun i => forall_congr' fun j => odd_iff h2 _
  · rw [OMA.x211c_gentry, OMA.x211c_cm1, exists_map_iff]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.one_mul, Matrix.mul_one]
    exact forall_congr' fun i => forall_congr' fun j => even_iff h2 _
  · rw [OMA.x211c_entry, OMA.x211c_cd]
    simp only [Matrix.diagonal_mul, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, neg_one_mul]
    constructor
    · rintro ⟨⟨h00, h01⟩, h10, h11⟩
      obtain ⟨a, ha⟩ := (even_iff h2 _).mp h00
      obtain ⟨b, hb⟩ := (even_iff h2 _).mp h01
      obtain ⟨c, hc⟩ := (odd_iff h2 _).mp h10
      obtain ⟨d, hd⟩ := (odd_iff h2 _).mp h11
      exact ⟨!![a, b; c, d], by simp [ha, hb], by simp [hc, hd]⟩
    · rintro ⟨N, hN0, hN1⟩
      exact ⟨⟨(even_iff h2 _).mpr ⟨_, hN0.1⟩, (even_iff h2 _).mpr ⟨_, hN0.2⟩⟩,
        (odd_iff h2 _).mpr ⟨_, hN1.1⟩, (odd_iff h2 _).mpr ⟨_, hN1.2⟩⟩
  · rw [OMA.x211c_gentry, OMA.x211c_cd]
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, neg_one_mul, mul_one, mul_neg, neg_neg]
    constructor
    · rintro ⟨⟨h00, h01⟩, h10, h11⟩
      obtain ⟨a, ha⟩ := (even_iff h2 _).mp h00
      obtain ⟨b, hb⟩ := (odd_iff h2 _).mp h01
      obtain ⟨c, hc⟩ := (odd_iff h2 _).mp h10
      obtain ⟨d, hd⟩ := (even_iff h2 _).mp h11
      exact ⟨!![a, b; c, d], by simp [ha], by simp [hd], by simp [hb], by simp [hc]⟩
    · rintro ⟨N, h00, h11, h01, h10⟩
      exact ⟨⟨(even_iff h2 _).mpr ⟨_, h00⟩, (odd_iff h2 _).mpr ⟨_, h01⟩⟩,
        (odd_iff h2 _).mpr ⟨_, h10⟩, (even_iff h2 _).mpr ⟨_, h11⟩⟩

theorem OMA.x211c_part4 {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
      (∀ c M : Matrix (Fin 2) (Fin 2) (Polynomial k),
        invMatrix c * c = 1 → invMatrix M = c * M →
        evalZero c * evalZero c = 1 ∧
        evalZero c * evalZero M = evalZero M ∧
        (Function.Injective (fun b : Bool => if b then evalZero c else 1) ↔
          evalZero c ≠ 1) ∧
        (∀ g g' : Matrix (Fin 2) (Fin 2) (Polynomial k),
          g * g' = 1 → g' * g = 1 →
          evalZero (invMatrix g * c * g') = evalZero g * evalZero c * evalZero g' ∧
          (evalZero (invMatrix g * c * g') ≠ 1 ↔ evalZero c ≠ 1))) ∧
      diagMix k ≠ (1 : Matrix (Fin 2) (Fin 2) k) ∧
      (-1 : Matrix (Fin 2) (Fin 2) k) ≠ (1 : Matrix (Fin 2) (Fin 2) k) := by
  have hm : ∀ A B : Matrix (Fin 2) (Fin 2) k[X], evalZero (A * B) = evalZero A * evalZero B := by
    intro A B; simp only [eval_eq, map_mul]
  have h1 : evalZero (1 : Matrix (Fin 2) (Fin 2) k[X]) = 1 := by simp only [eval_eq, map_one]
  have hne : (-1 : k) ≠ 1 := by
    intro h; apply h2; linear_combination -h
  refine ⟨fun c M hc hM => ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · conv_lhs => arg 1; rw [← evalZero_inv c]
      rw [← hm, hc, h1]
    · rw [← hm, ← hM, evalZero_inv]
    · constructor
      · intro hinj heq
        have := @hinj true false (by simp [heq])
        exact Bool.noConfusion this
      · intro hne1 b1 b2 hb
        cases b1 <;> cases b2 <;> simp at hb ⊢
        · exact hne1 hb.symm
        · exact hne1 hb
    · intro g g' hg hg'
      have e1 : evalZero g * evalZero g' = 1 := by rw [← hm, hg, h1]
      have e2 : evalZero g' * evalZero g = 1 := by rw [← hm, hg', h1]
      have key : evalZero (invMatrix g * c * g') = evalZero g * evalZero c * evalZero g' := by
        rw [hm, hm, evalZero_inv]
      refine ⟨key, ?_⟩
      rw [key, not_iff_not]
      constructor
      · intro h
        calc evalZero c = (evalZero g' * evalZero g) * evalZero c * (evalZero g' * evalZero g) := by
              rw [e2, Matrix.one_mul, Matrix.mul_one]
          _ = evalZero g' * (evalZero g * evalZero c * evalZero g') * evalZero g := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [h, Matrix.mul_one, e2]
      · intro h
        rw [h, Matrix.mul_one, e1]
  · intro h
    have := congrFun (congrFun h 1) 1
    simp [diagMix] at this
    exact hne this
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this
    exact hne this

theorem OMA.x211c_classify {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (J : Matrix (Fin 2) (Fin 2) k) (hJ : J * J = 1) :
    ∃ P P' : Matrix (Fin 2) (Fin 2) k,
      P * P' = 1 ∧ P' * P = 1 ∧
      (P' * J * P = 1 ∨ P' * J * P = -1 ∨ P' * J * P = diagMix k) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : k, J = !![a, b; c, d] :=
    ⟨J 0 0, J 0 1, J 1 0, J 1 1, Matrix.eta_fin_two J⟩
  have e00 := congrFun (congrFun hJ 0) 0
  have e01 := congrFun (congrFun hJ 0) 1
  have e10 := congrFun (congrFun hJ 1) 0
  have e11 := congrFun (congrFun hJ 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  by_cases hs : a + d = 0
  · have hd : d = -a := by linear_combination hs
    subst hd
    by_cases hb : b = 0
    · subst hb
      have ha : a * a = 1 := by simpa using e00
      rcases mul_self_eq_one_iff.mp ha with rfl | rfl
      · refine ⟨!![2, 0; c, 1], !![1/2, 0; -c/2, 1], ?_, ?_, Or.inr (Or.inr ?_)⟩ <;>
          ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, diagMix] <;> field_simp <;> ring
      · refine ⟨!![0, 2; 1, -c], !![c/2, 1; 1/2, 0], ?_, ?_, Or.inr (Or.inr ?_)⟩ <;>
          ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, diagMix] <;> field_simp <;> ring
    · have hbc : b * c = 1 - a * a := by linear_combination e00
      refine ⟨!![b, b; 1 - a, -1 - a], !![(1 + a) / (2 * b), 1/2; (1 - a) / (2 * b), -1/2],
        ?_, ?_, Or.inr (Or.inr ?_)⟩ <;>
        ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, diagMix] <;> field_simp <;>
        first | ring1 | linear_combination hbc | linear_combination -hbc
  · have hb : b = 0 := by
      have : b * (a + d) = 0 := by linear_combination e01
      exact (mul_eq_zero.mp this).resolve_right hs
    have hc : c = 0 := by
      have : c * (a + d) = 0 := by linear_combination e10
      exact (mul_eq_zero.mp this).resolve_right hs
    subst hb hc
    have ha : a * a = 1 := by simpa using e00
    have hd : d * d = 1 := by simpa using e11
    refine ⟨1, 1, by simp, by simp, ?_⟩
    rcases mul_self_eq_one_iff.mp ha with rfl | rfl <;>
      rcases mul_self_eq_one_iff.mp hd with rfl | rfl
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp
    · exact absurd (by ring) hs
    · exact absurd (by ring) hs
    · right; left; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_507761.main := by
  refine ⟨fun h2 => ⟨fun J hJ => OMA.x211c_classify h2 J hJ, ?_⟩,
    fun J hJ => OMA.x211c_part2 J hJ, fun h2 => OMA.x211c_part3 h2, fun h2 => OMA.x211c_part4 h2⟩
  intro P P' _ hP'P
  have hne := (OMA.x211c_part4 h2).2.2
  have hd := (OMA.x211c_part4 h2).2.1
  rw [Matrix.mul_one, hP'P]
  refine ⟨fun h => hne h.symm, fun h => hd h.symm, ?_⟩
  rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hP'P]
  intro h
  have := congrFun (congrFun h 0) 0
  simp [diagMix] at this
  exact h2 (by linear_combination -this)

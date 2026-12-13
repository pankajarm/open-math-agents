import OMAStatements.S_mo_260723
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

namespace W24Q
open MvPolynomial OMA.S_mo_260723

variable {K : Type} [Field K] [CharZero K]

noncomputable def Tn (n : ℕ) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (fun i : Fin n => X i + C (i : K))

noncomputable def Ti (n : ℕ) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (fun i : Fin n => X i - C (i : K))

theorem Tn_Ti (n : ℕ) (p : MvPolynomial (Fin n) K) : Tn n (Ti n p) = p := by
  have h : (Tn n).comp (Ti n) = AlgHom.id K _ := by
    ext i; simp [Tn, Ti]
  exact AlgHom.congr_fun h p

theorem Ti_Tn (n : ℕ) (p : MvPolynomial (Fin n) K) : Ti n (Tn n p) = p := by
  have h : (Ti n).comp (Tn n) = AlgHom.id K _ := by
    ext i; simp [Tn, Ti]
  exact AlgHom.congr_fun h p

noncomputable def Esy (n : ℕ) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (fun i : Fin n => esymm (Fin n) K (i + 1))

theorem Esy_inj (n : ℕ) : Function.Injective (Esy (K := K) n) := by
  intro p q h
  apply (esymmAlgHom_fin_bijective K n).1
  apply Subtype.ext
  rw [esymmAlgHom_apply, esymmAlgHom_apply]
  exact h

theorem Esy_surj (n : ℕ) (Q : MvPolynomial (Fin n) K) (hQ : Q.IsSymmetric) :
    ∃ P, Esy n P = Q := by
  obtain ⟨P, hP⟩ := (esymmAlgHom_fin_bijective K n).2 ⟨Q, hQ⟩
  refine ⟨P, ?_⟩
  have := congrArg Subtype.val hP
  rw [esymmAlgHom_apply] at this
  exact this

theorem aeval_symmW {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) K) (hg : ∀ j, (g j).IsSymmetric)
    (P : MvPolynomial (Fin m) K) : (aeval g P).IsSymmetric := by
  intro σ
  rw [comp_aeval_apply]
  have h : (fun i => rename σ (g i)) = g := funext fun j => hg j σ
  rw [h]

theorem msE_cons {S : Type*} [CommRing S] (a : S) (s : Multiset S) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem univ_snoc_map {S : Type*} {n : ℕ} (v : Fin n → S) (b : S) :
    (Finset.univ.val.map (Fin.snoc v b : Fin (n + 1) → S)) = b ::ₘ Finset.univ.val.map v := by
  rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
  rw [Multiset.cons_coe]
  exact Multiset.coe_eq_coe.2 (List.perm_append_singleton b _)

theorem aeval_snoc_esymm {S : Type*} [CommRing S] [Algebra K S] (n : ℕ) (v : Fin n → S) (b : S)
    (k : ℕ) : aeval (Fin.snoc v b : Fin (n + 1) → S) (esymm (Fin (n + 1)) K (k + 1)) =
      aeval v (esymm (Fin n) K (k + 1)) + b * aeval v (esymm (Fin n) K k) := by
  rw [aeval_esymm_eq_multiset_esymm, aeval_esymm_eq_multiset_esymm,
    aeval_esymm_eq_multiset_esymm, univ_snoc_map, msE_cons]

/-! Part 1 -/

noncomputable def etil (n : ℕ) (b : K) : ℕ → MvPolynomial (Fin (n + 1)) K
  | 0 => 1
  | k + 1 => esymm (Fin (n + 1)) K (k + 1) - C b * etil n b k

theorem etil_symm (n : ℕ) (b : K) : ∀ k, (etil n b k).IsSymmetric
  | 0 => IsSymmetric.one
  | k + 1 => (esymm_isSymmetric _ _ _).sub ((IsSymmetric.C b).mul (etil_symm n b k))

theorem etil_res (n : ℕ) (b : K) : ∀ k,
    aeval (Fin.snoc X (C b) : Fin (n + 1) → MvPolynomial (Fin n) K) (etil n b k) =
      esymm (Fin n) K k
  | 0 => by simp [etil]
  | k + 1 => by
      rw [etil, map_sub, map_mul, aeval_C, etil_res n b k, aeval_snoc_esymm, aeval_X_left_apply,
        aeval_X_left_apply, algebraMap_eq]
      ring

theorem part1Q (n : ℕ) (a : K) (g : MvPolynomial (Fin n) K) (hg : isShiftedSymmetric g) :
    ∃ f : MvPolynomial (Fin (n + 1)) K, isShiftedSymmetric f ∧ constSpec n a f = g := by
  obtain ⟨P, hP⟩ := Esy_surj n _ hg
  let b : K := a - n
  let F : MvPolynomial (Fin (n + 1)) K := aeval (fun i : Fin n => etil n b (i + 1)) P
  refine ⟨Ti (n + 1) F, ?_, ?_⟩
  · show (Tn (n + 1) (Ti (n + 1) F)).IsSymmetric
    rw [Tn_Ti]
    exact aeval_symmW _ (fun j => etil_symm n b _) P
  · have key : (constSpec n a).comp (Ti (n + 1)) =
        (Ti n).comp (aeval (Fin.snoc X (C b) : Fin (n + 1) → MvPolynomial (Fin n) K)) := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [constSpec, Ti, b]
      · simp [constSpec, Ti]
    have h1 : constSpec n a (Ti (n + 1) F) =
        Ti n (aeval (Fin.snoc X (C b) : Fin (n + 1) → MvPolynomial (Fin n) K) F) :=
      AlgHom.congr_fun key F
    rw [h1]
    have h2 : aeval (Fin.snoc X (C b) : Fin (n + 1) → MvPolynomial (Fin n) K) F = Esy n P := by
      simp only [F, comp_aeval_apply, etil_res]
      rfl
    rw [h2, hP]
    exact Ti_Tn n g

/-! Part 2 -/

theorem eval_aevalW {n m : ℕ} (y : Fin n → K) (g : Fin m → MvPolynomial (Fin n) K)
    (f : MvPolynomial (Fin m) K) : eval y (aeval g f) = eval (fun i => eval y (g i)) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, eval_X, hp]

theorem part2Q (n : ℕ) (a : K) (f : MvPolynomial (Fin (n + 1)) K) (hf : isSlCenter f)
    (hg : isSlCenter (constSpec n a f)) : ∃ c : K, f = C c := by
  have hS : ∀ (σ : Equiv.Perm (Fin (n + 1))) (y : Fin (n + 1) → K),
      eval (fun i => y (σ i) + (i : K)) f = eval (fun i => y i + (i : K)) f := by
    intro σ y
    have h := congrArg (eval y) (hf.1 σ)
    rw [eval_rename, eval_aevalW, eval_aevalW] at h
    simpa using h
  have hT : ∀ (c : K) (y : Fin (n + 1) → K), eval (fun i => y i + c) f = eval y f := by
    intro c y
    have h := congrArg (eval y) (hf.2 c)
    rw [eval_aevalW] at h
    simpa using h
  have hcs : ∀ x : Fin n → K, eval x (constSpec n a f) = eval (Fin.snoc x a) f := by
    intro x
    rw [constSpec, eval_aevalW]
    refine congrArg (fun v => eval v f) ?_
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  have hG : ∀ (c : K) (x : Fin n → K),
      eval (Fin.snoc (fun i => x i + c) a : Fin (n + 1) → K) f = eval (Fin.snoc x a) f := by
    intro c x
    have h := congrArg (eval x) (hg.2 c)
    rw [eval_aevalW, hcs] at h
    rw [← hcs x, ← h]
    simp
  have hA : ∀ (x : Fin n → K) (t : K), eval (Fin.snoc x t : Fin (n + 1) → K) f =
      eval (Fin.snoc x a) f := by
    intro x t
    rw [← hT (a - t), ← hG (a - t) x]
    refine congrArg (fun v => eval v f) ?_
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  let φ : (Fin (n + 1) → K) → K := fun y => eval (fun i => y i + (i : K)) f
  have hlast : ∀ (y : Fin (n + 1) → K) (t : K), φ (Function.update y (Fin.last n) t) = φ y := by
    intro y t
    have e1 : (fun i => Function.update y (Fin.last n) t i + ((i : ℕ) : K)) =
        Fin.snoc (fun j : Fin n => y (Fin.castSucc j) + ((j : ℕ) : K)) (t + (n : K)) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp [Function.update_of_ne (Fin.castSucc_lt_last j).ne]
    have e2 : (fun i => y i + ((i : ℕ) : K)) =
        Fin.snoc (fun j : Fin n => y (Fin.castSucc j) + ((j : ℕ) : K)) (y (Fin.last n) + (n : K)) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    show eval _ f = eval _ f
    rw [e1, e2, hA _ (t + (n : K)), hA _ (y (Fin.last n) + (n : K))]
  have hupd : ∀ (y : Fin (n + 1) → K) (i : Fin (n + 1)) (t : K),
      φ (Function.update y i t) = φ y := by
    intro y i t
    have hs1 : ∀ y' : Fin (n + 1) → K, φ (y' ∘ Equiv.swap i (Fin.last n)) = φ y' :=
      fun y' => hS (Equiv.swap i (Fin.last n)) y'
    rw [← hs1, Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left, hlast, hs1]
  have hzero : ∀ (y : Fin (n + 1) → K) (s : Finset (Fin (n + 1))),
      φ (fun j => if j ∈ s then 0 else y j) = φ y := by
    intro y s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      have : (fun j => if j ∈ insert b s then (0 : K) else y j) =
          Function.update (fun j => if j ∈ s then 0 else y j) b 0 := by
        funext j
        by_cases hj : j = b
        · subst hj; simp
        · simp [Function.update_of_ne hj, hj]
      rw [this, hupd, ih]
  refine ⟨φ 0, ?_⟩
  haveI : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply MvPolynomial.funext
  intro z
  rw [eval_C]
  have h1 := hzero (fun i => z i - (i : K)) Finset.univ
  simp only [Finset.mem_univ, if_true] at h1
  have h2 : φ (fun i => z i - (i : K)) = eval z f := by
    show eval _ f = eval z f
    refine congrArg (fun v => eval v f) ?_
    funext i
    ring
  rw [← h2, ← h1]
  rfl

/-! Part 3 -/

noncomputable def rho (n : ℕ) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (fun i : Fin n => X i - C ((n : K)⁻¹) * ∑ j, X j)

noncomputable def Sly (n : ℕ) : MvPolynomial (Fin (n - 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (fun k : Fin (n - 1) => rho n (esymm (Fin n) K (k.val + 2)))

noncomputable def piW (n : ℕ) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n - 1)) K :=
  aeval (fun i : Fin n => if h : (i : ℕ) = 0 then 0 else X ⟨(i : ℕ) - 1, by omega⟩)

theorem cse_eq (n k : ℕ) :
    centeredShiftedEsymm (K := K) n k = Ti n (rho n (esymm (Fin n) K k)) := by
  rw [centeredShiftedEsymm, rho, comp_aeval_apply]
  refine congrArg (fun v => aeval v (esymm (Fin n) K k)) ?_
  funext i
  simp [Ti, map_sum]

theorem slBasis_eq (n : ℕ) (P : MvPolynomial (Fin (n - 1)) K) :
    slBasisMap (K := K) n P = Ti n (Sly n P) := by
  rw [Sly, comp_aeval_apply, slBasisMap]
  refine congrArg (fun v => aeval v P) ?_
  funext k
  rw [cse_eq]

theorem sumX_symm (n : ℕ) : (∑ j : Fin n, (X j : MvPolynomial (Fin n) K)).IsSymmetric := by
  intro σ
  rw [map_sum]
  simp only [rename_X]
  exact Equiv.sum_comp σ (fun j => (X j : MvPolynomial (Fin n) K))

theorem rho_symm (n k : ℕ) : (rho n (esymm (Fin n) K k)).IsSymmetric := by
  intro σ
  rw [rho, comp_aeval_apply]
  have h : (fun i => rename σ (X i - C ((n : K)⁻¹) * ∑ j : Fin n, (X j : MvPolynomial (Fin n) K))) =
      (fun i => X i - C ((n : K)⁻¹) * ∑ j : Fin n, (X j : MvPolynomial (Fin n) K)) ∘ σ := by
    funext i
    simp only [map_sub, map_mul, rename_X, rename_C, Function.comp_apply]
    rw [sumX_symm n σ]
  rw [h, ← aeval_rename, esymm_isSymmetric (Fin n) K k σ]

theorem tau_cse (n : ℕ) (hn : 1 ≤ n) (c : K) (k : ℕ) :
    aeval (fun i : Fin n => X i + C c) (centeredShiftedEsymm (K := K) n k) =
      centeredShiftedEsymm n k := by
  haveI : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  rw [centeredShiftedEsymm, comp_aeval_apply]
  refine congrArg (fun v => aeval v (esymm (Fin n) K k)) ?_
  funext i
  apply MvPolynomial.funext
  intro z
  have hn' : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp [map_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  field_simp
  ring

theorem slBasis_center (n : ℕ) (hn : 1 ≤ n) (P : MvPolynomial (Fin (n - 1)) K) :
    isSlCenter (slBasisMap (K := K) n P) := by
  constructor
  · show (Tn n (slBasisMap n P)).IsSymmetric
    rw [slBasis_eq, Tn_Ti, Sly]
    exact aeval_symmW _ (fun k => rho_symm n _) P
  · intro c
    rw [slBasisMap, comp_aeval_apply]
    refine congrArg (fun v => aeval v P) ?_
    funext k
    exact tau_cse n hn c _

theorem rho_e1 (n : ℕ) (hn : 1 ≤ n) :
    rho n (∑ j : Fin n, (X j : MvPolynomial (Fin n) K)) = 0 := by
  haveI : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply MvPolynomial.funext
  intro z
  have hn' : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp [rho, map_sum, Finset.sum_sub_distrib]
  field_simp
  ring

theorem rhoEsy (n : ℕ) (hn : 1 ≤ n) (P0 : MvPolynomial (Fin n) K) :
    Sly n (piW n P0) = rho n (Esy n P0) := by
  rw [piW, comp_aeval_apply, Esy, comp_aeval_apply]
  refine congrArg (fun v => aeval v P0) ?_
  funext i
  by_cases h : (i : ℕ) = 0
  · simp only [h, dif_pos, map_zero, zero_add]
    rw [esymm_one, rho_e1 n hn]
  · simp only [h, dif_neg, not_false_eq_true, Sly, aeval_X]
    congr 2
    omega

theorem slBasis_gen (n : ℕ) (hn : 1 ≤ n) (f : MvPolynomial (Fin n) K) (hf : isSlCenter f) :
    ∃ P, slBasisMap n P = f := by
  haveI : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hQs : (Tn n f).IsSymmetric := hf.1
  have hQt : ∀ c : K, aeval (fun i : Fin n => X i + C c) (Tn n f) = Tn n f := by
    intro c
    have hcomm : (aeval (fun i : Fin n => (X i + C c : MvPolynomial (Fin n) K))).comp (Tn n) =
        (Tn n).comp (aeval (fun i : Fin n => X i + C c)) := by
      ext i
      simp [Tn]
      ring
    have := AlgHom.congr_fun hcomm f
    simp only [AlgHom.comp_apply] at this
    rw [this, hf.2 c]
  have hrho : rho n (Tn n f) = Tn n f := by
    apply MvPolynomial.funext
    intro z
    have h := congrArg (eval z) (hQt (-((n : K)⁻¹ * ∑ j, z j)))
    rw [eval_aevalW] at h
    rw [rho, eval_aevalW, ← h]
    refine congrArg (fun v => eval v (Tn n f)) ?_
    funext i
    simp [map_sum]
    ring
  obtain ⟨P0, hP0⟩ := Esy_surj n _ hQs
  refine ⟨piW n P0, ?_⟩
  rw [slBasis_eq, rhoEsy n hn P0, hP0, hrho, Ti_Tn]

theorem rho_sub_mem (n : ℕ) (p : MvPolynomial (Fin n) K) :
    rho n p - p ∈ Ideal.span {(∑ j : Fin n, (X j : MvPolynomial (Fin n) K))} := by
  have hz : Ideal.Quotient.mk (Ideal.span {(∑ j : Fin n, (X j : MvPolynomial (Fin n) K))})
      (∑ j : Fin n, (X j : MvPolynomial (Fin n) K)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have h : (Ideal.Quotient.mkₐ K (Ideal.span {(∑ j : Fin n, (X j : MvPolynomial (Fin n) K))})).comp
      (rho n) = Ideal.Quotient.mkₐ K _ := by
    ext i
    simp only [AlgHom.comp_apply, rho, aeval_X, Ideal.Quotient.mkₐ_eq_mk, map_sub, map_mul, hz,
      mul_zero, sub_zero]
  rw [← Ideal.Quotient.eq]
  have := AlgHom.congr_fun h p
  simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using this

theorem Sly_inj (n : ℕ) (hn : 1 ≤ n) : Function.Injective (Sly (K := K) n) := by
  have hθ : ∀ j : Fin (n - 1), ∃ θ, Esy n θ = rho n (esymm (Fin n) K (j.val + 2)) :=
    fun j => Esy_surj n _ (rho_symm n _)
  choose θ hθ using hθ
  have hEΘ : ∀ P, Esy n (aeval θ P) = Sly n P := by
    intro P
    rw [comp_aeval_apply, Sly]
    refine congrArg (fun v => aeval v P) ?_
    funext j
    exact hθ j
  have he1 : (∑ j : Fin n, (X j : MvPolynomial (Fin n) K)) ≠ 0 := by
    intro h
    have := congrArg (eval (fun _ => (1 : K))) h
    simp at this
    omega
  have hπΘ : ∀ P, piW n (aeval θ P) = P := by
    intro P
    have : (piW n).comp (aeval θ) = AlgHom.id K _ := by
      ext j
      simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
      obtain ⟨R, hR⟩ := Ideal.mem_span_singleton'.1 (rho_sub_mem n (esymm (Fin n) K (j.val + 2)))
      have hRs : R.IsSymmetric := by
        intro σ
        have h1 : rename σ (R * ∑ j : Fin n, (X j : MvPolynomial (Fin n) K)) =
            R * ∑ j : Fin n, (X j : MvPolynomial (Fin n) K) := by
          rw [hR]
          exact ((rho_symm n _).sub (esymm_isSymmetric _ _ _)) σ
        rw [map_mul, sumX_symm n σ] at h1
        exact mul_right_cancel₀ he1 h1
      obtain ⟨R', hR'⟩ := Esy_surj n R hRs
      have hj1 : j.val + 1 < n := by omega
      have key : θ j = X ⟨j.val + 1, hj1⟩ + R' * X ⟨0, by omega⟩ := by
        apply Esy_inj n
        rw [map_add, map_mul, hθ, hR', Esy, aeval_X, aeval_X]
        simp only [zero_add, esymm_one]
        rw [hR]
        ring
      rw [key, map_add, map_mul, piW, aeval_X, aeval_X]
      simp
    exact AlgHom.congr_fun this P
  intro P Q hPQ
  have h1 : aeval θ P = aeval θ Q := Esy_inj n (by rw [hEΘ, hEΘ, hPQ])
  rw [← hπΘ P, ← hπΘ Q, h1]

theorem part3Q (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (slBasisMap (K := K) n) ∧
      ∀ f : MvPolynomial (Fin n) K, isSlCenter f ↔ ∃ P, slBasisMap n P = f := by
  refine ⟨fun P Q h => Sly_inj n hn ?_, fun f => ⟨slBasis_gen n hn f, ?_⟩⟩
  · rw [slBasis_eq, slBasis_eq] at h
    have := congrArg (Tn n) h
    rwa [Tn_Ti, Tn_Ti] at this
  · rintro ⟨P, rfl⟩
    exact slBasis_center n hn P

/-! Part 4 -/

theorem gsumW (n : ℕ) : (∑ i : Fin n, ((i : ℕ) : K)) * 2 = (n : K) * ((n : K) - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : K)) n]
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring

theorem eval_snocX {n : ℕ} (z : Fin n → K) (m : MvPolynomial (Fin n) K) :
    (fun i => eval z ((Fin.snoc (fun i : Fin n => X i) m : Fin (n + 1) → MvPolynomial (Fin n) K) i))
      = Fin.snoc z (eval z m) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

theorem bary_u (n : ℕ) (hn : 1 ≤ n) :
    (fun i : Fin (n + 1) => barySpec (K := K) n ((X i - C ((i : ℕ) : K)) -
        C (((n + 1 : ℕ) : K)⁻¹) * ∑ j : Fin (n + 1), (X j - C ((j : ℕ) : K)))) =
      Fin.snoc (fun i : Fin n => (X i - C ((i : ℕ) : K)) -
        C ((n : K)⁻¹) * ∑ j : Fin n, (X j - C ((j : ℕ) : K))) 0 := by
  haveI : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hn' : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : K) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hG := gsumW (K := K) n
  have hG' : (∑ i : Fin n, ((i : ℕ) : K)) = (n : K) * ((n : K) - 1) / 2 := by
    rw [← hG]; ring
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · apply MvPolynomial.funext
    intro z
    rw [barySpec, eval_aevalW, eval_snocX]
    simp [Fin.sum_univ_castSucc, Finset.sum_sub_distrib, hG']
    field_simp
    ring
  · apply MvPolynomial.funext
    intro z
    rw [barySpec, eval_aevalW, eval_snocX]
    simp [Fin.sum_univ_castSucc, Finset.sum_sub_distrib, hG']
    field_simp
    ring

theorem esymm_bigW (n m : ℕ) (h : n < m) : esymm (Fin n) K m = 0 := by
  rw [esymm, Finset.powersetCard_eq_empty.2 (by simpa using h), Finset.sum_empty]

theorem bary_cse (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    barySpec (K := K) n (centeredShiftedEsymm (n + 1) k) = centeredShiftedEsymm n k := by
  rw [centeredShiftedEsymm, comp_aeval_apply, bary_u n hn, centeredShiftedEsymm]
  cases k with
  | zero => simp
  | succ k => rw [aeval_snoc_esymm, zero_mul, add_zero]

theorem part4Q (n : ℕ) (hn : 1 ≤ n) :
      (∀ f : MvPolynomial (Fin (n + 1)) K, isSlCenter f → isSlCenter (barySpec n f)) ∧
      (∀ g : MvPolynomial (Fin n) K, isSlCenter g →
        ∃ f : MvPolynomial (Fin (n + 1)) K, isSlCenter f ∧ barySpec n f = g) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ n →
        barySpec n (centeredShiftedEsymm (K := K) (n + 1) k) = centeredShiftedEsymm n k) ∧
      barySpec n (centeredShiftedEsymm (K := K) (n + 1) (n + 1)) = 0 := by
  have hbs : ∀ P : MvPolynomial (Fin (n + 1 - 1)) K, barySpec n (slBasisMap (n + 1) P) =
      aeval (fun k : Fin (n + 1 - 1) => centeredShiftedEsymm (K := K) n (k.val + 2)) P := by
    intro P
    rw [slBasisMap, comp_aeval_apply]
    refine congrArg (fun v => aeval v P) ?_
    funext k
    exact bary_cse n hn _
  refine ⟨?_, ?_, fun k _ _ => bary_cse n hn k, ?_⟩
  · intro f hf
    obtain ⟨P, rfl⟩ := ((part3Q (n + 1) (by omega)).2 f).1 hf
    rw [hbs]
    refine ((part3Q n hn).2 _).2 ⟨aeval (fun k : Fin (n + 1 - 1) =>
      if h : k.val + 2 ≤ n then (X ⟨k.val, by omega⟩ : MvPolynomial (Fin (n - 1)) K) else 0) P, ?_⟩
    rw [slBasisMap, comp_aeval_apply]
    refine congrArg (fun v => aeval v P) ?_
    funext k
    by_cases h : k.val + 2 ≤ n
    · simp only [h, dif_pos, aeval_X]
    · simp only [h, dif_neg, not_false_eq_true, map_zero]
      rw [centeredShiftedEsymm, esymm_bigW n _ (by omega), map_zero]
  · intro g hg
    obtain ⟨P, rfl⟩ := ((part3Q n hn).2 g).1 hg
    refine ⟨slBasisMap (n + 1) (rename (fun k : Fin (n - 1) =>
      (⟨k.val, by omega⟩ : Fin (n + 1 - 1))) P), slBasis_center (n + 1) (by omega) _, ?_⟩
    rw [hbs, aeval_rename, slBasisMap]
    rfl
  · rw [bary_cse n hn, centeredShiftedEsymm, esymm_bigW n _ (by omega), map_zero]

end W24Q

theorem OMA.solution : type_of% @OMA.S_mo_260723.main := by
  intro K _ _
  exact ⟨fun n a g hg => W24Q.part1Q n a g hg, fun n a f hf hg => W24Q.part2Q n a f hf hg,
    fun n hn => W24Q.part3Q n hn, fun n hn => W24Q.part4Q n hn⟩

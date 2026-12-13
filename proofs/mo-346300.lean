import OMAStatements.S_mo_346300
import Mathlib

-- Credit: @pankajarm

namespace OMA.X346300

open OMA.S_mo_346300

section EvalLemmas

variable {W : WeightMonoid} {R : Type} [CommRing R] [DecidableEq W.Λ] {V : W.Λ → RMod R}

theorem rmod_smul_zero (M : RMod R) (r : R) : M.smul r M.zero = M.zero := by
  rw [← M.zero_smul M.zero, ← M.mul_smul, mul_zero]

theorem rmod_left_comm (M : RMod R) (x y z : M.carrier) :
    M.add x (M.add y z) = M.add y (M.add x z) := by
  rw [← M.add_assoc, ← M.add_assoc, M.add_comm x y]

theorem evalAt_nil' (ω : W.Λ) : evalAt (V := V) ω [] = (V ω).zero := rfl

theorem evalAt_cons' (ω : W.Λ) (t : Σ lam : W.Λ, (V lam).carrier) (l : HomSum W V) :
    evalAt ω (t :: l) =
      if h : t.1 = ω then (V ω).add (h ▸ t.2) (evalAt ω l) else evalAt ω l := rfl

theorem evalAt_append' (ω : W.Λ) (l₁ l₂ : HomSum W V) :
    evalAt ω (l₁ ++ l₂) = (V ω).add (evalAt ω l₁) (evalAt ω l₂) := by
  induction l₁ with
  | nil => simp [evalAt_nil', (V ω).zero_add]
  | cons t l ih =>
    rw [List.cons_append, evalAt_cons', evalAt_cons', ih]
    split
    · rw [(V ω).add_assoc]
    · rfl

theorem evalAt_perm' (ω : W.Λ) {l₁ l₂ : HomSum W V} (p : l₁.Perm l₂) :
    evalAt ω l₁ = evalAt ω l₂ := by
  induction p with
  | nil => rfl
  | cons t _ ih => rw [evalAt_cons', evalAt_cons', ih]
  | swap a b l =>
    rw [evalAt_cons', evalAt_cons', evalAt_cons', evalAt_cons']
    split <;> split <;> try rfl
    exact rmod_left_comm _ _ _ _
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem evalAt_flatMap_congr' {α : Type} (ω : W.Λ) (l : List α) (f g : α → HomSum W V)
    (h : ∀ a ∈ l, evalAt ω (f a) = evalAt ω (g a)) :
    evalAt ω (l.flatMap f) = evalAt ω (l.flatMap g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, evalAt_append', evalAt_append',
      h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem flatMap_swap_perm {α β γ : Type} (l₁ : List α) (l₂ : List β) (f : α → β → List γ) :
    (l₁.flatMap (fun a => l₂.flatMap (fun b => f a b))).Perm
      (l₂.flatMap (fun b => l₁.flatMap (fun a => f a b))) := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (ih.append_left _).trans (List.flatMap_append_perm _ _ _)

theorem evalAt_scale' (ω : W.Λ) (s : W.Λ → R) (L : HomSum W V) :
    evalAt ω (L.map (fun t => (⟨t.1, (V t.1).smul (s t.1) t.2⟩ : Σ lam : W.Λ, (V lam).carrier))) =
      (V ω).smul (s ω) (evalAt ω L) := by
  induction L with
  | nil => simp [evalAt_nil', rmod_smul_zero]
  | cons t l ih =>
    obtain ⟨a, v⟩ := t
    rw [List.map_cons, evalAt_cons', evalAt_cons', ih]
    by_cases h : a = ω
    · subst h
      simp [(V a).smul_add]
    · simp [h]

end EvalLemmas

section Alg

variable {W : WeightMonoid} {R : Type} [CommRing R] [DecidableEq W.Λ]

theorem mulHom_eq_scale (A : WeightDecompAlg W R) (q : R) (l m : W.Λ)
    (f : (A.V l).carrier) (g : (A.V m).carrier) :
    mulHom A q l m f g =
      ((A.decomp l m).map (fun nu =>
        (⟨nu, A.proj l m nu f g⟩ : Σ lam : W.Λ, (A.V lam).carrier))).map
        (fun t => ⟨t.1, (A.V t.1).smul (q ^ (W.chi l + W.chi m - W.chi t.1)) t.2⟩) := by
  simp [mulHom, List.map_map, Function.comp_def]

theorem comm_pair (A : WeightDecompAlg W R) (q : R) (ω l m : W.Λ)
    (f : (A.V l).carrier) (g : (A.V m).carrier) :
    evalAt ω (mulHom A q l m f g) = evalAt ω (mulHom A q m l g f) := by
  rw [mulHom_eq_scale, mulHom_eq_scale,
    evalAt_scale' (V := A.V) ω (fun nu => q ^ (W.chi l + W.chi m - W.chi nu)),
    evalAt_scale' (V := A.V) ω (fun nu => q ^ (W.chi m + W.chi l - W.chi nu)), A.mul_comm_hom,
    Nat.add_comm (W.chi l)]

theorem assoc_list_left (A : WeightDecompAlg W R) (q : R) (l m r : W.Λ)
    (f : (A.V l).carrier) (g : (A.V m).carrier) (h : (A.V r).carrier) :
    (mulHom A q l m f g).flatMap (fun t => mulHom A q t.1 r t.2 h) =
      ((A.decomp l m).flatMap (fun nu =>
        (A.decomp nu r).map (fun tau =>
          (⟨tau, A.proj nu r tau (A.proj l m nu f g) h⟩ : Σ lam : W.Λ, (A.V lam).carrier)))).map
        (fun t => ⟨t.1, (A.V t.1).smul
          (q ^ (W.chi l + W.chi m + W.chi r - W.chi t.1)) t.2⟩) := by
  rw [List.map_flatMap]
  unfold mulHom
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro nu hnu
  rw [List.map_map]
  apply List.map_congr_left
  intro tau htau
  have h1 := A.chi_le l m nu hnu
  have h2 := A.chi_le nu r tau htau
  simp only [Function.comp_apply, A.proj_smul_left, ← (A.V tau).mul_smul, ← pow_add]
  congr 3
  omega

theorem assoc_list_right (A : WeightDecompAlg W R) (q : R) (l m r : W.Λ)
    (f : (A.V l).carrier) (g : (A.V m).carrier) (h : (A.V r).carrier) :
    (mulHom A q m r g h).flatMap (fun t => mulHom A q l t.1 f t.2) =
      ((A.decomp m r).flatMap (fun nu =>
        (A.decomp l nu).map (fun tau =>
          (⟨tau, A.proj l nu tau f (A.proj m r nu g h)⟩ : Σ lam : W.Λ, (A.V lam).carrier)))).map
        (fun t => ⟨t.1, (A.V t.1).smul
          (q ^ (W.chi l + W.chi m + W.chi r - W.chi t.1)) t.2⟩) := by
  rw [List.map_flatMap]
  unfold mulHom
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro nu hnu
  rw [List.map_map]
  apply List.map_congr_left
  intro tau htau
  have h1 := A.chi_le m r nu hnu
  have h2 := A.chi_le l nu tau htau
  simp only [Function.comp_apply, A.proj_smul_right, ← (A.V tau).mul_smul, ← pow_add]
  congr 3
  omega

theorem assoc_triple (A : WeightDecompAlg W R) (q : R) (ω l m r : W.Λ)
    (f : (A.V l).carrier) (g : (A.V m).carrier) (h : (A.V r).carrier) :
    evalAt ω ((mulHom A q l m f g).flatMap (fun t => mulHom A q t.1 r t.2 h)) =
      evalAt ω ((mulHom A q m r g h).flatMap (fun t => mulHom A q l t.1 f t.2)) := by
  rw [assoc_list_left, assoc_list_right,
    evalAt_scale' (V := A.V) ω (fun nu => q ^ (W.chi l + W.chi m + W.chi r - W.chi nu)),
    evalAt_scale' (V := A.V) ω (fun nu => q ^ (W.chi l + W.chi m + W.chi r - W.chi nu)),
    A.mul_assoc_hom]

theorem part1 (W : WeightMonoid) (R : Type) [CommRing R] [DecidableEq W.Λ]
    (A : WeightDecompAlg W R) (q : R) :
      (∀ (x y z : HomSum W A.V) (ω : W.Λ),
        evalAt ω (mulSum A q (mulSum A q x y) z) =
          evalAt ω (mulSum A q x (mulSum A q y z))) ∧
      (∀ (x y : HomSum W A.V) (ω : W.Λ),
        evalAt ω (mulSum A q x y) = evalAt ω (mulSum A q y x)) ∧
      (∀ (x : HomSum W A.V) (ω : W.Λ),
        evalAt ω (mulSum A q (oneSum A) x) = evalAt ω x ∧
        evalAt ω (mulSum A q x (oneSum A)) = evalAt ω x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z ω
    unfold mulSum
    simp only [List.flatMap_assoc]
    apply evalAt_flatMap_congr'
    intro tx _
    apply evalAt_flatMap_congr'
    intro ty _
    rw [evalAt_perm' ω (flatMap_swap_perm _ _ _)]
    apply evalAt_flatMap_congr'
    intro tz _
    exact assoc_triple A q ω tx.1 ty.1 tz.1 tx.2 ty.2 tz.2
  · intro x y ω
    unfold mulSum
    rw [evalAt_perm' ω (flatMap_swap_perm _ _ _)]
    apply evalAt_flatMap_congr'
    intro ty _
    apply evalAt_flatMap_congr'
    intro tx _
    exact comm_pair A q ω _ _ _ _
  · intro x ω
    constructor
    · congr 1
      simp [mulSum, oneSum, mulHom, A.decomp_zero_left, A.proj_one_left, W.chi_zero,
        (A.V _).one_smul]
    · congr 1
      simp [mulSum, oneSum, mulHom, A.decomp_zero_right, A.proj_one_right, W.chi_zero,
        (A.V _).one_smul]

theorem part2 (W : WeightMonoid) (R : Type) [CommRing R] [DecidableEq W.Λ]
    (A : WeightDecompAlg W R) (u uInv : R) (hu : u * uInv = 1) :
      (∀ (x y : HomSum W A.V) (ω : W.Λ),
        evalAt ω (scaleSum A u (mulSum A u x y)) =
          evalAt ω (mulSum A 1 (scaleSum A u x) (scaleSum A u y))) ∧
      (∀ (x : HomSum W A.V) (ω : W.Λ),
        evalAt ω (scaleSum A uInv (scaleSum A u x)) = evalAt ω x ∧
        evalAt ω (scaleSum A u (scaleSum A uInv x)) = evalAt ω x) := by
  refine ⟨?_, ?_⟩
  · intro x y ω
    congr 1
    unfold scaleSum mulSum
    rw [List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr
    intro tx _
    rw [List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr
    intro ty _
    unfold mulHom
    rw [List.map_map]
    apply List.map_congr_left
    intro nu hnu
    have h1 := A.chi_le _ _ nu hnu
    simp only [Function.comp_apply, A.proj_smul_left, A.proj_smul_right, one_pow,
      (A.V nu).one_smul, ← (A.V nu).mul_smul, ← pow_add]
    congr 3
    omega
  · intro x ω
    constructor
    · congr 1
      unfold scaleSum
      rw [List.map_map]
      conv_rhs => rw [← List.map_id x]
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, ← (A.V t.1).mul_smul, ← mul_pow, mul_comm uInv, hu,
        one_pow, (A.V t.1).one_smul, id]
    · congr 1
      unfold scaleSum
      rw [List.map_map]
      conv_rhs => rw [← List.map_id x]
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, ← (A.V t.1).mul_smul, ← mul_pow, hu,
        one_pow, (A.V t.1).one_smul, id]

theorem evalAt_map_sigma {V : W.Λ → RMod R} (ω : W.Λ) (F : ∀ nu : W.Λ, (V nu).carrier)
    (l : List W.Λ) :
    evalAt ω (l.map (fun nu => (⟨nu, F nu⟩ : Σ lam : W.Λ, (V lam).carrier))) =
      l.foldr (fun nu acc => if nu = ω then (V ω).add (F ω) acc else acc) (V ω).zero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, evalAt_cons', ih, List.foldr_cons]
    by_cases h : a = ω
    · subst h
      simp
    · simp [h]

theorem foldr_count_zero (M : RMod R) (ω : W.Λ) (X : M.carrier) (l : List W.Λ)
    (h : ω ∈ l → X = M.zero) :
    l.foldr (fun nu acc => if nu = ω then M.add X acc else acc) M.zero = M.zero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, ih (fun hm => h (by simp [hm]))]
    split
    · rename_i ha
      rw [h (by simp [ha]), M.zero_add]
    · rfl

theorem foldr_count_one (M : RMod R) (ω : W.Λ) (X : M.carrier) (l : List W.Λ)
    (h : l.count ω = 1) :
    l.foldr (fun nu acc => if nu = ω then M.add X acc else acc) M.zero = X := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons]
    by_cases ha : a = ω
    · subst ha
      rw [if_pos rfl, foldr_count_zero M a X l, M.add_zero]
      intro hm
      rw [List.count_cons_self] at h
      have := List.count_pos_iff.mpr hm
      omega
    · rw [if_neg ha]
      apply ih
      simpa [List.count_cons, ha] using h

theorem part3 (W : WeightMonoid) (R : Type) [CommRing R] [DecidableEq W.Λ]
    (A : WeightDecompAlg W R) (lam mu : W.Λ)
    (f : (A.V lam).carrier) (g : (A.V mu).carrier) :
      evalAt (W.add lam mu) (mulHom A 0 lam mu f g) = A.proj lam mu (W.add lam mu) f g ∧
      ∀ ω : W.Λ, ω ≠ W.add lam mu → evalAt ω (mulHom A 0 lam mu f g) = (A.V ω).zero := by
  unfold mulHom
  constructor
  · rw [evalAt_map_sigma (V := A.V) (W.add lam mu)
      (fun nu => (A.V nu).smul ((0 : R) ^ (W.chi lam + W.chi mu - W.chi nu))
        (A.proj lam mu nu f g))]
    rw [foldr_count_one _ _ _ _ (A.top_count lam mu)]
    simp [W.chi_add, (A.V _).one_smul]
  · intro ω hω
    rw [evalAt_map_sigma (V := A.V) ω
      (fun nu => (A.V nu).smul ((0 : R) ^ (W.chi lam + W.chi mu - W.chi nu))
        (A.proj lam mu nu f g))]
    apply foldr_count_zero
    intro hm
    have h1 := A.chi_le lam mu ω hm
    have h2 : W.chi ω ≠ W.chi lam + W.chi mu := fun he => hω (A.top_unique lam mu ω hm he)
    rw [zero_pow (by omega), (A.V ω).zero_smul]

end Alg

theorem sumRange_aux (N c : Nat) (h : N ≤ c) :
    2 * ((List.range N).map (fun j => c - j)).sum + N * N = 2 * N * c + N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have := ih (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, c = N + 1 + d := ⟨c - (N + 1), by omega⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this ⊢
    have e : N + 1 + d - N = d + 1 := by omega
    rw [e]
    nlinarith

theorem tri (N : Nat) : 2 * ((List.range N).map (fun j => N - j)).sum = N * N + N := by
  have := sumRange_aux N N le_rfl
  nlinarith

theorem part4a (n : Nat) :
    (sl2BasisOfDeg n).length = (n + 1) * (n + 1) ∧
        ∀ b ∈ sl2BasisOfDeg n, b.deg = n := by
  constructor
  · cases n with
    | zero => decide
    | succ m =>
      simp only [sl2BasisOfDeg, List.length_append, List.length_flatMap, List.length_map,
        List.length_range]
      have h1 := tri (m + 1 + 1)
      have h2 := tri (m + 1)
      nlinarith
  · intro b hb
    cases n with
    | zero =>
      simp [sl2BasisOfDeg] at hb
      subst hb
      rfl
    | succ m =>
      simp only [sl2BasisOfDeg, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range] at hb
      rcases hb with ⟨j, hj, k, hk, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
      · simp only [SL2Basis.deg]; omega
      · simp only [SL2Basis.deg]; omega

theorem part4b (R : Type) [CommRing R] (q : R) (b : SL2Basis) :
    sl2Coeff (mulSL2 q (genA R) (genD R)) b - sl2Coeff (mulSL2 q (genB R) (genC R)) b =
          q * q * sl2Coeff (genOne R) b := by
  simp only [mulSL2, genA, genB, genC, genD, genOne, mulSL2Basis, reduceSL2, sl2Coeff,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.append_nil, List.foldr_cons, List.foldr_nil]
  split_ifs <;> ring

def nfSL2 (A B C D : Nat) : SL2Basis :=
  if D < A then SL2Basis.aSide (A - D - 1) (B + D) (C + D)
  else SL2Basis.dSide (B + A) (C + A) (D - A)

theorem sl2Coeff_append {R : Type} [CommRing R] (l₁ l₂ : SL2Lin R) (b : SL2Basis) :
    sl2Coeff (l₁ ++ l₂) b = sl2Coeff l₁ b + sl2Coeff l₂ b := by
  induction l₁ with
  | nil => simp [sl2Coeff]
  | cons t l ih =>
    simp only [sl2Coeff, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih]
    split_ifs <;> ring

theorem sl2Coeff_map_zero {R : Type} [CommRing R] (l : SL2Lin R) (b : SL2Basis) :
    sl2Coeff (l.map (fun t => ((0 : R) * 0 * t.1, t.2))) b = 0 := by
  induction l with
  | nil => simp [sl2Coeff]
  | cons t l ih =>
    simp only [sl2Coeff, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    split_ifs <;> ring

theorem coeff_reduce0 {R : Type} [CommRing R] (A : Nat) :
    ∀ (B C D : Nat) (b : SL2Basis),
      sl2Coeff (reduceSL2 (0 : R) A B C D) b = if nfSL2 A B C D = b then 1 else 0 := by
  induction A with
  | zero =>
    intro B C D b
    simp [reduceSL2, sl2Coeff, nfSL2]
  | succ A ih =>
    intro B C D b
    cases D with
    | zero =>
      simp [reduceSL2, sl2Coeff, nfSL2]
    | succ D =>
      rw [reduceSL2, sl2Coeff_append, sl2Coeff_map_zero, add_zero, ih]
      have e : nfSL2 A (B + 1) (C + 1) D = nfSL2 (A + 1) B C (D + 1) := by
        unfold nfSL2
        by_cases h : D < A
        · rw [if_pos h, if_pos (by omega)]
          congr 1 <;> omega
        · rw [if_neg h, if_neg (by omega)]
          congr 1 <;> omega
      rw [e]

theorem limit_eq_nf (b₁ b₂ : SL2Basis) :
    ∃ A B C D, mulSL2Limit b₁ b₂ = nfSL2 A B C D ∧
      ∀ (R : Type) [CommRing R] (q : R), mulSL2Basis q b₁ b₂ = reduceSL2 q A B C D := by
  cases b₁ <;> cases b₂ <;> exact ⟨_, _, _, _, rfl, fun _ _ _ => rfl⟩

theorem part4c (R : Type) [CommRing R] (b₁ b₂ b : SL2Basis) :
    sl2Coeff (mulSL2Basis (R := R) 0 b₁ b₂) b = if mulSL2Limit b₁ b₂ = b then 1 else 0 := by
  obtain ⟨A, B, C, D, h1, h2⟩ := limit_eq_nf b₁ b₂
  rw [h1, h2, coeff_reduce0]

def segreToSL2' (m : SegreMon) : SL2Basis :=
  if m.f2 < m.e1 then SL2Basis.aSide (m.e1 - m.f2 - 1) m.f2 m.e2
  else SL2Basis.dSide m.e1 m.f1 (m.e2 - m.f1)

theorem segre_ext (m₁ m₂ : SegreMon) (h1 : m₁.e1 = m₂.e1) (h2 : m₁.e2 = m₂.e2)
    (h3 : m₁.f1 = m₂.f1) (h4 : m₁.f2 = m₂.f2) : m₁ = m₂ := by
  cases m₁; cases m₂; simp_all

theorem segre_nf (A B C D : Nat) :
    sl2ToSegre (nfSL2 A B C D) = ⟨A + B, C + D, A + C, B + D, by omega⟩ := by
  unfold nfSL2
  split_ifs with h
  · apply segre_ext <;> simp [sl2ToSegre] <;> omega
  · apply segre_ext <;> simp [sl2ToSegre] <;> omega

theorem part4d : ∃ segreToSL2 : SegreMon → SL2Basis,
        (∀ b, segreToSL2 (sl2ToSegre b) = b) ∧
        (∀ m, sl2ToSegre (segreToSL2 m) = m) ∧
        (∀ b₁ b₂, sl2ToSegre (mulSL2Limit b₁ b₂) = (sl2ToSegre b₁).mul (sl2ToSegre b₂)) := by
  refine ⟨segreToSL2', ?_, ?_, ?_⟩
  · intro b
    cases b with
    | aSide i j k =>
      have h : (sl2ToSegre (SL2Basis.aSide i j k)).f2 < (sl2ToSegre (SL2Basis.aSide i j k)).e1 := by
        change j < i + 1 + j
        omega
      rw [segreToSL2', if_pos h]
      have e1 : (sl2ToSegre (SL2Basis.aSide i j k)).e1 = i + 1 + j := rfl
      have e2 : (sl2ToSegre (SL2Basis.aSide i j k)).e2 = k := rfl
      have e4 : (sl2ToSegre (SL2Basis.aSide i j k)).f2 = j := rfl
      rw [e1, e2, e4, SL2Basis.aSide.injEq]
      omega
    | dSide j k l =>
      have h : ¬ (sl2ToSegre (SL2Basis.dSide j k l)).f2 < (sl2ToSegre (SL2Basis.dSide j k l)).e1 := by
        change ¬ (j + l < j)
        omega
      rw [segreToSL2', if_neg h]
      have e1 : (sl2ToSegre (SL2Basis.dSide j k l)).e1 = j := rfl
      have e2 : (sl2ToSegre (SL2Basis.dSide j k l)).e2 = k + l := rfl
      have e3 : (sl2ToSegre (SL2Basis.dSide j k l)).f1 = k := rfl
      rw [e1, e2, e3, SL2Basis.dSide.injEq]
      omega
  · intro m
    obtain ⟨e1, e2, f1, f2, bal⟩ := m
    simp only [segreToSL2']
    split_ifs with h
    · apply segre_ext <;> simp [sl2ToSegre] <;> omega
    · apply segre_ext <;> simp [sl2ToSegre] <;> omega
  · intro b₁ b₂
    obtain ⟨A, B, C, D, h1, -⟩ := limit_eq_nf b₁ b₂
    rw [h1, segre_nf]
    cases b₁ <;> cases b₂ <;> simp only [mulSL2Limit, nfSL2] at h1 <;>
      apply segre_ext <;> simp [SegreMon.mul, sl2ToSegre] <;> split_ifs at h1 <;>
      simp_all <;> omega

theorem part4e (R : Type) [CommRing R] :
        (sl2Eq (0 : R) 0 0 0 0 = 0 ∧ sl2Grad (0 : R) 0 0 0 = (0, 0, 0, 0)) ∧
        ((1 : R) ≠ 0 → ∀ a b c d : R, sl2Eq 1 a b c d = 0 → sl2Grad a b c d ≠ (0, 0, 0, 0)) := by
  refine ⟨⟨by simp [sl2Eq], by simp [sl2Grad]⟩, ?_⟩
  intro h1 a b c d he hg
  simp only [sl2Grad, Prod.mk.injEq, neg_eq_zero] at hg
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hg
  apply h1
  simp [sl2Eq] at he
  exact he

end OMA.X346300

open OMA.S_mo_346300 in
theorem OMA.solution : type_of% @OMA.S_mo_346300.main :=
  ⟨fun W R _ _ A q => OMA.X346300.part1 W R A q,
   fun W R _ _ A u uInv hu => OMA.X346300.part2 W R A u uInv hu,
   fun W R _ _ A lam mu f g => OMA.X346300.part3 W R A lam mu f g,
   ⟨OMA.X346300.part4a, fun R _ q b => OMA.X346300.part4b R q b,
    fun R _ b₁ b₂ b => OMA.X346300.part4c R b₁ b₂ b, OMA.X346300.part4d,
    fun R _ => OMA.X346300.part4e R⟩⟩

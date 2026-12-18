import OMAStatements.S_mo_434068

namespace OMA_mo_434068

open OMA.S_mo_434068

-- Part 1: sl₂ Lie bracket relations on Z_0(λ) modulo p

private lemma part1 (p : Nat) (lam : Int) (v : Fin p → Int) (i : Fin p) :
    ((eAct p lam (fAct p v) i - fAct p (eAct p lam v) i) - hAct p lam v i) % (p : Int) = 0 ∧
    ((hAct p lam (eAct p lam v) i - eAct p lam (hAct p lam v) i) - 2 * eAct p lam v i) % (p : Int) = 0 ∧
    ((hAct p lam (fAct p v) i - fAct p (hAct p lam v) i) + 2 * fAct p v i) % (p : Int) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold eAct fAct hAct
    by_cases h1 : i.val + 1 < p <;> by_cases h0 : 0 < i.val
    · simp only [h1, h0, ↓reduceDIte]
      have h10 : 0 < i.val + 1 := by omega
      have h01 : i.val - 1 + 1 < p := by omega
      simp only [h10, h01, ↓reduceDIte]
      have hsub1 : (⟨i.val + 1 - 1, by omega⟩ : Fin p) = i := Fin.ext rfl
      have hsub2 : (⟨i.val - 1 + 1, by omega⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
      rw [hsub1, hsub2]
      have hzero : (((i.val + 1 : Nat) : Int) * (lam - (i.val : Int)) * v i -
          (((i.val - 1 + 1 : Nat) : Int) * (lam - ((i.val - 1 : Nat) : Int)) * v i)) -
          (lam - 2 * (i.val : Int)) * v i = 0 := by
        have hnat : ((i.val - 1 : Nat) : Int) = (i.val : Int) - 1 := by omega
        have hnat2 : ((i.val - 1 + 1 : Nat) : Int) = (i.val : Int) := by omega
        have hnat3 : ((i.val + 1 : Nat) : Int) = (i.val : Int) + 1 := by omega
        rw [hnat, hnat2, hnat3]; grind
      rw [hzero]; simp
    · simp only [h1, h0, ↓reduceDIte]
      have hi0 : i.val = 0 := by omega
      have h10 : 0 < i.val + 1 := by omega
      simp only [h10, ↓reduceDIte]
      have hsub1 : (⟨i.val + 1 - 1, by omega⟩ : Fin p) = i := Fin.ext rfl
      rw [hsub1, hi0]
      have hzero : (((0 + 1 : Nat) : Int) * (lam - (0 : Nat)) * v i - 0) - (lam - 2 * (0 : Nat)) * v i = 0 := by grind
      rw [hzero]; simp
    · simp only [h1, h0, ↓reduceDIte]
      have h01 : i.val - 1 + 1 < p := by omega
      simp only [h01, ↓reduceDIte]
      have hsub2 : (⟨i.val - 1 + 1, by omega⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
      rw [hsub2]
      have hip : (i.val : Int) = (p : Int) - 1 := by have := i.is_lt; omega
      have hnat : ((i.val - 1 : Nat) : Int) = (p : Int) - 2 := by have := i.is_lt; omega
      have hnat2 : ((i.val - 1 + 1 : Nat) : Int) = (p : Int) - 1 := by have := i.is_lt; omega
      have hmul : (0 - ((i.val - 1 + 1 : Nat) : Int) * (lam - ((i.val - 1 : Nat) : Int)) * v i) -
          (lam - 2 * (i.val : Int)) * v i = (p : Int) * (-(lam - (p : Int) + 1) * v i) := by
        rw [hip, hnat, hnat2]; grind
      rw [hmul, Int.mul_emod_right]
    · simp only [h1, h0, ↓reduceDIte]
      have hp1 : (p : Int) = 1 := by have := i.is_lt; omega
      rw [hp1]; simp
  · unfold hAct eAct
    by_cases h1 : i.val + 1 < p
    · simp only [h1, ↓reduceDIte]
      have hzero : ((lam - 2 * (i.val : Int)) * (((i.val + 1 : Nat) : Int) * (lam - (i.val : Int)) * v ⟨i.val + 1, h1⟩) -
          ((i.val + 1 : Nat) : Int) * (lam - (i.val : Int)) * ((lam - 2 * ((i.val + 1 : Nat) : Int)) * v ⟨i.val + 1, h1⟩)) -
          2 * (((i.val + 1 : Nat) : Int) * (lam - (i.val : Int)) * v ⟨i.val + 1, h1⟩) = 0 := by
        have hnat : ((i.val + 1 : Nat) : Int) = (i.val : Int) + 1 := by omega
        rw [hnat]; grind
      rw [hzero]; simp
    · simp only [h1, ↓reduceDIte]; simp
  · unfold hAct fAct
    by_cases h0 : 0 < i.val
    · simp only [h0, ↓reduceDIte]
      have hzero : ((lam - 2 * (i.val : Int)) * v ⟨i.val - 1, by omega⟩ -
          (lam - 2 * ((i.val - 1 : Nat) : Int)) * v ⟨i.val - 1, by omega⟩) +
          2 * v ⟨i.val - 1, by omega⟩ = 0 := by
        have hnat : ((i.val - 1 : Nat) : Int) = (i.val : Int) - 1 := by omega
        rw [hnat]; grind
      rw [hzero]; simp
    · simp only [h0, ↓reduceDIte]; simp

-- Part 2: Explicit sl₂-equivariant infinite 2-periodic baby Verma resolution of L_0(λ)

private lemma shift_equivariant (p r : Nat) (hr1 : 1 ≤ r) (hr2 : r < p)
    (w : Fin p → Int) (i : Fin p) :
    let lam : Int := (r : Int) - 1
    let lam' : Int := (p : Int) - 1 - (r : Int)
    (hAct p lam (d1Map p r w) i - d1Map p r (hAct p lam' w) i) % (p : Int) = 0 ∧
    fAct p (d1Map p r w) i = d1Map p r (fAct p w) i ∧
    (eAct p lam (d1Map p r w) i - d1Map p r (eAct p lam' w) i) % (p : Int) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hAct d1Map
    by_cases hr : r ≤ i.val
    · simp only [hr, ↓reduceDIte]
      have hnat : ((i.val - r : Nat) : Int) = (i.val : Int) - (r : Int) := by omega
      have hmul : (((r : Int) - 1 - 2 * (i.val : Int)) * w ⟨i.val - r, by omega⟩ -
          ((p : Int) - 1 - (r : Int) - 2 * ((i.val - r : Nat) : Int)) * w ⟨i.val - r, by omega⟩) =
          (p : Int) * (-w ⟨i.val - r, by omega⟩) := by
        rw [hnat]; grind
      rw [hmul, Int.mul_emod_right]
    · simp only [hr, ↓reduceDIte]; simp
  · unfold fAct d1Map
    by_cases h0 : 0 < i.val <;> by_cases hr : r ≤ i.val
    · simp only [h0, hr, ↓reduceDIte]
      by_cases hrm : r ≤ i.val - 1
      · have hpos : 0 < i.val - r := by omega
        simp only [hrm, hpos, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · have hnotpos : ¬ (0 < i.val - r) := by omega
        simp only [hrm, hnotpos, ↓reduceDIte]
    · simp only [h0, hr, ↓reduceDIte]
      have hnotrm : ¬ (r ≤ i.val - 1) := by omega
      simp only [hnotrm, ↓reduceDIte]
    · omega
    · simp only [h0, hr, ↓reduceDIte]
  · unfold eAct d1Map
    by_cases h1 : i.val + 1 < p <;> by_cases hr : r ≤ i.val
    · simp only [h1, hr, ↓reduceDIte]
      have hr1' : r ≤ i.val + 1 := by omega
      have h1' : i.val - r + 1 < p := by omega
      simp only [hr1', h1', ↓reduceDIte]
      have hfin : (⟨i.val + 1 - r, by omega⟩ : Fin p) = ⟨i.val - r + 1, h1'⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]
      have hnat1 : ((i.val + 1 : Nat) : Int) = (i.val : Int) + 1 := by omega
      have hnat2 : ((i.val - r + 1 : Nat) : Int) = (i.val : Int) - (r : Int) + 1 := by omega
      have hnat3 : ((i.val - r : Nat) : Int) = (i.val : Int) - (r : Int) := by omega
      have hmul : (((i.val + 1 : Nat) : Int) * (((r : Int) - 1) - (i.val : Int)) * w ⟨i.val - r + 1, h1'⟩ -
          ((i.val - r + 1 : Nat) : Int) * (((p : Int) - 1 - (r : Int)) - ((i.val - r : Nat) : Int)) * w ⟨i.val - r + 1, h1'⟩) =
          (p : Int) * (-((i.val : Int) - (r : Int) + 1) * w ⟨i.val - r + 1, h1'⟩) := by
        rw [hnat1, hnat2, hnat3]; grind
      rw [hmul, Int.mul_emod_right]
    · simp only [h1, hr, ↓reduceDIte]
      by_cases hr1' : r ≤ i.val + 1
      · simp only [hr1', ↓reduceDIte]
        have hir : (i.val : Int) = (r : Int) - 1 := by omega
        have hzero : ((i.val + 1 : Nat) : Int) * (((r : Int) - 1) - (i.val : Int)) * w ⟨i.val + 1 - r, by omega⟩ - 0 = 0 := by
          rw [hir]; grind
        rw [hzero]; simp
      · simp only [hr1', ↓reduceDIte]; simp
    · simp only [h1, hr, ↓reduceDIte]
      have h1' : i.val - r + 1 < p := by have := i.is_lt; omega
      simp only [h1', ↓reduceDIte]
      have hip : (i.val : Int) = (p : Int) - 1 := by have := i.is_lt; omega
      have hnat3 : ((i.val - r : Nat) : Int) = (p : Int) - 1 - (r : Int) := by have := i.is_lt; omega
      have hzero : 0 - ((i.val - r + 1 : Nat) : Int) * (((p : Int) - 1 - (r : Int)) - ((i.val - r : Nat) : Int)) *
          w ⟨i.val - r + 1, h1'⟩ = 0 := by
        rw [hnat3]; grind
      rw [hzero]; simp
    · simp only [h1, hr, ↓reduceDIte]; simp

private lemma part2 (p r : Nat) (hr1 : 1 ≤ r) (hr2 : r < p) :
    let lam : Int := (r : Int) - 1
    let lam' : Int := (p : Int) - 1 - (r : Int)
    (∀ (w : Fin p → Int) (i : Fin p),
      (hAct p lam (d1Map p r w) i - d1Map p r (hAct p lam' w) i) % (p : Int) = 0 ∧
      fAct p (d1Map p r w) i = d1Map p r (fAct p w) i ∧
      (eAct p lam (d1Map p r w) i - d1Map p r (eAct p lam' w) i) % (p : Int) = 0) ∧
    (∀ (v : Fin p → Int) (j : Fin p),
      (hAct p lam' (d2Map p r v) j - d2Map p r (hAct p lam v) j) % (p : Int) = 0 ∧
      fAct p (d2Map p r v) j = d2Map p r (fAct p v) j ∧
      (eAct p lam' (d2Map p r v) j - d2Map p r (eAct p lam v) j) % (p : Int) = 0) ∧
    (∀ (v : Fin p → Int) (i : Fin r),
      hAct r lam (projMap p r (by omega) v) i = projMap p r (by omega) (hAct p lam v) i ∧
      fAct r (projMap p r (by omega) v) i = projMap p r (by omega) (fAct p v) i ∧
      eAct r lam (projMap p r (by omega) v) i = projMap p r (by omega) (eAct p lam v) i) ∧
    (∀ u : Fin r → Int, ∃ v : Fin p → Int, projMap p r (by omega) v = u) ∧
    (∀ v : Fin p → Int,
      (∀ i, projMap p r (by omega) v i = 0) ↔ ∃ w : Fin p → Int, d1Map p r w = v) ∧
    (∀ w : Fin p → Int,
      (∀ i, d1Map p r w i = 0) ↔ ∃ v : Fin p → Int, d2Map p r v = w) ∧
    (∀ v : Fin p → Int,
      (∀ j, d2Map p r v j = 0) ↔ ∃ w : Fin p → Int, d1Map p r w = v) := by
  refine ⟨shift_equivariant p r hr1 hr2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- d2Map is d1Map with r' = p - r!
    intro v j
    have h := shift_equivariant p (p - r) (by omega) (by omega) v j
    have hlam1 : ((p - r : Nat) : Int) - 1 = (p : Int) - 1 - (r : Int) := by omega
    have hlam2 : (p : Int) - 1 - ((p - r : Nat) : Int) = (r : Int) - 1 := by omega
    have hd : d2Map p r = d1Map p (p - r) := rfl
    rw [hd, ← hlam1, ← hlam2]
    exact h
  · -- projMap equivariance
    intro v i
    refine ⟨rfl, ?_, ?_⟩
    · unfold fAct projMap
      by_cases h0 : 0 < i.val <;> simp [h0]
    · unfold eAct projMap
      by_cases h1 : i.val + 1 < r
      · have h1p : i.val + 1 < p := by omega
        simp [h1, h1p]
      · have h1p : i.val + 1 < p := by have := i.is_lt; omega
        have hir : (i.val : Int) = (r : Int) - 1 := by have := i.is_lt; omega
        simp only [h1, h1p, ↓reduceDIte]
        rw [hir]; grind
  · -- projMap surjectivity
    intro u
    refine ⟨fun i => if h : i.val < r then u ⟨i.val, h⟩ else 0, ?_⟩
    funext i
    unfold projMap
    simp [i.is_lt]
  · -- ker(proj) = im(d1)
    intro v
    constructor
    · intro hv
      refine ⟨fun j => if h : j.val + r < p then v ⟨j.val + r, h⟩ else 0, ?_⟩
      funext i
      unfold d1Map
      by_cases hr : r ≤ i.val
      · have hlt : i.val - r + r < p := by have := i.is_lt; omega
        simp only [hr, hlt, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [hr, ↓reduceDIte]
        exact (hv ⟨i.val, by omega⟩).symm
    · rintro ⟨w, rfl⟩ i
      unfold projMap d1Map
      have hnot : ¬ (r ≤ i.val) := by have := i.is_lt; omega
      simp [hnot]
  · -- ker(d1) = im(d2)
    intro w
    constructor
    · intro hw
      refine ⟨fun i => if h : i.val + (p - r) < p then w ⟨i.val + (p - r), h⟩ else 0, ?_⟩
      funext j
      unfold d2Map
      by_cases hpr : p - r ≤ j.val
      · have hlt : j.val - (p - r) + (p - r) < p := by have := j.is_lt; omega
        simp only [hpr, hlt, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [hpr, ↓reduceDIte]
        have hwi := hw ⟨j.val + r, by omega⟩
        unfold d1Map at hwi
        have hge : r ≤ j.val + r := by omega
        simp only [hge, ↓reduceDIte] at hwi
        have heq : (⟨j.val + r - r, by omega⟩ : Fin p) = j := Fin.ext (by dsimp; omega)
        rw [heq] at hwi
        exact hwi.symm
    · rintro ⟨v, rfl⟩ i
      unfold d1Map d2Map
      by_cases hr : r ≤ i.val
      · have hnot : ¬ (p - r ≤ i.val - r) := by have := i.is_lt; omega
        simp [hr, hnot]
      · simp [hr]
  · -- ker(d2) = im(d1)
    intro v
    constructor
    · intro hv
      refine ⟨fun j => if h : j.val + r < p then v ⟨j.val + r, h⟩ else 0, ?_⟩
      funext i
      unfold d1Map
      by_cases hr : r ≤ i.val
      · have hlt : i.val - r + r < p := by have := i.is_lt; omega
        simp only [hr, hlt, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [hr, ↓reduceDIte]
        have hvj := hv ⟨i.val + (p - r), by omega⟩
        unfold d2Map at hvj
        have hge : p - r ≤ i.val + (p - r) := by omega
        simp only [hge, ↓reduceDIte] at hvj
        have heq : (⟨i.val + (p - r) - (p - r), by omega⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
        rw [heq] at hvj
        exact hvj.symm
    · rintro ⟨w, rfl⟩ j
      unfold d2Map d1Map
      by_cases hpr : p - r ≤ j.val
      · have hnot : ¬ (r ≤ j.val - (p - r)) := by have := j.is_lt; omega
        simp [hpr, hnot]
      · simp [hpr]

-- Helper lemmas for intSum

private lemma intSum_add (f g : Nat → Int) : ∀ n : Nat,
    intSum (fun i => f i + g i) n = intSum f n + intSum g n
  | 0 => rfl
  | n + 1 => by simp only [intSum, intSum_add f g n]; omega

private lemma intSum_mul_left (c : Int) (f : Nat → Int) : ∀ n : Nat,
    intSum (fun i => c * f i) n = c * intSum f n
  | 0 => by simp [intSum]
  | n + 1 => by simp only [intSum, intSum_mul_left c f n, Int.mul_add]

private lemma intSum_comm (f : Nat → Nat → Int) : ∀ (m n : Nat),
    intSum (fun i => intSum (fun j => f i j) n) m =
    intSum (fun j => intSum (fun i => f i j) m) n
  | 0, n => by
    simp only [intSum]
    induction n with
    | zero => rfl
    | succ k ih => simp only [intSum, ← ih]; rfl
  | m + 1, n => by
    simp only [intSum, intSum_comm f m n, intSum_add]

private lemma intSum_congr {f g : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    intSum f n = intSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [intSum, ih (fun i hi => h i (by omega)), h k (by omega)]

private lemma intSum_even {f : Nat → Int} : ∀ (n : Nat),
    (∀ i, i < n → f i % 2 = 0) → intSum f n % 2 = 0
  | 0, _ => rfl
  | n + 1, hf => by
    simp only [intSum]
    have h1 := intSum_even n (fun i hi => hf i (by omega))
    have h2 := hf n (by omega)
    omega

private lemma intSum_single (f : Nat → Int) (s0 : Nat) (h0 : ∀ s, s ≠ s0 → f s = 0) :
    ∀ N : Nat, intSum f N = if s0 < N then f s0 else 0
  | 0 => by simp [intSum]
  | N + 1 => by
    simp only [intSum, intSum_single f s0 h0 N]
    by_cases hN : N = s0
    · subst hN; simp
    · rw [h0 N hN, Int.add_zero]
      by_cases hlt : s0 < N
      · have hlt' : s0 < N + 1 := by omega
        simp [hlt, hlt']
      · have hnot : ¬ (s0 < N + 1) := by omega
        simp [hlt, hnot]

-- Part 3: Grothendieck-group parity obstruction

private lemma part3 (n m : Nat) (Z : Nat → Fin n → Int) (k : Fin n)
    (heven : ∀ idx, idx < m →
      intSum (fun j => if hj : j < n then Z idx ⟨j, hj⟩ else 0) n % 2 = 0) :
    ¬ ∃ c : Nat → Int,
      ∀ j : Fin n, intSum (fun idx => c idx * Z idx j) m = simpleClass n k j := by
  rintro ⟨c, hc⟩
  have hlhs : intSum (fun j => if hj : j < n then intSum (fun idx => c idx * Z idx ⟨j, hj⟩) m else 0) n % 2 = 0 := by
    have hswap : intSum (fun j => if hj : j < n then intSum (fun idx => c idx * Z idx ⟨j, hj⟩) m else 0) n =
        intSum (fun idx => c idx * intSum (fun j => if hj : j < n then Z idx ⟨j, hj⟩ else 0) n) m := by
      have h1 : intSum (fun j => if hj : j < n then intSum (fun idx => c idx * Z idx ⟨j, hj⟩) m else 0) n =
          intSum (fun j => intSum (fun idx => if hj : j < n then c idx * Z idx ⟨j, hj⟩ else 0) m) n := by
        apply intSum_congr; intro j hj; simp [hj]
      rw [h1, intSum_comm]
      apply intSum_congr; intro idx _
      rw [← intSum_mul_left]
      apply intSum_congr; intro j hj; simp [hj]
    rw [hswap]
    apply intSum_even
    intro idx hidx
    have h2 := heven idx hidx
    rw [Int.mul_emod, h2]; simp
  have hrhs : intSum (fun j => if hj : j < n then intSum (fun idx => c idx * Z idx ⟨j, hj⟩) m else 0) n = 1 := by
    have h1 : intSum (fun j => if hj : j < n then intSum (fun idx => c idx * Z idx ⟨j, hj⟩) m else 0) n =
        intSum (fun j => if hj : j < n then simpleClass n k ⟨j, hj⟩ else 0) n := by
      apply intSum_congr; intro j hj; simp [hj, hc ⟨j, hj⟩]
    rw [h1, intSum_single _ k.val]
    · simp [k.is_lt, simpleClass]
    · intro s hs
      by_cases hsn : s < n
      · have hne : (⟨s, hsn⟩ : Fin n) ≠ k := fun h => hs (congrArg Fin.val h)
        simp [hsn, simpleClass, hne]
      · simp [hsn]
  rw [hrhs] at hlhs
  omega

-- Part 4: Finite alternating BGG formula on the open type-A_{n-1} chain

private lemma part4 (n : Nat) (k j : Fin n) :
    intSum (fun s =>
      if hs : k.val + s < n then
        altOne s * openChainVerma n ⟨k.val + s, hs⟩ j
      else 0) (n - k.val) = simpleClass n k j := by
  let g : Nat → Int := fun s =>
    if hs : k.val + s < n then altOne s * openChainVerma n ⟨k.val + s, hs⟩ j else 0
  change intSum g (n - k.val) = simpleClass n k j
  by_cases hlt : j.val < k.val
  · have h0 : ∀ s, s < n - k.val → g s = 0 := fun s hs => by
      dsimp [g, openChainVerma]
      have hks : k.val + s < n := by omega
      simp only [hks, ↓reduceDIte]
      have h1 : j.val ≠ k.val + s := by omega
      have h2 : j.val ≠ k.val + s + 1 := by omega
      simp [h1, h2]
    have hzero : intSum g (n - k.val) = intSum (fun _ => 0) (n - k.val) := intSum_congr h0
    have hsum0 : ∀ N : Nat, intSum (fun _ => 0) N = 0 := fun N => by
      induction N with | zero => rfl | succ m ih => simp [intSum, ih]
    rw [hzero, hsum0]
    have hne : j ≠ k := fun h => by subst h; omega
    simp [simpleClass, hne]
  · by_cases heq : j.val = k.val
    · have hjk : j = k := Fin.ext heq
      rw [intSum_single g 0]
      · have hpos : 0 < n - k.val := by have := k.is_lt; omega
        simp only [hpos, ↓reduceIte, g, openChainVerma, altOne, simpleClass, hjk]
        simp
      · intro s hs
        dsimp [g, openChainVerma]
        by_cases hks : k.val + s < n
        · simp only [hks, ↓reduceDIte]
          have h1 : j.val ≠ k.val + s := by omega
          have h2 : j.val ≠ k.val + s + 1 := by omega
          simp [h1, h2]
        · simp [hks]
    · have hgt : k.val < j.val := by omega
      let s1 := j.val - k.val - 1
      let s2 := j.val - k.val
      have hsplit : g = fun s =>
          (if s = s1 then g s1 else 0) + (if s = s2 then g s2 else 0) := by
        funext s
        by_cases hs1 : s = s1
        · subst hs1
          have hne : s1 ≠ s2 := by omega
          simp [hne]
        · by_cases hs2 : s = s2
          · subst hs2; simp [hs1]
          · simp only [hs1, hs2, ↓reduceIte, Int.add_zero]
            dsimp [g, openChainVerma]
            by_cases hks : k.val + s < n
            · simp only [hks, ↓reduceDIte]
              have h1 : j.val ≠ k.val + s := by omega
              have h2 : j.val ≠ k.val + s + 1 := by omega
              simp [h1, h2]
            · simp [hks]
      rw [hsplit, intSum_add, intSum_single (fun s => if s = s1 then g s1 else 0) s1 (fun s hs => by simp [hs]),
          intSum_single (fun s => if s = s2 then g s2 else 0) s2 (fun s hs => by simp [hs])]
      have hs1_lt : s1 < n - k.val := by have := j.is_lt; omega
      have hs2_lt : s2 < n - k.val := by have := j.is_lt; omega
      simp only [hs1_lt, hs2_lt, ↓reduceIte]
      have hg1 : g s1 = altOne s1 := by
        dsimp [g, openChainVerma]
        have hks : k.val + s1 < n := by have := j.is_lt; omega
        simp only [hks, ↓reduceDIte]
        have h2 : j.val = k.val + s1 + 1 := by omega
        simp [h2]
      have hg2 : g s2 = altOne s2 := by
        dsimp [g, openChainVerma]
        have hks : k.val + s2 < n := by have := j.is_lt; omega
        simp only [hks, ↓reduceDIte]
        have h1 : j.val = k.val + s2 := by omega
        simp [h1]
      rw [hg1, hg2]
      have hne : j ≠ k := fun h => by subst h; omega
      simp only [simpleClass, hne, ↓reduceIte, altOne]
      have hpar : s2 = s1 + 1 := by omega
      rw [hpar]
      by_cases hmod : s1 % 2 = 0
      · have hmod2 : (s1 + 1) % 2 ≠ 0 := by omega
        simp [hmod, hmod2]
      · have hmod2 : (s1 + 1) % 2 = 0 := by omega
        simp [hmod, hmod2]

end OMA_mo_434068

theorem OMA.solution : type_of% @OMA.S_mo_434068.main :=
  ⟨OMA_mo_434068.part1, OMA_mo_434068.part2, OMA_mo_434068.part3, OMA_mo_434068.part4⟩

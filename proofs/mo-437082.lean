import OMAStatements.S_mo_437082
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Data.Nat.Pairing

namespace MO437082Proof

open OMA.S_mo_437082 Classical

-- Part 1: Every quotient of X injects into X (using Classical.choice via Quot.out).
theorem part1.{u} :
    LEM → UniqueChoice.{u, u} →
      ∀ (X : Type u), Nonempty (WellOrdering X) → ¬ AdmitsParadoxicalPartition X := by
  intro _ _ X _ ⟨R, _, _, hno⟩
  apply hno
  refine ⟨Quot.out, fun q₁ q₂ h => ?_⟩
  rw [← Quot.out_eq q₁, ← Quot.out_eq q₂, h]

-- Part 2: Explicit injection Cantor → Quot E0.
private def v2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m => if m % 2 = 0 then v2Aux fuel (m / 2) + 1 else 0

private lemma v2Aux_pow_mul (a b fuel : Nat) (hf : a < fuel) :
    v2Aux fuel (2 ^ a * (2 * b + 1)) = a := by
  induction a generalizing fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp [v2Aux]
  | succ a ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have hmul : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
      have hmod : (2 ^ (a + 1) * (2 * b + 1)) % 2 = 0 := by
        rw [hmul]; omega
      have hdiv : (2 ^ (a + 1) * (2 * b + 1)) / 2 = 2 ^ a * (2 * b + 1) := by
        rw [hmul]; omega
      simp only [v2Aux, hmod, ↓reduceIte, hdiv]
      rw [ih f (by omega)]

private def tz (n : Nat) : Nat := v2Aux (n + 1) (n + 1)

private lemma tz_pow_mul (a b : Nat) :
    tz (2 ^ a * (2 * b + 1) - 1) = a := by
  have hpos : 0 < 2 ^ a * (2 * b + 1) :=
    Nat.mul_pos (Nat.two_pow_pos a) (by omega)
  have hsub : 2 ^ a * (2 * b + 1) - 1 + 1 = 2 ^ a * (2 * b + 1) := by omega
  unfold tz
  rw [hsub]
  apply v2Aux_pow_mul
  have hpow : a < 2 ^ a := Nat.lt_two_pow_self
  have hle : 2 ^ a ≤ 2 ^ a * (2 * b + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

private def ιRaw (x : Cantor) : Cantor := fun n => x (tz n)

private lemma E0_equiv : IsEquivRel E0 := by
  refine ⟨fun x => ⟨0, fun _ _ => rfl⟩, ?_, ?_⟩
  · intro x y ⟨N, hN⟩
    exact ⟨N, fun n hn => (hN n hn).symm⟩
  · intro x y z ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    exact ⟨max N₁ N₂, fun n hn =>
      (h₁ n (le_trans (le_max_left _ _) hn)).trans (h₂ n (le_trans (le_max_right _ _) hn))⟩

private lemma E0_of_quot_eq {x y : Cantor} (h : Quot.mk E0 x = Quot.mk E0 y) : E0 x y := by
  let P : Quot E0 → Prop := Quot.lift (E0 x) (fun a b hab =>
    propext ⟨fun hxa => E0_equiv.2.2 hxa hab, fun hxb => E0_equiv.2.2 hxb (E0_equiv.2.1 hab)⟩)
  have hx : P (Quot.mk E0 x) := E0_equiv.1 x
  rw [h] at hx
  exact hx

theorem part2 : ∃ ι : Cantor → Quot E0, Function.Injective ι := by
  refine ⟨fun x => Quot.mk E0 (ιRaw x), fun x y h => ?_⟩
  obtain ⟨N, hN⟩ := E0_of_quot_eq h
  funext a
  let n := 2 ^ a * (2 * N + 1) - 1
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hn : N ≤ n := by
    have hmul : 2 * N + 1 ≤ 2 ^ a * (2 * N + 1) := Nat.le_mul_of_pos_left _ hpos
    omega
  have hEq := hN n hn
  unfold ιRaw at hEq
  rw [tz_pow_mul a N] at hEq
  exact hEq

-- Part 3: Bijection (Cantor → Prop) ↔ (Quot E0 → Prop) via Cantor-Schröder-Bernstein.
theorem part3 :
    LEM → UniqueChoice.{0, 0} →
      ∃ (f : (Cantor → Prop) → (Quot E0 → Prop)),
        Function.Injective f ∧ Function.Surjective f := by
  intro _ _
  obtain ⟨ι, hι⟩ := part2
  let f₁ : (Cantor → Prop) → (Quot E0 → Prop) := fun S q => ∃ x : Cantor, ι x = q ∧ S x
  have hf₁ : Function.Injective f₁ := by
    intro S₁ S₂ h
    funext x
    apply propext
    have hq : f₁ S₁ (ι x) = f₁ S₂ (ι x) := congrFun h (ι x)
    constructor
    · intro hx
      have : f₁ S₂ (ι x) := hq ▸ ⟨x, rfl, hx⟩
      rcases this with ⟨x', hx', hx'S⟩
      rw [← hι hx']
      exact hx'S
    · intro hx
      have : f₁ S₁ (ι x) := hq.symm ▸ ⟨x, rfl, hx⟩
      rcases this with ⟨x', hx', hx'S⟩
      rw [← hι hx']
      exact hx'S
  let f₂ : (Quot E0 → Prop) → (Cantor → Prop) := fun P x => P (Quot.mk E0 x)
  have hf₂ : Function.Injective f₂ := by
    intro P₁ P₂ h
    funext q
    induction q using Quot.ind with
    | _ x => exact congrFun h x
  exact Function.Embedding.schroeder_bernstein hf₁ hf₂

-- Part 4: Baire Category Theorem, 0-1 law for E0-invariant sets, and no injection Quot E0 → Cantor.

private lemma cyl_append_left {s t : List Bool} {x : Cantor} (h : cyl (s ++ t) x) : cyl s x := by
  intro i hi
  have hi' : i < (s ++ t).length := by simp; omega
  have hEq := h i hi'
  rw [List.getElem_append_left hi] at hEq
  exact hEq

private lemma isMeager_mono {A B : Cantor → Prop} (hsub : ∀ x, A x → B x) (hB : IsMeager B) :
    IsMeager A := by
  rcases hB with ⟨F, hnd, hcov⟩
  exact ⟨F, hnd, fun x hx => hcov x (hsub x hx)⟩

private lemma isMeager_union {A B : Cantor → Prop} (hA : IsMeager A) (hB : IsMeager B) :
    IsMeager (fun x => A x ∨ B x) := by
  rcases hA with ⟨F, hFnd, hFcov⟩
  rcases hB with ⟨G, hGnd, hGcov⟩
  refine ⟨fun n => if n % 2 = 0 then F (n / 2) else G (n / 2), ?_, ?_⟩
  · intro n
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte]; exact hFnd _
    · simp only [h, ↓reduceIte]; exact hGnd _
  · intro x hx
    rcases hx with hxA | hxB
    · obtain ⟨k, hk⟩ := hFcov x hxA
      refine ⟨2 * k, ?_⟩
      have hmod : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      exact hk
    · obtain ⟨k, hk⟩ := hGcov x hxB
      refine ⟨2 * k + 1, ?_⟩
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      exact hk

private lemma isMeager_iUnion {A : Nat → Cantor → Prop} (hA : ∀ n, IsMeager (A n)) :
    IsMeager (fun x => ∃ n, A n x) := by
  choose F hFnd hFcov using hA
  refine ⟨fun k => F (Nat.unpair k).1 (Nat.unpair k).2, fun k => hFnd _ _, ?_⟩
  intro x ⟨n, hnx⟩
  obtain ⟨m, hmx⟩ := hFcov n x hnx
  refine ⟨Nat.pair n m, ?_⟩
  dsimp only
  rw [Nat.unpair_pair]
  exact hmx

private lemma isNowhereDense_singleton (z : Cantor) : IsNowhereDense (fun x => x = z) := by
  intro s
  refine ⟨[!z s.length], fun x hx hxz => ?_⟩
  have hi : s.length < (s ++ [!z s.length]).length := by simp
  have h1 := hx s.length hi
  rw [List.getElem_append_right (le_refl _)] at h1
  simp only [Nat.sub_self, List.getElem_cons_zero] at h1
  rw [hxz] at h1
  cases z s.length <;> simp at h1

-- XOR by a finite mask m : List Bool.
private def xorMask (m : List Bool) (x : Cantor) : Cantor :=
  fun i => if hi : i < m.length then xor (x i) m[i] else x i

private lemma xorMask_invol (m : List Bool) (x : Cantor) :
    xorMask m (xorMask m x) = x := by
  funext i
  unfold xorMask
  by_cases hi : i < m.length
  · simp only [hi, ↓reduceDIte]
    cases x i <;> cases m[i] <;> rfl
  · simp only [hi, ↓reduceDIte]

private lemma xorMask_E0 (m : List Bool) (x : Cantor) : E0 (xorMask m x) x := by
  refine ⟨m.length, fun n hn => ?_⟩
  unfold xorMask
  have hnot : ¬ n < m.length := by omega
  simp [hnot]

private def xorList (m s : List Bool) : List Bool :=
  List.ofFn (fun i : Fin s.length =>
    if hi : i.1 < m.length then xor s[i.1] m[i.1] else s[i.1])

private lemma cyl_xorMask_iff (m s : List Bool) (x : Cantor) :
    cyl s (xorMask m x) ↔ cyl (xorList m s) x := by
  constructor
  · intro h i hi
    simp only [xorList, List.length_ofFn] at hi
    simp only [xorList, List.getElem_ofFn]
    have hsi := h i hi
    unfold xorMask at hsi
    by_cases him : i < m.length
    · simp only [him, ↓reduceDIte] at hsi ⊢
      cases hx : x i <;> cases hm : m[i] <;> simp [hx, hm] at hsi ⊢ <;> exact hsi
    · simp only [him, ↓reduceDIte] at hsi ⊢
      exact hsi
  · intro h i hi
    have hi' : i < (xorList m s).length := by simp [xorList, hi]
    have hxi := h i hi'
    simp only [xorList, List.getElem_ofFn] at hxi
    unfold xorMask
    by_cases him : i < m.length
    · simp only [him, ↓reduceDIte] at hxi ⊢
      rw [hxi]
      cases s[i] <;> cases m[i] <;> rfl
    · simp only [him, ↓reduceDIte] at hxi ⊢
      exact hxi

private lemma xorList_append (m s t : List Bool) (hms : m.length ≤ s.length) :
    xorList m (s ++ t) = xorList m s ++ t := by
  apply List.ext_getElem
  · simp [xorList]
  · intro i h₁ h₂
    have hlen : (xorList m s).length = s.length := by simp [xorList]
    by_cases his : i < s.length
    · rw [List.getElem_append_left (by omega)]
      simp only [xorList, List.getElem_ofFn]
      rw [List.getElem_append_left his]
    · have him : ¬ i < m.length := by omega
      rw [List.getElem_append_right (by omega)]
      simp only [hlen]
      simp only [xorList, List.getElem_ofFn, dif_neg him]
      rw [List.getElem_append_right (by omega)]

private lemma isNowhereDense_preimage_xorMask (m : List Bool) {A : Cantor → Prop}
    (hA : IsNowhereDense A) : IsNowhereDense (fun x => A (xorMask m x)) := by
  intro s
  -- Pad s with falses if s.length < m.length so m.length ≤ (s ++ pad).length
  let pad : List Bool := List.replicate (m.length - s.length) false
  let s' := s ++ pad
  have hms' : m.length ≤ s'.length := by simp [s', pad]; omega
  obtain ⟨t, ht⟩ := hA (xorList m s')
  refine ⟨pad ++ t, fun x hx => ?_⟩
  have hx' : cyl (s' ++ t) x := by
    simpa [s', List.append_assoc] using hx
  have hx'' : cyl (xorList m (s' ++ t)) (xorMask m x) := by
    rw [← cyl_xorMask_iff, xorMask_invol]
    exact hx'
  rw [xorList_append m s' t hms'] at hx''
  exact ht (xorMask m x) hx''

private lemma isMeager_preimage_xorMask (m : List Bool) {A : Cantor → Prop}
    (hA : IsMeager A) : IsMeager (fun x => A (xorMask m x)) := by
  rcases hA with ⟨F, hnd, hcov⟩
  exact ⟨fun n x => F n (xorMask m x), fun n => isNowhereDense_preimage_xorMask m (hnd n),
    fun x hx => hcov (xorMask m x) hx⟩

-- Cleaner version: induct on remaining bits to specify!
private lemma isMeager_cyl_of_extend (s : List Bool) (k : Nat) (A : Cantor → Prop)
    (h : ∀ t : List Bool, t.length = k → IsMeager (fun x => cyl (s ++ t) x ∧ A x)) :
    IsMeager (fun x => cyl s x ∧ A x) := by
  induction k generalizing s with
  | zero =>
    have h0 := h [] rfl
    simpa using h0
  | succ k ih =>
    have hsub : ∀ x, (cyl s x ∧ A x) →
        (cyl (s ++ [false]) x ∧ A x) ∨ (cyl (s ++ [true]) x ∧ A x) := by
      intro x ⟨hcs, hAx⟩
      cases hval : x s.length
      · left
        refine ⟨fun i hi => ?_, hAx⟩
        by_cases his : i < s.length
        · rw [List.getElem_append_left his]; exact hcs i his
        · have hieq : i = s.length := by simp at hi; omega
          subst hieq
          rw [List.getElem_append_right (le_refl _)]
          simp [hval]
      · right
        refine ⟨fun i hi => ?_, hAx⟩
        by_cases his : i < s.length
        · rw [List.getElem_append_left his]; exact hcs i his
        · have hieq : i = s.length := by simp at hi; omega
          subst hieq
          rw [List.getElem_append_right (le_refl _)]
          simp [hval]
    apply isMeager_mono hsub
    apply isMeager_union
    · apply ih (s ++ [false])
      intro t ht
      have h' := h (false :: t) (by simp [ht])
      simpa [List.append_assoc] using h'
    · apply ih (s ++ [true])
      intro t ht
      have h' := h (true :: t) (by simp [ht])
      simpa [List.append_assoc] using h'

-- 0-1 Law for E0-invariant sets with the Baire Property.
private lemma zero_one_law {A : Cantor → Prop}
    (hinv : ∀ x y, E0 x y → (A x ↔ A y))
    (hbp : HasBaireProperty A) :
    IsMeager A ∨ IsMeager (fun x => ¬ A x) := by
  rcases hbp with ⟨U, hUopen, hUmeag⟩
  by_cases hUempty : ∀ x, ¬ U x
  · left
    apply isMeager_mono _ hUmeag
    intro x hAx
    left
    exact ⟨hAx, hUempty x⟩
  · right
    push Not at hUempty
    rcases hUempty with ⟨x₀, hx₀⟩
    obtain ⟨s, _, hsU⟩ := hUopen x₀ hx₀
    have hs_meag : IsMeager (fun x => cyl s x ∧ ¬ A x) := by
      apply isMeager_mono _ hUmeag
      intro x ⟨hcs, hnA⟩
      right
      exact ⟨hsU x hcs, hnA⟩
    have hall : IsMeager (fun x => cyl [] x ∧ ¬ A x) := by
      apply isMeager_cyl_of_extend [] s.length (fun x => ¬ A x)
      intro t ht
      simp only [List.nil_append]
      let m : List Bool := List.ofFn (fun i : Fin s.length =>
        xor s[i.1] (t.get ⟨i.1, by omega⟩))
      have hm_len : m.length = s.length := by simp [m]
      have hpre := isMeager_preimage_xorMask m hs_meag
      apply isMeager_mono _ hpre
      intro x ⟨hct, hnAx⟩
      refine ⟨?_, ?_⟩
      · rw [cyl_xorMask_iff]
        have hxor_s : xorList m s = t := by
          apply List.ext_getElem
          · simp [xorList, ht]
          · intro i h₁ h₂
            simp only [xorList, List.getElem_ofFn]
            have him : i < m.length := by omega
            rw [dif_pos him]
            simp only [m, List.getElem_ofFn, List.get_eq_getElem]
            cases s[i] <;> cases t[i] <;> rfl
        rw [hxor_s]
        exact hct
      · intro hA_xor
        exact hnAx ((hinv (xorMask m x) x (xorMask_E0 m x)).mp hA_xor)
    apply isMeager_mono _ hall
    intro x hnA
    exact ⟨fun i hi => by simp at hi, hnA⟩

-- Baire Category Theorem for Cantor space: Cantor is not meager.
private lemma not_isMeager_univ : ¬ IsMeager (fun _ : Cantor => True) := by
  rintro ⟨F, hnd, hcov⟩
  -- Build nested finite prefixes avoiding F n at step n+1, with length ≥ n.
  let step : Nat → List Bool := fun n =>
    Nat.rec [] (fun k prev => prev ++ Classical.choose (hnd k prev) ++ [false]) n
  have hstep_succ : ∀ k, step (k + 1) = step k ++ Classical.choose (hnd k (step k)) ++ [false] :=
    fun _ => rfl
  have hstep_len : ∀ k, k ≤ (step k).length := by
    intro k
    induction k with
    | zero => simp [step]
    | succ k ih =>
      rw [hstep_succ]
      simp
      omega
  have hstep_mono : ∀ k m, k ≤ m → (step k).length ≤ (step m).length := by
    intro k m hkm
    induction hkm with
    | refl => exact le_refl _
    | @step m _ ih =>
      rw [hstep_succ]; simp; omega
  have hstep_le : ∀ k m (hkm : k ≤ m) (i : Nat) (hi : i < (step k).length),
      (step m)[i]'(lt_of_lt_of_le hi (hstep_mono k m hkm)) = (step k)[i] := by
    intro k m hkm
    induction hkm with
    | refl => intro _ _; rfl
    | @step m hkm ih =>
      intro i hi
      have him : i < (step m).length := lt_of_lt_of_le hi (hstep_mono k m hkm)
      have h1 : (step (m + 1))[i]'(by rw [hstep_succ]; simp; omega) = (step m)[i] := by
        simp only [hstep_succ, List.append_assoc]
        exact List.getElem_append_left him
      rw [h1]
      exact ih i hi
  let x : Cantor := fun i => (step (i + 1))[i]'(by have := hstep_len (i + 1); omega)
  have hx_cyl : ∀ n, cyl (step n) x := by
    intro n i hi
    show (step (i + 1))[i]'(by have := hstep_len (i + 1); omega) = (step n)[i]
    by_cases hin : i + 1 ≤ n
    · exact (hstep_le (i + 1) n hin i (by have := hstep_len (i + 1); omega)).symm
    · have hni : n ≤ i + 1 := by omega
      exact hstep_le n (i + 1) hni i hi
  obtain ⟨n, hnx⟩ := hcov x trivial
  have havoid := Classical.choose_spec (hnd n (step n)) x
  have hcx : cyl (step n ++ Classical.choose (hnd n (step n))) x :=
    cyl_append_left (hx_cyl (n + 1))
  exact havoid hcx hnx

-- Each E0-equivalence class is countable, hence meager.
private lemma isMeager_E0_class (x₀ : Cantor) : IsMeager (fun x => E0 x x₀) := by
  have hsub : ∀ x, E0 x x₀ → ∃ N : Nat, ∀ n, N ≤ n → x n = x₀ n := fun _ h => h
  apply isMeager_mono hsub
  apply isMeager_iUnion
  intro N
  -- {x | ∀ n ≥ N, x n = x₀ n} is covered by cyl t for t of length N, and on each cyl t
  -- there is at most one such x!
  have hcyl : IsMeager (fun x => cyl [] x ∧ ∀ n, N ≤ n → x n = x₀ n) := by
    apply isMeager_cyl_of_extend [] N (fun x => ∀ n, N ≤ n → x n = x₀ n)
    intro t ht
    simp only [List.nil_append]
    let z : Cantor := fun i => if hi : i < t.length then t[i] else x₀ i
    have hsub_z : ∀ x, (cyl t x ∧ ∀ n, N ≤ n → x n = x₀ n) → x = z := by
      intro x ⟨hct, htail⟩
      funext i
      unfold z
      by_cases hi : i < t.length
      · simp only [hi, ↓reduceDIte]
        exact hct i hi
      · simp only [hi, ↓reduceDIte]
        exact htail i (by omega)
    exact isMeager_mono hsub_z ⟨fun _ => (fun x => x = z),
      fun _ => isNowhereDense_singleton z, fun _ h => ⟨0, h⟩⟩
  apply isMeager_mono _ hcyl
  intro x hx
  exact ⟨fun i hi => by simp at hi, hx⟩

theorem part4 :
    DependentChoice0 → LEM → AllBaireProperty →
      (¬ ∃ f : Quot E0 → Cantor, Function.Injective f) ∧
      AdmitsParadoxicalPartition Cantor := by
  intro _ _ hBP
  have hno : ¬ ∃ f : Quot E0 → Cantor, Function.Injective f := by
    rintro ⟨f, hf⟩
    let A : Nat → Cantor → Prop := fun n x => f (Quot.mk E0 x) n = true
    have hA_01 : ∀ n, IsMeager (A n) ∨ IsMeager (fun x => ¬ A n x) := by
      intro n
      apply zero_one_law _ (hBP (A n))
      intro x y hxy
      have hq : Quot.mk E0 x = Quot.mk E0 y := Quot.sound hxy
      simp [A, hq]
    let y : Cantor := fun n => if IsMeager (A n) then false else true
    let B : Nat → Cantor → Prop := fun n x => f (Quot.mk E0 x) n ≠ y n
    have hB_meag : ∀ n, IsMeager (B n) := by
      intro n
      by_cases h : IsMeager (A n)
      · have hy : y n = false := by simp [y, h]
        apply isMeager_mono _ h
        intro x hBx
        dsimp only [B] at hBx
        rw [hy] at hBx
        show f (Quot.mk E0 x) n = true
        cases hval : f (Quot.mk E0 x) n
        · exact absurd hval hBx
        · rfl
      · have hy : y n = true := by simp [y, h]
        have hcomp : IsMeager (fun x => ¬ A n x) := (hA_01 n).resolve_left h
        apply isMeager_mono _ hcomp
        intro x hBx
        dsimp only [B] at hBx
        rw [hy] at hBx
        exact hBx
    have hBU : IsMeager (fun x => ∃ n, B n x) := isMeager_iUnion hB_meag
    by_cases hex : ∃ x₀ : Cantor, ∀ n, ¬ B n x₀
    · rcases hex with ⟨x₀, hx₀⟩
      have hfy : f (Quot.mk E0 x₀) = y := by
        funext n
        by_contra hne
        exact hx₀ n hne
      have htot : IsMeager (fun _ : Cantor => True) := by
        have hcov : ∀ x : Cantor, True → (∃ n, B n x) ∨ E0 x x₀ := by
          intro x _
          by_cases hB : ∃ n, B n x
          · exact Or.inl hB
          · right
            have hfx : f (Quot.mk E0 x) = y := by
              funext n
              by_contra hne
              exact hB ⟨n, hne⟩
            have hq : Quot.mk E0 x = Quot.mk E0 x₀ := hf (hfx.trans hfy.symm)
            exact E0_of_quot_eq hq
        exact isMeager_mono hcov (isMeager_union hBU (isMeager_E0_class x₀))
      exact not_isMeager_univ htot
    · have htot : IsMeager (fun _ : Cantor => True) := by
        apply isMeager_mono _ hBU
        intro x _
        by_contra hnot
        exact hex ⟨x, fun n hn => hnot ⟨n, hn⟩⟩
      exact not_isMeager_univ htot
  exact ⟨hno, ⟨E0, E0_equiv, part2, hno⟩⟩

end MO437082Proof

theorem OMA.solution : type_of% @OMA.S_mo_437082.main :=
  ⟨MO437082Proof.part1, MO437082Proof.part2, MO437082Proof.part3, MO437082Proof.part4⟩

import OMAStatements.S_oeis_a060693_c2
import Mathlib

/-! Proof of oeis-a060693-c2. Part (i) reuses the proof on upstream main (credited to @caa1982, PR #32870), namespaces renamed. -/

namespace OMA.P_oeis_a060693_c2
open OMA.S_oeis_a060693_c2 Step

def swap : List Step → List Step
  | [] => []
  | U :: D :: r => H :: swap r
  | H :: r => U :: D :: swap r
  | U :: r => U :: swap r
  | D :: r => D :: swap r

def headD : List Step → Prop
  | D :: _ => True
  | _ => False

lemma swap_headD (r : List Step) : headD (swap r) ↔ headD r := by
  induction r using swap.induct <;> simp_all [swap, headD]

lemma swap_U (r : List Step) (h : ∀ r', r ≠ D :: r') : swap (U :: r) = U :: swap r := by
  match r with
  | [] => simp [swap]
  | U :: _ => simp [swap]
  | H :: _ => simp [swap]
  | D :: r' => exact absurd rfl (h r')

lemma notD {r : List Step} (h : ∀ r', r ≠ D :: r') : ∀ r', swap r ≠ D :: r' := by
  intro r' e
  have : headD (swap r) := by rw [e]; simp [headD]
  rw [swap_headD] at this
  match r with
  | D :: x => exact h x rfl
  | [] => simp [headD] at this
  | U :: _ => simp [headD] at this
  | H :: _ => simp [headD] at this

lemma swap_swap (p : List Step) : swap (swap p) = p := by
  induction p using swap.induct with
  | case1 => simp [swap]
  | case2 r ih => simp [swap, ih]
  | case3 r ih => simp [swap, ih]
  | case4 r h ih =>
    rw [swap_U r (fun r' e => h r' e), swap_U _ (notD (fun r' e => h r' e)), ih]
  | case5 r ih => simp [swap, ih]


lemma peaks_nil : peaks [] = 0 := rfl
lemma peaks_single (a : Step) : peaks [a] = 0 := rfl
lemma peaks_cc (a b : Step) (r : List Step) :
    peaks (a :: b :: r) = (if (a, b) = (U, D) then 1 else 0) + peaks (b :: r) := by
  simp only [peaks, List.tail_cons, List.zip_cons_cons, List.count_cons]
  split_ifs <;> simp_all <;> omega

lemma peaks_D (x : List Step) : peaks (D :: x) = peaks x := by
  match x with
  | [] => rfl
  | b :: r => rw [peaks_cc]; simp

lemma peaks_H (x : List Step) : peaks (H :: x) = peaks x := by
  match x with
  | [] => rfl
  | b :: r => rw [peaks_cc]; simp

lemma peaks_UD (x : List Step) : peaks (U :: D :: x) = peaks x + 1 := by
  rw [peaks_cc, peaks_D]; simp; omega

lemma peaks_U (x : List Step) (h : ∀ r', x ≠ D :: r') : peaks (U :: x) = peaks x := by
  match x with
  | [] => rfl
  | D :: r => exact absurd rfl (h r)
  | U :: r => rw [peaks_cc]; simp
  | H :: r => rw [peaks_cc]; simp

lemma peaks_swap (p : List Step) : peaks (swap p) = p.count H := by
  induction p using swap.induct with
  | case1 => rfl
  | case2 r ih => simp [swap, peaks_H, ih]
  | case3 r ih => simp [swap, peaks_UD, ih]
  | case4 r h ih =>
    rw [swap_U r (fun r' e => h r' e), peaks_U _ (notD (fun r' e => h r' e)), ih]; simp
  | case5 r ih => simp [swap, peaks_D, ih]

lemma sumdx_swap (p : List Step) : ((swap p).map Step.dx).sum = (p.map Step.dx).sum := by
  induction p using swap.induct with
  | case1 => rfl
  | case2 r ih => simp [swap, ih, Step.dx]; omega
  | case3 r ih => simp [swap, ih, Step.dx]; omega
  | case4 r h ih => rw [swap_U r (fun r' e => h r' e)]; simp [ih]
  | case5 r ih => simp [swap, ih]

lemma sumdy_swap (p : List Step) : ((swap p).map Step.dy).sum = (p.map Step.dy).sum := by
  induction p using swap.induct with
  | case1 => rfl
  | case2 r ih => simp [swap, ih, Step.dy]
  | case3 r ih => simp [swap, ih, Step.dy]
  | case4 r h ih => rw [swap_U r (fun r' e => h r' e)]; simp [ih]
  | case5 r ih => simp [swap, ih]

def G (h : ℤ) (p : List Step) : Prop := ∀ i : ℕ, 0 ≤ h + ((p.take i).map Step.dy).sum

lemma G_nil (h : ℤ) : G h [] ↔ 0 ≤ h := by simp [G]

lemma G_cons (h : ℤ) (s : Step) (r : List Step) : G h (s :: r) ↔ 0 ≤ h ∧ G (h + s.dy) r := by
  constructor
  · intro g
    refine ⟨by simpa using g 0, fun i => ?_⟩
    have := g (i + 1); simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at this; linarith
  · rintro ⟨h0, g⟩ i
    cases i with
    | zero => simpa using h0
    | succ i => have := g i; simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; linarith

lemma G_swap (h : ℤ) (p : List Step) : G h (swap p) ↔ G h p := by
  induction p using swap.induct generalizing h with
  | case1 => rfl
  | case2 r ih => simp only [swap, G_cons, ih, Step.dy]; constructor <;> intro ⟨a, b⟩ <;> simp_all <;> omega
  | case3 r ih => simp only [swap, G_cons, ih, Step.dy]; constructor <;> intro ⟨a, b⟩ <;> simp_all <;> omega
  | case4 r h' ih => rw [swap_U r (fun r' e => h' r' e)]; simp only [G_cons, ih]
  | case5 r ih => simp only [swap, G_cons, ih]


lemma isS_iff (n : ℕ) (p : List Step) : IsSchroderPath n p ↔
    (p.map Step.dx).sum = 2 * n ∧ (p.map Step.dy).sum = 0 ∧ G 0 p := by
  simp [IsSchroderPath, G]

lemma isS_swap (n : ℕ) (p : List Step) : IsSchroderPath n (swap p) ↔ IsSchroderPath n p := by
  rw [isS_iff, isS_iff, sumdx_swap, sumdy_swap, G_swap]

lemma T_eq_flat (n k : ℕ) : T n k =
    Nat.card {p : List Step // IsSchroderPath n p ∧ p.count H = k} := by
  unfold T
  refine Nat.card_congr
    { toFun := fun p => ⟨swap p.1, (isS_swap n _).2 p.2.1, by rw [← peaks_swap, swap_swap]; exact p.2.2⟩
      invFun := fun p => ⟨swap p.1, (isS_swap n _).2 p.2.1, by rw [peaks_swap]; exact p.2.2⟩
      left_inv := fun p => by simp [swap_swap]
      right_inv := fun p => by simp [swap_swap] }

def erase (p : List Step) : List Step := p.filter (fun s => s ≠ H)

lemma erase_nil : erase [] = [] := rfl
lemma erase_H (r : List Step) : erase (H :: r) = erase r := by simp [erase]
lemma erase_ne (a : Step) (r : List Step) (ha : a ≠ H) : erase (a :: r) = a :: erase r := by
  simp [erase, ha]

lemma G_nonneg {h : ℤ} {p : List Step} (g : G h p) : 0 ≤ h := by simpa using g 0

lemma G_erase (h : ℤ) (p : List Step) : G h (erase p) ↔ G h p := by
  induction p generalizing h with
  | nil => rfl
  | cons a r ih =>
    by_cases ha : a = H
    · subst ha
      rw [erase_H, G_cons, ih]; simp only [Step.dy, add_zero]
      exact ⟨fun g => ⟨G_nonneg g, g⟩, fun g => g.2⟩
    · rw [erase_ne a r ha, G_cons, G_cons, ih]

lemma sumdy_erase (p : List Step) : ((erase p).map Step.dy).sum = (p.map Step.dy).sum := by
  induction p with
  | nil => rfl
  | cons a r ih =>
    by_cases ha : a = H
    · subst ha; rw [erase_H, ih]; simp [Step.dy]
    · rw [erase_ne a r ha]; simp [ih]

lemma sumdx_erase (p : List Step) : (p.map Step.dx).sum = (erase p).length + 2 * p.count H := by
  induction p with
  | nil => rfl
  | cons a r ih =>
    by_cases ha : a = H
    · subst ha; rw [erase_H]; simp [Step.dx, ih]; omega
    · rw [erase_ne a r ha]; cases a <;> simp_all [Step.dx] <;> omega


def ins : List Step → ℕ → Finset (List Step)
  | [], 0 => {[]}
  | [], k + 1 => (ins [] k).image (H :: ·)
  | a :: v, 0 => (ins v 0).image (a :: ·)
  | a :: v, k + 1 => (ins (a :: v) k).image (H :: ·) ∪ (ins v (k + 1)).image (a :: ·)
termination_by v k => v.length + k

lemma mem_ins_imp (v : List Step) (k : ℕ) (hv : ∀ s ∈ v, s ≠ H) :
    ∀ w ∈ ins v k, erase w = v ∧ w.count H = k := by
  induction v, k using ins.induct with
  | case1 => intro w hw; simp [ins] at hw; subst hw; simp [erase]
  | case2 k ih =>
    intro w hw; simp only [ins, Finset.mem_image] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    obtain ⟨h1, h2⟩ := ih hv x hx
    simp [erase_H, h1, h2]
  | case3 a v ih =>
    intro w hw; simp only [ins, Finset.mem_image] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    have ha : a ≠ H := hv a (by simp)
    obtain ⟨h1, h2⟩ := ih (fun s hs => hv s (by simp [hs])) x hx
    simp [erase_ne a x ha, h1, h2, ha]
  | case4 a v k ih1 ih2 =>
    intro w hw; simp only [ins, Finset.mem_union, Finset.mem_image] at hw
    have ha : a ≠ H := hv a (by simp)
    rcases hw with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · obtain ⟨h1, h2⟩ := ih1 hv x hx
      simp [erase_H, h1, h2]
    · obtain ⟨h1, h2⟩ := ih2 (fun s hs => hv s (by simp [hs])) x hx
      simp [erase_ne a x ha, h1, h2, ha]

lemma mem_ins_of (w : List Step) : w ∈ ins (erase w) (w.count H) := by
  induction w with
  | nil => simp [ins, erase]
  | cons a r ih =>
    by_cases ha : a = H
    · subst ha
      rw [erase_H, List.count_cons_self]
      cases h : erase r with
      | nil => rw [ins]; rw [h] at ih; exact Finset.mem_image.2 ⟨r, ih, rfl⟩
      | cons b v => rw [ins]; rw [h] at ih; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨r, ih, rfl⟩)
    · rw [erase_ne a r ha, List.count_cons_of_ne ha]
      cases h : r.count H with
      | zero => rw [ins]; rw [h] at ih; exact Finset.mem_image.2 ⟨r, ih, rfl⟩
      | succ j => rw [ins]; rw [h] at ih; exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨r, ih, rfl⟩)

lemma card_ins (v : List Step) (k : ℕ) (hv : ∀ s ∈ v, s ≠ H) :
    (ins v k).card = (v.length + k).choose k := by
  induction v, k using ins.induct with
  | case1 => simp [ins]
  | case2 k ih =>
    rw [ins, Finset.card_image_of_injective _ (List.cons_injective), ih hv]; simp
  | case3 a v ih =>
    rw [ins, Finset.card_image_of_injective _ (List.cons_injective), ih (fun s hs => hv s (by simp [hs]))]; simp
  | case4 a v k ih1 ih2 =>
    have ha : a ≠ H := hv a (by simp)
    rw [ins, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (List.cons_injective),
      Finset.card_image_of_injective _ (List.cons_injective), ih1 hv,
      ih2 (fun s hs => hv s (by simp [hs]))]
    · simp only [List.length_cons]
      rw [show v.length + 1 + (k + 1) = (v.length + k + 1) + 1 by omega, Nat.choose_succ_succ]
      ring_nf; simp [Nat.succ_eq_add_one, add_comm]
    · rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨x, -, rfl⟩ := h1
      obtain ⟨y, -, e⟩ := h2
      exact ha (List.cons_eq_cons.1 e).1


def toS : DyckStep → Step
  | DyckStep.U => U
  | DyckStep.D => D

def ofS : Step → DyckStep
  | D => DyckStep.D
  | _ => DyckStep.U

lemma toS_inj : Function.Injective toS := by
  intro a b h; cases a <;> cases b <;> simp_all [toS]

lemma toS_ne_H (a : DyckStep) : toS a ≠ H := by cases a <;> simp [toS]

lemma sum_toS (l : List DyckStep) :
    ((l.map toS).map Step.dy).sum = (l.count DyckStep.U : ℤ) - l.count DyckStep.D := by
  induction l with
  | nil => simp
  | cons a r ih => rw [List.map_map] at ih; cases a <;> simp [toS, Step.dy, ih] <;> ring

lemma G_toS (l : List DyckStep) : G 0 (l.map toS) ↔
    ∀ i, (l.take i).count DyckStep.D ≤ (l.take i).count DyckStep.U := by
  unfold G
  refine forall_congr' fun i => ?_
  rw [← List.map_take, sum_toS]; omega

lemma length_UD (l : List DyckStep) : l.length = l.count DyckStep.U + l.count DyckStep.D := by
  induction l with
  | nil => simp
  | cons a r ih => cases a <;> simp [ih] <;> omega

lemma map_ofS (v : List Step) (hv : ∀ s ∈ v, s ≠ H) : (v.map ofS).map toS = v := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id v]
  refine List.map_congr_left fun s hs => ?_
  have := hv s hs
  cases s <;> simp_all [ofS, toS]

lemma erase_noH (p : List Step) : ∀ s ∈ erase p, s ≠ H := by
  intro s hs; simp [erase] at hs; exact hs.2

lemma flat_count (n k : ℕ) (hk : k ≤ n) :
    Nat.card {p : List Step // IsSchroderPath n p ∧ p.count H = k} =
      catalan (n - k) * (2 * (n - k) + k).choose k := by
  classical
  let S : Finset (List Step) := (Finset.univ : Finset {d : DyckWord // d.semilength = n - k}).biUnion
    (fun d => ins (d.1.toList.map toS) k)
  have hS : ∀ p, p ∈ S ↔ IsSchroderPath n p ∧ p.count H = k := by
    intro p
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨h1, h2⟩ := mem_ins_imp _ k (by simp [toS_ne_H]) p hd
      refine ⟨?_, h2⟩
      rw [isS_iff, sumdx_erase, ← sumdy_erase, ← G_erase, h1, h2, sum_toS, G_toS]
      refine ⟨?_, ?_, d.1.count_D_le_count_U⟩
      · have := d.1.two_mul_semilength_eq_length; rw [d.2] at this; simp; omega
      · rw [d.1.count_U_eq_count_D]; ring
    · rintro ⟨hp, hc⟩
      rw [isS_iff] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      have hv := erase_noH p
      have e := map_ofS _ hv
      rw [← sumdy_erase, ← e, sum_toS] at h2
      rw [← G_erase, ← e, G_toS] at h3
      let d : DyckWord := ⟨(erase p).map ofS, by omega, h3⟩
      have hlen := length_UD ((erase p).map ofS)
      rw [List.length_map] at hlen
      rw [sumdx_erase] at h1
      refine ⟨⟨d, ?_⟩, ?_⟩
      · show ((erase p).map ofS).count DyckStep.U = n - k
        omega
      · show p ∈ ins (((erase p).map ofS).map toS) k
        rw [e, ← hc]; exact mem_ins_of p
  have hcard : Nat.card {p : List Step // IsSchroderPath n p ∧ p.count H = k} = S.card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun p => (hS p).symm)
  rw [hcard, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun d _ => card_ins _ k (by simp [toS_ne_H]))]
    rw [Finset.sum_congr rfl (fun (d : {d : DyckWord // d.semilength = n - k}) _ => by
      rw [List.length_map, ← d.1.two_mul_semilength_eq_length, d.2])]
    rw [Finset.sum_const, Finset.card_univ, DyckWord.card_dyckWord_semilength_eq_catalan, smul_eq_mul]
  · intro d1 _ d2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    have e1 := (mem_ins_imp _ k (by simp [toS_ne_H]) w h1).1
    have e2 := (mem_ins_imp _ k (by simp [toS_ne_H]) w h2).1
    apply hne
    apply Subtype.ext
    apply DyckWord.ext
    exact List.map_injective_iff.2 toS_inj (e1.symm.trans e2)


lemma closed (n k : ℕ) (hk : k ≤ n) :
    catalan (n - k) * (2 * (n - k) + k).choose k = n.choose k * (2 * n - k).choose n / (n + 1 - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  rw [show m + k - k = m by omega, show 2 * (m + k) - k = 2 * m + k by omega,
    show m + k + 1 - k = m + 1 by omega]
  have h1 := Nat.choose_mul (n := 2 * m + k) (k := 2 * m) (s := m) (by omega)
  rw [show 2 * m + k - m = m + k by omega, show 2 * m - m = m by omega] at h1
  have e1 : (2 * m + k).choose (2 * m) = (2 * m + k).choose k := by
    rw [Nat.choose_symm_of_eq_add]; omega
  have e2 : (2 * m + k).choose m = (2 * m + k).choose (m + k) := by
    rw [Nat.choose_symm_of_eq_add]; omega
  have e3 : (m + k).choose m = (m + k).choose k := by
    rw [Nat.choose_symm_of_eq_add]; omega
  rw [e1, e2, e3, ← Nat.centralBinom_eq_two_mul_choose] at h1
  rw [catalan_eq_centralBinom_div, mul_comm,
    ← Nat.mul_div_assoc _ (Nat.succ_dvd_centralBinom m), h1, mul_comm ((2 * m + k).choose (m + k))]

lemma T_closed (n k : ℕ) (hk : k ≤ n) :
    T n k = n.choose k * (2 * n - k).choose n / (n + 1 - k) := by
  rw [T_eq_flat, flat_count n k hk, closed n k hk]

open Finset

theorem parent : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k *
          ((Nat.choose n k * Nat.choose (2 * n - k) n / (n + 1 - k) : ℕ) : ℤ) *
          ((n + 1 - k : ℕ) : ℤ) ^ 2 =
        1 + (n : ℤ) + (n : ℤ) ^ 2 := fun n => by

  have tm : ∀ k ≤ n, (-1 : ℤ) ^ k * ((n.choose k * (2 * n - k).choose n / (n + 1 - k) : ℕ) : ℤ) *
      ((n + 1 - k : ℕ) : ℤ) ^ 2 =
      (-1 : ℤ) ^ k * ((n.choose k * (2 * n - k).choose n : ℕ) : ℤ) * ((n + 1 - k : ℕ) : ℤ) := fun k hk => by
    have hd : (n + 1 - k) ∣ n.choose k * (2 * n - k).choose n := by
      let j := n - k
      have h1 : (n + j).choose (2 * j) * (2 * j).choose j = (n + j).choose j * n.choose j := by
        simpa [show n + j - j = n by omega, show 2 * j - j = j by omega] using
          @Nat.choose_mul (n + j) (2 * j) j (by omega)
      have h2 : (n + j).choose j = (n + j).choose n := Nat.choose_symm_of_eq_add (by ring)
      have h3 : (j + 1) ∣ n.choose j * (n + j).choose n := by
        rw [mul_comm, ← h2, ← h1, ← Nat.centralBinom_eq_two_mul_choose]
        exact Dvd.dvd.mul_left (Nat.succ_dvd_centralBinom j) _
      rwa [show j + 1 = n + 1 - k by omega, Nat.choose_symm hk, show n + j = 2 * n - k by omega] at h3
    rw [sq, ← mul_assoc, mul_assoc ((-1 : ℤ) ^ k), ← Nat.cast_mul, Nat.div_mul_cancel hd]
  have req : ∀ j, (((n + j).choose n : ℕ) : ℤ) * ((j : ℤ) + 1) =
      ((n : ℤ) + 1) * (((j + (n + 1)).choose (n + 1) : ℕ) : ℤ) - (n : ℤ) * (((j + n).choose n : ℕ) : ℤ) := fun j => by
    have h := Nat.add_one_mul_choose_eq (j + n) n
    rw [show j + n + 1 = j + (n + 1) by ring] at h
    have h' : ((j + n + 1 : ℕ) : ℤ) * ((j + n).choose n : ℤ) =
        ((j + (n + 1)).choose (n + 1) : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast h
    rw [show n + j = j + n by ring]; push_cast at h' ⊢; linear_combination h'
  have sf : ∀ f : ℕ → ℤ, ∑ k ∈ range (n + 1), (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * f k =
      (fwdDiff 1)^[n] f 0 := fun f => by
    rw [fwdDiff_iter_eq_sum_shift]; exact sum_congr rfl fun _ _ => by simp [smul_eq_mul]
  have key : ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) *
      ((((n + j).choose n : ℕ) : ℤ) * ((j : ℤ) + 1)) = 1 + n + n ^ 2 := by
    simp only [req, mul_sub]; rw [sum_sub_distrib]
    rw [show ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) *
          (((n : ℤ) + 1) * ((j + (n + 1)).choose (n + 1) : ℤ)) =
        ((n : ℤ) + 1) * ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) *
          (fun r => ((r + (n + 1)).choose (n + 1) : ℤ)) j by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring,
      show ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) * ((n : ℤ) * ((j + n).choose n : ℤ)) =
        (n : ℤ) * ∑ j ∈ range (n + 1), (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) *
          (fun r => ((r + n).choose n : ℤ)) j by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring,
      sf, sf, fwdDiff_iter_comp_add 1 (fun x => (x.choose (n + 1) : ℤ)) (n + 1) n 0,
      fwdDiff_iter_comp_add 1 (fun x => (x.choose n : ℤ)) n n 0,
      fwdDiff_iter_choose 1 n, (by simpa using fwdDiff_iter_choose 0 n : (fwdDiff 1)^[n] (fun x => (x.choose n : ℤ)) = fun _ => 1)]
    simp; ring
  rw [sum_congr rfl fun k hk => tm k (by simp at hk; omega), ← sum_range_reflect, ← key]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hj
  rw [show n + 1 - 1 - j = n - j by omega, show 2 * n - (n - j) = n + j by omega,
    show n + 1 - (n - j) = j + 1 by omega, Nat.choose_symm (by omega : j ≤ n)]
  push_cast; ring

theorem final :
    (∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k *
          ((Nat.choose n k * Nat.choose (2 * n - k) n / (n + 1 - k) : ℕ) : ℤ) *
          ((n + 1 - k : ℕ) : ℤ) ^ 2 =
        1 + (n : ℤ) + (n : ℤ) ^ 2) ∧
    (∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (T n k : ℤ) * ((n + 1 - k : ℕ) : ℤ) ^ 2 =
        1 + (n : ℤ) + (n : ℤ) ^ 2) := by
  refine ⟨parent, fun n => ?_⟩
  rw [← parent n]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [T_closed n k (by simp at hk; omega)]

end OMA.P_oeis_a060693_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a060693_c2.main := OMA.P_oeis_a060693_c2.final

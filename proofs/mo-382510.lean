import OMAStatements.S_mo_382510
import Mathlib

namespace W283
open OMA.S_mo_382510

def raise {n : ℕ} (u : Word n) (i : Fin n) : Word n := Function.update u i ((u i).1, true)

def Cnd {n : ℕ} (u : Word n) (i : Fin n) : Prop :=
  ∃ h : i.val + 1 < n, (u i).2 = false ∧ (firstColor (u i) ↔ firstColor (u ⟨i.val + 1, h⟩))

noncomputable def sg {n : ℕ} (u : Word n) (i : Fin n) : ℚ := (-1 : ℚ) ^ prefixDegree u i

open Classical in
theorem d_apply (n : ℕ) (v u : Word n) :
    differential n v u = ∑ i : Fin n, if Cnd u i ∧ v = raise u i then sg u i else 0 := by
  unfold differential
  simp only [Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val + 1 < n
  · simp only [hi, dif_pos]
    by_cases hc : (u i).2 = false ∧ (firstColor (u i) ↔ firstColor (u ⟨i.val + 1, hi⟩)) ∧
        v = Function.update u i ((u i).1, true)
    · rw [if_pos hc, if_pos ⟨⟨hi, hc.1, hc.2.1⟩, hc.2.2⟩]; rfl
    · rw [if_neg hc, if_neg]
      rintro ⟨⟨h', h1, h2⟩, h3⟩
      exact hc ⟨h1, h2, h3⟩
  · rw [dif_neg hi, if_neg]
    rintro ⟨⟨h', -⟩, -⟩
    exact hi h'

theorem raise_fst {n : ℕ} (u : Word n) (i k : Fin n) : ((raise u i) k).1 = (u k).1 := by
  unfold raise
  by_cases h : k = i
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem raise_ne {n : ℕ} (u : Word n) (i k : Fin n) (h : k ≠ i) : (raise u i) k = u k := by
  unfold raise; simp [Function.update_of_ne h]

theorem raise_self {n : ℕ} (u : Word n) (i : Fin n) : (raise u i) i = ((u i).1, true) := by
  unfold raise; simp

theorem fc_raise {n : ℕ} (u : Word n) (i k : Fin n) :
    firstColor ((raise u i) k) ↔ firstColor (u k) := by
  unfold firstColor; rw [raise_fst]

theorem cnd_raise_self {n : ℕ} (u : Word n) (i : Fin n) : ¬ Cnd (raise u i) i := by
  rintro ⟨h, h1, -⟩
  rw [raise_self] at h1
  simp at h1

theorem cnd_raise_ne {n : ℕ} (u : Word n) (i k : Fin n) (h : k ≠ i) :
    Cnd (raise u i) k ↔ Cnd u k := by
  unfold Cnd
  simp only [raise_ne u i k h, fc_raise]

theorem raise_comm {n : ℕ} (u : Word n) (i k : Fin n) (h : k ≠ i) :
    raise (raise u i) k = raise (raise u k) i := by
  unfold raise
  rw [Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
  exact (Function.update_comm h _ _ _).symm

theorem degree_raise {n : ℕ} (u : Word n) (i j : Fin n) (hu : (u i).2 = false) :
    degree ((raise u i) j) = degree (u j) + if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h; rw [raise_self]; simp [degree, hu]
  · rw [raise_ne u i j h]; simp [h]

theorem prefix_raise {n : ℕ} (u : Word n) (i k : Fin n) (hu : (u i).2 = false) :
    prefixDegree (raise u i) k = prefixDegree u k + if i < k then 1 else 0 := by
  unfold prefixDegree
  have : ∀ j : Fin n, (if j < k then degree ((raise u i) j) else 0) =
      (if j < k then degree (u j) else 0) + (if j = i then (if i < k then 1 else 0) else 0) := by
    intro j
    rw [degree_raise u i j hu]
    by_cases hj : j = i
    · subst hj; split_ifs <;> simp
    · simp [hj]
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
  simp

theorem sg_raise {n : ℕ} (u : Word n) (i k : Fin n) (hu : (u i).2 = false) :
    sg (raise u i) k = sg u k * (if i < k then -1 else 1) := by
  unfold sg; rw [prefix_raise u i k hu, pow_add]; split_ifs <;> simp

open Classical in
theorem dd (n : ℕ) : differential n * differential n = 0 := by
  ext v w
  rw [Matrix.mul_apply, Matrix.zero_apply]
  let F : Fin n → Fin n → ℚ := fun i k =>
    if Cnd w i ∧ Cnd (raise w i) k ∧ v = raise (raise w i) k then sg (raise w i) k * sg w i else 0
  have step : ∑ u, differential n v u * differential n u w = ∑ i, ∑ k, F i k := by
    simp_rw [d_apply n _ w, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ u, (differential n v u * if Cnd w i ∧ u = raise w i then sg w i else 0) =
        if u = raise w i then (if Cnd w i then differential n v u * sg w i else 0) else 0 := by
      intro u
      by_cases h1 : u = raise w i <;> by_cases h2 : Cnd w i <;> simp [h1, h2]
    rw [Finset.sum_congr rfl fun u _ => this u, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    by_cases h2 : Cnd w i
    · rw [if_pos h2, d_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [F]
      by_cases h3 : Cnd (raise w i) k ∧ v = raise (raise w i) k
      · rw [if_pos h3, if_pos ⟨h2, h3⟩]
      · rw [if_neg h3, if_neg (fun h => h3 h.2), zero_mul]
    · rw [if_neg h2]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [F]
      rw [if_neg (fun h => h2 h.1)]
  have anti : ∀ i k, F i k + F k i = 0 := by
    intro i k
    by_cases hik : k = i
    · subst hik
      simp only [F]
      rw [if_neg (fun h => cnd_raise_self w k h.2.1)]
      simp
    · simp only [F]
      rw [cnd_raise_ne w i k hik, cnd_raise_ne w k i (Ne.symm hik), raise_comm w i k hik]
      by_cases hc : Cnd w i ∧ Cnd w k ∧ v = raise (raise w k) i
      · have hc' : Cnd w k ∧ Cnd w i ∧ v = raise (raise w k) i := ⟨hc.2.1, hc.1, hc.2.2⟩
        rw [if_pos hc, if_pos hc']
        obtain ⟨⟨_, hi2, _⟩, ⟨_, hk2, _⟩, _⟩ := hc
        rw [sg_raise w i k hi2, sg_raise w k i hk2]
        rcases lt_or_gt_of_ne hik with h | h
        · rw [if_neg (not_lt.mpr h.le), if_pos h]; ring
        · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
      · rw [if_neg hc, if_neg]
        · simp
        · rintro ⟨a, b, c⟩; exact hc ⟨b, a, c⟩
  rw [step]
  have h2 : ∑ i, ∑ k, F i k = ∑ i, ∑ k, F k i := Finset.sum_comm
  have h3 : ∑ i, ∑ k, (F i k + F k i) = 0 := by simp [anti]
  simp only [Finset.sum_add_distrib] at h3
  linarith


def setDeg {n : ℕ} (u : Word n) (i : Fin n) (b : Bool) : Word n := Function.update u i ((u i).1, b)

theorem setDeg_fst {n : ℕ} (u : Word n) (i k : Fin n) (b : Bool) : ((setDeg u i b) k).1 = (u k).1 := by
  unfold setDeg
  by_cases h : k = i
  · subst h; simp
  · simp [Function.update_of_ne h]

def CC {n : ℕ} (u : Word n) (i : Fin n) : Prop :=
  ∃ h : i.val + 1 < n, (firstColor (u i) ↔ firstColor (u ⟨i.val + 1, h⟩))

def G {n : ℕ} (u : Word n) : Prop := ∃ i, CC u i

theorem CC_of_fst {n : ℕ} (u w : Word n) (h : ∀ k, (u k).1 = (w k).1) : CC u = CC w := by
  funext i
  unfold CC firstColor
  simp only [h]

theorem CC_setDeg {n : ℕ} (u : Word n) (i : Fin n) (b : Bool) : CC (setDeg u i b) = CC u :=
  CC_of_fst _ _ (setDeg_fst u i · b)

theorem CC_raise {n : ℕ} (u : Word n) (i : Fin n) : CC (raise u i) = CC u :=
  CC_of_fst _ _ (raise_fst u i)

open Classical in
noncomputable def kOf {n : ℕ} (hn : 0 < n) (P : Fin n → Prop) : Fin n :=
  if h : ∃ i, P i then Classical.choose h else ⟨0, hn⟩

theorem kOf_spec {n : ℕ} (hn : 0 < n) (P : Fin n → Prop) (h : ∃ i, P i) : P (kOf hn P) := by
  unfold kOf; rw [dif_pos h]; exact Classical.choose_spec h

noncomputable def kk {n : ℕ} (hn : 0 < n) (u : Word n) : Fin n := kOf hn (CC u)

theorem G_raise {n : ℕ} (u : Word n) (i : Fin n) : G (raise u i) ↔ G u := by
  unfold G; rw [CC_raise]

theorem d_eq_zero_of {n : ℕ} (v u : Word n) (h : ¬ G v ∨ ¬ G u) : differential n v u = 0 := by
  rw [d_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  rintro ⟨⟨hi, -, hc⟩, rfl⟩
  have hu : G u := ⟨i, hi, hc⟩
  rcases h with h | h
  · exact h ((G_raise u i).mpr hu)
  · exact h hu

theorem cnd_kk {n : ℕ} (hn : 0 < n) (u : Word n) (hG : G u) (hd : (u (kk hn u)).2 = false) :
    Cnd u (kk hn u) := by
  obtain ⟨h1, h2⟩ := kOf_spec hn (CC u) hG
  exact ⟨h1, hd, h2⟩

open Classical in
theorem d_test {n : ℕ} (hn : 0 < n) (u u' : Word n) (hG : G u) (hd : (u (kk hn u)).2 = false)
    (hG' : G u') (hd' : (u' (kk hn u')).2 = false) :
    differential n (raise u' (kk hn u')) u = if u = u' then sg u (kk hn u) else 0 := by
  rw [d_apply]
  have key : ∀ i, (Cnd u i ∧ raise u' (kk hn u') = raise u i) ↔ (i = kk hn u ∧ u = u') := by
    intro i
    constructor
    · rintro ⟨hc, he⟩
      have hCC : CC u' = CC u := by
        rw [← CC_raise u' (kk hn u'), he, CC_raise]
      have hk : kk hn u' = kk hn u := by unfold kk; rw [hCC]
      rw [hk] at he hd'
      by_cases hi : i = kk hn u
      · refine ⟨hi, ?_⟩
        rw [← hi] at hd hd'
        rw [← hi] at he
        funext j
        by_cases hj : j = i
        · rw [hj]
          have := congrArg (fun w => (w i).1) he
          simp only [raise_fst] at this
          exact Prod.ext this.symm (hd.trans hd'.symm)
        · have := congrFun he j
          rw [raise_ne _ _ _ hj, raise_ne _ _ _ hj] at this
          exact this.symm
      · exfalso
        have := congrArg (fun w => (w (kk hn u)).2) he
        simp only [raise_self, raise_ne u i _ (Ne.symm hi)] at this
        rw [hd] at this
        exact Bool.false_ne_true this.symm
    · rintro ⟨rfl, rfl⟩
      exact ⟨cnd_kk hn u hG hd, rfl⟩
  simp_rw [key]
  by_cases hu : u = u'
  · simp [hu]
  · simp [hu]

theorem li_diag {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (f : ι → Word n → ℚ) (t : ι → Word n) (c : ι → ℚ)
    (hc : ∀ i, c i ≠ 0) (hf : ∀ i j, f j (t i) = if j = i then c i else 0) :
    LinearIndependent ℚ f := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrFun hg (t i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hf, Pi.zero_apply] at this
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  exact (mul_eq_zero.mp this).resolve_right (hc i)

theorem sg_ne {n : ℕ} (u : Word n) (i : Fin n) : sg u i ≠ 0 := by
  unfold sg; exact pow_ne_zero _ (by norm_num)

open Classical in
theorem rank_eq {n : ℕ} (hn : 0 < n) :
    (differential n).rank = (Finset.univ.filter (fun u : Word n => G u ∧ (u (kk hn u)).2 = false)).card
    ∧ Fintype.card (Word n) = (Finset.univ.filter (fun u : Word n => ¬ G u)).card +
      2 * (Finset.univ.filter (fun u : Word n => G u ∧ (u (kk hn u)).2 = false)).card := by
  set A := Finset.univ.filter (fun u : Word n => G u ∧ (u (kk hn u)).2 = false) with hA
  set B := Finset.univ.filter (fun u : Word n => G u ∧ ¬ (u (kk hn u)).2 = false) with hB
  set W := Finset.univ.filter (fun u : Word n => ¬ G u) with hW
  set D := (differential n).mulVecLin with hD
  have hcol : ∀ u, D (Pi.single u 1) = fun v => differential n v u := by
    intro u; funext v; simp [hD]
  have hDD : ∀ x, D (D x) = 0 := by
    intro x
    have : D ∘ₗ D = (differential n * differential n).mulVecLin := by
      rw [hD, Matrix.mulVecLin_mul]
    have h2 := LinearMap.congr_fun this x
    simp only [LinearMap.comp_apply] at h2
    rw [h2, dd]; simp
  -- card A = card B
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun u _ => raise u (kk hn u)) ?_ ?_ ?_
    · intro u hu
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
      have hk : kk hn (raise u (kk hn u)) = kk hn u := by unfold kk; rw [CC_raise]
      refine ⟨(G_raise _ _).mpr hu.1, ?_⟩
      rw [hk, raise_self]; simp
    · intro u hu u' hu' he
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
      have h1 := d_test hn u u' hu.1 hu.2 hu'.1 hu'.2
      have h2 := d_test hn u u hu.1 hu.2 hu.1 hu.2
      rw [← he] at h1
      rw [h1, if_pos rfl] at h2
      by_contra hne
      rw [if_neg hne] at h2
      exact sg_ne _ _ h2.symm
    · intro w hw
      simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hk : kk hn (setDeg w (kk hn w) false) = kk hn w := by unfold kk; rw [CC_setDeg]
      have hG : G (setDeg w (kk hn w) false) := by unfold G; rw [CC_setDeg]; exact hw.1
      refine ⟨setDeg w (kk hn w) false, ?_, ?_⟩
      · simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hG, ?_⟩
        rw [hk]; simp [setDeg]
      · rw [hk]
        funext j
        unfold raise setDeg
        by_cases hj : j = kk hn w
        · subst hj
          simp only [Function.update_self]
          have := hw.2
          simp only [Bool.not_eq_false] at this
          rw [← this]
        · simp [Function.update_of_ne hj]
  have hcard : Fintype.card (Word n) = W.card + A.card + B.card := by
    rw [← Finset.card_univ, add_assoc]
    have e1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Word n))) (fun u : Word n => G u)
    have e2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun u : Word n => G u)) (fun u : Word n => (u (kk hn u)).2 = false)
    rw [Finset.filter_filter, Finset.filter_filter] at e2
    rw [hA, hB, hW, e2]
    omega
  -- lower bound
  have hlow : A.card ≤ (differential n).rank := by
    have li : LinearIndependent ℚ (fun u : A => (fun v => differential n v u.1 : Word n → ℚ)) := by
      refine li_diag _ (fun u => raise u.1 (kk hn u.1)) (fun u => sg u.1 (kk hn u.1))
        (fun u => sg_ne _ _) ?_
      intro i j
      have hi := (Finset.mem_filter.mp i.2).2
      have hj := (Finset.mem_filter.mp j.2).2
      rw [d_test hn j.1 i.1 hj.1 hj.2 hi.1 hi.2]
      by_cases h : j = i
      · subst h; simp
      · rw [if_neg (fun h' => h (Subtype.ext h')), if_neg h]
    let f : A → LinearMap.range D := fun u => ⟨fun v => differential n v u.1, by
      rw [← hcol]; exact LinearMap.mem_range_self _ _⟩
    have li2 : LinearIndependent ℚ f := LinearIndependent.of_comp (LinearMap.range D).subtype li
    have := li2.fintype_card_le_finrank
    simpa [Matrix.rank, hD] using this
  -- upper bound
  have hup : W.card + A.card ≤ Module.finrank ℚ (LinearMap.ker D) := by
    let f0 : W ⊕ A → Word n → ℚ := fun s => match s with
      | Sum.inl u => Pi.single u.1 1
      | Sum.inr u => fun v => differential n v u.1
    have li : LinearIndependent ℚ f0 := by
      refine li_diag f0 (fun s => match s with
        | Sum.inl u => u.1
        | Sum.inr u => raise u.1 (kk hn u.1))
        (fun s => match s with
        | Sum.inl _ => 1
        | Sum.inr u => sg u.1 (kk hn u.1)) ?_ ?_
      · intro s; rcases s with s | s
        · simp
        · exact sg_ne _ _
      · intro i j
        rcases i with i | i <;> rcases j with j | j
        · have : j = i ↔ j.1 = i.1 := Subtype.ext_iff
          by_cases h : j = i
          · subst h; simp [f0]
          · simp only [f0, Sum.inl.injEq, if_neg h]
            rw [Pi.single_apply, if_neg (fun h' => h (Subtype.ext h'.symm))]
        · simp only [f0, reduceCtorEq, if_false]
          have hi := (Finset.mem_filter.mp i.2).2
          exact d_eq_zero_of _ _ (Or.inl hi)
        · simp only [f0, reduceCtorEq, if_false]
          have hi := (Finset.mem_filter.mp i.2).2
          have hj := (Finset.mem_filter.mp j.2).2
          rw [Pi.single_apply, if_neg]
          intro h
          apply hj
          rw [← h]
          exact (G_raise _ _).mpr hi.1
        · simp only [f0, Sum.inr.injEq]
          have hi := (Finset.mem_filter.mp i.2).2
          have hj := (Finset.mem_filter.mp j.2).2
          rw [d_test hn j.1 i.1 hj.1 hj.2 hi.1 hi.2]
          by_cases h : j = i
          · subst h; simp
          · rw [if_neg (fun h' => h (Subtype.ext h')), if_neg h]
    have mem : ∀ s, f0 s ∈ LinearMap.ker D := by
      intro s; rcases s with u | u
      · simp only [f0, LinearMap.mem_ker]
        rw [hcol]
        funext v
        exact d_eq_zero_of _ _ (Or.inr (Finset.mem_filter.mp u.2).2)
      · simp only [f0, LinearMap.mem_ker]
        rw [← hcol]; exact hDD _
    let f : W ⊕ A → LinearMap.ker D := fun s => ⟨f0 s, mem s⟩
    have li2 : LinearIndependent ℚ f := LinearIndependent.of_comp (LinearMap.ker D).subtype li
    have := li2.fintype_card_le_finrank
    simpa using this
  have rn := LinearMap.finrank_range_add_finrank_ker D
  rw [Module.finrank_fintype_fun_eq_card] at rn
  have hr : (differential n).rank = Module.finrank ℚ (LinearMap.range D) := rfl
  refine ⟨?_, by omega⟩
  omega


def col (l : Letter) : Bool := decide (l.1 = 0)

theorem fc_iff (l : Letter) : firstColor l ↔ col l = true := by
  unfold firstColor col; simp

def par (m : ℕ) : Bool := decide (m % 2 = 1)

theorem par_succ (m : ℕ) : par (m + 1) = !par m := by
  unfold par
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have : (m + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (m + 1) % 2 = 0 := by omega
    simp [h, this]

def P {n : ℕ} (s : Bool) (u : Word n) : Prop := ∀ i : Fin n, col (u i) = (s ^^ par i.val)

theorem notG_iff {n : ℕ} (hn : 0 < n) (u : Word n) : ¬ G u ↔ P true u ∨ P false u := by
  constructor
  · intro hG
    have step : ∀ m (h : m + 1 < n), col (u ⟨m + 1, h⟩) = !col (u ⟨m, by omega⟩) := by
      intro m h
      have : ¬ CC u ⟨m, by omega⟩ := fun hc => hG ⟨_, hc⟩
      unfold CC at this
      simp only [not_exists] at this
      have := this h
      rw [fc_iff, fc_iff] at this
      revert this
      cases col (u ⟨m, by omega⟩) <;> cases col (u ⟨m + 1, h⟩) <;> simp
    have main : ∀ m (h : m < n), col (u ⟨m, h⟩) = (col (u ⟨0, hn⟩) ^^ par m) := by
      intro m
      induction m with
      | zero => intro h; simp [par]
      | succ m ih =>
        intro h
        rw [step m h, ih (by omega), par_succ]
        cases col (u ⟨0, hn⟩) <;> cases par m <;> rfl
    cases hc : col (u ⟨0, hn⟩)
    · right; intro i; have := main i.val i.2; rw [hc] at this; exact this
    · left; intro i; have := main i.val i.2; rw [hc] at this; exact this
  · rintro hP ⟨i, hi, hc⟩
    rw [fc_iff, fc_iff] at hc
    have key : ∀ s, P s u → False := by
      intro s hs
      have h1 := hs i
      have h2 := hs ⟨i.val + 1, hi⟩
      simp only [par_succ] at h2
      rw [h1, h2] at hc
      revert hc
      cases s <;> cases par i.val <;> simp
    rcases hP with h | h
    · exact key _ h
    · exact key _ h

def gg (b : Bool) : ℕ := if b then 2 else 4

theorem card_col (b : Bool) : Fintype.card {l : Letter // col l = b} = gg b := by
  cases b <;> rfl

open Classical in
theorem card_P {n : ℕ} (s : Bool) :
    (Finset.univ.filter (fun u : Word n => P s u)).card = ∏ i : Fin n, gg (s ^^ par i.val) := by
  rw [← Fintype.card_subtype]
  have e : {u : Word n // P s u} ≃ ∀ i : Fin n, {l : Letter // col l = (s ^^ par i.val)} :=
    @Equiv.subtypePiEquivPi (Fin n) (fun _ => Letter) (fun i l => col l = (s ^^ par i.val))
  rw [Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_col _

theorem prod_even (s : Bool) (m : ℕ) :
    ∏ i ∈ Finset.range (2 * m), gg (s ^^ par i) = 8 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      par_succ]
    have : par (2 * m) = false := by unfold par; simp
    rw [this]
    cases s <;> simp [gg] <;> ring

theorem prod_odd (s : Bool) (m : ℕ) :
    ∏ i ∈ Finset.range (2 * m + 1), gg (s ^^ par i) = 8 ^ m * gg s := by
  rw [Finset.prod_range_succ, prod_even]
  have : par (2 * m) = false := by unfold par; simp
  rw [this]; simp

open Classical in
theorem card_W {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter (fun u : Word n => ¬ G u)).card =
      if n % 2 = 0 then 2 * 8 ^ (n / 2) else 6 * 8 ^ (n / 2) := by
  have h1 : Finset.univ.filter (fun u : Word n => ¬ G u) =
      Finset.univ.filter (fun u : Word n => P true u) ∪ Finset.univ.filter (fun u : Word n => P false u) := by
    rw [← Finset.filter_or]
    exact Finset.filter_congr fun u _ => notG_iff hn u
  have h2 : Disjoint (Finset.univ.filter (fun u : Word n => P true u))
      (Finset.univ.filter (fun u : Word n => P false u)) := by
    rw [Finset.disjoint_filter]
    intro u _ ha hb
    have := (ha ⟨0, hn⟩).symm.trans (hb ⟨0, hn⟩)
    simp at this
  rw [h1, Finset.card_union_of_disjoint h2, card_P, card_P,
    Fin.prod_univ_eq_prod_range (fun i => gg (true ^^ par i)),
    Fin.prod_univ_eq_prod_range (fun i => gg (false ^^ par i))]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [prod_even, prod_even]
    have : 2 * m % 2 = 0 := by omega
    rw [if_pos this, show 2 * m / 2 = m by omega]; ring
  · rw [prod_odd, prod_odd]
    have : ¬ (2 * m + 1) % 2 = 0 := by omega
    rw [if_neg this, show (2 * m + 1) / 2 = m by omega]; simp [gg]; ring

theorem hom_eq (n : ℕ) (hn : 0 < n) :
    homologyDimension n = if n % 2 = 0 then 2 * 8 ^ (n / 2) else 6 * 8 ^ (n / 2) := by
  classical
  obtain ⟨h1, h2⟩ := rank_eq hn
  unfold homologyDimension
  rw [← card_W hn]
  rw [h1, h2]
  omega


theorem h_even (m : ℕ) : (homologyDimension (2 * m + 2) : ℝ) = 2 * 8 ^ (m + 1) := by
  rw [hom_eq _ (by omega), if_pos (by omega), show (2 * m + 2) / 2 = m + 1 by omega]; push_cast; ring

theorem h_odd (m : ℕ) : (homologyDimension (2 * m + 1) : ℝ) = 6 * 8 ^ m := by
  rw [hom_eq _ (by omega), if_neg (by omega), show (2 * m + 1) / 2 = m by omega]; push_cast; ring

open Filter Topology in
theorem no_asym : ¬ ∃ (C a : ℝ) (b : ℤ), 0 < C ∧ 0 < a ∧ IsAlgebraic ℚ a ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => (homologyDimension n : ℝ))
        (fun n : ℕ => C * a ^ n * (n : ℝ) ^ b) := by
  rintro ⟨C, a, b, hC, ha, -, hE⟩
  set h : ℕ → ℝ := fun n => (homologyDimension n : ℝ) with hh
  set f : ℕ → ℝ := fun n => C * a ^ n * (n : ℝ) ^ b with hf
  have hE1 : Asymptotics.IsEquivalent atTop (fun n => h (n + 1)) (fun n => f (n + 1)) :=
    hE.comp_tendsto (tendsto_add_atTop_nat 1)
  have hR : Asymptotics.IsEquivalent atTop (fun n => h (n + 1) / h n) (fun n => f (n + 1) / f n) :=
    hE1.div hE
  have hq : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have h1 := (tendsto_one_div_atTop_nhds_zero_nat).const_add (1 : ℝ)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have hz : Tendsto (fun n : ℕ => a * (((n : ℝ) + 1) / n) ^ b) atTop (𝓝 (a * 1 ^ b)) :=
    (((continuousAt_zpow₀ (1 : ℝ) b (Or.inl one_ne_zero)).tendsto).comp hq).const_mul a
  rw [one_zpow, mul_one] at hz
  have hfr : Tendsto (fun n => f (n + 1) / f n) atTop (𝓝 a) := by
    refine hz.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [hf]
    push_cast
    rw [div_zpow, pow_succ]
    field_simp
  have hhr : Tendsto (fun n => h (n + 1) / h n) atTop (𝓝 a) := hR.symm.tendsto_nhds hfr
  have t1 : Tendsto (fun m : ℕ => 2 * m + 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
  have t2 : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
  have e1 := hhr.comp t1
  have e2 := hhr.comp t2
  have c1 : ((fun n => h (n + 1) / h n) ∘ fun m : ℕ => 2 * m + 2) = fun _ => (3 : ℝ) := by
    funext m
    simp only [Function.comp, hh]
    rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, h_odd, h_even]
    field_simp; ring
  have c2 : ((fun n => h (n + 1) / h n) ∘ fun m : ℕ => 2 * m + 1) = fun _ => (8 / 3 : ℝ) := by
    funext m
    simp only [Function.comp, hh]
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, h_odd, h_even]
    field_simp; ring
  rw [c1] at e1
  rw [c2] at e2
  have a1 := tendsto_nhds_unique tendsto_const_nhds e1
  have a2 := tendsto_nhds_unique tendsto_const_nhds e2
  rw [← a1] at a2
  norm_num at a2

end W283

theorem OMA.solution : type_of% @OMA.S_mo_382510.main :=
  ⟨W283.dd, W283.hom_eq, W283.no_asym⟩


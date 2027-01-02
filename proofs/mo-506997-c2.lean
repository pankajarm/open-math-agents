import OMAStatements.S_mo_506997_c2
import Mathlib

namespace OMA.P_mo_506997_c2
open groupCohomology OMA.S_mo_506997_c2

noncomputable def cs := CoxeterMatrix.H₄.toCoxeterSystem

lemma liftable : CoxeterMatrix.H₄.IsLiftable (fun _ : Fin 4 => Multiplicative.ofAdd (1 : ZMod 2)) := by
  intro i j
  have : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
  rw [this, one_pow]

noncomputable def sg : H4 →* Multiplicative (ZMod 2) := cs.lift ⟨_, liftable⟩
noncomputable def w (g : H4) : ZMod 2 := (sg g).toAdd

lemma w_mul (g h : H4) : w (g * h) = w g + w h := by simp [w]
lemma w_one : w 1 = 0 := by simp [w]
lemma w_refl (i : Fin 4) : w (refl i) = 1 := by
  have : sg (refl i) = Multiplicative.ofAdd (1 : ZMod 2) := cs.lift_apply_simple liftable i
  rw [w, this]; rfl
lemma refl_sq (i : Fin 4) : refl i * refl i = 1 := cs.simple_mul_simple_self i

lemma two0 (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

lemma dform (n : ℕ) (f : (Fin n → H4) → ZMod 2) (g : Fin (n + 1) → H4) :
    (inhomogeneousCochains.d F2 n f : (Fin (n + 1) → H4) → ZMod 2) g =
      f (fun i => g i.succ) + ∑ j : Fin (n + 1), f (Fin.contractNth j (· * ·) g) := by
  have h := inhomogeneousCochains.d_hom_apply F2 n f g
  refine h.trans ?_
  have e : (-1 : ZMod 2) = 1 := by decide
  simp only [e, one_pow, one_smul]
  rfl

lemma contract (n : ℕ) (g : Fin (n + 1) → H4) (j : Fin n) :
    cupPower w n (Fin.contractNth j.castSucc (· * ·) g) =
      (∏ k, w (g (j.castSucc.succAbove k))) + ∏ k, w (g (j.succ.succAbove k)) := by
  unfold cupPower
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun k => w (g (j.castSucc.succAbove k))) (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun k => w (g (j.succ.succAbove k))) (Finset.mem_univ j)]
  have h1 : ∏ k ∈ Finset.univ.erase j, w (Fin.contractNth j.castSucc (· * ·) g k) =
      ∏ k ∈ Finset.univ.erase j, w (g (j.castSucc.succAbove k)) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Fin.contractNth_apply_of_ne]
    have := Finset.ne_of_mem_erase hk
    intro h; exact this (Fin.ext (by simpa using h.symm))
  have h2 : ∏ k ∈ Finset.univ.erase j, w (g (j.succ.succAbove k)) =
      ∏ k ∈ Finset.univ.erase j, w (g (j.castSucc.succAbove k)) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have h3 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hk)
    congr 2
    ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp <;> omega
  rw [h1, h2, Fin.contractNth_apply_of_eq _ _ _ _ (by simp), w_mul,
    Fin.succAbove_castSucc_self, Fin.succAbove_succ_self]
  ring

lemma cocycle (n : ℕ) : inhomogeneousCochains.d F2 n (cupPower w n) = 0 := by
  refine funext fun g => ?_
  refine (dform n _ g).trans ?_
  change _ = (0 : ZMod 2)
  rw [Fin.sum_univ_castSucc]
  simp only [contract]
  have hl : cupPower w n (Fin.contractNth (Fin.last n) (· * ·) g) = ∏ k, w (g ((Fin.last n).succAbove k)) := by
    unfold cupPower
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.contractNth_apply_of_ne]
    have := k.2
    simp; omega
  have h0 : cupPower w n (fun i => g i.succ) = ∏ k, w (g ((0 : Fin (n+1)).succAbove k)) := by
    simp [cupPower]
  rw [hl, h0, Finset.sum_add_distrib]
  have a1 := Fin.sum_univ_castSucc (fun j : Fin (n + 1) => ∏ k, w (g (j.succAbove k)))
  have a2 := Fin.sum_univ_succ (fun j : Fin (n + 1) => ∏ k, w (g (j.succAbove k)))
  have a3 := two0 (∑ j : Fin (n + 1), ∏ k, w (g (j.succAbove k)))
  nth_rewrite 1 [a1] at a3
  rw [a2] at a3
  linear_combination a3

noncomputable def tau (b : Bool) : H4 := if b then refl 0 else 1

lemma tau_xor (a b : Bool) : tau (xor a b) = tau a * tau b := by
  cases a <;> cases b <;> simp [tau, refl_sq]

/-- evaluation on the standard cycle of the subgroup of order two -/
noncomputable def ev (n : ℕ) (f : (Fin n → H4) → ZMod 2) : ZMod 2 := ∑ e : Fin n → Bool, f (fun i => tau (e i))

def flip {n : ℕ} (j : ℕ) (e : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  fun i => if (i : ℕ) = j ∨ (i : ℕ) = j + 1 then !(e i) else e i

lemma flip_flip {n : ℕ} (j : ℕ) (e : Fin (n + 1) → Bool) : flip j (flip j e) = e := by
  funext i; unfold flip; split_ifs <;> simp

lemma flip_ne {n : ℕ} (j : Fin (n + 1)) (e : Fin (n + 1) → Bool) : flip j e ≠ e := by
  intro h
  have := congrFun h j
  simp [flip] at this

lemma flip_contract {n : ℕ} (j : Fin (n + 1)) (e : Fin (n + 1) → Bool) :
    Fin.contractNth j xor (flip j e) = Fin.contractNth j xor e := by
  funext k
  rcases lt_trichotomy (k : ℕ) j with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h, Fin.contractNth_apply_of_lt _ _ _ _ h]
    simp only [flip, Fin.val_castSucc]
    rw [if_neg (by omega)]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h, Fin.contractNth_apply_of_eq _ _ _ _ h]
    simp only [flip, Fin.val_castSucc, Fin.val_succ]
    rw [if_pos (by omega), if_pos (by omega)]
    simp
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h, Fin.contractNth_apply_of_gt _ _ _ _ h]
    simp only [flip, Fin.val_succ]
    rw [if_neg (by omega)]

lemma ev_d (n : ℕ) (f : (Fin n → H4) → ZMod 2) :
    ev (n + 1) (inhomogeneousCochains.d F2 n f) = 0 := by
  unfold ev
  have h1 : ∀ e : Fin (n + 1) → Bool,
      (inhomogeneousCochains.d F2 n f : (Fin (n + 1) → H4) → ZMod 2) (fun i => tau (e i)) =
      f (fun i => tau (e i.succ)) + ∑ j : Fin (n + 1), f (fun k => tau (Fin.contractNth j xor e k)) := by
    intro e
    rw [dform]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    funext k
    unfold Fin.contractNth
    split_ifs
    · rfl
    · exact (tau_xor _ _).symm
    · rfl
  refine (Finset.sum_congr rfl fun e _ => h1 e).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have h2 : ∑ e : Fin (n + 1) → Bool, f (fun i => tau (e i.succ)) = 0 := by
    refine Finset.sum_involution (fun e _ => Function.update e 0 (!(e 0))) ?_ ?_ ?_ ?_
    · intro e _
      simp only [Function.update_of_ne (Fin.succ_ne_zero _)]
      exact two0 _
    · intro e _ _ h
      have := congrFun h 0
      simp at this
    · intro e _; exact Finset.mem_univ _
    · intro e _; simp
  have h3 : ∀ j : Fin (n + 1), ∑ e : Fin (n + 1) → Bool, f (fun k => tau (Fin.contractNth j xor e k)) = 0 := by
    intro j
    refine Finset.sum_involution (fun e _ => flip j e) ?_ ?_ ?_ ?_
    · intro e _; rw [flip_contract]; exact two0 _
    · intro e _ _; exact flip_ne j e
    · intro e _; exact Finset.mem_univ _
    · intro e _; exact flip_flip j e
  rw [h2, Finset.sum_eq_zero fun j _ => h3 j, add_zero]

lemma ev_cup (n : ℕ) : ev n (cupPower w n) = 1 := by
  unfold ev
  rw [Finset.sum_eq_single (fun _ => true)]
  · simp [cupPower, tau, w_refl]
  · intro e _ he
    obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have : e i = false := by simpa using hi
    simp [this, tau, w_one]
  · simp

lemma bdry (n : ℕ) (z : cocycles F2 n) (h : π F2 n z = 0) :
    ∃ c, ((inhomogeneousCochains F2).d ((ComplexShape.up ℕ).prev n) n) c = iCocycles F2 n z := by
  let S := (inhomogeneousCochains F2).sc n
  have ex := S.toCycles_comp_homologyπ
  have ex2 := (CategoryTheory.ShortComplex.mk _ _ ex).exact_of_g_is_cokernel S.homologyIsCokernel
  obtain ⟨c, hc⟩ := (CategoryTheory.ShortComplex.moduleCat_exact_iff _).1 ex2 z h
  refine ⟨c, ?_⟩
  rw [← hc]
  exact (congrArg (fun m => m.hom c) S.toCycles_i).symm

lemma ne0 (n : ℕ) : π F2 n (cocyclesMk (cupPower w n) (cocycle n)) ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := bdry n _ h
  rw [iCocycles_mk] at hc
  have e1 := ev_cup n
  cases n with
  | zero =>
    rw [(inhomogeneousCochains F2).shape _ _ (by simp)] at hc
    have := congrArg (ev 0) hc.symm
    rw [e1] at this
    have h0 : ev 0 (fun _ => 0) = 1 := this.symm
    simp [ev] at h0
  | succ n =>
    have hp : (ComplexShape.up ℕ).prev (n + 1) = n := by simp
    generalize (ComplexShape.up ℕ).prev (n + 1) = q at c hc hp
    subst hp
    rw [inhomogeneousCochains.d_def] at hc
    have := congrArg (ev (q + 1)) hc.symm
    rw [e1] at this
    exact one_ne_zero (this.trans (ev_d q c))

lemma homs (u : H4 →* Multiplicative (ZMod 2)) : u = 1 ∨ u = sg := by
  have key : ∀ i j : Fin 4, Odd (CoxeterMatrix.H₄ i j) → u (refl i) = u (refl j) := by
    intro i j ho
    have h : (refl i * refl j) ^ (CoxeterMatrix.H₄ i j) = 1 := cs.simple_mul_simple_pow i j
    have h2 := congrArg u h
    rw [map_pow, map_mul, map_one] at h2
    have sq : ∀ x : Multiplicative (ZMod 2), x ^ 2 = 1 := by decide
    obtain ⟨m, hm⟩ := ho
    rw [hm, pow_succ, pow_mul, sq, one_pow, one_mul] at h2
    have : ∀ x y : Multiplicative (ZMod 2), x * y = 1 → x = y := by decide
    exact this _ _ h2
  have a := key 0 1 (by decide)
  have b := key 1 2 (by decide)
  have c := key 2 3 (by decide)
  have hall : ∀ i, u (refl i) = u (refl 0) := by
    intro i; fin_cases i
    · rfl
    · exact a.symm
    · exact b.symm.trans a.symm
    · exact c.symm.trans (b.symm.trans a.symm)
  have : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  rcases this (u (refl 0)) with h | h
  · left; refine cs.ext_simple fun i => ?_
    exact (hall i).trans h
  · right; refine cs.ext_simple fun i => ?_
    exact ((hall i).trans h).trans (cs.lift_apply_simple liftable i).symm

lemma h1 (x : groupCohomology F2 1) : x = 0 ∨ x = π F2 1 (cocyclesMk (cupPower w 1) (cocycle 1)) := by
  refine groupCohomology_induction_on x fun z => ?_
  obtain ⟨f, hf⟩ : ∃ f : (Fin 1 → H4) → ZMod 2, f = iCocycles F2 1 z := ⟨_, rfl⟩
  have hd : inhomogeneousCochains.d F2 1 f = 0 := by
    rw [hf, ← inhomogeneousCochains.d_def]
    exact congrArg (fun m => m.hom z) ((inhomogeneousCochains F2).iCycles_d 1 2)
  have hz : z = cocyclesMk f hd := by
    apply (ModuleCat.mono_iff_injective (iCocycles F2 1)).1 inferInstance
    rw [iCocycles_mk, hf]
  have hadd : ∀ g h : H4, f (fun _ => g * h) = f (fun _ => g) + f (fun _ => h) := by
    intro g h
    have := (dform 1 f ![g, h]).symm.trans (congrFun hd ![g, h])
    change _ = (0 : ZMod 2) at this
    rw [Fin.sum_univ_two] at this
    have e1 : (fun i : Fin 1 => (![g, h] : Fin 2 → H4) i.succ) = fun _ => h := by
      funext i; fin_cases i; rfl
    have e2 : Fin.contractNth (0 : Fin 2) (· * ·) ![g, h] = fun _ => g * h := by
      funext i; fin_cases i; rfl
    have e3 : Fin.contractNth (1 : Fin 2) (· * ·) ![g, h] = fun _ => g := by
      funext i; fin_cases i; rfl
    rw [e1, e2, e3] at this
    have t := two0 (f fun _ => g * h)
    linear_combination t - this
  let u : H4 →* Multiplicative (ZMod 2) := MonoidHom.mk' (fun g => Multiplicative.ofAdd (f fun _ => g))
    (fun g h => by rw [hadd]; rfl)
  have hfu : ∀ g : Fin 1 → H4, f g = (u (g 0)).toAdd := by
    intro g
    change f g = f fun _ => g 0
    congr 1; funext i; rw [Subsingleton.elim i 0]
  subst hz
  rcases homs u with h | h
  · left
    have f0 : f = 0 := by funext g; rw [hfu, h]; rfl
    subst f0
    have : cocyclesMk (A := F2) (n := 1) 0 hd = 0 := by
      apply (ModuleCat.mono_iff_injective (iCocycles F2 1)).1 inferInstance
      rw [iCocycles_mk, map_zero]
    rw [this, map_zero]
  · right
    have f0 : f = cupPower w 1 := by funext g; rw [hfu, h]; simp [cupPower, w]
    subst f0
    rfl

theorem X : type_of% @OMA.S_mo_506997_c2.main := ⟨w, cocycle, w_refl, w_mul, h1, ne0⟩
end OMA.P_mo_506997_c2

theorem OMA.solution : type_of% @OMA.S_mo_506997_c2.main := OMA.P_mo_506997_c2.X

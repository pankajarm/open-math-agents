import OMAStatements.S_mo_391644
import Mathlib

namespace OMA_H_S
open OMA.S_mo_391644 Matrix

lemma rec2 (n : ℕ) (A : Matrix (Fin (n+2)) (Fin (n+2)) ℤ) (h01 : A 0 1 = 1) (h10 : A 1 0 = 1)
    (h0 : ∀ j : Fin n, A 0 j.succ.succ = 0) (h1 : ∀ i : Fin n, A i.succ.succ 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det -
      (A.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ)).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hz : (∑ i : Fin n, (-1 : ℤ) ^ (i.succ.succ : ℕ) * A 0 i.succ.succ *
      (A.submatrix Fin.succ i.succ.succ.succAbove).det) = 0 :=
    Finset.sum_eq_zero (fun i _ => by rw [h0]; simp)
  have h2 : (A.submatrix Fin.succ (Fin.succAbove 1)).det =
      (A.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ)).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    have hz2 : (∑ i : Fin n, (-1 : ℤ) ^ (i.succ : ℕ) *
        (A.submatrix Fin.succ (Fin.succAbove 1)) i.succ 0 *
        ((A.submatrix Fin.succ (Fin.succAbove 1)).submatrix i.succ.succAbove Fin.succ).det) = 0 :=
      Finset.sum_eq_zero (fun i _ => by simp [h1])
    rw [hz2]
    have e : (A.submatrix Fin.succ (Fin.succAbove 1)).submatrix (Fin.succAbove 0) Fin.succ =
        A.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ) := by
      ext i j
      simp [Fin.one_succAbove_succ]
    rw [e]
    simp [h10]
  rw [hz]
  simp only [Fin.succ_zero_eq_one, Fin.succAbove_zero]
  rw [h2, h01]
  simp
  ring

def M (a : ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then (if i.val = 0 then a else -2)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

lemma sub1 (a : ℤ) (n : ℕ) : (M a (n+1)).submatrix Fin.succ Fin.succ = negCartanA n := by
  ext i j
  simp [M, negCartanA]

lemma subN (n : ℕ) : (negCartanA (n+1)).submatrix Fin.succ Fin.succ = negCartanA n := by
  ext i j
  simp [negCartanA]

lemma Mrec (a : ℤ) (n : ℕ) : (M a (n+2)).det = a * (negCartanA (n+1)).det - (negCartanA n).det := by
  rw [rec2 n (M a (n+2)) (by simp [M]) (by simp [M])
    (fun j => by simp [M, Fin.ext_iff]) (fun j => by simp [M, Fin.ext_iff])]
  have e : (M a (n+2)).submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ) = negCartanA n := by
    ext i j
    simp [M, negCartanA]
  rw [e, sub1]
  simp [M]

lemma Meq (n : ℕ) : negCartanA n = M (-2) n := by
  ext i j
  simp [M, negCartanA]

lemma D (n : ℕ) : (negCartanA n).det = (-1 : ℤ) ^ n * (n + 1 : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 => simp [det_fin_one, negCartanA]
    | m+2 =>
      rw [Meq (m+2), Mrec, ih (m+1) (by omega), ih m (by omega)]
      push_cast
      ring

lemma X (p : ℕ) : (chainX p).det = (-1 : ℤ) ^ p := by
  have e : chainX p = M (-1) p := rfl
  rw [e]
  match p with
  | 0 => simp
  | 1 => simp [det_fin_one, M]
  | m+2 =>
    rw [Mrec, D, D]
    push_cast
    ring

lemma XK (p : ℕ) (k : ℤ) : (chainXK p k).det = (-1 : ℤ) ^ p * (k + (p : ℤ)) := by
  match p with
  | 0 => simp [det_fin_one, chainXK]
  | m+1 =>
    rw [rec2 m (chainXK (m+1) k) (by simp [chainXK]) (by simp [chainXK])
      (fun j => by simp [chainXK, Fin.ext_iff]) (fun j => by simp [chainXK, Fin.ext_iff])]
    have e1 : (chainXK (m+1) k).submatrix Fin.succ Fin.succ = chainX (m+1) := by
      ext i j
      simp [chainXK, chainX]
    have e2 : (chainXK (m+1) k).submatrix (fun i : Fin m => i.succ.succ) (fun i : Fin m => i.succ.succ)
        = negCartanA m := by
      ext i j
      simp [chainXK, negCartanA]
    rw [e1, e2, X, D]
    have : (chainXK (m+1) k) 0 0 = k := by simp [chainXK]
    rw [this]
    push_cast
    ring

def E (n m : ℕ) : Fin n → ℤ := fun i => if i.val = m then 1 else 0

lemma coker (n : ℕ) : Nonempty (((Fin n → ℤ) ⧸ LinearMap.range (negCartanA n).mulVecLin) ≃+ ZMod (n + 1)) := by
  set R := LinearMap.range (negCartanA n).mulVecLin with hR
  let φ : (Fin n → ℤ) →ₗ[ℤ] ZMod (n+1) :=
    (Int.castAddHom (ZMod (n+1))).toIntLinearMap.comp
      (∑ i : Fin n, ((i.val : ℤ) + 1) • LinearMap.proj i)
  have φa : ∀ v, φ v = ((∑ i : Fin n, ((i.val : ℤ) + 1) * v i : ℤ) : ZMod (n+1)) := by
    intro v
    simp [φ]
  have col : ∀ j : Fin n, (negCartanA n).mulVecLin (Pi.single j 1) =
      E n (j.val+1) - (2:ℤ) • E n j.val + (if j.val = 0 then 0 else E n (j.val - 1)) := by
    intro j
    ext i
    rw [mulVecLin_apply, mulVec_single_one]
    simp only [col_apply, negCartanA, E, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      ite_apply, Pi.zero_apply, Fin.ext_iff, smul_eq_mul]
    split_ifs <;> omega
  have gen : ∀ m, m ≤ n → E n m - ((m:ℤ)+1) • E n 0 ∈ R := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      match m, ih, hm with
      | 0, _, _ => simp
      | k+1, ih, hm =>
        have hc : (negCartanA n).mulVecLin (Pi.single ⟨k, by omega⟩ 1) ∈ R :=
          LinearMap.mem_range_self _ _
        rw [col] at hc
        dsimp only at hc
        have h1 := ih k (by omega) (by omega)
        by_cases hk : k = 0
        · subst hk
          rw [if_pos rfl, add_zero] at hc
          convert hc using 1
          push_cast
          module
        · rw [if_neg hk] at hc
          have h2 := ih (k-1) (by omega) (by omega)
          have := R.add_mem hc (R.sub_mem (R.smul_mem (2:ℤ) h1) h2)
          convert this using 1
          have c : ((k-1 : ℕ) : ℤ) = (k:ℤ) - 1 := by omega
          rw [c]
          push_cast
          module
  have hker : LinearMap.ker φ = R := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker, φa, ZMod.intCast_zmod_eq_zero_iff_dvd] at hv
      obtain ⟨t, ht⟩ := hv
      have hv1 : v = ∑ i : Fin n, v i • E n i.val := by
        ext j
        simp [E, Finset.sum_apply, ← Fin.ext_iff]
      have hn : ((n:ℤ)+1) • E n 0 ∈ R := by
        have := gen n le_rfl
        have z : E n n = 0 := by
          ext i
          have := i.isLt
          simp [E]
          omega
        rw [z, zero_sub] at this
        exact (R.neg_mem_iff).1 this
      have hs : ∑ i : Fin n, v i • (E n i.val - ((i.val:ℤ)+1) • E n 0) ∈ R :=
        R.sum_mem (fun i _ => R.smul_mem _ (gen i.val (le_of_lt i.isLt)))
      have := R.add_mem hs (R.smul_mem t hn)
      convert this using 1
      conv_lhs => rw [hv1]
      simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
      have : ∑ i : Fin n, v i * ((i.val:ℤ)+1) = t * ((n:ℤ)+1) := by
        rw [mul_comm t]
        push_cast at ht
        rw [← ht]
        exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      rw [this]
      abel
    · rintro _ ⟨w, rfl⟩
      have : φ.comp (negCartanA n).mulVecLin = 0 := by
        apply LinearMap.pi_ext'
        intro j
        apply LinearMap.ext_ring
        have key : ∀ m, m ≤ n → φ (E n m) = if m < n then ((m:ZMod (n+1))+1) else 0 := by
          intro m _
          rw [φa]
          split_ifs with h
          · rw [Finset.sum_eq_single ⟨m, h⟩]
            · simp [E]
            · intro b _ hb
              have : b.val ≠ m := fun e => hb (Fin.ext e)
              simp [E, this]
            · simp
          · rw [Finset.sum_eq_zero]
            · simp
            · intro b _
              have : b.val ≠ m := by omega
              simp [E, this]
        simp only [LinearMap.comp_apply, LinearMap.coe_single, LinearMap.zero_comp,
          LinearMap.zero_apply]
        rw [col, map_add, map_sub, map_smul]
        have hj := j.isLt
        have e1 : φ (E n (j.val+1)) = (j.val : ZMod (n+1)) + 2 := by
          rw [key _ (by omega)]
          split_ifs with h
          · push_cast; ring
          · have : j.val + 2 = n+1 := by omega
            have c : ((j.val + 2 : ℕ) : ZMod (n+1)) = 0 := by rw [this]; exact ZMod.natCast_self _
            push_cast at c
            exact c.symm
        have e2 : φ (if j.val = 0 then 0 else E n (j.val - 1)) = (j.val : ZMod (n+1)) := by
          split_ifs with h
          · simp [h]
          · rw [key _ (by omega), if_pos (by omega)]
            rw [Nat.cast_sub (by omega)]
            push_cast; ring
        rw [e1, e2, key _ (by omega), if_pos hj]
        simp only [zsmul_eq_mul]
        push_cast; ring
      exact LinearMap.congr_fun this w
  have surj : Function.Surjective φ := by
    intro z
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, Subsingleton.elim (α := ZMod 1) _ _⟩
    · obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
      refine ⟨Pi.single ⟨0, by omega⟩ a, ?_⟩
      rw [φa, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
  exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (φ.quotKerEquivOfSurjective surj)).toAddEquiv⟩

end OMA_H_S

open OMA.S_mo_391644 in
theorem OMA.solution : type_of% @OMA.S_mo_391644.main := by
  have g2 : ∀ p f₀ : ℤ, (gluedZ p f₀).det = f₀ * p - 1 := by
    intro p f
    rw [Matrix.det_fin_two]
    simp [gluedZ]
  have g3 : ∀ p f k : ℤ, (gluedZK p f k).det = k * (f * p - 1) - p := by
    intro p f k
    rw [Matrix.det_fin_three]
    simp [gluedZK]
    ring
  have ab : ∀ (p : ℕ) (k : ℤ), |(chainXK p k).det| = |k + (p:ℤ)| := by
    intro p k
    rw [OMA_H_S.XK, abs_mul, abs_neg_one_pow, one_mul]
  refine ⟨OMA_H_S.D, OMA_H_S.coker, ?_, OMA_H_S.XK, g2, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [OMA_H_S.X]
    exact ⟨rfl, abs_neg_one_pow p⟩
  · intro p f hp
    rw [g2]
    constructor
    · intro h
      rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).1 h with h | h
      · exfalso
        have : f * p = 2 := by omega
        rcases lt_trichotomy f 0 with hf | hf | hf
        · nlinarith
        · subst hf; omega
        · nlinarith
      · have : f * p = 0 := by omega
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · omega
    · rintro rfl
      simp
  · intro p hp h
    rw [g2] at h
    rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).1 h with h | h <;> omega
  · intro p hp h
    rw [g2] at h
    rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).1 h with h | h <;> omega
  · intro p k
    have : (gluedZK (p:ℤ) 0 k).det = -(k + (p:ℤ)) := by rw [g3]; ring
    exact ⟨this, by rw [this, abs_neg, ab]⟩
  · intro p k hp hk h
    rw [g3, ab] at h
    have hp' : (3:ℤ) ≤ p := by exact_mod_cast hp
    rcases (abs_eq_abs.1 h).symm with h | h
    · have : k * (p:ℤ) = 0 := by linear_combination (-1 : ℤ) * h
      rcases mul_eq_zero.1 this with h | h
      · exact hk h
      · omega
    · have e : (k+2) * ((p:ℤ)+2) = 4 := by linear_combination (-1 : ℤ) * h
      rcases le_or_gt (k+2) 0 with c | c
      · nlinarith
      · have : 1 ≤ k+2 := by omega
        nlinarith

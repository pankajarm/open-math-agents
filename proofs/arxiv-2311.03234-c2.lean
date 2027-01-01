import OMAStatements.S_arxiv_2311_03234_c2
import Mathlib

namespace NDW
open OMA.S_arxiv_2311_03234_c2 PowerSeries

/-- fixed point of a contracting map on power series -/
lemma fixed (F : PowerSeries ℚ → PowerSeries ℚ)
    (hF : ∀ (n : ℕ) a b, X ^ n ∣ a - b → X ^ (n + 1) ∣ F a - F b) : ∃ V, V = F V := by
  let s : ℕ → PowerSeries ℚ := fun n => F^[n] 0
  have hs : ∀ n, s (n + 1) = F (s n) := fun n => Function.iterate_succ_apply' F n 0
  have h1 : ∀ n, X ^ n ∣ s (n + 1) - s n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hF n _ _ ih
      rwa [← hs, ← hs] at this
  have h2 : ∀ n k, X ^ n ∣ s (n + k) - s n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have := dvd_add ((pow_dvd_pow X (Nat.le_add_right n k)).trans (h1 (n + k))) ih
      simpa [add_assoc] using this
  let V : PowerSeries ℚ := PowerSeries.mk fun n => coeff n (s (n + 1))
  have h3 : ∀ n, X ^ n ∣ V - s n := by
    intro n
    rw [X_pow_dvd_iff]
    intro m hm
    have h4 := (X_pow_dvd_iff.1 (h2 (m + 1) (n - (m + 1)))) m (Nat.lt_succ_self m)
    rw [show m + 1 + (n - (m + 1)) = n by omega, map_sub] at h4
    simp only [V, map_sub, coeff_mk]
    linarith
  refine ⟨V, ?_⟩
  ext n
  have h4 := (X_pow_dvd_iff.1 (hF n _ _ (h3 n))) n (Nat.lt_succ_self n)
  have h5 := (X_pow_dvd_iff.1 (h3 (n + 1))) n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at h4 h5
  rw [h4, h5, hs]

def Reach {S : Finset (Finset ℤ)} {n : ℕ} (m : ℕ) (w : Fin n → S) : Prop :=
  ∃ h : Fin (n + 1) → ℤ, h 0 = m ∧ h (Fin.last n) = 0 ∧
    (∀ i, 0 ≤ h i) ∧ ∀ i : Fin n, h i.succ - h i.castSucc ∈ (w i).val

lemma reach_cons {S : Finset (Finset ℤ)} {n : ℕ} (m : ℕ) (s : S) (w : Fin n → S) :
    Reach m (Fin.cons s w : Fin (n + 1) → S) ↔ ∃ k : ℕ, ((k : ℤ) - m) ∈ s.val ∧ Reach k w := by
  constructor
  · rintro ⟨h, h0, hl, hp, hs⟩
    refine ⟨(h 1).toNat, ?_, fun i => h i.succ, ?_, ?_, fun i => hp _, fun i => ?_⟩
    · have := hs 0
      rw [Int.toNat_of_nonneg (hp 1), ← h0]
      simpa using this
    · rw [Int.toNat_of_nonneg (hp 1)]; rfl
    · rw [← hl]; rfl
    · have := hs i.succ
      simpa using this
  · rintro ⟨k, hk, h, h0, hl, hp, hs⟩
    refine ⟨Fin.cons (m : ℤ) h, rfl, ?_, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]; exact hl
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simpa using hp i
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero, h0]
        exact hk
      · have := hs i
        rw [← Fin.succ_castSucc]
        simpa only [Fin.cons_succ] using this

/-- The least reachable point decides. -/
lemma reach_iff {S : Finset (Finset ℤ)} (f : S → ℕ → ℕ) (r : ℕ → ℕ → Prop)
    (hr : ∀ a b, r a b → a ≤ b) (hmono : ∀ s a b, r a b → r (f s a) (f s b))
    (hmem : ∀ s m, ((f s m : ℤ) - m) ∈ s.val)
    (hmin : ∀ s (m k : ℕ), ((k : ℤ) - m) ∈ s.val → r (f s m) k) :
    ∀ (n : ℕ) (w : Fin n → S) (a b : ℕ), r a b → Reach b w → Reach a w := by
  intro n
  induction n with
  | zero =>
    rintro w a b hab ⟨h, h0, hl, hp, hs⟩
    have : (b : ℤ) = 0 := by rw [← h0, ← hl]; rfl
    have hb : b = 0 := by exact_mod_cast this
    have ha : a = 0 := by have := hr a b hab; omega
    exact ⟨h, by rw [h0, ha, hb], hl, hp, hs⟩
  | succ n ih =>
    intro w a b hab
    rw [← Fin.cons_self_tail w, reach_cons, reach_cons]
    rintro ⟨k, hk, hR⟩
    exact ⟨f (w 0) a, hmem _ _, ih _ _ _ (hmono _ _ _ hab) (ih _ _ _ (hmin _ _ _ hk) hR)⟩

open Classical in
noncomputable def G (S : Finset (Finset ℤ)) (p : Finset ℤ → ℚ) (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ w : Fin n → S, if Reach m w then ∏ i, p (w i).val else 0

lemma G_rec {S : Finset (Finset ℤ)} (p : Finset ℤ → ℚ) (f : S → ℕ → ℕ)
    (hf : ∀ (n : ℕ) (w : Fin n → S) s m, Reach m (Fin.cons s w : Fin (n + 1) → S) ↔ Reach (f s m) w) (m : ℕ) :
    G S p m = (if m = 0 then 1 else 0) + X * ∑ s : S, C (p s.val) * G S p (f s m) := by
  classical
  ext n
  cases n with
  | zero =>
    have : (∀ w : Fin 0 → S, Reach m w ↔ m = 0) := by
      intro w
      constructor
      · rintro ⟨h, h0, hl, -, -⟩
        have : (m : ℤ) = 0 := by rw [← h0, ← hl]; rfl
        exact_mod_cast this
      · rintro rfl
        exact ⟨fun _ => 0, by simp, rfl, by simp, fun i => i.elim0⟩
    simp only [G, coeff_mk, this, map_add, coeff_zero_X_mul, add_zero]
    split_ifs <;> simp
  | succ n =>
    rw [map_add, coeff_succ_X_mul, map_sum]
    have h0 : coeff (n + 1) (if m = 0 then (1 : PowerSeries ℚ) else 0) = 0 := by
      split_ifs
      · simp [coeff_one]
      · simp
    rw [h0, zero_add]
    simp only [G, coeff_mk, coeff_C_mul]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => (S : Type))).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h1 := hf n w s m
    by_cases hR : Reach (f s m) w
    · refine (if_pos (h1.2 hR)).trans ?_
      rw [if_pos hR, Fin.prod_univ_succ]
      simp
    · refine (if_neg (fun h => hR (h1.1 h))).trans ?_
      rw [if_neg hR, mul_zero]

lemma unique_sol {S : Finset (Finset ℤ)} (p : Finset ℤ → ℚ) (f : S → ℕ → ℕ) (A B : ℕ → PowerSeries ℚ)
    (hA : ∀ m, A m = (if m = 0 then 1 else 0) + X * ∑ s : S, C (p s.val) * A (f s m))
    (hB : ∀ m, B m = (if m = 0 then 1 else 0) + X * ∑ s : S, C (p s.val) * B (f s m)) (m : ℕ) :
    A m = B m := by
  ext n
  induction n generalizing m with
  | zero => rw [hA, hB]; simp
  | succ n ih =>
    rw [hA, hB, map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [coeff_C_mul, coeff_C_mul, ih]

lemma alg_X : IsAlgebraic (Polynomial ℚ) (X : PowerSeries ℚ) := by
  have := isAlgebraic_algebraMap (R := Polynomial ℚ) (A := PowerSeries ℚ) Polynomial.X
  rwa [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, Polynomial.coe_X, PowerSeries.map_X] at this

lemma alg_C (c : ℚ) : IsAlgebraic (Polynomial ℚ) (C c : PowerSeries ℚ) := by
  have := isAlgebraic_algebraMap (R := Polynomial ℚ) (A := PowerSeries ℚ) (Polynomial.C c)
  rwa [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, Polynomial.coe_C, PowerSeries.map_C, RingHom.id_apply] at this

lemma alg_sum {ι : Type} (T : Finset ι) (g : ι → PowerSeries ℚ)
    (h : ∀ i, IsAlgebraic (Polynomial ℚ) (g i)) : IsAlgebraic (Polynomial ℚ) (∑ i ∈ T, g i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isAlgebraic_zero
  | insert a T ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih

lemma core {S : Finset (Finset ℤ)} (p : Finset ℤ → ℚ) (f : S → ℕ → ℕ) (u : S → ℕ)
    (hu : ∀ s m, f s (m + 1) = m + u s)
    (hf : ∀ (n : ℕ) (w : Fin n → S) s m, Reach m (Fin.cons s w : Fin (n + 1) → S) ↔ Reach (f s m) w) :
    IsAlgebraic (Polynomial ℚ) (G S p 0) := by
  classical
  obtain ⟨V, hV⟩ := fixed (fun V => X * ∑ s : S, C (p s.val) * V ^ u s) (by
    intro n a b hab
    rw [← mul_sub, ← Finset.sum_sub_distrib, pow_succ']
    refine mul_dvd_mul_left _ (Finset.dvd_sum fun s _ => ?_)
    rw [← mul_sub]
    exact ((hab.trans (sub_dvd_pow_sub_pow a b (u s)))).mul_left _)
  let d : PowerSeries ℚ := 1 - X * ∑ s : S, C (p s.val) * V ^ f s 0
  have hd : d * d⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [d])
  have hG : ∀ m, G S p m = V ^ m * d⁻¹ := by
    refine unique_sol p f _ _ (G_rec p f hf) ?_
    intro m
    have h1 : ∑ s : S, C (p s.val) * (V ^ f s m * d⁻¹) = (∑ s : S, C (p s.val) * V ^ f s m) * d⁻¹ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
    rw [h1]
    cases m with
    | zero =>
      simp only [if_true, pow_zero, one_mul]
      have : X * ∑ s : S, C (p s.val) * V ^ f s 0 = 1 - d := by simp [d]
      rw [← mul_assoc, this]
      linear_combination hd
    | succ m =>
      have h2 : ∑ s : S, C (p s.val) * V ^ f s (m + 1) = V ^ m * ∑ s : S, C (p s.val) * V ^ u s := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by rw [hu, pow_add]; ring
      rw [h2, if_neg (Nat.succ_ne_zero m), pow_succ]
      linear_combination (V ^ m * d⁻¹) * hV
  have hVa : IsAlgebraic (Polynomial ℚ) V := by
    refine ⟨Polynomial.X - Polynomial.C Polynomial.X *
      ∑ s : S, Polynomial.C (Polynomial.C (p s.val)) * Polynomial.X ^ u s, ?_, ?_⟩
    · intro h
      have h1 := congrArg (Polynomial.map (Polynomial.evalRingHom (0 : ℚ))) h
      simp at h1
    · have hX : algebraMap (Polynomial ℚ) (PowerSeries ℚ) Polynomial.X = X := by
        rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, Polynomial.coe_X, PowerSeries.map_X]
      have hC : ∀ c, algebraMap (Polynomial ℚ) (PowerSeries ℚ) (Polynomial.C c) = C c := by
        intro c
        rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, Polynomial.coe_C, PowerSeries.map_C, RingHom.id_apply]
      simp only [map_sub, map_mul, map_sum, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hX, hC]
      exact sub_eq_zero.2 hV
  have hda : IsAlgebraic (Polynomial ℚ) d :=
    isAlgebraic_one.sub (alg_X.mul (alg_sum _ _ fun s => (alg_C _).mul (hVa.pow _)))
  rw [hG 0, pow_zero, one_mul]
  let _ : Invertible d := ⟨d⁻¹, by rw [mul_comm]; exact hd, hd⟩
  exact hda.invOf

/-- the move of the least reachable point -/
def step {A : Type} (z u : A → ℕ) (s : A) : ℕ → ℕ
  | 0 => z s
  | m + 1 => m + u s

lemma final (S : Finset (Finset ℤ)) (p : Finset ℤ → ℚ) (hne : ∀ s ∈ S, s.Nonempty)
    (hge : ∀ s ∈ S, ∀ x ∈ s, -1 ≤ x)
    (z : S → ℕ) (r : ℕ → ℕ → Prop) (hr : ∀ a b, r a b → a ≤ b) 
    (hz : ∀ s : S, (z s : ℤ) ∈ s.val)
    (hz' : ∀ (s : S) (k : ℕ), (k : ℤ) ∈ s.val → r (z s) k)
    (h1 : ∀ (s : S) (b : ℕ), r 0 (b + 1) → r (z s) (b + ((s.val.min' (hne _ s.2)) + 1).toNat))
    (h2 : ∀ (s : S) (a b : ℕ), r (a + 1) (b + 1) → ∀ c, r (a + c) (b + c))
    (h3 : ∀ s : S, r (z s) (z s))
    (h4 : ∀ (s : S) (m k : ℕ), ((k : ℤ) - (m + 1 : ℕ)) ∈ s.val →
      r (m + ((s.val.min' (hne _ s.2)) + 1).toNat) k) :
    IsAlgebraic (Polynomial ℚ) (G S p 0) := by
  let u : S → ℕ := fun s => ((s.val.min' (hne _ s.2)) + 1).toNat
  have hu : ∀ s : S, ((u s : ℕ) : ℤ) = s.val.min' (hne _ s.2) + 1 := by
    intro s
    have := hge _ s.2 _ (Finset.min'_mem _ (hne _ s.2))
    exact Int.toNat_of_nonneg (by linarith)
  let f : S → ℕ → ℕ := step z u
  have hmem : ∀ (s : S) (m : ℕ), (((step z u s m : ℕ) : ℤ) - m) ∈ s.val := by
    intro s m
    cases m with
    | zero => simpa [step] using hz s
    | succ m =>
      have : ((f s (m + 1) : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) = s.val.min' (hne _ s.2) := by
        change ((m + u s : ℕ) : ℤ) - _ = _
        push_cast; rw [hu]; ring
      rw [this]; exact Finset.min'_mem _ _
  have hmin : ∀ s (m k : ℕ), ((k : ℤ) - m) ∈ s.val → r (f s m) k := by
    intro s m k hk
    cases m with
    | zero => exact hz' s k (by simpa using hk)
    | succ m => exact h4 s m k hk
  have hmono : ∀ s a b, r a b → r (f s a) (f s b) := by
    intro s a b hab
    cases a with
    | zero =>
      cases b with
      | zero => exact h3 s
      | succ b => exact h1 s b hab
    | succ a =>
      cases b with
      | zero => exact absurd (hr _ _ hab) (by omega)
      | succ b => exact h2 s a b hab _
  have hR := reach_iff f r hr hmono hmem hmin
  refine core p f u (fun s m => rfl) ?_
  intro n w s m
  rw [reach_cons]
  constructor
  · rintro ⟨k, hk, hk'⟩
    exact hR n w _ _ (hmin s m k hk) hk'
  · intro h
    exact ⟨(f s m : ℕ), hmem s m, h⟩

end NDW

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_03234_c2.main := by
  intro S p hne hge hcase
  have hE : OMA.S_arxiv_2311_03234_c2.excursionSeries S p = NDW.G S p 0 := by
    ext n
    simp only [OMA.S_arxiv_2311_03234_c2.excursionSeries, NDW.G, PowerSeries.coeff_mk]
    rfl
  rw [hE]
  have hminle : ∀ (s : S) x (hx : x ∈ s.val), s.val.min' (hne _ s.2) ≤ x := fun s x hx => Finset.min'_le _ _ hx
  have hminmem : ∀ (s : S), s.val.min' (hne _ s.2) ∈ s.val := fun s => Finset.min'_mem _ _
  have hminge : ∀ (s : S), -1 ≤ s.val.min' (hne _ s.2) := fun s => hge _ s.2 _ (hminmem s)
  rcases hcase with hA | ⟨hodd, hB⟩
  · have h0 : ∀ s : S, s.val.min' (hne _ s.2) = -1 → (0 : ℤ) ∈ s.val := fun s h =>
      hA _ s.2 (h ▸ hminmem s)
    refine NDW.final S p hne hge (fun s => (s.val.min' (hne _ s.2)).toNat) (fun a b => a ≤ b)
      (fun _ _ h => h) ?_ ?_ ?_ ?_ ?_ ?_
    · intro s
      have h1 := hminge s
      have h2 := h0 s
      have h3 := hminmem s
      rcases eq_or_lt_of_le h1 with h | h
      · rw [← h]; exact h2 h.symm
      · rw [Int.toNat_of_nonneg (by omega)]; exact h3
    · intro s k hk
      have := hminle s _ hk
      omega
    · intro s b _
      omega
    · intro s a b h c
      omega
    · intro s; exact le_rfl
    · intro s m k hk
      have := hminle s _ hk
      have := hminge s
      push_cast at *; omega
  · have h0 : ∀ s : S, s.val.min' (hne _ s.2) = -1 → (1 : ℤ) ∈ s.val := fun s h =>
      hB _ s.2 (h ▸ hminmem s)
    refine NDW.final S p hne hge (fun s => if s.val.min' (hne _ s.2) = -1 then 1 else
      (s.val.min' (hne _ s.2)).toNat) (fun a b => a ≤ b ∧ a % 2 = b % 2)
      (fun _ _ h => h.1) ?_ ?_ ?_ ?_ ?_ ?_
    · intro s
      split_ifs with h
      · exact_mod_cast h0 s h
      · have := hminge s
        rw [Int.toNat_of_nonneg (by omega)]; exact hminmem s
    · intro s k hk
      have h1 := hminle s _ hk
      have h2 := Int.odd_iff.1 (hodd _ s.2 _ hk)
      have h3 := Int.odd_iff.1 (hodd _ s.2 _ (hminmem s))
      have := hminge s
      split_ifs <;> omega
    · rintro s b ⟨_, h⟩
      have h3 := Int.odd_iff.1 (hodd _ s.2 _ (hminmem s))
      have := hminge s
      split_ifs <;> omega
    · rintro s a b ⟨h, h'⟩ c
      omega
    · intro s; exact ⟨le_rfl, rfl⟩
    · intro s m k hk
      have h1 := hminle s _ hk
      have h2 := Int.odd_iff.1 (hodd _ s.2 _ hk)
      have h3 := Int.odd_iff.1 (hodd _ s.2 _ (hminmem s))
      have := hminge s
      push_cast at *; omega

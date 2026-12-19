import OMAStatements.S_mo_395050
import Mathlib
-- Credit: @pankajarm

namespace OMA.P395050
open OMA.S_mo_395050

section gen
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

lemma seq_eq {T : Module.End ℂ V} {c c' : ℕ → V} (h0 : c 0 = c' 0)
    (h : ∀ n : ℕ, T (c n) = ((n : ℂ) + 1) • c (n+1))
    (h' : ∀ n : ℕ, T (c' n) = ((n : ℂ) + 1) • c' (n+1)) : ∀ n, c n = c' n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have := (h n).symm.trans ((congrArg T ih).trans (h' n))
    exact smul_right_injective V hne this

lemma sum_ext {c : ℕ → V} {N N' : ℕ} (hN : ∀ n ≥ N, c n = 0) (hN' : ∀ n ≥ N', c n = 0) :
    ∑ n ∈ Finset.range N, c n = ∑ n ∈ Finset.range N', c n := by
  wlog h : N ≤ N' generalizing N N'
  · exact (this hN' hN (by omega)).symm
  apply Finset.sum_subset (Finset.range_subset_range.2 h)
  intro n _ hn
  simp only [Finset.mem_range, not_lt] at hn
  exact hN n hn

lemma expAt_unique {T : Module.End ℂ V} {v w w' : V} (h : ExpAt T v w) (h' : ExpAt T v w') :
    w = w' := by
  obtain ⟨c, N, h0, hr, hz, hs⟩ := h
  obtain ⟨c', N', h0', hr', hz', hs'⟩ := h'
  have he := seq_eq (h0.trans h0'.symm) hr hr'
  rw [← hs, ← hs']
  have : c = c' := funext he
  subst this
  exact sum_ext hz hz'

lemma expAt_smul {T : Module.End ℂ V} {v : V} {c : ℕ → V} {N : ℕ} (h0 : c 0 = v)
    (hr : ∀ n : ℕ, T (c n) = ((n : ℂ) + 1) • c (n+1)) (hz : ∀ n ≥ N, c n = 0) (t : ℂ) :
    ExpAt (t • T) v (∑ n ∈ Finset.range N, t ^ n • c n) := by
  refine ⟨fun n => t ^ n • c n, N, by simp [h0], ?_, ?_, rfl⟩
  · intro n
    simp only [LinearMap.smul_apply, map_smul, hr n, smul_smul, pow_succ]
    congr 1; ring
  · intro n hn; simp [hz n hn]

lemma mem_of_poly {W : Submodule ℂ V} {c : ℕ → V} {N : ℕ} (hz : ∀ n ≥ N, c n = 0)
    (h : ∀ t : ℂ, ∑ n ∈ Finset.range N, t ^ n • c n ∈ W) (m : ℕ) : c m ∈ W := by
  by_cases hm : N ≤ m
  · rw [hz m hm]; exact W.zero_mem
  push Not at hm
  rw [← Submodule.Quotient.mk_eq_zero]
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  let p : Polynomial ℂ := ∑ n ∈ Finset.range N,
    Polynomial.C (f (Submodule.Quotient.mk (c n))) * Polynomial.X ^ n
  have hp : p = 0 := by
    apply Polynomial.funext
    intro t
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
    have := (Submodule.Quotient.mk_eq_zero W).2 (h t)
    have h2 : (f ∘ₗ W.mkQ) (∑ n ∈ Finset.range N, t ^ n • c n) = 0 := by
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, this, map_zero]
    rw [map_sum] at h2
    simp only [map_smul, smul_eq_mul, LinearMap.comp_apply, Submodule.mkQ_apply] at h2
    rw [← h2]; apply Finset.sum_congr rfl; intro n _; ring
  have := congrArg (fun q => Polynomial.coeff q m) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single m] at this
  · simpa using this
  · intro b _ hb; simp [Ne.symm hb]
  · intro hmN; simp at hmN; omega

variable {A : Type*} [AddCommGroup A] [Module ℂ A]

lemma expAt_leib (L : A →ₗ[ℂ] Module.End ℂ V) (S : Module.End ℂ A) (T : Module.End ℂ V)
    (hc : ∀ b u, T (L b u) = L (S b) u + L b (T u)) {b b' : A} {u u' : V}
    (hb : ExpAt S b b') (hu : ExpAt T u u') : ExpAt T (L b u) (L b' u') := by
  obtain ⟨a, N1, ha0, har, haz, has⟩ := hb
  obtain ⟨c, N2, hc0, hcr, hcz, hcs⟩ := hu
  let F : ℕ × ℕ → V := fun p => L (a p.1) (c p.2)
  refine ⟨fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p, N1 + N2, ?_, ?_, ?_, ?_⟩
  · simp [F, ha0, hc0]
  · intro n
    rw [map_sum]
    have e1 : ∀ p : ℕ × ℕ, T (F p) = ((p.1 : ℂ) + 1) • F (p.1 + 1, p.2)
        + ((p.2 : ℂ) + 1) • F (p.1, p.2 + 1) := by
      intro p; simp only [F]; rw [hc, har, hcr, map_smul, LinearMap.smul_apply, map_smul]
    simp_rw [e1, Finset.sum_add_distrib]
    have e2 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1), ((n : ℂ) + 1) • F p
        = (p.1 : ℂ) • F p + (p.2 : ℂ) • F p := by
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [← add_smul]; congr 1
      have : ((p.1 + p.2 : ℕ) : ℂ) = ((n+1 : ℕ) : ℂ) := by rw [hp]
      push_cast at this; exact this.symm
    rw [Finset.smul_sum, Finset.sum_congr rfl e2, Finset.sum_add_distrib,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
    simp
  · intro n hn
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [F]
    by_cases h1 : N1 ≤ p.1
    · simp [haz _ h1]
    · rw [hcz p.2 (by omega), map_zero]
  · have hLs : L (∑ j ∈ Finset.range N1, a j) (∑ l ∈ Finset.range N2, c l)
        = ∑ j ∈ Finset.range N1, ∑ l ∈ Finset.range N2, F (j, l) := by
      simp only [map_sum, LinearMap.sum_apply, F]
      exact Finset.sum_comm
    rw [← has, ← hcs, hLs]
    show ∑ n ∈ Finset.range (N1 + N2), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p = _
    simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_range_diag_flip (N1 + N2) (fun i j => F (i, j))]
    symm
    have hsub := Finset.sum_subset (Finset.range_subset_range.2 (by omega : N1 ≤ N1 + N2))
      (f := fun j => ∑ i ∈ Finset.range (N1 + N2 - j), F (j, i)) ?_
    · rw [← hsub]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      apply Finset.sum_subset (Finset.range_subset_range.2 (by omega : N2 ≤ N1 + N2 - j))
      intro i _ hi
      simp only [Finset.mem_range, not_lt] at hi
      simp [F, hcz i hi]
    · intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      apply Finset.sum_eq_zero
      intro i _
      simp [F, haz j hj]

end gen

theorem sol : type_of% @OMA.S_mo_395050.main := by
  intro V 𝔤 I K _ _ _ _ _ O g x br Ad L diag D ad hgen hspan hscal hAd hL hpiece
  have hcomm : ∀ i b u, D i (L b u) = L (ad i b) u + L b (D i u) := by
    intro i b u
    have := hL (x i, x i) b u
    simp only [ad, D, diag, LinearMap.prodMap_apply] at this ⊢
    rw [this]; abel
  constructor
  · intro hLHS
    -- sup of pieces
    have hsup : ∀ W1 W2 : Submodule ℂ V, Piece diag W1 → Piece diag W2 → Piece diag (W1 ⊔ W2) := by
      rintro W1 W2 ⟨f1, s1⟩ ⟨f2, s2⟩
      refine ⟨inferInstance, ?_⟩
      intro y v hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (s1 y a ha))
        (Submodule.mem_sup_right (s2 y b hb))
    let r : ∀ W : Submodule ℂ V, Piece diag W → (K →* Module.End ℂ W) :=
      fun W hW => Classical.choose (hpiece W hW)
    have hr : ∀ W hW, Regular O (r W hW) ∧
        ∀ i (v : W), ExpAt (D i) v.val ((r W hW) (g i) v).val :=
      fun W hW => Classical.choose_spec (hpiece W hW)
    have hmemr : ∀ W hW k (v : V) (hv : v ∈ W), ((r W hW) k ⟨v, hv⟩).val ∈ W :=
      fun W hW k v hv => ((r W hW) k ⟨v, hv⟩).prop
    have agree_le : ∀ W hW W' hW' (hWW : W ≤ W') k (v : V) (hv : v ∈ W),
        ((r W hW) k ⟨v, hv⟩).val = ((r W' hW') k ⟨v, SetLike.le_def.1 hWW hv⟩).val := by
      intro W hW W' hW' hWW k
      refine hgen (fun k => ∀ (v : V) (hv : v ∈ W),
        ((r W hW) k ⟨v, hv⟩).val = ((r W' hW') k ⟨v, SetLike.le_def.1 hWW hv⟩).val) ?_ ?_ k
      · intro v hv; simp
      · intro i k ih v hv
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
        have e : (r W' hW') k ⟨v, SetLike.le_def.1 hWW hv⟩
            = ⟨((r W hW) k ⟨v, hv⟩).val, SetLike.le_def.1 hWW (hmemr W hW k v hv)⟩ := Subtype.ext (ih v hv).symm
        rw [e]
        exact expAt_unique ((hr W hW).2 i _)
          ((hr W' hW').2 i ⟨_, SetLike.le_def.1 hWW (hmemr W hW k v hv)⟩)
    have agree : ∀ W hW W' hW' k (v : V) (hv : v ∈ W) (hv' : v ∈ W'),
        ((r W hW) k ⟨v, hv⟩).val = ((r W' hW') k ⟨v, hv'⟩).val := by
      intro W hW W' hW' k v hv hv'
      exact (agree_le W hW _ (hsup W W' hW hW') le_sup_left k v hv).trans
        (agree_le W' hW' _ (hsup W W' hW hW') le_sup_right k v hv').symm
    let PW : V → Submodule ℂ V := fun v => Classical.choose (hLHS v v)
    have hPW : ∀ v, Piece diag (PW v) ∧ v ∈ PW v := fun v =>
      ⟨(Classical.choose_spec (hLHS v v)).1, (Classical.choose_spec (hLHS v v)).2.1⟩
    let R0 : K → V → V := fun k v => ((r (PW v) (hPW v).1) k ⟨v, (hPW v).2⟩).val
    have Req : ∀ W hW k v (hv : v ∈ W), R0 k v = ((r W hW) k ⟨v, hv⟩).val :=
      fun W hW k v hv => agree _ (hPW v).1 W hW k v (hPW v).2 hv
    let R1 : K → Module.End ℂ V := fun k =>
      { toFun := R0 k
        map_add' := by
          intro v w
          obtain ⟨W, hW, hv, hw⟩ := hLHS v w
          rw [Req W hW k v hv, Req W hW k w hw, Req W hW k (v + w) (W.add_mem hv hw)]
          rw [← Submodule.coe_add, ← map_add]; rfl
        map_smul' := by
          intro t v
          obtain ⟨W, hW, hv, _⟩ := hLHS v v
          rw [Req W hW k v hv, Req W hW k (t • v) (W.smul_mem t hv)]
          rw [RingHom.id_apply, ← Submodule.coe_smul, ← map_smul]; rfl }
    let R : K →* Module.End ℂ V :=
      { toFun := R1
        map_one' := by
          ext v
          obtain ⟨W, hW, hv, _⟩ := hLHS v v
          show R0 1 v = v
          rw [Req W hW 1 v hv, map_one]; rfl
        map_mul' := by
          intro k1 k2; ext v
          obtain ⟨W, hW, hv, _⟩ := hLHS v v
          show R0 (k1 * k2) v = R0 k1 (R0 k2 v)
          rw [Req W hW (k1*k2) v hv, Req W hW k2 v hv, Req W hW k1 _ (hmemr W hW k2 v hv),
            map_mul]; rfl }
    have hExpR : ∀ i v, ExpAt (D i) v (R (g i) v) := by
      intro i v
      obtain ⟨W, hW, hv, _⟩ := hLHS v v
      show ExpAt _ v (R0 (g i) v)
      rw [Req W hW _ v hv]
      exact (hr W hW).2 i ⟨v, hv⟩
    refine ⟨R, ⟨⟨?_, hExpR, ?_⟩, ?_⟩, ?_⟩
    · intro v l
      exact (hr (PW v) (hPW v).1).1 ⟨v, (hPW v).2⟩ (l ∘ₗ (PW v).subtype)
    · intro v w
      obtain ⟨W, hW, hv, hw⟩ := hLHS v w
      refine ⟨W, hW.1, hv, hw, ?_⟩
      intro k u hu
      show R0 k u ∈ W
      rw [Req W hW k u hu]
      exact hmemr W hW k u hu
    · intro k
      refine hgen (fun k => ∀ a v, R k (L a v) = L (Ad k a) (R k v)) ?_ ?_ k
      · intro a v; simp
      · intro i k ih a v
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
          Module.End.mul_apply, ih]
        exact expAt_unique (hExpR i _)
          (expAt_leib L (ad i) (D i) (hcomm i) (hAd i _) (hExpR i _))
    · rintro R' ⟨⟨_, hE', _⟩, _⟩
      apply MonoidHom.ext
      intro k
      refine hgen (fun k => R' k = R k) ?_ ?_ k
      · simp
      · intro i k ih
        rw [map_mul, map_mul, ih]
        ext v
        simp only [Module.End.mul_apply]
        exact expAt_unique (hE' i _) (hExpR i _)
  · rintro ⟨R, ⟨⟨_, hExp, hW⟩, _⟩, _⟩
    intro v w
    obtain ⟨W, hfin, hv, hw, hst⟩ := hW v w
    refine ⟨W, ⟨hfin, ?_⟩, hv, hw⟩
    have hDi : ∀ i, ∀ u ∈ W, D i u ∈ W := by
      intro i u hu
      obtain ⟨c, N, h0, hr, hz, hs⟩ := hExp i u
      have key : ∀ t : ℂ, ∑ n ∈ Finset.range N, t ^ n • c n ∈ W := by
        intro t
        obtain ⟨j, hj⟩ := hscal i t
        have hDj : D j = t • D i := by
          simp only [D, diag, hj]
          rw [← Prod.smul_mk, map_smul]
        have h1 := expAt_smul h0 hr hz t
        rw [← hDj] at h1
        have e := expAt_unique (hExp j u) h1
        rw [← e]; exact hst _ _ hu
      have h2 := mem_of_poly hz key 1
      have h3 := hr 0
      rw [h0] at h3
      rw [h3]
      exact W.smul_mem _ h2
    intro y u hu
    have hy : y ∈ Submodule.span ℂ (Set.range x) := hspan ▸ Submodule.mem_top
    induction hy using Submodule.span_induction generalizing u with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact hDi i u hu
    | zero =>
      show L (0, 0) u ∈ W
      rw [← Prod.zero_eq_mk, map_zero, LinearMap.zero_apply]; exact W.zero_mem
    | add y z _ _ hy hz =>
      show L (y + z, y + z) u ∈ W
      rw [← Prod.mk_add_mk, map_add, LinearMap.add_apply]
      exact W.add_mem (hy u hu) (hz u hu)
    | smul t y _ hy =>
      show L (t • y, t • y) u ∈ W
      rw [← Prod.smul_mk, map_smul, LinearMap.smul_apply]
      exact W.smul_mem _ (hy u hu)

end OMA.P395050

theorem OMA.solution : type_of% @OMA.S_mo_395050.main := OMA.P395050.sol

import OMAStatements.S_mo_120315_c2

/-!
# Proof of `mo-120315-c2`: Cancellation in torsion-free, virtually abelian groups and the candidate family

Source: https://mathoverflow.net/questions/120315
Author: HenrikRüping
Credit: @pankajarm, @huddster2000, @faddat, @xor2k, @AndrewG179

Prior edition credits:
* Parent statement `statements/mo-120315.lean` (PR #131049, commit 343703ea90): @huddster2000.
* Parent first proof `proofs/mo-120315.lean` (PR #204274, commit e10e09551e): @faddat.
* Parent shortened proof (PR #187111, commit b1b2be6a21): @xor2k.
* Current shortest proof on `main` (PR #202395, commit 62c697377d): @AndrewG179
  (adapted in `OMA.Mo120315Parent` below for Conjunct 1).
* This corrected edition `mo-120315-c2`: @pankajarm (the explicit isomorphism
  `a ↦ (1 + t + t^2) a, s ↦ s, u ↦ v s^{-2}` and its generalization to `n` coprime to `3`
  were also noted by @Cameron-Lyons in community review issue 223211).

Review status on upstream main:
* `content/community_review.json` records `mo-120315` under `known` (issue 223211, reported by
  @CydeWeys, confirmed by @Cameron-Lyons and @doncan-orozco, 2026-12-29), noting that the parent
  statement omitted the specific candidate pair proposed in MathOverflow 120315.
* `content/open_review.json` has no entry for `mo-120315`.

Proof outline:
1. Conjunct 1 (general existence): adapted from `proofs/mo-120315.lean` on `main` (`@AndrewG179`).
2. Conjuncts 2 and 3 (the `n = 5` candidate pair and all `n > 0` with `Nat.Coprime n 3`):
   In `R_n = ℤ[t]/(t^n + 1)`, the element `α = 1 + t + t^2` is a unit whenever `3 ∤ n`:
   * for `n = 3q + 1`, its explicit inverse is `1 + (t^3 - t^2) ∑_{j < q} t^{3j}`;
   * for `n = 3q + 2`, its explicit inverse is `-t + t^2 (1 - t^2) ∑_{j < q} t^{3j}`.
   Multiplication by `α` on `R_n` induces an automorphism `θ` of `K_n` fixing the inner
   generator `s = (0, 1)`, and sending `k ∈ K_n` to `θ(k)` and the outer generator `u` of `G_n`
   to `v * s^{-2}` in `H_n` gives an explicit group isomorphism `G_n ≃* H_n`.
-/

namespace OMA.Mo120315Parent

abbrev V := Fin 4 → ℤ
abbrev W := Multiplicative V
abbrev N := Fin 3 → W

def zf (v : V) : V := ![-v 3, v 0 - v 3, v 1 - v 3, v 2 - v 3]
def zi (v : V) : V := ![v 1 - v 0, v 2 - v 0, v 3 - v 0, -v 0]

def zA : MulAut W where
  toFun x := Multiplicative.ofAdd (zf x.toAdd)
  invFun x := Multiplicative.ofAdd (zi x.toAdd)
  left_inv v := by
    apply Multiplicative.toAdd.injective
    funext i; fin_cases i <;> simp [zf, zi]
  right_inv v := by
    apply Multiplicative.toAdd.injective
    funext i; fin_cases i <;> simp [zf, zi]
  map_mul' v w := by
    apply Multiplicative.toAdd.injective
    funext i; fin_cases i <;> simp [zf] <;> ring

lemma zA_apply (v : W) : (zA v).toAdd = zf v.toAdd := rfl

lemma zA_pow5 : zA ^ (5 : ℕ) = 1 := by
  ext v i
  fin_cases i <;> simp [pow_succ, MulAut.mul_apply, zA_apply, zf] <;> ring

lemma zA_zpow_congr {m n : ℤ} (h : (5 : ℤ) ∣ m - n) : zA ^ m = zA ^ n := by
  rw [zpow_eq_zpow_emod' m zA_pow5, zpow_eq_zpow_emod' n zA_pow5]
  congr 1
  push_cast
  omega

lemma zA_fix (m : ℤ) (w : W) (hm : ¬ (5 : ℤ) ∣ m) (h : (zA ^ m) w = w) : w = 1 := by
  rw [zpow_eq_zpow_emod' m zA_pow5] at h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m % ((5 : ℕ) : ℤ) = (k : ℤ) := ⟨(m % ((5:ℕ):ℤ)).toNat, by omega⟩
  rw [hk, zpow_natCast] at h
  have hk1 : k < 5 := by omega
  have hk2 : k ≠ 0 := by omega
  have e := fun i => congrFun (congrArg Multiplicative.toAdd h) i
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  apply Multiplicative.toAdd.injective
  interval_cases k <;> simp [pow_succ, MulAut.mul_apply, zA_apply, zf] at e0 e1 e2 e3 <;>
    (funext i; fin_cases i <;> simp <;> omega)

def Θ (a b c : MulAut W) : MulAut N := MulEquiv.piCongrRight (fun i => (![a, b, c] : Fin 3 → MulAut W) i)

def T (m n : ℤ) : MulAut N := Θ (zA ^ m) (zA ^ n) (zA ^ (m + n))

lemma T_apply (m n : ℤ) (x : N) (i : Fin 3) :
    (T m n x) i = ((![zA ^ m, zA ^ n, zA ^ (m + n)] : Fin 3 → MulAut W) i) (x i) := rfl
lemma T0 (m n : ℤ) (x : N) : (T m n x) 0 = (zA ^ m) (x 0) := rfl
lemma T1 (m n : ℤ) (x : N) : (T m n x) 1 = (zA ^ n) (x 1) := rfl
lemma T2 (m n : ℤ) (x : N) : (T m n x) 2 = (zA ^ (m + n)) (x 2) := rfl

def phi (k : ℤ) : Multiplicative (ℤ × ℤ) →* MulAut N where
  toFun g := T (k * g.toAdd.1) g.toAdd.2
  map_one' := by
    ext x i; fin_cases i <;> simp [T0, T1, T2]
  map_mul' g h := by
    ext x i
    fin_cases i
    · simp [T0, mul_add, ← MulAut.mul_apply, ← zpow_add]
    · simp [T1, ← MulAut.mul_apply, ← zpow_add]
    · simp [T2, mul_add, ← MulAut.mul_apply, ← zpow_add]; ring_nf

lemma phi_apply (k : ℤ) (g : Multiplicative (ℤ × ℤ)) : phi k g = T (k * g.toAdd.1) g.toAdd.2 := rfl

abbrev Grp (k : ℤ) := SemidirectProduct N (Multiplicative (ℤ × ℤ)) (phi k)

lemma prodZ (c : ℤ) (d : ℤ) (hd : d = 1 ∨ d = 2) (w : W) :
    ∏ a ∈ Finset.range 5, (zA ^ (c + d * (a : ℤ))) w = 1 := by
  have : ∀ a : ℕ, (zA ^ (c + d * (a : ℤ))) w = (zA ^ c) ((zA ^ (d * (a : ℤ))) w) := by
    intro a; rw [zpow_add, MulAut.mul_apply]
  simp only [this]
  rw [← map_prod]
  convert map_one (zA ^ c)
  rcases hd with rfl | rfl
  · apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> simp [Finset.prod_range_succ, pow_succ, MulAut.mul_apply, zA_apply, zf, Matrix.vecHead, Matrix.vecTail] <;> ring
  · apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> simp [Finset.prod_range_succ, pow_succ, MulAut.mul_apply, zA_apply, zf, Matrix.vecHead, Matrix.vecTail] <;> ring

lemma pow25 (y : Multiplicative (ℤ × ℤ)) (h : y ^ 25 = 1) : y = 1 := by
  have h1 := congrArg (fun z => (Multiplicative.toAdd z).1) h
  have h2 := congrArg (fun z => (Multiplicative.toAdd z).2) h
  simp at h1 h2
  apply Multiplicative.toAdd.injective
  ext <;> simp <;> omega

lemma kill_inl (k : ℤ) (hk : k = 1 ∨ k = 2) (f : Grp k →* Multiplicative (ℤ × ℤ)) (x : N) :
    f (SemidirectProduct.inl x) = 1 := by
  set F := f.comp SemidirectProduct.inl with hF
  have inv : ∀ g y, F (phi k g y) = F y := by
    intro g y
    simp only [F, MonoidHom.comp_apply, SemidirectProduct.inl_aut, map_mul, map_inv]
    exact mul_inv_cancel_comm _ _
  have prodid : ∏ a ∈ Finset.range 5, ∏ b ∈ Finset.range 5,
      phi k (Multiplicative.ofAdd ((a:ℤ), (b:ℤ))) x = 1 := by
    funext i
    simp only [Finset.prod_apply]
    fin_cases i
    · simp only [phi_apply, T_apply, toAdd_ofAdd]; simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      simp only [Finset.prod_const, Finset.card_range, Finset.prod_pow]
      have := prodZ 0 k hk (x 0)
      simp only [zero_add] at this
      simp [this]
    · simp only [phi_apply, T_apply, toAdd_ofAdd]; simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      have := prodZ 0 1 (Or.inl rfl) (x 1)
      simp only [zero_add, one_mul, zpow_natCast] at this
      simp [this]
    · simp only [phi_apply, T_apply, toAdd_ofAdd]; simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
      have : ∀ a : ℕ, ∏ b ∈ Finset.range 5, (zA ^ (k * (a:ℤ) + (b:ℤ))) (x 2) = 1 := by
        intro a
        have := prodZ (k * (a:ℤ)) 1 (Or.inl rfl) (x 2)
        simpa using this
      simp [this]
  have h25 : F x ^ 25 = 1 := by
    have := congrArg F prodid
    rw [map_one, map_prod] at this
    simp_rw [map_prod, inv] at this
    simpa [Finset.prod_const, ← pow_mul] using this
  exact pow25 _ h25

open SemidirectProduct in
lemma conj_inl (k : ℤ) (x : Grp k) (n : N) :
    x * inl n * x⁻¹ = inl (phi k x.right n) := by
  have hx := inl_left_mul_inr_right x
  calc x * inl n * x⁻¹
      = inl x.left * (inr x.right * inl n * inr x.right⁻¹) * (inl x.left)⁻¹ := by
        conv_lhs => rw [← hx]
        simp only [mul_inv_rev, map_inv, mul_assoc]
    _ = inl (phi k x.right n) := by
        rw [← inl_aut, ← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm]

lemma final_contra (p q r s : ℤ) (hd : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (h1 : (5:ℤ) ∣ 2*p ∨ (5:ℤ) ∣ q ∨ (5:ℤ) ∣ 2*p+q)
    (h2 : (5:ℤ) ∣ 2*r ∨ (5:ℤ) ∣ s ∨ (5:ℤ) ∣ 2*r+s)
    (h3 : (5:ℤ) ∣ 2*(p-r) ∨ (5:ℤ) ∣ (q-s) ∨ (5:ℤ) ∣ 2*(p-r)+(q-s)) : False := by
  have key : ∀ a b c d : ZMod 5, (a*d - b*c = 1 ∨ a*d - b*c = -1) →
      (2*a = 0 ∨ b = 0 ∨ 2*a+b = 0) → (2*c = 0 ∨ d = 0 ∨ 2*c+d = 0) →
      (2*(a-c) = 0 ∨ (b-d) = 0 ∨ 2*(a-c)+(b-d) = 0) → False := by decide
  have hz : ∀ t : ℤ, (5:ℤ) ∣ t → ((t : ℤ) : ZMod 5) = 0 := fun t ht =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd t 5).mpr (by exact_mod_cast ht)
  apply key (p : ZMod 5) (q : ZMod 5) (r : ZMod 5) (s : ZMod 5)
  · rcases hd with hd | hd
    · left; have := congrArg (fun t : ℤ => (t : ZMod 5)) hd; push_cast at this; exact this
    · right; have := congrArg (fun t : ℤ => (t : ZMod 5)) hd; push_cast at this; exact this
  · rcases h1 with h | h | h <;> have := hz _ h <;> push_cast at this <;> simp [this]
  · rcases h2 with h | h | h <;> have := hz _ h <;> push_cast at this <;> simp [this]
  · rcases h3 with h | h | h <;> have := hz _ h <;> push_cast at this <;> simp [this]

lemma noFixH (g : Multiplicative (ℤ × ℤ)) (u : N) (hu : u ≠ 1) (h : phi 2 g u = u) :
    (5:ℤ) ∣ 2 * g.toAdd.1 ∨ (5:ℤ) ∣ g.toAdd.2 ∨ (5:ℤ) ∣ 2 * g.toAdd.1 + g.toAdd.2 := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  apply hu
  funext i
  have hi := congrFun h i
  rw [phi_apply, T_apply] at hi
  fin_cases i
  · exact zA_fix _ _ c1 hi
  · exact zA_fix _ _ c2 hi
  · exact zA_fix _ _ c3 hi

def w1 : W := Multiplicative.ofAdd ![1, 0, 0, 0]
lemma w1_ne : w1 ≠ 1 := by
  intro h
  have := congrFun (congrArg Multiplicative.toAdd h) 0
  simp [w1] at this

lemma decomp (y : Multiplicative (ℤ × ℤ)) :
    y = Multiplicative.ofAdd ((1:ℤ), (0:ℤ)) ^ y.toAdd.1 * Multiplicative.ofAdd ((0:ℤ), (1:ℤ)) ^ y.toAdd.2 := by
  apply Multiplicative.toAdd.injective
  ext <;> simp

open SemidirectProduct in
lemma not_iso : IsEmpty (Grp 1 ≃* Grp 2) := by
  constructor
  intro e
  have hH : ∀ n, rightHom (e (inl n)) = 1 := fun n =>
    kill_inl 1 (Or.inl rfl) ((rightHom : Grp 2 →* _).comp e.toMonoidHom) n
  have eL : ∀ n, e (inl n) = inl (e (inl n)).left := by
    intro n
    conv_lhs => rw [← inl_left_mul_inr_right (e (inl n))]
    have h1 : (e (inl n)).right = 1 := by simpa using hH n
    rw [h1, map_one, mul_one]
  have key : ∀ g v, phi 1 g v = v → v ≠ 1 →
      ∃ u : N, u ≠ 1 ∧ phi 2 (e (inr g)).right u = u := by
    intro g v hv hne
    refine ⟨(e (inl v)).left, ?_, ?_⟩
    · intro hu
      apply hne
      have h0 : e (inl v) = 1 := by rw [eL v, hu, map_one]
      have h00 : (inl v : Grp 1) = 1 := e.injective (h0.trans e.map_one.symm)
      simpa using congrArg SemidirectProduct.left h00
    · have h1 : (inl v : Grp 1) = inr g * inl v * (inr g)⁻¹ := by
        rw [← map_inv, ← inl_aut, hv]
      have h2 := congrArg e h1
      rw [map_mul, map_mul, map_inv, eL v, conj_inl] at h2
      have h3 := congrArg SemidirectProduct.left h2
      simp only [left_inl] at h3
      exact h3.symm
  set Bh : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
    (rightHom : Grp 2 →* _).comp (e.toMonoidHom.comp inr) with hBh
  set Ch : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
    (rightHom : Grp 1 →* _).comp (e.symm.toMonoidHom.comp inr) with hCh
  have BC : ∀ g, Bh (Ch g) = g := by
    intro g
    have hx := inl_left_mul_inr_right (e.symm (inr g))
    have : (inr (Ch g) : Grp 1) = (inl (e.symm (inr g)).left)⁻¹ * e.symm (inr g) := by
      rw [eq_inv_mul_iff_mul_eq]; exact hx
    show rightHom (e (inr (Ch g))) = g
    rw [this, map_mul, map_inv, MulEquiv.apply_symm_apply, map_mul, map_inv, hH, inv_one,
      one_mul, rightHom_inr]
  have keyB : ∀ g v, phi 1 g v = v → v ≠ 1 →
      ∃ u : N, u ≠ 1 ∧ phi 2 (Bh g) u = u := key
  set g1 : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd ((1:ℤ), (0:ℤ)) with hg1
  set g2 : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd ((0:ℤ), (1:ℤ)) with hg2
  have fix1 : phi 1 g1 ![1, w1, 1] = ![1, w1, 1] := by
    funext i; fin_cases i <;> simp [phi_apply, T_apply, g1]
  have fix2 : phi 1 g2 ![w1, 1, 1] = ![w1, 1, 1] := by
    funext i; fin_cases i <;> simp [phi_apply, T_apply, g2]
  have fix3 : phi 1 (g1 * g2⁻¹) ![1, 1, w1] = ![1, 1, w1] := by
    funext i; fin_cases i <;> simp [phi_apply, T_apply, g1, g2]
  have ne1 : (![1, w1, 1] : N) ≠ 1 := fun h => w1_ne (by simpa using congrFun h 1)
  have ne2 : (![w1, 1, 1] : N) ≠ 1 := fun h => w1_ne (by simpa using congrFun h 0)
  have ne3 : (![1, 1, w1] : N) ≠ 1 := fun h => w1_ne (by simpa using congrFun h 2)
  obtain ⟨u1, hu1, f1⟩ := keyB _ _ fix1 ne1
  obtain ⟨u2, hu2, f2⟩ := keyB _ _ fix2 ne2
  obtain ⟨u3, hu3, f3⟩ := keyB _ _ fix3 ne3
  have K1 := noFixH _ _ hu1 f1
  have K2 := noFixH _ _ hu2 f2
  have K3 := noFixH _ _ hu3 f3
  rw [map_mul, map_inv] at K3
  have E1 := BC g1
  have E2 := BC g2
  rw [decomp (Ch g1), map_mul, map_zpow, map_zpow] at E1
  rw [decomp (Ch g2), map_mul, map_zpow, map_zpow] at E2
  have E11 := congrArg (fun y => y.toAdd.1) E1
  have E12 := congrArg (fun y => y.toAdd.2) E1
  have E21 := congrArg (fun y => y.toAdd.1) E2
  have E22 := congrArg (fun y => y.toAdd.2) E2
  simp only [toAdd_mul, toAdd_zpow, toAdd_inv, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, toAdd_ofAdd, g1, g2] at E11 E12 E21 E22 K3
  apply final_contra (Bh g1).toAdd.1 (Bh g1).toAdd.2 (Bh g2).toAdd.1 (Bh g2).toAdd.2
  · apply Int.eq_one_or_neg_one_of_mul_eq_one
      (v := (Ch g1).toAdd.1 * (Ch g2).toAdd.2 - (Ch g1).toAdd.2 * (Ch g2).toAdd.1)
    linear_combination ((Ch g2).toAdd.1 * (Bh g1).toAdd.2 + (Ch g2).toAdd.2 * (Bh g2).toAdd.2) * E11 + E22
      - ((Ch g2).toAdd.1 * (Bh g1).toAdd.1 + (Ch g2).toAdd.2 * (Bh g2).toAdd.1) * E12
  · exact K1
  · exact K2
  · simpa [sub_eq_add_neg] using K3

open SemidirectProduct in
lemma fg_sdp {N G : Type} [Group N] [Group G] [hN : Group.FG N] [hG : Group.FG G]
    (φ : G →* MulAut N) : Group.FG (N ⋊[φ] G) := by
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.1 hN
  obtain ⟨T, hT, hTf⟩ := Group.fg_iff.1 hG
  refine Group.fg_iff.2 ⟨inl '' S ∪ inr '' T, ?_, (hSf.image _).union (hTf.image _)⟩
  refine eq_top_iff.2 fun x _ => ?_
  rw [← inl_left_mul_inr_right x]
  apply Subgroup.mul_mem
  · have : inl x.left ∈ (Subgroup.closure S).map (inl : N →* N ⋊[φ] G) := by
      rw [hS]; exact ⟨_, Subgroup.mem_top _, rfl⟩
    rw [MonoidHom.map_closure] at this
    exact Subgroup.closure_mono Set.subset_union_left this
  · have : inr x.right ∈ (Subgroup.closure T).map (inr : G →* N ⋊[φ] G) := by
      rw [hT]; exact ⟨_, Subgroup.mem_top _, rfl⟩
    rw [MonoidHom.map_closure] at this
    exact Subgroup.closure_mono Set.subset_union_right this

lemma tfN (n : N) (m : ℕ) (hm : 0 < m) (h : n ^ m = 1) : n = 1 := by
  funext i
  apply Multiplicative.toAdd.injective
  funext j
  have := congrFun (congrArg Multiplicative.toAdd (congrFun h i)) j
  simp at this
  simp
  rcases this with h1 | h1
  · omega
  · exact h1

open SemidirectProduct in
lemma tf (k : ℤ) : OMA.S_mo_120315_c2.IsTorsionFree (Grp k) := by
  intro g hg hfin
  obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have hr : g.right ^ m = 1 := by
    have := congrArg (rightHom : Grp k →* _) h
    rw [map_pow, map_one] at this
    exact this
  have hr1 : g.right = 1 := by
    have h1 := congrArg (fun z => (Multiplicative.toAdd z).1) hr
    have h2 := congrArg (fun z => (Multiplicative.toAdd z).2) hr
    simp at h1 h2
    apply Multiplicative.toAdd.injective
    ext <;> simp <;> [rcases h1 with h1 | h1; rcases h2 with h1 | h1] <;> omega
  have hg' : g = inl g.left := by
    conv_lhs => rw [← inl_left_mul_inr_right g]
    rw [hr1, map_one, mul_one]
  rw [hg', ← map_pow] at h
  have : g.left ^ m = 1 := by
    have := congrArg SemidirectProduct.left h
    rw [left_inl] at this
    exact this
  apply hg
  rw [hg', tfN _ m hm this, map_one]

def red : Multiplicative (ℤ × ℤ) →* Multiplicative (ZMod 5 × ZMod 5) :=
  AddMonoidHom.toMultiplicative ((Int.castAddHom (ZMod 5)).prodMap (Int.castAddHom (ZMod 5)))

open SemidirectProduct in
lemma va (k : ℤ) : OMA.S_mo_120315_c2.IsVirtuallyAbelian (Grp k) := by
  refine ⟨(red.comp (rightHom : Grp k →* _)).ker, inferInstance, ?_⟩
  have triv : ∀ g : Grp k, g ∈ (red.comp (rightHom : Grp k →* _)).ker → phi k g.right = 1 := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    have h1 := congrArg (fun z => (Multiplicative.toAdd z).1) hg
    have h2 := congrArg (fun z => (Multiplicative.toAdd z).2) hg
    simp [red] at h1 h2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
    push_cast at h1 h2
    refine MulEquiv.ext fun x => funext fun i => ?_
    fin_cases i
    · show (zA ^ (k * g.right.toAdd.1)) (x 0) = x 0
      rw [zA_zpow_congr (n := 0) (by rw [sub_zero]; exact Dvd.dvd.mul_left h1 k)]; rfl
    · show (zA ^ (g.right.toAdd.2)) (x 1) = x 1
      rw [zA_zpow_congr (n := 0) (by rw [sub_zero]; exact h2)]; rfl
    · show (zA ^ (k * g.right.toAdd.1 + g.right.toAdd.2)) (x 2) = x 2
      rw [zA_zpow_congr (n := 0) (by rw [sub_zero]; exact dvd_add (Dvd.dvd.mul_left h1 k) h2)]; rfl
  intro a ha b hb
  have hab : ∀ a b : Grp k, phi k a.right = 1 → phi k b.right = 1 → (a * b).left = a.left * b.left := by
    intro a b ha hb
    simp [ha]
  refine SemidirectProduct.ext ?_ ?_
  · rw [hab a b (triv a ha) (triv b hb), hab b a (triv b hb) (triv a ha), mul_comm]
  · show a.right * b.right = b.right * a.right
    exact mul_comm _ _

def fwdR (g : Multiplicative (ℤ × ℤ) × Multiplicative ℤ) : Multiplicative (ℤ × ℤ) × Multiplicative ℤ :=
  (Multiplicative.ofAdd (3 * g.1.toAdd.1 + 5 * g.2.toAdd, g.1.toAdd.2),
    Multiplicative.ofAdd (g.1.toAdd.1 + 2 * g.2.toAdd))

def bwdR (g : Multiplicative (ℤ × ℤ) × Multiplicative ℤ) : Multiplicative (ℤ × ℤ) × Multiplicative ℤ :=
  (Multiplicative.ofAdd (2 * g.1.toAdd.1 - 5 * g.2.toAdd, g.1.toAdd.2),
    Multiplicative.ofAdd (-g.1.toAdd.1 + 3 * g.2.toAdd))

lemma phi_fwd (g : Multiplicative (ℤ × ℤ) × Multiplicative ℤ) : phi 2 (fwdR g).1 = phi 1 g.1 := by
  refine MulEquiv.ext fun x => funext fun i => ?_
  fin_cases i
  · show (zA ^ (2 * (3 * g.1.toAdd.1 + 5 * g.2.toAdd))) (x 0) = (zA ^ (1 * g.1.toAdd.1)) (x 0)
    rw [zA_zpow_congr (n := 1 * g.1.toAdd.1) (by exact ⟨g.1.toAdd.1 + 2 * g.2.toAdd, by ring⟩)]
  · rfl
  · show (zA ^ (2 * (3 * g.1.toAdd.1 + 5 * g.2.toAdd) + g.1.toAdd.2)) (x 2) =
      (zA ^ (1 * g.1.toAdd.1 + g.1.toAdd.2)) (x 2)
    rw [zA_zpow_congr (n := 1 * g.1.toAdd.1 + g.1.toAdd.2) (by exact ⟨g.1.toAdd.1 + 2 * g.2.toAdd, by ring⟩)]

open SemidirectProduct in
def isoZ : Grp 1 × Multiplicative ℤ ≃* Grp 2 × Multiplicative ℤ where
  toFun p := (⟨p.1.left, (fwdR (p.1.right, p.2)).1⟩, (fwdR (p.1.right, p.2)).2)
  invFun p := (⟨p.1.left, (bwdR (p.1.right, p.2)).1⟩, (bwdR (p.1.right, p.2)).2)
  left_inv p := by
    obtain ⟨⟨n, g⟩, c⟩ := p
    simp only [fwdR, bwdR, toAdd_ofAdd]
    refine Prod.ext (SemidirectProduct.ext rfl ?_) ?_
    · apply Multiplicative.toAdd.injective; refine Prod.ext (by simp; ring) (by simp)
    · apply Multiplicative.toAdd.injective; simp; ring
  right_inv p := by
    obtain ⟨⟨n, g⟩, c⟩ := p
    simp only [fwdR, bwdR, toAdd_ofAdd]
    refine Prod.ext (SemidirectProduct.ext rfl ?_) ?_
    · apply Multiplicative.toAdd.injective; refine Prod.ext (by simp; ring) (by simp)
    · apply Multiplicative.toAdd.injective; simp; ring
  map_mul' p q := by
    refine Prod.ext (SemidirectProduct.ext ?_ ?_) ?_
    · show p.1.left * phi 1 p.1.right q.1.left = p.1.left * phi 2 (fwdR (p.1.right, p.2)).1 q.1.left
      rw [phi_fwd]
    · apply Multiplicative.toAdd.injective
      simp [fwdR]; ring
    · apply Multiplicative.toAdd.injective
      simp [fwdR]; ring

end OMA.Mo120315Parent

namespace OMA.Mo120315Candidate

open OMA.S_mo_120315_c2

lemma tGen_pow (n : ℕ) : tGen n ^ n = -1 := by
  have h : tGen n ^ n + 1 = 0 := by
    change Ideal.Quotient.mk _ Polynomial.X ^ n + Ideal.Quotient.mk _ 1 = 0
    rw [← map_pow, ← map_add, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact eq_neg_of_add_eq_zero_left h

lemma geom_sum_cube {R : Type*} [CommRing R] (r : R) (q : ℕ) :
    (r ^ 3 - 1) * ∑ j ∈ Finset.range q, r ^ (3 * j) = r ^ (3 * q) - 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : r ^ 3 * r ^ (3 * q) = r ^ (3 * (q + 1)) := by
      rw [← pow_add]; congr 1; omega
    linear_combination hpow

lemma alpha_unit (n : ℕ) (hcop : Nat.Coprime n 3) :
    ∃ β : CandidateRing n, (1 + tGen n + tGen n ^ 2) * β = 1 := by
  set t := tGen n
  set q := n / 3
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    have hne0 : n % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ Nat.gcd n 3 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 3)
      rw [hcop.gcd_eq_one] at hdvd
      omega
    omega
  rcases hmod with h1 | h2
  · have hn : 3 * q + 1 = n := by omega
    refine ⟨1 + (t ^ 3 - t ^ 2) * ∑ j ∈ Finset.range q, t ^ (3 * j), ?_⟩
    have hgeom := geom_sum_cube t q
    have hpow : t * t ^ (3 * q) = -1 := by
      rw [← pow_succ', show 3 * q + 1 = n from hn]
      exact tGen_pow n
    linear_combination t ^ 2 * hgeom + t * hpow
  · have hn : 3 * q + 2 = n := by omega
    refine ⟨-t + t ^ 2 * (1 - t ^ 2) * ∑ j ∈ Finset.range q, t ^ (3 * j), ?_⟩
    have hgeom := geom_sum_cube t q
    have hpow : t ^ 2 * t ^ (3 * q) = -1 := by
      rw [← pow_add, show 2 + 3 * q = n by omega]
      exact tGen_pow n
    linear_combination -(t ^ 2 * (1 + t)) * hgeom - (1 + t) * hpow

noncomputable def mulAlpha (n : ℕ) (β : CandidateRing n)
    (hβ : (1 + tGen n + tGen n ^ 2) * β = 1) :
    MulAut (Multiplicative (CandidateRing n)) where
  toFun a := Multiplicative.ofAdd ((1 + tGen n + tGen n ^ 2) * a.toAdd)
  invFun a := Multiplicative.ofAdd (β * a.toAdd)
  left_inv a := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    calc β * ((1 + tGen n + tGen n ^ 2) * a.toAdd)
        = (1 + tGen n + tGen n ^ 2) * β * a.toAdd := by ring
      _ = a.toAdd := by rw [hβ, one_mul]
  right_inv a := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    calc (1 + tGen n + tGen n ^ 2) * (β * a.toAdd)
        = (1 + tGen n + tGen n ^ 2) * β * a.toAdd := by ring
      _ = a.toAdd := by rw [hβ, one_mul]
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp [mul_add]

lemma mulAlpha_comm_mulT (n : ℕ) (hn : 0 < n) (β : CandidateRing n)
    (hβ : (1 + tGen n + tGen n ^ 2) * β = 1) :
    mulAlpha n β hβ * mulT n hn = mulT n hn * mulAlpha n β hβ := by
  ext a
  apply Multiplicative.toAdd.injective
  simp [mulAlpha, mulT, mul_left_comm]

lemma mulAlpha_comm_actT (n : ℕ) (hn : 0 < n) (β : CandidateRing n)
    (hβ : (1 + tGen n + tGen n ^ 2) * β = 1) (m : Multiplicative ℤ)
    (a : Multiplicative (CandidateRing n)) :
    mulAlpha n β hβ (actT n hn m a) = actT n hn m (mulAlpha n β hβ a) := by
  have hcomm : Commute (mulAlpha n β hβ) (mulT n hn) := mulAlpha_comm_mulT n hn β hβ
  have hz : Commute (mulAlpha n β hβ) (mulT n hn ^ m.toAdd) := hcomm.zpow_right m.toAdd
  change (mulAlpha n β hβ * (mulT n hn ^ m.toAdd)) a =
    ((mulT n hn ^ m.toAdd) * mulAlpha n β hβ) a
  rw [hz.eq]

noncomputable def theta (n : ℕ) (hn : 0 < n) (β : CandidateRing n)
    (hβ : (1 + tGen n + tGen n ^ 2) * β = 1) : MulAut (CandidateK n hn) where
  toFun x := ⟨mulAlpha n β hβ x.left, x.right⟩
  invFun x := ⟨(mulAlpha n β hβ).symm x.left, x.right⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by
    ext
    · change mulAlpha n β hβ (x.left * actT n hn x.right y.left) =
        mulAlpha n β hβ x.left * actT n hn x.right (mulAlpha n β hβ y.left)
      rw [map_mul, mulAlpha_comm_actT]
    · rfl

lemma theta_inl (n : ℕ) (hn : 0 < n) (β : CandidateRing n)
    (hβ : (1 + tGen n + tGen n ^ 2) * β = 1) (a : Multiplicative (CandidateRing n)) :
    theta n hn β hβ (SemidirectProduct.inl a) = SemidirectProduct.inl (mulAlpha n β hβ a) := by
  ext <;> simp [theta]

lemma theta_inr (n : ℕ) (hn : 0 < n) (β : CandidateRing n)
    (hβ : (1 + tGen n + tGen n ^ 2) * β = 1) (m : Multiplicative ℤ) :
    theta n hn β hβ (SemidirectProduct.inr m) = SemidirectProduct.inr m := by
  ext <;> simp [theta]

lemma theta_symm_inr (n : ℕ) (hn : 0 < n) (β : CandidateRing n)
    (hβ : (1 + tGen n + tGen n ^ 2) * β = 1) (m : Multiplicative ℤ) :
    (theta n hn β hβ).symm (SemidirectProduct.inr m) = SemidirectProduct.inr m := by
  ext <;> simp [theta]

lemma candidatePhi_inl (n : ℕ) (hn : 0 < n) (a : Multiplicative (CandidateRing n)) :
    candidatePhi n hn (SemidirectProduct.inl a) = SemidirectProduct.inl (mulT n hn a) := by
  change candidatePhiHom n hn (SemidirectProduct.inl a) = _
  simp [candidatePhiHom]

lemma candidatePhi_inr_one (n : ℕ) (hn : 0 < n) :
    candidatePhi n hn (SemidirectProduct.inr (Multiplicative.ofAdd 1)) =
      SemidirectProduct.inl (Multiplicative.ofAdd 1) *
        SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
  change candidatePhiHom n hn (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = _
  simp only [candidatePhiHom, SemidirectProduct.lift_inr, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd, zpow_one]
  ext <;> simp

lemma candidatePhi_cube_inl (n : ℕ) (hn : 0 < n) (a : Multiplicative (CandidateRing n)) :
    (candidatePhi n hn ^ (3 : ℤ)) (SemidirectProduct.inl a) =
      SemidirectProduct.inl ((mulT n hn ^ (3 : ℤ)) a) := by
  change (candidatePhi n hn) ((candidatePhi n hn) ((candidatePhi n hn) (SemidirectProduct.inl a))) =
    SemidirectProduct.inl ((mulT n hn) ((mulT n hn) ((mulT n hn) a)))
  simp [candidatePhi_inl]

lemma candidatePhi_cube_inr_one (n : ℕ) (hn : 0 < n) :
    (candidatePhi n hn ^ (3 : ℤ)) (SemidirectProduct.inr (Multiplicative.ofAdd 1)) =
      SemidirectProduct.inl (Multiplicative.ofAdd (1 + tGen n + tGen n ^ 2)) *
        SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
  have h1 := candidatePhi_inr_one n hn
  change (candidatePhi n hn) ((candidatePhi n hn)
    ((candidatePhi n hn) (SemidirectProduct.inr (Multiplicative.ofAdd 1)))) = _
  rw [h1, map_mul, candidatePhi_inl, h1, map_mul, map_mul, candidatePhi_inl, candidatePhi_inl, h1]
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  congr 1
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [mulT, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_mul, toAdd_ofAdd]
  ring

lemma multZ_hom_ext {M : Type*} [Group M] {f g : Multiplicative ℤ →* M}
    (h : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) : f = g := by
  apply MonoidHom.ext
  intro m
  have hm : m = Multiplicative.ofAdd (1 : ℤ) ^ m.toAdd := by
    apply Multiplicative.toAdd.injective; simp
  conv_lhs => rw [hm, map_zpow, h, ← map_zpow, ← hm]

lemma conj_zpow {K M : Type*} [Group K] [Group M]
    (f : K →* M) (α : MulAut K) (w : M)
    (h : ∀ x, f (α x) = w * f x * w⁻¹) (m : ℤ) (x : K) :
    f ((α ^ m) x) = w ^ m * f x * (w ^ m)⁻¹ := by
  have hnat : ∀ (k : ℕ) (y : K), f ((α ^ k) y) = w ^ k * f y * (w ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ', MulAut.mul_apply, h, ih, pow_succ']
      group
  have hinv : ∀ y, f (α⁻¹ y) = w⁻¹ * f y * w := by
    intro y
    have hy := h (α⁻¹ y)
    rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply] at hy
    rw [hy]
    group
  have hinvnat : ∀ (k : ℕ) (y : K), f ((α⁻¹ ^ k) y) = (w⁻¹) ^ k * f y * ((w⁻¹) ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ', MulAut.mul_apply, hinv, ih, pow_succ']
      group
  cases m with
  | ofNat k =>
    simpa using hnat k x
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    exact hinvnat (k + 1) x

def zpowHom {M : Type*} [Group M] (w : M) : Multiplicative ℤ →* M where
  toFun m := w ^ m.toAdd
  map_one' := by simp
  map_mul' m₁ m₂ := by simp [zpow_add]

lemma candidateIso_of_unit (n : ℕ) (hn : 0 < n) (β : CandidateRing n)
    (hβ : (1 + tGen n + tGen n ^ 2) * β = 1) :
    Nonempty (CandidateG n hn ≃* CandidateH n hn) := by
  let θ := theta n hn β hβ
  let sK : CandidateK n hn := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  let wH : CandidateH n hn :=
    SemidirectProduct.inr (Multiplicative.ofAdd 1) * SemidirectProduct.inl (sK ^ (-2 : ℤ))
  let wG : CandidateG n hn :=
    SemidirectProduct.inr (Multiplicative.ofAdd 1) * SemidirectProduct.inl (sK ^ (2 : ℤ))
  have hconjH : ∀ x : CandidateK n hn,
      (SemidirectProduct.inl (θ (candidatePhi n hn x)) : CandidateH n hn) =
        wH * SemidirectProduct.inl (θ x) * wH⁻¹ := by
    have heq : (SemidirectProduct.inl : CandidateK n hn →* CandidateH n hn).comp
          (θ.toMonoidHom.comp (candidatePhi n hn).toMonoidHom) =
        (MulAut.conj wH).toMonoidHom.comp
          ((SemidirectProduct.inl : CandidateK n hn →* CandidateH n hn).comp θ.toMonoidHom) := by
      apply SemidirectProduct.hom_ext
      · apply MonoidHom.ext
        intro a
        simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
          MulAut.conj_apply]
        rw [candidatePhi_inl, theta_inl, theta_inl]
        have hs : sK ^ (-2 : ℤ) * SemidirectProduct.inl (mulAlpha n β hβ a) * (sK ^ (-2 : ℤ))⁻¹ =
            SemidirectProduct.inl ((mulT n hn ^ (-2 : ℤ)) (mulAlpha n β hβ a)) := by
          have h1 : sK ^ (-2 : ℤ) = SemidirectProduct.inr (Multiplicative.ofAdd (-2 : ℤ)) := by
            simp only [sK, ← map_zpow]
            congr 1
          rw [h1, ← map_inv, ← SemidirectProduct.inl_aut]
          rfl
        have hstep : (SemidirectProduct.inl (sK ^ (-2 : ℤ)) : CandidateH n hn) *
            SemidirectProduct.inl (SemidirectProduct.inl (mulAlpha n β hβ a)) *
            (SemidirectProduct.inl (sK ^ (-2 : ℤ)))⁻¹ =
            SemidirectProduct.inl
              (SemidirectProduct.inl ((mulT n hn ^ (-2 : ℤ)) (mulAlpha n β hβ a))) := by
          rw [← map_inv, ← map_mul, ← map_mul, hs]
        have hv : (SemidirectProduct.inr (Multiplicative.ofAdd 1) : CandidateH n hn) *
            SemidirectProduct.inl
              (SemidirectProduct.inl ((mulT n hn ^ (-2 : ℤ)) (mulAlpha n β hβ a))) *
            (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
            SemidirectProduct.inl ((candidatePhi n hn ^ (3 : ℤ))
              (SemidirectProduct.inl ((mulT n hn ^ (-2 : ℤ)) (mulAlpha n β hβ a)))) := by
          rw [← map_inv, ← SemidirectProduct.inl_aut]
          change SemidirectProduct.inl (((candidatePhi n hn ^ (3 : ℤ)) ^ (1 : ℤ)) _) = _
          simp
        calc (SemidirectProduct.inl (SemidirectProduct.inl (mulAlpha n β hβ (mulT n hn a))) :
                CandidateH n hn)
            = SemidirectProduct.inl (SemidirectProduct.inl
                ((mulT n hn ^ (3 : ℤ)) ((mulT n hn ^ (-2 : ℤ)) (mulAlpha n β hβ a)))) := by
              congr 2
              change (mulAlpha n β hβ * mulT n hn) a =
                ((mulT n hn ^ (3 : ℤ) * mulT n hn ^ (-2 : ℤ)) * mulAlpha n β hβ) a
              rw [← zpow_add, show (3 : ℤ) + (-2 : ℤ) = 1 by decide, zpow_one, mulAlpha_comm_mulT]
          _ = SemidirectProduct.inl ((candidatePhi n hn ^ (3 : ℤ))
                (SemidirectProduct.inl ((mulT n hn ^ (-2 : ℤ)) (mulAlpha n β hβ a)))) := by
              rw [candidatePhi_cube_inl]
          _ = (SemidirectProduct.inr (Multiplicative.ofAdd 1) : CandidateH n hn) *
                SemidirectProduct.inl
                  (SemidirectProduct.inl ((mulT n hn ^ (-2 : ℤ)) (mulAlpha n β hβ a))) *
                (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ := hv.symm
          _ = (SemidirectProduct.inr (Multiplicative.ofAdd 1) : CandidateH n hn) *
                (SemidirectProduct.inl (sK ^ (-2 : ℤ)) *
                  SemidirectProduct.inl (SemidirectProduct.inl (mulAlpha n β hβ a)) *
                  (SemidirectProduct.inl (sK ^ (-2 : ℤ)))⁻¹) *
                (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ := by
              rw [hstep]
          _ = wH * SemidirectProduct.inl (SemidirectProduct.inl (mulAlpha n β hβ a)) * wH⁻¹ := by
              simp only [wH, mul_inv_rev, mul_assoc]
      · apply multZ_hom_ext
        simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
          MulAut.conj_apply]
        rw [candidatePhi_inr_one, map_mul, theta_inl, theta_inr]
        have hs : sK ^ (-2 : ℤ) * sK * (sK ^ (-2 : ℤ))⁻¹ = sK := by group
        have hstep : (SemidirectProduct.inl (sK ^ (-2 : ℤ)) : CandidateH n hn) *
            SemidirectProduct.inl sK * (SemidirectProduct.inl (sK ^ (-2 : ℤ)))⁻¹ =
            SemidirectProduct.inl sK := by
          rw [← map_inv, ← map_mul, ← map_mul, hs]
        have hv : (SemidirectProduct.inr (Multiplicative.ofAdd 1) : CandidateH n hn) *
            SemidirectProduct.inl sK *
            (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
            SemidirectProduct.inl ((candidatePhi n hn ^ (3 : ℤ)) sK) := by
          rw [← map_inv, ← SemidirectProduct.inl_aut]
          change SemidirectProduct.inl (((candidatePhi n hn ^ (3 : ℤ)) ^ (1 : ℤ)) sK) = _
          simp
        calc (SemidirectProduct.inl (SemidirectProduct.inl (mulAlpha n β hβ (Multiplicative.ofAdd 1)) *
                SemidirectProduct.inr (Multiplicative.ofAdd 1)) : CandidateH n hn)
            = SemidirectProduct.inl ((candidatePhi n hn ^ (3 : ℤ)) sK) := by
              congr 1
              rw [candidatePhi_cube_inr_one]
              congr 2
              apply Multiplicative.toAdd.injective
              simp [mulAlpha]
          _ = (SemidirectProduct.inr (Multiplicative.ofAdd 1) : CandidateH n hn) *
                SemidirectProduct.inl sK *
                (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ := hv.symm
          _ = (SemidirectProduct.inr (Multiplicative.ofAdd 1) : CandidateH n hn) *
                (SemidirectProduct.inl (sK ^ (-2 : ℤ)) * SemidirectProduct.inl sK *
                  (SemidirectProduct.inl (sK ^ (-2 : ℤ)))⁻¹) *
                (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ := by
              rw [hstep]
          _ = wH * SemidirectProduct.inl sK * wH⁻¹ := by
              simp only [wH, mul_inv_rev, mul_assoc]
    intro x
    simpa [MonoidHom.comp_apply, MulAut.conj_apply] using DFunLike.congr_fun heq x
  have hconjG : ∀ x : CandidateK n hn,
      (SemidirectProduct.inl (θ.symm ((candidatePhi n hn ^ (3 : ℤ)) x)) : CandidateG n hn) =
        wG * SemidirectProduct.inl (θ.symm x) * wG⁻¹ := by
    have heq : (SemidirectProduct.inl : CandidateK n hn →* CandidateG n hn).comp
          (θ.symm.toMonoidHom.comp (candidatePhi n hn ^ (3 : ℤ)).toMonoidHom) =
        (MulAut.conj wG).toMonoidHom.comp
          ((SemidirectProduct.inl : CandidateK n hn →* CandidateG n hn).comp θ.symm.toMonoidHom) := by
      apply SemidirectProduct.hom_ext
      · apply MonoidHom.ext
        intro a
        simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
          MulAut.conj_apply]
        rw [candidatePhi_cube_inl]
        have hts : ∀ b : Multiplicative (CandidateRing n),
            θ.symm (SemidirectProduct.inl b) = SemidirectProduct.inl ((mulAlpha n β hβ).symm b) := by
          intro b; ext <;> simp [θ, theta]
        rw [hts, hts]
        have hcomm_symm : (mulAlpha n β hβ).symm * mulT n hn = mulT n hn * (mulAlpha n β hβ).symm := by
          ext b
          apply Multiplicative.toAdd.injective
          simp [mulAlpha, mulT, mul_left_comm]
        have hs : sK ^ (2 : ℤ) * SemidirectProduct.inl ((mulAlpha n β hβ).symm a) * (sK ^ (2 : ℤ))⁻¹ =
            SemidirectProduct.inl ((mulT n hn ^ (2 : ℤ)) ((mulAlpha n β hβ).symm a)) := by
          have h1 : sK ^ (2 : ℤ) = SemidirectProduct.inr (Multiplicative.ofAdd (2 : ℤ)) := by
            simp only [sK, ← map_zpow]
            congr 1
          rw [h1, ← map_inv, ← SemidirectProduct.inl_aut]
          rfl
        have hstep : (SemidirectProduct.inl (sK ^ (2 : ℤ)) : CandidateG n hn) *
            SemidirectProduct.inl (SemidirectProduct.inl ((mulAlpha n β hβ).symm a)) *
            (SemidirectProduct.inl (sK ^ (2 : ℤ)))⁻¹ =
            SemidirectProduct.inl
              (SemidirectProduct.inl ((mulT n hn ^ (2 : ℤ)) ((mulAlpha n β hβ).symm a))) := by
          rw [← map_inv, ← map_mul, ← map_mul, hs]
        have hv : (SemidirectProduct.inr (Multiplicative.ofAdd 1) : CandidateG n hn) *
            SemidirectProduct.inl
              (SemidirectProduct.inl ((mulT n hn ^ (2 : ℤ)) ((mulAlpha n β hβ).symm a))) *
            (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
            SemidirectProduct.inl (candidatePhi n hn
              (SemidirectProduct.inl ((mulT n hn ^ (2 : ℤ)) ((mulAlpha n β hβ).symm a)))) := by
          rw [← map_inv, ← SemidirectProduct.inl_aut]
          change SemidirectProduct.inl (((candidatePhi n hn ^ (1 : ℤ)) ^ (1 : ℤ)) _) = _
          simp
        have hcomm3 : (mulAlpha n β hβ).symm ((mulT n hn ^ (3 : ℤ)) a) =
            mulT n hn ((mulT n hn ^ (2 : ℤ)) ((mulAlpha n β hβ).symm a)) := by
          have hc : Commute (mulAlpha n β hβ).symm (mulT n hn) := hcomm_symm
          have hc3 : Commute (mulAlpha n β hβ).symm (mulT n hn ^ (3 : ℤ)) := hc.zpow_right 3
          calc (mulAlpha n β hβ).symm ((mulT n hn ^ (3 : ℤ)) a)
              = ((mulAlpha n β hβ).symm * (mulT n hn ^ (3 : ℤ))) a := rfl
            _ = ((mulT n hn ^ (3 : ℤ)) * (mulAlpha n β hβ).symm) a := by rw [hc3.eq]
            _ = (mulT n hn * (mulT n hn ^ (2 : ℤ))) ((mulAlpha n β hβ).symm a) := by
                change ((mulT n hn ^ (3 : ℤ)) ((mulAlpha n β hβ).symm a)) = _
                rw [show (3 : ℤ) = 1 + 2 by decide, zpow_add, zpow_one]
            _ = mulT n hn ((mulT n hn ^ (2 : ℤ)) ((mulAlpha n β hβ).symm a)) := rfl
        calc (SemidirectProduct.inl (SemidirectProduct.inl
                ((mulAlpha n β hβ).symm ((mulT n hn ^ (3 : ℤ)) a))) : CandidateG n hn)
            = SemidirectProduct.inl (SemidirectProduct.inl
                (mulT n hn ((mulT n hn ^ (2 : ℤ)) ((mulAlpha n β hβ).symm a)))) := by
              rw [hcomm3]
          _ = SemidirectProduct.inl (candidatePhi n hn
                (SemidirectProduct.inl ((mulT n hn ^ (2 : ℤ)) ((mulAlpha n β hβ).symm a)))) := by
              rw [candidatePhi_inl]
          _ = (SemidirectProduct.inr (Multiplicative.ofAdd 1) : CandidateG n hn) *
                SemidirectProduct.inl
                  (SemidirectProduct.inl ((mulT n hn ^ (2 : ℤ)) ((mulAlpha n β hβ).symm a))) *
                (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ := hv.symm
          _ = (SemidirectProduct.inr (Multiplicative.ofAdd 1) : CandidateG n hn) *
                (SemidirectProduct.inl (sK ^ (2 : ℤ)) *
                  SemidirectProduct.inl (SemidirectProduct.inl ((mulAlpha n β hβ).symm a)) *
                  (SemidirectProduct.inl (sK ^ (2 : ℤ)))⁻¹) *
                (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ := by
              rw [hstep]
          _ = wG * SemidirectProduct.inl (SemidirectProduct.inl ((mulAlpha n β hβ).symm a)) * wG⁻¹ := by
              simp only [wG, mul_inv_rev, mul_assoc]
      · apply multZ_hom_ext
        simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
          MulAut.conj_apply]
        rw [candidatePhi_cube_inr_one, map_mul, theta_symm_inr]
        have hts1 : θ.symm (SemidirectProduct.inl (Multiplicative.ofAdd (1 + tGen n + tGen n ^ 2))) =
            SemidirectProduct.inl (Multiplicative.ofAdd 1) := by
          ext
          · change Multiplicative.ofAdd (β * (1 + tGen n + tGen n ^ 2)) = Multiplicative.ofAdd 1
            apply Multiplicative.toAdd.injective
            simp [mul_comm β, hβ]
          · simp [θ, theta]
        rw [hts1]
        have hs : sK ^ (2 : ℤ) * sK * (sK ^ (2 : ℤ))⁻¹ = sK := by group
        have hstep : (SemidirectProduct.inl (sK ^ (2 : ℤ)) : CandidateG n hn) *
            SemidirectProduct.inl sK * (SemidirectProduct.inl (sK ^ (2 : ℤ)))⁻¹ =
            SemidirectProduct.inl sK := by
          rw [← map_inv, ← map_mul, ← map_mul, hs]
        have hv : (SemidirectProduct.inr (Multiplicative.ofAdd 1) : CandidateG n hn) *
            SemidirectProduct.inl sK *
            (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
            SemidirectProduct.inl (candidatePhi n hn sK) := by
          rw [← map_inv, ← SemidirectProduct.inl_aut]
          change SemidirectProduct.inl (((candidatePhi n hn ^ (1 : ℤ)) ^ (1 : ℤ)) sK) = _
          simp
        calc (SemidirectProduct.inl (SemidirectProduct.inl (Multiplicative.ofAdd 1) *
                SemidirectProduct.inr (Multiplicative.ofAdd 1)) : CandidateG n hn)
            = SemidirectProduct.inl (candidatePhi n hn sK) := by
              rw [candidatePhi_inr_one]
          _ = (SemidirectProduct.inr (Multiplicative.ofAdd 1) : CandidateG n hn) *
                SemidirectProduct.inl sK *
                (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ := hv.symm
          _ = (SemidirectProduct.inr (Multiplicative.ofAdd 1) : CandidateG n hn) *
                (SemidirectProduct.inl (sK ^ (2 : ℤ)) * SemidirectProduct.inl sK *
                  (SemidirectProduct.inl (sK ^ (2 : ℤ)))⁻¹) *
                (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ := by
              rw [hstep]
          _ = wG * SemidirectProduct.inl sK * wG⁻¹ := by
              simp only [wG, mul_inv_rev, mul_assoc]
    intro x
    simpa [MonoidHom.comp_apply, MulAut.conj_apply] using DFunLike.congr_fun heq x
  let psi : CandidateG n hn →* CandidateH n hn :=
    SemidirectProduct.lift
      ((SemidirectProduct.inl : CandidateK n hn →* CandidateH n hn).comp θ.toMonoidHom)
      (zpowHom wH)
      (fun g => by
        apply MonoidHom.ext
        intro x
        simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
          MulAut.conj_apply, zpowHom, MonoidHom.coe_mk, OneHom.coe_mk]
        change SemidirectProduct.inl (θ (((candidatePhi n hn ^ (1 : ℤ)) ^ g.toAdd) x)) = _
        rw [zpow_one]
        exact conj_zpow
          ((SemidirectProduct.inl : CandidateK n hn →* CandidateH n hn).comp θ.toMonoidHom)
          (candidatePhi n hn) wH hconjH g.toAdd x)
  let psiInv : CandidateH n hn →* CandidateG n hn :=
    SemidirectProduct.lift
      ((SemidirectProduct.inl : CandidateK n hn →* CandidateG n hn).comp θ.symm.toMonoidHom)
      (zpowHom wG)
      (fun g => by
        apply MonoidHom.ext
        intro x
        simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
          MulAut.conj_apply, zpowHom, MonoidHom.coe_mk, OneHom.coe_mk]
        change SemidirectProduct.inl (θ.symm (((candidatePhi n hn ^ (3 : ℤ)) ^ g.toAdd) x)) = _
        exact conj_zpow
          ((SemidirectProduct.inl : CandidateK n hn →* CandidateG n hn).comp θ.symm.toMonoidHom)
          (candidatePhi n hn ^ (3 : ℤ)) wG hconjG g.toAdd x)
  have hleft : psiInv.comp psi = MonoidHom.id _ := by
    apply SemidirectProduct.hom_ext
    · apply MonoidHom.ext
      intro x
      simp [psi, psiInv]
    · apply multZ_hom_ext
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, psi, SemidirectProduct.lift_inr,
        zpowHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_one]
      simp only [wH, map_mul, psiInv, SemidirectProduct.lift_inr, SemidirectProduct.lift_inl,
        MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        zpowHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_one]
      rw [map_zpow, theta_symm_inr]
      simp only [wG, sK, map_zpow, mul_assoc]
      group
  have hright : psi.comp psiInv = MonoidHom.id _ := by
    apply SemidirectProduct.hom_ext
    · apply MonoidHom.ext
      intro x
      simp [psi, psiInv]
    · apply multZ_hom_ext
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, psiInv, SemidirectProduct.lift_inr,
        zpowHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_one]
      simp only [wG, map_mul, psi, SemidirectProduct.lift_inr, SemidirectProduct.lift_inl,
        MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        zpowHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_one]
      rw [map_zpow, theta_inr]
      simp only [wH, sK, map_zpow, mul_assoc]
      group
  exact
    ⟨{ toFun := psi
       invFun := psiInv
       left_inv := fun x => DFunLike.congr_fun hleft x
       right_inv := fun x => DFunLike.congr_fun hright x
       map_mul' := psi.map_mul }⟩

lemma candidateIso_nonempty (n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime n 3) :
    Nonempty (CandidateG n hn ≃* CandidateH n hn) := by
  obtain ⟨β, hβ⟩ := alpha_unit n hcop
  exact candidateIso_of_unit n hn β hβ

end OMA.Mo120315Candidate

theorem OMA.solution : type_of% @OMA.S_mo_120315_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · have : Group.FG (OMA.Mo120315Parent.Grp 1) := OMA.Mo120315Parent.fg_sdp _
    have : Group.FG (OMA.Mo120315Parent.Grp 2) := OMA.Mo120315Parent.fg_sdp _
    exact ⟨OMA.Mo120315Parent.Grp 1, OMA.Mo120315Parent.Grp 2, inferInstance, inferInstance,
      inferInstance, inferInstance, OMA.Mo120315Parent.tf 1, OMA.Mo120315Parent.tf 2,
      OMA.Mo120315Parent.va 1, OMA.Mo120315Parent.va 2, OMA.Mo120315Parent.not_iso,
      ⟨OMA.Mo120315Parent.isoZ⟩⟩
  · exact OMA.Mo120315Candidate.candidateIso_nonempty 5 (Nat.zero_lt_succ 4) (by decide)
  · intro n hn hcop
    exact OMA.Mo120315Candidate.candidateIso_nonempty n hn hcop

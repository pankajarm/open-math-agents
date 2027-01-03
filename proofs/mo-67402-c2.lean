import OMAStatements.S_mo_67402_c2
import Mathlib

/-!
# Proof for `mo-67402-c2`: Torsion - subgroup and quotient (Questions 1 and 2)

Credit: @pankajarm (corrected edition and proof of Question 1); extending parent statement
`mo-67402` (PR #150818, blob `b35c5d095d84`) and first and sole proof on upstream `main`
(receipt 20809, blob `b0d558ada884`) by `@StanislavHronek94`.

Part 1 preserves `@StanislavHronek94`'s dihedral-product witness for Question 2.
Part 2 settles Question 1 affirmatively by constructing a 2-generated pro-2 group `G₁`
inside `∏ k : ℕ, Hk k`, where `Hk k` is the finite central-extension 2-group on
`ZMod (2^(k+1)) × (ZMod (2^(k+3)) → ZMod (2^(k+1))) × ZMod (2^(k+3))` with shift-invariant
bilinear cocycle `β_k(u, w) = ∑ i, u i * w (i + 2^k)`. Compatible projections force every
torsion element of `G₁` to lie in the central abelian kernel `{t = 0, v = 0}`, making the
torsion set `T` a subgroup, while the commutators `w_m = [x, y^(2^m) x y^(-2^m)] ∈ T` have
Kronecker-delta coordinates `δ_{m,k}` in the center, so their finite products converge to the
non-torsion element `(1, 1, 1, …) ∈ closure T \ T`.
-/

namespace OMA_mo_67402_c2_Parent

open DihedralGroup

private abbrev D (k : ℕ) := DihedralGroup (2 ^ (k + 1))

local instance (n : ℕ) : TopologicalSpace (DihedralGroup n) := ⊥
local instance (n : ℕ) : DiscreteTopology (DihedralGroup n) := ⟨rfl⟩

private abbrev L (k : ℕ) := D k × D k × D k
private abbrev P := ∀ k : ℕ, L k

private def c2 (k : ℕ) : ZMod (2 ^ (k + 1)) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2)

private lemma oa11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := rfl

@[local simp] private lemma c2_two (k : ℕ) : c2 k 2 = 0 := by rw [map_ofNat]; rfl

private def par (k : ℕ) : D k →* Multiplicative (ZMod 2) where
  toFun x := match x with
    | r i => Multiplicative.ofAdd (c2 k i)
    | sr i => Multiplicative.ofAdd (c2 k i)
  map_one' := by show Multiplicative.ofAdd (c2 k 0) = 1; simp
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;>
    · simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_ofAdd, map_add, map_sub]
      try (generalize c2 k i = a; generalize c2 k j = b; revert a b; decide)

private def refl (k : ℕ) : D k →* Multiplicative (ZMod 2) where
  toFun x := match x with
    | r _ => 1
    | sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;> first | rfl | exact oa11.symm

@[local simp] private lemma par_r (k : ℕ) (i : ZMod (2 ^ (k + 1))) :
    par k (r i) = Multiplicative.ofAdd (c2 k i) := rfl
@[local simp] private lemma par_sr (k : ℕ) (i : ZMod (2 ^ (k + 1))) :
    par k (sr i) = Multiplicative.ofAdd (c2 k i) := rfl
@[local simp] private lemma refl_r (k : ℕ) (i : ZMod (2 ^ (k + 1))) : refl k (r i) = 1 := rfl
@[local simp] private lemma refl_sr (k : ℕ) (i : ZMod (2 ^ (k + 1))) :
    refl k (sr i) = Multiplicative.ofAdd 1 := rfl

private lemma oa2 : Multiplicative.ofAdd (2 : ZMod 2) = 1 := rfl

private def cond (k : ℕ) (q : L 0 × L k) : Prop :=
  par k q.2.1 = par 0 q.1.1 ∧ par k q.2.2.1 = par 0 q.1.1 ∧
    par k q.2.2.2 = par 0 q.1.1 ∧ refl k q.2.1 * refl k q.2.2.1 * refl k q.2.2.2 = 1

private def Inv : Subgroup P where
  carrier := {x | ∀ k, cond k (x 0, x k)}
  one_mem' k := by simp [cond]
  mul_mem' {x y} hx hy k := by
    obtain ⟨h1, h2, h3, h4⟩ := hx k
    obtain ⟨h1', h2', h3', h4'⟩ := hy k
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.mul_apply, Prod.fst_mul, map_mul] at *; rw [h1, h1']
    · simp only [Pi.mul_apply, Prod.fst_mul, Prod.snd_mul, map_mul] at *; rw [h2, h2']
    · simp only [Pi.mul_apply, Prod.fst_mul, Prod.snd_mul, map_mul] at *; rw [h3, h3']
    · simp only [Pi.mul_apply, Prod.fst_mul, Prod.snd_mul, map_mul] at *
      have := congrArg₂ (· * ·) h4 h4'
      simp only [one_mul] at this
      rw [← this]; ac_rfl
  inv_mem' {x} hx k := by
    obtain ⟨h1, h2, h3, h4⟩ := hx k
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Pi.inv_apply, Prod.fst_inv, map_inv] at *; rw [h1]
    · simp only [Pi.inv_apply, Prod.fst_inv, Prod.snd_inv, map_inv] at *; rw [h2]
    · simp only [Pi.inv_apply, Prod.fst_inv, Prod.snd_inv, map_inv] at *; rw [h3]
    · simp only [Pi.inv_apply, Prod.fst_inv, Prod.snd_inv, map_inv] at *
      rw [← mul_inv, ← mul_inv, h4, inv_one]

private lemma isClosed_Inv : IsClosed (Inv : Set P) := by
  have : (Inv : Set P) = ⋂ k, (fun x : P => (x 0, x k)) ⁻¹' {q | cond k q} := by
    ext x; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]; exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun k => (isClosed_discrete _).preimage (by fun_prop)

private lemma mem_Inv {x : P} (hx : x ∈ Inv) (k : ℕ) : cond k (x 0, x k) := hx k

private def g : P := fun _ => (r 1, r 1, r 1)
private def A : P := fun _ => (sr 0, sr 0, 1)
private def B : P := fun _ => (1, sr 2, sr 0)
private def C : P := fun _ => (sr 2, 1, sr 2)

private lemma A_sq : A ^ 2 = 1 := by
  funext k; simp [A, pow_two, sr_mul_sr, Prod.ext_iff]
private lemma B_sq : B ^ 2 = 1 := by
  funext k; simp [B, pow_two, sr_mul_sr, Prod.ext_iff]
private lemma C_sq : C ^ 2 = 1 := by
  funext k; simp [C, pow_two, sr_mul_sr, Prod.ext_iff]
private lemma ABC : A * B * C = g ^ 2 := by
  funext k; simp [A, B, C, g, pow_two, sr_mul_sr, r_mul_r, one_add_one_eq_two]

private def gens : Set P := {g, A, B, C}

private lemma gens_le_Inv : gens ⊆ (Inv : Set P) := by
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl <;> intro k <;>
    (simp [cond, g, A, B, C, oa11]; try (rw [c2_two]; rfl))

private def K : Subgroup P := Subgroup.closure gens
private def H : Subgroup P := K.topologicalClosure

private lemma H_le_Inv : H ≤ Inv :=
  Subgroup.topologicalClosure_minimal K ((Subgroup.closure_le _).mpr gens_le_Inv) isClosed_Inv

private lemma odd_r_dvd {k : ℕ} {j : ZMod (2 ^ (k + 1))} (hj : c2 k j = 1) {n : ℕ}
    (hn : (r j : D k) ^ n = 1) : 2 ^ (k + 1) ∣ n := by
  have h := orderOf_dvd_of_pow_eq_one hn
  rw [orderOf_r] at h
  have hv : ((j.val : ℕ) : ZMod 2) = ((1 : ℕ) : ZMod 2) := by
    rw [Nat.cast_one, ← hj, c2, ZMod.castHom_apply, ZMod.cast_eq_val]
  have hodd : Odd j.val := by
    rw [ZMod.natCast_eq_natCast_iff'] at hv
    exact Nat.odd_iff.mpr hv
  have hcop : Nat.Coprime (2 ^ (k + 1)) j.val :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd)
  rwa [hcop.gcd_eq_one, Nat.div_one] at h

private lemma refl_ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide

private lemma torsion_even {x : P} (hx : x ∈ Inv) {n : ℕ} (hn : 0 < n) (hxn : x ^ n = 1) :
    par 0 (x 0).1 = 1 := by
  by_contra hp
  have hp' : par 0 (x 0).1 = Multiplicative.ofAdd 1 := by
    generalize par 0 (x 0).1 = a at hp ⊢; revert a; decide
  obtain ⟨h1, h2, h3, h4⟩ := mem_Inv hx n
  dsimp only at h1 h2 h3 h4
  have hxk : (x n) ^ n = 1 := by rw [← Pi.pow_apply, hxn]; rfl
  have hk : ∀ y : D n, y ^ n = 1 → par n y = Multiplicative.ofAdd 1 → ∃ j, y = sr j := by
    intro y hy hpy
    rcases y with j | j
    · exfalso
      have hj : c2 n j = 1 := Multiplicative.ofAdd.injective hpy
      have hd := Nat.le_of_dvd hn (odd_r_dvd hj hy)
      have h1 := n.lt_two_pow_self
      have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ n)
      omega
    · exact ⟨j, rfl⟩
  obtain ⟨a, ha⟩ := hk _ (by simpa using congrArg Prod.fst hxk) (h1.trans hp')
  obtain ⟨b, hb⟩ := hk _ (by simpa using congrArg (fun q => q.2.1) hxk) (h2.trans hp')
  obtain ⟨c, hc⟩ := hk _ (by simpa using congrArg (fun q => q.2.2) hxk) (h3.trans hp')
  rw [ha, hb, hc, refl_sr, refl_sr, refl_sr, oa11, one_mul] at h4
  exact refl_ne h4

local instance : CompactSpace H :=
  isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure K).isCompact

private def G : ProfiniteGrp.{0} := ProfiniteGrp.of H

private lemma card_L (i : ℕ) : Nat.card (L i) = 2 ^ (3 * (i + 2)) := by
  simp only [L, D, Nat.card_prod, DihedralGroup.nat_card]; ring

private lemma proP (N : Subgroup H) (_hN : N.Normal) (ho : IsOpen (N : Set H)) :
    ∃ k : ℕ, N.index = 2 ^ k := by
  obtain ⟨U, hU, hUN⟩ := isOpen_induced_iff.mp ho
  have h1 : (1 : P) ∈ U := by
    have : (1 : H) ∈ (N : Set H) := N.one_mem
    rw [← hUN] at this; exact this
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU 1 h1
  let f : H →* (∀ i : I, L i) :=
    (MonoidHom.pi fun i : I => Pi.evalMonoidHom L (i : ℕ)).comp H.subtype
  have hker : f.ker ≤ N := by
    intro x hx
    have hx' : ∀ i ∈ I, (x : P) i = 1 := fun i hi => congrFun hx ⟨i, hi⟩
    have hxU : (x : P) ∈ U := hsub (fun i hi => by rw [hx' i hi]; exact (hu i hi).2)
    rw [← SetLike.mem_coe, ← hUN]; exact hxU
  have hdvd : N.index ∣ f.ker.index := Subgroup.index_dvd_of_le hker
  rw [Subgroup.index_ker] at hdvd
  have hcard : Nat.card (∀ i : I, L i) = 2 ^ (∑ i : I, 3 * ((i : ℕ) + 2)) := by
    rw [Nat.card_pi]; simp_rw [card_L]; rw [Finset.prod_pow_eq_pow_sum]
  have h2 : Nat.card f.range ∣ 2 ^ (∑ i : I, 3 * ((i : ℕ) + 2)) :=
    hcard ▸ Subgroup.card_subgroup_dvd_card _
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hdvd.trans h2)
  exact ⟨k, hk⟩

private lemma g_mem : g ∈ H := K.le_topologicalClosure (Subgroup.subset_closure (by simp [gens]))
private lemma A_mem : A ∈ H := K.le_topologicalClosure (Subgroup.subset_closure (by simp [gens]))
private lemma B_mem : B ∈ H := K.le_topologicalClosure (Subgroup.subset_closure (by simp [gens]))
private lemma C_mem : C ∈ H := K.le_topologicalClosure (Subgroup.subset_closure (by simp [gens]))

private lemma topFG : ∃ S : Finset H, (Subgroup.closure (S : Set H)).topologicalClosure = ⊤ := by
  classical
  let S : Finset H := {⟨g, g_mem⟩, ⟨A, A_mem⟩, ⟨B, B_mem⟩, ⟨C, C_mem⟩}
  refine ⟨S, ?_⟩
  have himg : Subtype.val '' ((Subgroup.closure (S : Set H) : Subgroup H) : Set H) = (K : Set P) := by
    have := MonoidHom.map_closure H.subtype (S : Set H)
    show ((Subgroup.closure (S : Set H)).map H.subtype : Set P) =
      ((Subgroup.closure gens : Subgroup P) : Set P)
    rw [this]
    congr 2
    ext x; simp [S, gens, eq_comm]
  rw [eq_top_iff]
  intro x _
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe,
    Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  erw [himg]
  rw [← Subgroup.topologicalClosure_coe]
  exact x.2

private def φ0 : P →* Multiplicative (ZMod 2) :=
  (par 0).comp ((MonoidHom.fst _ _).comp (Pi.evalMonoidHom L 0))

private lemma isClosed_ker_φ0 : IsClosed (φ0.ker : Set P) := by
  have : (φ0.ker : Set P) = (fun x : P => x 0) ⁻¹' {y | par 0 y.1 = 1} := rfl
  rw [this]
  exact (isClosed_discrete _).preimage (continuous_apply 0)

private def E : Subgroup H := φ0.ker.comap H.subtype

private lemma isClosed_E : IsClosed (E : Set H) :=
  isClosed_ker_φ0.preimage continuous_subtype_val

private lemma closure_T_le_E : (Subgroup.closure {x : H | IsOfFinOrder x}).topologicalClosure ≤ E := by
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr ?_) isClosed_E
  intro x hx
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have hxn' : (x : P) ^ n = 1 := by simpa using congrArg Subtype.val hxn
  exact torsion_even (H_le_Inv x.2) hn hxn'

private lemma not_mem : (⟨g, g_mem⟩ : H) ∉
    (Subgroup.closure {x : H | IsOfFinOrder x}).topologicalClosure := by
  intro hmem
  have h := closure_T_le_E hmem
  change par 0 (r 1) = 1 at h
  rw [par_r, map_one] at h
  exact refl_ne h

private lemma fin_of_sq {x : H} (hx : x ^ 2 = 1) : x ∈ Subgroup.closure {x : H | IsOfFinOrder x} :=
  Subgroup.subset_closure (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, hx⟩)

private lemma sq_mem : (⟨g, g_mem⟩ : H) ^ 2 ∈
    (Subgroup.closure {x : H | IsOfFinOrder x}).topologicalClosure := by
  have e : (⟨g, g_mem⟩ : H) ^ 2 = ⟨A, A_mem⟩ * ⟨B, B_mem⟩ * ⟨C, C_mem⟩ :=
    Subtype.ext ABC.symm
  rw [e]
  refine Subgroup.le_topologicalClosure _ (mul_mem (mul_mem ?_ ?_) ?_)
  · exact fin_of_sq (Subtype.ext A_sq)
  · exact fin_of_sq (Subtype.ext B_sq)
  · exact fin_of_sq (Subtype.ext C_sq)

theorem question2 :
    ∃ (p : ℕ) (G : ProfiniteGrp.{0}), p.Prime ∧
      (∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ k : ℕ, N.index = p ^ k) ∧
      (∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) ∧
      ∃ g : G, g ∉ (Subgroup.closure {x : G | IsOfFinOrder x}).topologicalClosure ∧
        ∃ n : ℕ, 0 < n ∧ g ^ n ∈ (Subgroup.closure {x : G | IsOfFinOrder x}).topologicalClosure :=
  ⟨2, G, Nat.prime_two, proP, topFG, ⟨g, g_mem⟩, not_mem, 2, two_pos, sq_mem⟩

end OMA_mo_67402_c2_Parent

namespace OMA_mo_67402_c2_Q1

open Filter Topology

private abbrev Mk (k : ℕ) := ZMod (2 ^ (k + 1))
private abbrev Ck (k : ℕ) := ZMod (2 ^ (k + 3))
private abbrev Vk (k : ℕ) := Ck k → Mk k

private def shift (k : ℕ) (t : Ck k) (v : Vk k) : Vk k := fun i => v (i - t)

private lemma shift_zero (k : ℕ) (v : Vk k) : shift k 0 v = v := by
  funext i; simp [shift]

private lemma shift_add (k : ℕ) (t₁ t₂ : Ck k) (v : Vk k) :
    shift k (t₁ + t₂) v = shift k t₁ (shift k t₂ v) := by
  funext i; simp [shift, sub_sub]

private lemma shift_vzero (k : ℕ) (t : Ck k) : shift k t 0 = 0 := by
  funext i; rfl

private lemma shift_vadd (k : ℕ) (t : Ck k) (u w : Vk k) :
    shift k t (u + w) = shift k t u + shift k t w := by
  funext i; rfl

private lemma shift_vneg (k : ℕ) (t : Ck k) (u : Vk k) :
    shift k t (-u) = -shift k t u := by
  funext i; rfl

private def beta (k : ℕ) (u w : Vk k) : Mk k :=
  ∑ i : Ck k, u i * w (i + ((2 ^ k : ℕ) : Ck k))

private lemma beta_zero_left (k : ℕ) (w : Vk k) : beta k 0 w = 0 := by
  simp [beta]

private lemma beta_zero_right (k : ℕ) (u : Vk k) : beta k u 0 = 0 := by
  simp [beta]

private lemma beta_add_left (k : ℕ) (u₁ u₂ w : Vk k) :
    beta k (u₁ + u₂) w = beta k u₁ w + beta k u₂ w := by
  simp only [beta, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma beta_add_right (k : ℕ) (u w₁ w₂ : Vk k) :
    beta k u (w₁ + w₂) = beta k u w₁ + beta k u w₂ := by
  simp only [beta, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma beta_neg_left (k : ℕ) (u w : Vk k) :
    beta k (-u) w = -beta k u w := by
  simp only [beta, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma beta_shift (k : ℕ) (t : Ck k) (u w : Vk k) :
    beta k (shift k t u) (shift k t w) = beta k u w := by
  unfold beta shift
  refine Fintype.sum_equiv (Equiv.subRight t) _ _ fun i => ?_
  simp only [Equiv.subRight_apply]
  congr 2
  ring

private structure Hk (k : ℕ) where
  z : Mk k
  v : Vk k
  t : Ck k

private lemma Hk.ext {k : ℕ} {a b : Hk k} (hz : a.z = b.z) (hv : a.v = b.v) (ht : a.t = b.t) :
    a = b := by
  cases a; cases b; cases hz; cases hv; cases ht; rfl

private def Hk.equivProd (k : ℕ) : Hk k ≃ Mk k × Vk k × Ck k where
  toFun a := (a.z, a.v, a.t)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by rcases p with ⟨z, v, t⟩; rfl

local instance (k : ℕ) : Fintype (Hk k) := Fintype.ofEquiv _ (Hk.equivProd k).symm
local instance (k : ℕ) : Finite (Hk k) := Finite.of_fintype (Hk k)
local instance (k : ℕ) : TopologicalSpace (Hk k) := ⊥
local instance (k : ℕ) : DiscreteTopology (Hk k) := ⟨rfl⟩

private lemma card_Hk (k : ℕ) :
    Nat.card (Hk k) = 2 ^ ((k + 1) + (k + 1) * 2 ^ (k + 3) + (k + 3)) := by
  rw [Nat.card_congr (Hk.equivProd k), Nat.card_prod, Nat.card_prod, Nat.card_fun,
    Nat.card_zmod, Nat.card_zmod, ← pow_mul, ← pow_add, ← pow_add]
  congr 1; ring

local instance (k : ℕ) : One (Hk k) := ⟨⟨0, 0, 0⟩⟩
local instance (k : ℕ) : Mul (Hk k) :=
  ⟨fun a b => ⟨a.z + b.z + beta k a.v (shift k a.t b.v), a.v + shift k a.t b.v, a.t + b.t⟩⟩
local instance (k : ℕ) : Inv (Hk k) :=
  ⟨fun a => ⟨-a.z + beta k a.v a.v, -shift k (-a.t) a.v, -a.t⟩⟩

private lemma Hk.one_z (k : ℕ) : (1 : Hk k).z = 0 := rfl
private lemma Hk.one_v (k : ℕ) : (1 : Hk k).v = 0 := rfl
private lemma Hk.one_t (k : ℕ) : (1 : Hk k).t = 0 := rfl
private lemma Hk.mul_z (k : ℕ) (a b : Hk k) :
    (a * b).z = a.z + b.z + beta k a.v (shift k a.t b.v) := rfl
private lemma Hk.mul_v (k : ℕ) (a b : Hk k) :
    (a * b).v = a.v + shift k a.t b.v := rfl
private lemma Hk.mul_t (k : ℕ) (a b : Hk k) :
    (a * b).t = a.t + b.t := rfl
private lemma Hk.inv_z (k : ℕ) (a : Hk k) : (a⁻¹).z = -a.z + beta k a.v a.v := rfl
private lemma Hk.inv_v (k : ℕ) (a : Hk k) : (a⁻¹).v = -shift k (-a.t) a.v := rfl
private lemma Hk.inv_t (k : ℕ) (a : Hk k) : (a⁻¹).t = -a.t := rfl

local instance (k : ℕ) : Group (Hk k) where
  mul_assoc a b c := by
    apply Hk.ext
    · simp only [Hk.mul_z, Hk.mul_v, Hk.mul_t, shift_add, shift_vadd, beta_add_left,
        beta_add_right, beta_shift]
      ring
    · simp only [Hk.mul_v, Hk.mul_t, shift_vadd, shift_add, add_assoc]
    · simp only [Hk.mul_t, add_assoc]
  one_mul a := by
    apply Hk.ext
    · simp only [Hk.mul_z, Hk.one_z, Hk.one_v, Hk.one_t, beta_zero_left, zero_add, add_zero]
    · simp only [Hk.mul_v, Hk.one_v, Hk.one_t, shift_zero, zero_add]
    · simp only [Hk.mul_t, Hk.one_t, zero_add]
  mul_one a := by
    apply Hk.ext
    · simp only [Hk.mul_z, Hk.one_z, Hk.one_v, shift_vzero, beta_zero_right, add_zero]
    · simp only [Hk.mul_v, Hk.one_v, shift_vzero, add_zero]
    · simp only [Hk.mul_t, Hk.one_t, add_zero]
  inv_mul_cancel a := by
    apply Hk.ext
    · simp only [Hk.mul_z, Hk.inv_z, Hk.inv_v, Hk.inv_t, Hk.one_z, beta_neg_left, beta_shift]
      ring
    · simp only [Hk.mul_v, Hk.inv_v, Hk.inv_t, Hk.one_v, neg_add_cancel]
    · simp only [Hk.mul_t, Hk.inv_t, Hk.one_t, neg_add_cancel]

private lemma Hk.pow_t (k : ℕ) (a : Hk k) (n : ℕ) : (a ^ n).t = n • a.t := by
  induction n with
  | zero => simp [Hk.one_t]
  | succ n ih => rw [pow_succ, Hk.mul_t, ih, succ_nsmul]

private lemma Hk.pow_v_of_t_zero (k : ℕ) (a : Hk k) (ht : a.t = 0) (n : ℕ) :
    (a ^ n).v = n • a.v := by
  induction n with
  | zero => simp [Hk.one_v]
  | succ n ih =>
    rw [pow_succ, Hk.mul_v, ih, Hk.pow_t, ht, smul_zero, shift_zero, succ_nsmul]

private lemma Hk.pow_z_of_v_zero (k : ℕ) (a : Hk k) (hv : a.v = 0) (n : ℕ) :
    (a ^ n).z = n • a.z := by
  have hv_pow : ∀ m : ℕ, (a ^ m).v = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, Hk.mul_v, ih, hv, shift_vzero, add_zero]
  induction n with
  | zero => simp [Hk.one_z]
  | succ n ih =>
    rw [pow_succ, Hk.mul_z, ih, hv_pow n, beta_zero_left, add_zero, succ_nsmul]

/-! ## Ambient product `P`, compatibility projections, and 2-generated closed subgroup `H` -/

private abbrev P := ∀ k : ℕ, Hk k

private def projC (k : ℕ) : Ck (k + 1) →+* Ck k :=
  ZMod.castHom (pow_dvd_pow 2 (by omega)) (Ck k)

private def projM (k : ℕ) : Mk (k + 1) →+* Mk k :=
  ZMod.castHom (pow_dvd_pow 2 (by omega)) (Mk k)

private def projV (k : ℕ) (f : Vk (k + 1)) : Vk k :=
  fun i => ∑ j ∈ Finset.univ.filter (fun j : Ck (k + 1) => projC k j = i), projM k (f j)

private lemma projV_zero (k : ℕ) : projV k 0 = 0 := by
  funext i; simp [projV]

private lemma projV_add (k : ℕ) (u w : Vk (k + 1)) :
    projV k (u + w) = projV k u + projV k w := by
  funext i
  simp only [projV, Pi.add_apply, map_add, Finset.sum_add_distrib]

private lemma projV_neg (k : ℕ) (u : Vk (k + 1)) :
    projV k (-u) = -projV k u := by
  funext i
  simp only [projV, Pi.neg_apply, map_neg, Finset.sum_neg_distrib]

private lemma projV_nsmul (k : ℕ) (n : ℕ) (u : Vk (k + 1)) :
    projV k (n • u) = n • projV k u := by
  induction n with
  | zero => simp [projV_zero]
  | succ n ih => rw [succ_nsmul, projV_add, ih, succ_nsmul]

private lemma projV_shift (k : ℕ) (t : Ck (k + 1)) (u : Vk (k + 1)) :
    projV k (shift (k + 1) t u) = shift k (projC k t) (projV k u) := by
  funext i
  unfold projV shift
  refine Finset.sum_nbij (fun j => j - t) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [map_sub, hj]
  · intro j₁ _ j₂ _ heq
    exact sub_left_injective heq
  · intro j' hj'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    refine ⟨j' + t, ?_, by simp⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_add, hj', sub_add_cancel]
  · intro j _; rfl

private def e0 (k : ℕ) : Vk k := fun i => if i = 0 then 1 else 0

private lemma projV_e0 (k : ℕ) : projV k (e0 (k + 1)) = e0 k := by
  funext i
  unfold projV e0
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl, Finset.sum_eq_single (0 : Ck (k + 1))]
    · simp
    · intro j _ hj0; simp [hj0]
    · intro h0; exfalso; apply h0; simp
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj0 : j ≠ 0 := by intro h; rw [h, map_zero] at hj; exact hi hj.symm
    simp [hj0]

private def Compat : Subgroup P where
  carrier := {g : P | ∀ k : ℕ, projC k (g (k + 1)).t = (g k).t ∧ projV k (g (k + 1)).v = (g k).v}
  one_mem' k := by
    exact ⟨map_zero _, projV_zero k⟩
  mul_mem' {a b} ha hb k := by
    obtain ⟨hat, hav⟩ := ha k
    obtain ⟨hbt, hbv⟩ := hb k
    constructor
    · change projC k ((a (k + 1)).t + (b (k + 1)).t) = (a k).t + (b k).t
      rw [map_add, hat, hbt]
    · change projV k ((a (k + 1)).v + shift (k + 1) (a (k + 1)).t (b (k + 1)).v) =
        (a k).v + shift k (a k).t (b k).v
      rw [projV_add, hav, projV_shift, hat, hbv]
  inv_mem' {a} ha k := by
    obtain ⟨hat, hav⟩ := ha k
    constructor
    · change projC k (-(a (k + 1)).t) = -(a k).t
      rw [map_neg, hat]
    · change projV k (-shift (k + 1) (-(a (k + 1)).t) (a (k + 1)).v) =
        -shift k (-(a k).t) (a k).v
      rw [projV_neg, projV_shift, map_neg, hat, hav]

private lemma isClosed_Compat : IsClosed (Compat : Set P) := by
  have : (Compat : Set P) =
      ⋂ k : ℕ, (fun g : P => (g k, g (k + 1))) ⁻¹'
        {q : Hk k × Hk (k + 1) | projC k q.2.t = q.1.t ∧ projV k q.2.v = q.1.v} := by
    ext g; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]; exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun k => (isClosed_discrete _).preimage (by fun_prop)

private def genX : P := fun k => ⟨0, e0 k, 0⟩
private def genY : P := fun _ => ⟨0, 0, 1⟩

private def K : Subgroup P := Subgroup.closure ({genX, genY} : Set P)
private def H : Subgroup P := K.topologicalClosure

private lemma H_le_Compat : H ≤ Compat := by
  refine Subgroup.topologicalClosure_minimal K ((Subgroup.closure_le _).mpr ?_) isClosed_Compat
  intro g hg
  rcases hg with rfl | rfl
  · intro k; exact ⟨map_zero _, projV_e0 k⟩
  · intro k; exact ⟨map_one _, projV_zero k⟩

local instance : CompactSpace H :=
  isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure K).isCompact

private def G1 : ProfiniteGrp.{0} := ProfiniteGrp.of H

private lemma proP (N : Subgroup H) (_hN : N.Normal) (ho : IsOpen (N : Set H)) :
    ∃ k : ℕ, N.index = 2 ^ k := by
  obtain ⟨U, hU, hUN⟩ := isOpen_induced_iff.mp ho
  have h1 : (1 : P) ∈ U := by
    have : (1 : H) ∈ (N : Set H) := N.one_mem
    rw [← hUN] at this; exact this
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU 1 h1
  let f : H →* (∀ i : I, Hk i) :=
    (MonoidHom.pi fun i : I => Pi.evalMonoidHom Hk (i : ℕ)).comp H.subtype
  have hker : f.ker ≤ N := by
    intro x hx
    have hx' : ∀ i ∈ I, (x : P) i = 1 := fun i hi => congrFun hx ⟨i, hi⟩
    have hxU : (x : P) ∈ U := hsub (fun i hi => by rw [hx' i hi]; exact (hu i hi).2)
    rw [← SetLike.mem_coe, ← hUN]; exact hxU
  have hdvd : N.index ∣ f.ker.index := Subgroup.index_dvd_of_le hker
  rw [Subgroup.index_ker] at hdvd
  have hcard : Nat.card (∀ i : I, Hk i) =
      2 ^ (∑ i : I, (((i : ℕ) + 1) + ((i : ℕ) + 1) * 2 ^ ((i : ℕ) + 3) + ((i : ℕ) + 3))) := by
    rw [Nat.card_pi]; simp_rw [card_Hk]; rw [Finset.prod_pow_eq_pow_sum]
  have h2 : Nat.card f.range ∣
      2 ^ (∑ i : I, (((i : ℕ) + 1) + ((i : ℕ) + 1) * 2 ^ ((i : ℕ) + 3) + ((i : ℕ) + 3))) :=
    hcard ▸ Subgroup.card_subgroup_dvd_card _
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hdvd.trans h2)
  exact ⟨k, hk⟩

private lemma genX_mem : genX ∈ H := K.le_topologicalClosure (Subgroup.subset_closure (by simp))
private lemma genY_mem : genY ∈ H := K.le_topologicalClosure (Subgroup.subset_closure (by simp))

private lemma topFG : ∃ S : Finset H, (Subgroup.closure (S : Set H)).topologicalClosure = ⊤ := by
  classical
  let S : Finset H := {⟨genX, genX_mem⟩, ⟨genY, genY_mem⟩}
  refine ⟨S, ?_⟩
  have himg : Subtype.val '' ((Subgroup.closure (S : Set H) : Subgroup H) : Set H) = (K : Set P) := by
    have := MonoidHom.map_closure H.subtype (S : Set H)
    show ((Subgroup.closure (S : Set H)).map H.subtype : Set P) =
      ((Subgroup.closure ({genX, genY} : Set P) : Subgroup P) : Set P)
    rw [this]
    congr 2
    ext x; simp [S, eq_comm]
  rw [eq_top_iff]
  intro x _
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe,
    Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  erw [himg]
  rw [← Subgroup.topologicalClosure_coe]
  exact x.2

/-! ## Every torsion element of `H` lies in the central abelian kernel `{t = 0, v = 0}` -/

private lemma zmod_two_mul_cast_zero {d : ℕ} {x : ZMod (2 ^ (d + 1))} (hx : 2 • x = 0) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ d)) (ZMod (2 ^ d)) x = 0 := by
  have hx' : (2 : ZMod (2 ^ (d + 1))) * x = 0 := by
    simpa [nsmul_eq_mul] using hx
  have hcast : ((2 * x.val : ℕ) : ZMod (2 ^ (d + 1))) = 0 := by
    rw [Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val]
    exact hx'
  have hdvd : 2 ^ (d + 1) ∣ 2 * x.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hdvd2 : 2 * 2 ^ d ∣ 2 * x.val := by
    have hpow : 2 * 2 ^ d = 2 ^ (d + 1) := (pow_succ' 2 d).symm
    exact hpow.symm ▸ hdvd
  have hdvd' : 2 ^ d ∣ x.val := (mul_dvd_mul_iff_left two_ne_zero).mp hdvd2
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  exact hdvd'

private lemma zmod_odd_nsmul_eq_zero {d m : ℕ} (hm : Odd m) {x : ZMod (2 ^ d)} (hx : m • x = 0) :
    x = 0 := by
  have hcop : Nat.Coprime m (2 ^ d) :=
    Nat.Coprime.pow_right d (Nat.coprime_two_right.mpr hm)
  have hu : IsUnit (m : ZMod (2 ^ d)) := (ZMod.isUnit_iff_coprime m (2 ^ d)).mpr hcop
  rw [nsmul_eq_mul] at hx
  exact hu.mul_left_cancel (by rw [hx, mul_zero])

private lemma compat_t_zero_of_two_pow {t : ∀ k : ℕ, Ck k}
    (hc : ∀ k, projC k (t (k + 1)) = t k) :
    ∀ r : ℕ, (∀ k, (2 ^ r) • t k = 0) → ∀ k, t k = 0 := by
  intro r
  induction r with
  | zero => intro h k; simpa using h k
  | succ r ih =>
    intro h
    refine ih fun k => ?_
    have h2 : 2 • ((2 ^ r) • t (k + 1)) = 0 := by
      rw [← mul_nsmul, ← pow_succ]
      exact h (k + 1)
    have hcast := zmod_two_mul_cast_zero h2
    have hmap : projC k ((2 ^ r) • t (k + 1)) = (2 ^ r) • t k := by
      rw [map_nsmul, hc k]
    rw [← hmap]
    exact hcast

private lemma compat_v_zero_of_two_pow {v : ∀ k : ℕ, Vk k}
    (hc : ∀ k, projV k (v (k + 1)) = v k) :
    ∀ r : ℕ, (∀ k, (2 ^ r) • v k = 0) → ∀ k, v k = 0 := by
  intro r
  induction r with
  | zero => intro h k; simpa using h k
  | succ r ih =>
    intro h
    refine ih fun k => ?_
    have h2 : ∀ j : Ck (k + 1), 2 • (((2 ^ r) • v (k + 1)) j) = 0 := by
      intro j
      have h' := congrFun (h (k + 1)) j
      simp only [Pi.smul_apply, Pi.zero_apply] at h' ⊢
      rw [← mul_nsmul, ← pow_succ]
      exact h'
    have hpv : projV k ((2 ^ r) • v (k + 1)) = 0 := by
      funext i
      unfold projV
      refine Finset.sum_eq_zero fun j _ => ?_
      exact zmod_two_mul_cast_zero (h2 j)
    rw [projV_nsmul, hc k] at hpv
    exact hpv

private lemma torsion_in_center {g : H} (hg : IsOfFinOrder g) :
    ∀ k : ℕ, ((g : P) k).t = 0 ∧ ((g : P) k).v = 0 := by
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  obtain ⟨r, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hn)
  have hcomp := H_le_Compat g.2
  have hpow : ∀ k : ℕ, ((g : P) k) ^ (2 ^ r * m) = 1 := by
    intro k
    have h1 : (g : P) ^ (2 ^ r * m) = 1 := by simpa using congrArg Subtype.val hgn
    exact congrFun h1 k
  have ht : ∀ k : ℕ, ((g : P) k).t = 0 := by
    refine compat_t_zero_of_two_pow (fun k => (hcomp k).1) r fun k => ?_
    have h1 := congrArg Hk.t (hpow k)
    rw [Hk.pow_t, Hk.one_t, mul_nsmul] at h1
    exact zmod_odd_nsmul_eq_zero hm h1
  have hv : ∀ k : ℕ, ((g : P) k).v = 0 := by
    refine compat_v_zero_of_two_pow (fun k => (hcomp k).2) r fun k => ?_
    have h1 := congrArg Hk.v (hpow k)
    rw [Hk.pow_v_of_t_zero k _ (ht k), Hk.one_v, mul_nsmul] at h1
    funext j
    have h2 := congrFun h1 j
    simp only [Pi.smul_apply, Pi.zero_apply] at h2 ⊢
    exact zmod_odd_nsmul_eq_zero hm h2
  exact fun k => ⟨ht k, hv k⟩

private def torsionSubgroup : Subgroup H where
  carrier := {x : H | IsOfFinOrder x}
  one_mem' := isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow 1⟩
  mul_mem' {a b} ha hb := by
    have hca := torsion_in_center ha
    have hcb := torsion_in_center hb
    have hcomm : a * b = b * a := by
      apply Subtype.ext; funext k
      apply Hk.ext
      · change ((a : P) k * (b : P) k).z = ((b : P) k * (a : P) k).z
        rw [Hk.mul_z, Hk.mul_z, (hca k).2, (hcb k).2, shift_vzero, beta_zero_left,
          shift_vzero, beta_zero_left, add_zero, add_zero, add_comm]
      · change ((a : P) k * (b : P) k).v = ((b : P) k * (a : P) k).v
        rw [Hk.mul_v, Hk.mul_v, (hca k).2, (hcb k).2, shift_vzero, shift_vzero]
      · change ((a : P) k * (b : P) k).t = ((b : P) k * (a : P) k).t
        rw [Hk.mul_t, Hk.mul_t, (hca k).1, (hcb k).1]
    obtain ⟨na, hna, hpa⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
    obtain ⟨nb, hnb, hpb⟩ := isOfFinOrder_iff_pow_eq_one.mp hb
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨na * nb, Nat.mul_pos hna hnb, ?_⟩
    rw [Commute.mul_pow hcomm, pow_mul, hpa, one_pow, one_mul, mul_comm, pow_mul, hpb, one_pow]
  inv_mem' {a} ha := ha.inv

/-! ## Commutators `w m ∈ T` with Kronecker-delta central coordinates -/

private def xH : H := ⟨genX, genX_mem⟩
private def yH : H := ⟨genY, genY_mem⟩

private def wH (m : ℕ) : H :=
  xH * (yH ^ (2 ^ m) * xH * (yH ^ (2 ^ m))⁻¹) * xH⁻¹ * (yH ^ (2 ^ m) * xH * (yH ^ (2 ^ m))⁻¹)⁻¹

private lemma zmod_two_pow_eq_iff (k m : ℕ) :
    ((2 ^ k : ℕ) : Ck k) = ((2 ^ m : ℕ) : Ck k) ↔ m = k := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (2 ^ k : ℕ) < 2 ^ (k + 3) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have h2 : (2 ^ m : ℕ) < 2 ^ (k + 3) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have heq := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at heq
      have hlt2 : 2 ^ m < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hlt
      omega
    · have hsub : ((2 ^ m - 2 ^ k : ℕ) : Ck k) = 0 := by
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (le_of_lt hgt)), h, sub_self]
      have hdvd : 2 ^ (k + 3) ∣ 2 ^ m - 2 ^ k := (ZMod.natCast_eq_zero_iff _ _).mp hsub
      have hdvd1 : 2 ^ (k + 1) ∣ 2 ^ m - 2 ^ k :=
        dvd_trans (pow_dvd_pow 2 (by omega)) hdvd
      have hdvd_m : 2 ^ (k + 1) ∣ 2 ^ m := pow_dvd_pow 2 (by omega)
      have hdvd_k : 2 ^ (k + 1) ∣ 2 ^ k := by
        have := Nat.dvd_sub hdvd_m hdvd1
        rwa [Nat.sub_sub_self (Nat.pow_le_pow_right (by norm_num) (le_of_lt hgt))] at this
      have hle := Nat.le_of_dvd (by positivity) hdvd_k
      have hlt2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
  · rintro rfl; rfl

private lemma zmod_two_pow_add_ne_zero (k m : ℕ) :
    ((2 ^ m + 2 ^ k : ℕ) : Ck k) ≠ 0 := by
  intro h
  have hdvd : 2 ^ (k + 3) ∣ 2 ^ m + 2 ^ k := (ZMod.natCast_eq_zero_iff _ _).mp h
  rcases le_or_gt m k with hle | hgt
  · have hbound : 2 ^ m + 2 ^ k < 2 ^ (k + 3) := by
      have h1 : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hle
      have h2 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
      have hpos : 0 < 2 ^ k := by positivity
      omega
    have hge := Nat.le_of_dvd (by positivity) hdvd
    omega
  · have hdvd1 : 2 ^ (k + 1) ∣ 2 ^ m + 2 ^ k :=
      dvd_trans (pow_dvd_pow 2 (by omega)) hdvd
    have hdvd_m : 2 ^ (k + 1) ∣ 2 ^ m := pow_dvd_pow 2 (by omega)
    have hdvd_k : 2 ^ (k + 1) ∣ 2 ^ k := (Nat.dvd_add_right hdvd_m).mp hdvd1
    have hge := Nat.le_of_dvd (by positivity) hdvd_k
    have hlt2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega

private lemma wH_coord (m k : ℕ) :
    (wH m : P) k = if k = m then ⟨1, 0, 0⟩ else ⟨0, 0, 0⟩ := by
  have hy_pow : ∀ n : ℕ, ((yH ^ n : H) : P) k = ⟨0, 0, (n : Ck k)⟩ := by
    intro n
    induction n with
    | zero =>
      apply Hk.ext <;> simp [Hk.one_z, Hk.one_v, Hk.one_t]
    | succ n ih =>
      have hmul : ((yH ^ (n + 1) : H) : P) k = ((yH ^ n : H) : P) k * (yH : P) k := by
        rw [pow_succ]; rfl
      rw [hmul, ih]
      apply Hk.ext
      · simp [Hk.mul_z, yH, genY, beta_zero_left]
      · simp [Hk.mul_v, yH, genY, shift_vzero]
      · simp [Hk.mul_t, yH, genY]
  have hconj : ((yH ^ (2 ^ m) * xH * (yH ^ (2 ^ m))⁻¹ : H) : P) k =
      ⟨0, shift k ((2 ^ m : ℕ) : Ck k) (e0 k), 0⟩ := by
    have h1 : ((yH ^ (2 ^ m) * xH * (yH ^ (2 ^ m))⁻¹ : H) : P) k =
        ((yH ^ (2 ^ m) : H) : P) k * (xH : P) k * (((yH ^ (2 ^ m) : H) : P) k)⁻¹ := rfl
    rw [h1, hy_pow (2 ^ m)]
    apply Hk.ext
    · simp [Hk.mul_z, Hk.inv_z, Hk.inv_v, xH, genX, beta_zero_left, beta_zero_right, shift_vzero]
    · simp [Hk.mul_v, Hk.inv_v, xH, genX, shift_vzero]
    · simp [Hk.mul_t, Hk.inv_t, xH, genX]
  have hcomm_t0 : ∀ u w : Vk k,
      (⟨0, u, 0⟩ : Hk k) * ⟨0, w, 0⟩ * (⟨0, u, 0⟩ : Hk k)⁻¹ * (⟨0, w, 0⟩ : Hk k)⁻¹ =
        ⟨beta k u w - beta k w u, 0, 0⟩ := by
    intro u w
    apply Hk.ext
    · simp only [Hk.mul_z, Hk.mul_v, Hk.mul_t, Hk.inv_z, Hk.inv_v, Hk.inv_t,
        shift_zero, neg_zero, add_zero, zero_add, beta_add_left, beta_neg_left,
        shift_vneg]
      have hnr : ∀ a b : Vk k, beta k a (-b) = -beta k a b := by
        intro a b; simp only [beta, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      rw [hnr, hnr, hnr, hnr]
      ring
    · simp [Hk.mul_v, Hk.mul_t, Hk.inv_v, Hk.inv_t, shift_zero]
    · simp [Hk.mul_t, Hk.inv_t]
  have hw_eq : (wH m : P) k =
      ⟨beta k (e0 k) (shift k ((2 ^ m : ℕ) : Ck k) (e0 k)) -
        beta k (shift k ((2 ^ m : ℕ) : Ck k) (e0 k)) (e0 k), 0, 0⟩ := by
    have h1 : (wH m : P) k = (xH : P) k *
        ((yH ^ (2 ^ m) * xH * (yH ^ (2 ^ m))⁻¹ : H) : P) k *
        ((xH : P) k)⁻¹ * (((yH ^ (2 ^ m) * xH * (yH ^ (2 ^ m))⁻¹ : H) : P) k)⁻¹ := rfl
    rw [h1, hconj]
    exact hcomm_t0 (e0 k) (shift k ((2 ^ m : ℕ) : Ck k) (e0 k))
  have hb1 : beta k (e0 k) (shift k ((2 ^ m : ℕ) : Ck k) (e0 k)) =
      if k = m then 1 else 0 := by
    unfold beta shift e0
    rw [Finset.sum_eq_single (0 : Ck k)]
    · simp only [ite_true, one_mul, zero_add, sub_eq_zero, zmod_two_pow_eq_iff k m, eq_comm]
    · intro i _ hi0; simp [hi0]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hb2 : beta k (shift k ((2 ^ m : ℕ) : Ck k) (e0 k)) (e0 k) = 0 := by
    unfold beta shift e0
    rw [Finset.sum_eq_single ((2 ^ m : ℕ) : Ck k)]
    · simp only [sub_self, ite_true, one_mul]
      rw [if_neg (by simpa [Nat.cast_add] using zmod_two_pow_add_ne_zero k m)]
    · intro i _ him
      rw [if_neg (sub_ne_zero.mpr him), zero_mul]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hw_eq, hb1, hb2, sub_zero]
  split_ifs <;> rfl

private lemma wH_mem_torsion (m : ℕ) : wH m ∈ torsionSubgroup := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ (m + 1), by positivity, ?_⟩
  apply Subtype.ext; funext k
  have h1 : ((wH m ^ (2 ^ (m + 1)) : H) : P) k = ((wH m : P) k) ^ (2 ^ (m + 1)) := rfl
  rw [h1, wH_coord m k]
  split_ifs with hkm
  · subst hkm
    apply Hk.ext
    · rw [Hk.pow_z_of_v_zero k _ rfl, nsmul_eq_mul, mul_one, ZMod.natCast_self]; rfl
    · rw [Hk.pow_v_of_t_zero k _ rfl, smul_zero]; rfl
    · rw [Hk.pow_t, smul_zero]; rfl
  · change (1 : Hk k) ^ (2 ^ (m + 1)) = 1
    rw [one_pow]

private def zStar : P := fun _ => ⟨1, 0, 0⟩

private lemma torsion_not_closed : ¬ IsClosed {x : H | IsOfFinOrder x} := by
  intro hclosed
  let seq : ℕ → H := fun N => Nat.rec 1 (fun m acc => acc * wH m) N
  have hseq_mem : ∀ N : ℕ, seq N ∈ torsionSubgroup := by
    intro N
    induction N with
    | zero => exact torsionSubgroup.one_mem
    | succ N ih => exact torsionSubgroup.mul_mem ih (wH_mem_torsion N)
  have hseq_coord : ∀ N k : ℕ, (seq N).val k = if k < N then ⟨1, 0, 0⟩ else ⟨0, 0, 0⟩ := by
    intro N k
    induction N with
    | zero => simp [seq]; rfl
    | succ N ih =>
      have hmul : (seq (N + 1)).val k = (seq N).val k * (wH N).val k := rfl
      rw [hmul, ih, wH_coord N k]
      by_cases hkN : k < N
      · rw [if_pos hkN, if_neg (by omega), if_pos (by omega)]
        apply Hk.ext <;> simp [Hk.mul_z, Hk.mul_v, Hk.mul_t, beta_zero_left, shift_vzero]
      · by_cases hkeq : k = N
        · rw [if_neg hkN, if_pos hkeq, if_pos (by omega)]
          apply Hk.ext <;> simp [Hk.mul_z, Hk.mul_v, Hk.mul_t, beta_zero_left, shift_vzero]
        · rw [if_neg hkN, if_neg hkeq, if_neg (by omega)]
          apply Hk.ext <;> simp [Hk.mul_z, Hk.mul_v, Hk.mul_t, beta_zero_left, shift_vzero]
  have htend : Tendsto (fun N => (seq N).val) atTop (𝓝 zStar) := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN => ?_
    rw [hseq_coord N k, if_pos (by omega)]
    rfl
  have hzStar_mem : zStar ∈ H :=
    (Subgroup.isClosed_topologicalClosure K).mem_of_tendsto htend
      (Eventually.of_forall fun N => (seq N).2)
  have htend_H : Tendsto seq atTop (𝓝 (⟨zStar, hzStar_mem⟩ : H)) :=
    tendsto_subtype_rng.mpr htend
  have hzStar_tor : IsOfFinOrder (⟨zStar, hzStar_mem⟩ : H) :=
    hclosed.mem_of_tendsto htend_H (Eventually.of_forall hseq_mem)
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hzStar_tor
  have hcoord : (zStar n) ^ n = 1 := by
    have h1 : zStar ^ n = 1 := by simpa using congrArg Subtype.val hpow
    exact congrFun h1 n
  have hz_eq : ((zStar n) ^ n).z = 0 := congrArg Hk.z hcoord
  rw [Hk.pow_z_of_v_zero n (zStar n) rfl, zStar, nsmul_eq_mul, mul_one,
    ZMod.natCast_eq_zero_iff] at hz_eq
  have hle := Nat.le_of_dvd hn hz_eq
  have hlt : n < 2 ^ (n + 1) := lt_of_lt_of_le n.lt_two_pow_self
    (Nat.pow_le_pow_right two_pos (Nat.le_succ n))
  omega

theorem question1 :
    ∃ (p : ℕ) (G : ProfiniteGrp.{0}), p.Prime ∧
      (∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ k : ℕ, N.index = p ^ k) ∧
      (∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) ∧
      (∃ T : Subgroup G, (T : Set G) = {x : G | IsOfFinOrder x}) ∧
      ¬ IsClosed {x : G | IsOfFinOrder x} :=
  ⟨2, G1, Nat.prime_two, proP, topFG, ⟨torsionSubgroup, rfl⟩, torsion_not_closed⟩

end OMA_mo_67402_c2_Q1

theorem OMA.solution : type_of% @OMA.S_mo_67402_c2.main :=
  ⟨OMA_mo_67402_c2_Parent.question2, OMA_mo_67402_c2_Q1.question1⟩

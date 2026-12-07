import OMAStatements.S_mo_245325
import Mathlib

namespace W208
open Subgroup MulAction OMA.S_mo_245325

variable {G : Type*} [Group G]

lemma zp_eq_of_mem [Finite G] {x y : G} (h : y ∈ zpowers x) (ho : orderOf y = orderOf x) :
    zpowers y = zpowers x := by
  apply Subgroup.eq_of_le_of_card_ge
  · exact (Subgroup.zpowers_le).2 h
  · rw [Nat.card_zpowers, Nat.card_zpowers, ho]

lemma smul_val {k : ℕ} (g : G) (H : CyclicSub G k) :
    (g • H).1 = H.1.map (MulAut.conj g).toMonoidHom := rfl

lemma fixed_iff [Finite G] {k : ℕ} (hk : 0 < k) (g x : G) (hx : orderOf x = k) :
    (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers x ↔
      ∃ a : Fin k, a.val.Coprime k ∧ g * x * g⁻¹ = x ^ a.val := by
  rw [MonoidHom.map_zpowers]
  have hc : (MulAut.conj g).toMonoidHom x = g * x * g⁻¹ := rfl
  rw [hc]
  have ho : orderOf (g * x * g⁻¹) = k := by
    rw [← hc]; exact ((MulAut.conj g).orderOf_eq x).trans hx
  constructor
  · intro h
    have hm : g * x * g⁻¹ ∈ zpowers x := by rw [← h]; exact mem_zpowers _
    obtain ⟨j0, hj0⟩ := (mem_powers_iff_mem_zpowers).2 hm
    have hj1 : j0 % k < k := Nat.mod_lt _ hk
    have hj2 : x ^ (j0 % k) = g * x * g⁻¹ := by rw [← hx, pow_mod_orderOf]; exact hj0
    set j := j0 % k
    refine ⟨⟨j, by omega⟩, ?_, hj2.symm⟩
    have h3 : orderOf (x ^ j) = k := by rw [hj2]; exact ho
    rw [orderOf_pow, hx] at h3
    have hg : Nat.gcd k j = 1 := by
      have hpos : 0 < Nat.gcd k j := Nat.gcd_pos_of_pos_left _ hk
      by_contra hne
      have : 2 ≤ Nat.gcd k j := by omega
      have : k / Nat.gcd k j < k := Nat.div_lt_self hk (by omega)
      omega
    exact Nat.Coprime.symm hg
  · rintro ⟨a, ha, h⟩
    rw [h]
    apply zp_eq_of_mem (pow_mem (mem_zpowers x) _)
    rw [Nat.Coprime.orderOf_pow (by rw [hx]; exact ha.symm)]

lemma fiber_card [Finite G] {k : ℕ} (H : CyclicSub G k) :
    Nat.card {x : G // orderOf x = k ∧ zpowers x = H.1} = k.totient := by
  classical
  obtain ⟨x0, hx0, hH⟩ := H.2
  have e : {x : G // orderOf x = k ∧ zpowers x = H.1} ≃ {y : zpowers x0 // orderOf y = k} :=
    { toFun := fun x => ⟨⟨x.1, by
          have h2 : zpowers x.1 = zpowers x0 := x.2.2.trans hH.symm
          rw [← h2]; exact mem_zpowers _⟩,
        by rw [Subgroup.orderOf_mk]; exact x.2.1⟩
      invFun := fun y => ⟨y.1.1, by rw [Subgroup.orderOf_coe]; exact y.2, by
        rw [← hH]; apply zp_eq_of_mem y.1.2; rw [Subgroup.orderOf_coe, y.2, hx0]⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [Nat.card_congr e]
  let _ : Fintype (zpowers x0) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply IsCyclic.card_orderOf_eq_totient
  rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hx0]


lemma fixedGen_eq [Fintype G] [DecidableEq G] {k : ℕ} (g : G) (a : Fin k) :
    fixedGen k g a = (Finset.univ.filter fun x : G => orderOf x = k ∧ g*x*g⁻¹ = x^a.val).card := by
  unfold fixedGen; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma per_g [Fintype G] {k : ℕ} (hk : 0 < k) (g : G) :
    (∑ a : Fin k, if a.val.Coprime k then fixedGen k g a else 0) =
      k.totient * Nat.card (fixedBy (CyclicSub G k) g) := by
  classical
  let _ : Fintype (CyclicSub G k) := Fintype.ofFinite _
  have s1 : (∑ a : Fin k, if a.val.Coprime k then fixedGen k g a else 0) =
      (Finset.univ.filter fun x : G => orderOf x = k ∧
        (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers x).card := by
    rw [← Finset.sum_filter]
    simp_rw [fixedGen_eq]
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, hx, h⟩
        exact ⟨hx, (fixed_iff hk g x hx).2 ⟨a, ha, h⟩⟩
      · rintro ⟨hx, h⟩
        obtain ⟨a, ha, h⟩ := (fixed_iff hk g x hx).1 h
        exact ⟨a, ha, hx, h⟩
    · intro a _ b _ hab
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxa hxb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxa hxb
      apply hab
      have h1 : x ^ a.val = x ^ b.val := hxa.2.symm.trans hxb.2
      rw [pow_inj_mod, hxa.1, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at h1
      exact Fin.ext h1
  rw [s1]
  let F := Finset.univ.filter fun H : CyclicSub G k => g • H = H
  have s2 : Nat.card (fixedBy (CyclicSub G k) g) = F.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset]
    rfl
  rw [s2]
  have s3 : (Finset.univ.filter fun x : G => orderOf x = k ∧
        (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers x) =
      F.biUnion (fun H => Finset.univ.filter fun x : G => orderOf x = k ∧ zpowers x = H.1) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, F]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨(⟨zpowers x, x, hx, rfl⟩ : CyclicSub G k), Subtype.ext ?_, hx, rfl⟩
      exact h
    · rintro ⟨H, hH, hx, h⟩
      refine ⟨hx, ?_⟩
      have := congrArg Subtype.val hH
      rw [smul_val] at this
      rw [h]; exact this
  rw [s3, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ => k.totient), Finset.sum_const, smul_eq_mul, mul_comm]
    intro H _
    rw [← fiber_card H, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro H1 _ H2 _ h12
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h12 (Subtype.ext (h1.2.symm.trans h2.2))

lemma burnside_count [Fintype G] {k : ℕ} (hk : 0 < k) :
    (∑ g : G, ∑ a : Fin k, if a.val.Coprime k then fixedGen k g a else 0) =
      Fintype.card G * k.totient * classCount G k := by
  classical
  let _ : Fintype (CyclicSub G k) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient G (CyclicSub G k)) := Fintype.ofFinite _
  simp_rw [per_g hk, ← Finset.mul_sum, Nat.card_eq_fintype_card]
  rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, classCount,
    Nat.card_eq_fintype_card]
  ring


lemma pair_count {H : Type*} [Group H] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    {k : ℕ} (hk : 0 < k) (g : G) (h : H) (a : ℕ) :
    (∑ d : OrderPairs k,
      (Finset.univ.filter fun x : G => orderOf x = d.1.1.val ∧ g*x*g⁻¹ = x^a).card *
      (Finset.univ.filter fun y : H => orderOf y = d.1.2.val ∧ h*y*h⁻¹ = y^a).card) =
    (Finset.univ.filter fun z : G × H => orderOf z = k ∧ (g, h)*z*(g, h)⁻¹ = z^a).card := by
  rw [← Finset.sum_congr rfl (fun d _ => Finset.card_product _ _), ← Finset.card_biUnion]
  · congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_filter, Prod.orderOf_mk, Prod.mk_mul_mk, Prod.inv_mk, Prod.pow_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨d, ⟨h1, h2⟩, h3, h4⟩
      refine ⟨?_, h2, h4⟩
      rw [h1, h3]; exact d.2
    · rintro ⟨hl, h2, h4⟩
      have hx : orderOf x ≤ k := Nat.le_of_dvd hk (hl ▸ Nat.dvd_lcm_left _ _)
      have hy : orderOf y ≤ k := Nat.le_of_dvd hk (hl ▸ Nat.dvd_lcm_right _ _)
      exact ⟨⟨(⟨orderOf x, by omega⟩, ⟨orderOf y, by omega⟩), hl⟩, ⟨rfl, h2⟩, rfl, h4⟩
  · intro d1 _ d2 _ h12
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hA hB
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    apply h12
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext (hA.1.1.symm.trans hB.1.1)
    · exact Fin.ext (hA.2.1.symm.trans hB.2.1)

lemma part1_num {H : Type*} [Group H] [Fintype G] [Fintype H] {k : ℕ} (hk : 0 < k) :
    (∑ a : Fin k, if a.val.Coprime k then ∑ d : OrderPairs k,
      twistedOrder G d.1.1.val a.val * twistedOrder H d.1.2.val a.val else 0) =
    ∑ z : G × H, ∑ a : Fin k, if a.val.Coprime k then fixedGen k z a else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with ha
  · simp only [twistedOrder, fixedGen_eq, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.sum_mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    exact pair_count hk g h a.val
  · simp

lemma part1 {H : Type*} [Group H] [Fintype G] [Fintype H] {k : ℕ} (hk : 0 < k) :
    classCount (G × H) k = productAnswer G H k := by
  rw [productAnswer, part1_num hk, burnside_count hk, Fintype.card_prod]
  rw [Nat.mul_div_cancel_left]
  apply Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) (Nat.totient_pos.2 hk)

end W208

namespace W208
open Subgroup MulAction OMA.S_mo_245325

section GLsec
variable {p m n : ℕ} [hp : Fact p.Prime]

def cst (p m : ℕ) (hm : 0 < m) : ZMod (p ^ m) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p)

def red (p m n : ℕ) (hm : 0 < m) : GL (Fin n) (ZMod (p ^ m)) →* GL (Fin n) (ZMod p) :=
  Matrix.GeneralLinearGroup.map (cst p m hm)

lemma isUnit_of_cst (hm : 0 < m) (r : ZMod (p ^ m)) (h : cst p m hm r ≠ 0) : IsUnit r := by
  have hv : cst p m hm r = (r.val : ZMod p) := by
    rw [← map_natCast (cst p m hm), ZMod.natCast_zmod_val]
  rw [hv, Ne, ZMod.natCast_eq_zero_iff] at h
  have hc : r.val.Coprime (p ^ m) :=
    Nat.Coprime.pow_right m (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp.out).2 h))
  have := (ZMod.unitOfCoprime r.val hc).isUnit
  rwa [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val] at this

omit hp in
lemma red_val (hm : 0 < m) (g : GL (Fin n) (ZMod (p ^ m))) :
    ((red p m n hm g : GL (Fin n) (ZMod p)) : Matrix (Fin n) (Fin n) (ZMod p)) =
      (cst p m hm).mapMatrix (g : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) := rfl

lemma avg (hm : 0 < m) {k : ℕ} (_hk : 0 < k) (hkp : k.Coprime p)
    (x y : GL (Fin n) (ZMod (p ^ m))) (hx : x ^ k = 1) (hy : y ^ k = 1)
    (hxy : red p m n hm x = red p m n hm y) : ∃ g, g * x * g⁻¹ = y := by
  let f : ℕ → Matrix (Fin n) (Fin n) (ZMod (p ^ m)) := fun i => ((y ^ i * x⁻¹ ^ i : GL _ _) : _)
  let T := ∑ i ∈ Finset.range k, f i
  have hshift : ∑ i ∈ Finset.range k, f (i + 1) = T := by
    have h1 := Finset.sum_range_succ' f k
    have h2 := Finset.sum_range_succ f k
    have hfk : f k = f 0 := by
      simp only [f, hy, inv_pow, hx, inv_one, mul_one, pow_zero]
    rw [h2, hfk] at h1
    exact (add_right_cancel h1).symm
  have hcomm : (y : Matrix (Fin n) (Fin n) (ZMod (p ^ m))) * T = T * (x : Matrix _ _ _) := by
    conv_rhs => rw [← hshift]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f]
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  have hred : (cst p m hm).mapMatrix T = ∑ i ∈ Finset.range k, (1 : Matrix (Fin n) (Fin n) (ZMod p)) := by
    simp only [T, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f]
    rw [← red_val, map_mul, map_pow, map_pow, map_inv, hxy, inv_pow, mul_inv_cancel,
      Units.val_one]
  have hdet : IsUnit T.det := by
    apply isUnit_of_cst hm
    rw [RingHom.map_det, hred, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul (ZMod p),
      Matrix.det_smul, Matrix.det_one, mul_one]
    apply pow_ne_zero
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.Coprime.coprime_dvd_left hd hkp
    rw [Nat.coprime_self] at this
    exact hp.out.one_lt.ne' this
  let g : GL (Fin n) (ZMod (p ^ m)) := ((Matrix.isUnit_iff_isUnit_det T).2 hdet).unit
  refine ⟨g, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  simp only [Units.val_mul, g, IsUnit.unit_spec]
  exact hcomm.symm


lemma kerTriv (hm : 0 < m) {e : ℕ} (he : 0 < e) (hep : e.Coprime p)
    (u : GL (Fin n) (ZMod (p ^ m))) (hu : red p m n hm u = 1) (hue : u ^ e = 1) : u = 1 := by
  obtain ⟨g, hg⟩ := avg hm he hep u 1 hue (one_pow e) (by rw [hu, map_one])
  rw [mul_inv_eq_one, mul_eq_left] at hg
  exact hg

lemma red_surj (hm : 0 < m) : Function.Surjective (red p m n hm) := by
  intro gb
  let M : Matrix (Fin n) (Fin n) (ZMod (p ^ m)) :=
    (gb : Matrix (Fin n) (Fin n) (ZMod p)).map (fun a => ((a.val : ℕ) : ZMod (p ^ m)))
  have hM : (cst p m hm).mapMatrix M = (gb : Matrix (Fin n) (Fin n) (ZMod p)) := by
    ext i j
    simp [M]
  have hdet : IsUnit M.det := by
    apply isUnit_of_cst hm
    rw [RingHom.map_det, hM]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 gb.isUnit).ne_zero
  refine ⟨((Matrix.isUnit_iff_isUnit_det M).2 hdet).unit, ?_⟩
  apply Units.ext
  rw [red_val]
  simpa using hM

lemma ord_red (hm : 0 < m) {k : ℕ} (hk : 0 < k) (hkp : k.Coprime p)
    (x : GL (Fin n) (ZMod (p ^ m))) (hx : orderOf x = k) : orderOf (red p m n hm x) = k := by
  apply Nat.dvd_antisymm
  · rw [← hx]; exact orderOf_map_dvd _ _
  · rw [← hx]
    apply orderOf_dvd_of_pow_eq_one
    apply kerTriv hm hk hkp
    · rw [map_pow, pow_orderOf_eq_one]
    · rw [← pow_mul, mul_comm, pow_mul, ← hx, pow_orderOf_eq_one, one_pow]

lemma lift_ord (hm : 0 < m) {k : ℕ} (hk : 0 < k) (hkp : k.Coprime p)
    (xb : GL (Fin n) (ZMod p)) (hxb : orderOf xb = k) :
    ∃ x, red p m n hm x = xb ∧ orderOf x = k := by
  obtain ⟨y, hy⟩ := red_surj hm xb
  let u := y ^ k
  have hu : red p m n hm u = 1 := by
    simp only [u, map_pow, hy, ← hxb, pow_orderOf_eq_one]
  set r := orderOf u with hr
  have hrpos : 0 < r := orderOf_pos u
  have hcop : r.Coprime k := by
    set c := Nat.gcd r k with hc
    have hcpos : 0 < c := Nat.gcd_pos_of_pos_left _ hrpos
    have hcr : c ∣ r := Nat.gcd_dvd_left r k
    have hck : c ∣ k := Nat.gcd_dvd_right r k
    have hv : u ^ (r / c) = 1 := by
      apply kerTriv hm hcpos (Nat.Coprime.coprime_dvd_left hck hkp)
      · rw [map_pow, hu, one_pow]
      · rw [← pow_mul, Nat.div_mul_cancel hcr, hr, pow_orderOf_eq_one]
    have h1 : r ∣ r / c := orderOf_dvd_of_pow_eq_one hv
    have h2 : r / c ≠ 0 := by
      intro h0
      rw [Nat.div_eq_zero_iff] at h0
      rcases h0 with h0 | h0 <;> [omega; exact absurd (Nat.le_of_dvd hrpos hcr) (by omega)]
    have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1
    by_contra hne
    have : 2 ≤ c := by
      rcases Nat.lt_or_ge c 2 with h | h
      · exfalso; apply hne; show Nat.gcd r k = 1; omega
      · exact h
    have : r / c < r := Nat.div_lt_self hrpos (by omega)
    omega
  obtain ⟨t, ht⟩ : ∃ t, r * t % k = 1 % k := by
    rcases Nat.lt_or_ge 1 k with h | h
    · obtain ⟨t, _, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h
      exact ⟨t, by rw [ht, Nat.mod_eq_of_lt h]⟩
    · exact ⟨0, by have : k = 1 := by omega
                   subst this; simp⟩
  refine ⟨y ^ (r * t), ?_, ?_⟩
  · rw [map_pow, hy, ← pow_mod_orderOf, hxb, ht, ← hxb, pow_mod_orderOf, pow_one]
  · have hk1 : (y ^ (r * t)) ^ k = 1 := by
      rw [← pow_mul, show r * t * k = k * r * t by ring, pow_mul, pow_mul]
      show (u ^ r) ^ t = 1
      rw [hr, pow_orderOf_eq_one, one_pow]
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hk1)
    have := orderOf_map_dvd (red p m n hm) (y ^ (r * t))
    rwa [map_pow, hy, ← pow_mod_orderOf, hxb, ht, ← hxb, pow_mod_orderOf, pow_one, hxb] at this


def Phi (hm : 0 < m) {k : ℕ} (hk : 0 < k) (hkp : k.Coprime p)
    (H : CyclicSub (GL (Fin n) (ZMod (p ^ m))) k) : CyclicSub (GL (Fin n) (ZMod p)) k :=
  ⟨H.1.map (red p m n hm), by
    obtain ⟨x, hx, hH⟩ := H.2
    exact ⟨red p m n hm x, ord_red hm hk hkp x hx, by rw [← hH, MonoidHom.map_zpowers]⟩⟩

lemma Phi_smul (hm : 0 < m) {k : ℕ} (hk : 0 < k) (hkp : k.Coprime p)
    (g : GL (Fin n) (ZMod (p ^ m))) (H : CyclicSub (GL (Fin n) (ZMod (p ^ m))) k) :
    Phi hm hk hkp (g • H) = red p m n hm g • Phi hm hk hkp H := by
  apply Subtype.ext
  change (H.1.map (MulAut.conj g).toMonoidHom).map (red p m n hm) =
    (H.1.map (red p m n hm)).map (MulAut.conj (red p m n hm g)).toMonoidHom
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext z : 1
  simp [map_mul, map_inv]

lemma Phi_inj (hm : 0 < m) {k : ℕ} (hk : 0 < k) (hkp : k.Coprime p)
    (a b : CyclicSub (GL (Fin n) (ZMod (p ^ m))) k) (h : Phi hm hk hkp a = Phi hm hk hkp b) :
    ∃ g : GL (Fin n) (ZMod (p ^ m)), g • a = b := by
  obtain ⟨x, hx, ha⟩ := a.2
  obtain ⟨y, hy, hb⟩ := b.2
  have h1 := congrArg Subtype.val h
  change a.1.map (red p m n hm) = b.1.map (red p m n hm) at h1
  rw [← ha, ← hb, MonoidHom.map_zpowers, MonoidHom.map_zpowers] at h1
  have hm1 : red p m n hm x ∈ zpowers (red p m n hm y) := by rw [← h1]; exact mem_zpowers _
  obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers).2 hm1
  have hj' : red p m n hm x = red p m n hm (y ^ j) := by rw [map_pow]; exact hj.symm
  have hyk : (y ^ j) ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, ← hy, pow_orderOf_eq_one, one_pow]
  have hxk : x ^ k = 1 := by rw [← hx, pow_orderOf_eq_one]
  obtain ⟨g, hg⟩ := avg hm hk hkp x (y ^ j) hxk hyk hj'
  have hoj : orderOf (y ^ j) = k := by
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hyk)
    have := orderOf_map_dvd (red p m n hm) (y ^ j)
    rwa [← hj', ord_red hm hk hkp x hx] at this
  refine ⟨g, Subtype.ext ?_⟩
  change a.1.map (MulAut.conj g).toMonoidHom = b.1
  rw [← ha, ← hb, MonoidHom.map_zpowers]
  change zpowers (g * x * g⁻¹) = zpowers y
  rw [hg]
  exact zp_eq_of_mem (pow_mem (mem_zpowers y) j) (hoj.trans hy.symm)

lemma classCount_eq (hm : 0 < m) {k : ℕ} (hk : 0 < k) (hkp : k.Coprime p) :
    classCount (GL (Fin n) (ZMod (p ^ m))) k = classCount (GL (Fin n) (ZMod p)) k := by
  unfold classCount
  let ψ : MulAction.orbitRel.Quotient (GL (Fin n) (ZMod (p ^ m)))
      (CyclicSub (GL (Fin n) (ZMod (p ^ m))) k) →
      MulAction.orbitRel.Quotient (GL (Fin n) (ZMod p)) (CyclicSub (GL (Fin n) (ZMod p)) k) :=
    Quotient.map' (Phi hm hk hkp) (by
      intro a b hab
      change a ∈ MulAction.orbit _ b at hab
      change Phi hm hk hkp a ∈ MulAction.orbit _ (Phi hm hk hkp b)
      obtain ⟨g, hg⟩ := hab
      exact ⟨red p m n hm g, by
        change red p m n hm g • Phi hm hk hkp b = Phi hm hk hkp a
        rw [← Phi_smul]; congr 1⟩)
  apply Nat.card_eq_of_bijective ψ
  constructor
  · intro qa qb hq
    induction qa using Quotient.inductionOn' with | h a => ?_
    induction qb using Quotient.inductionOn' with | h b => ?_
    have h2 : MulAction.orbitRel _ _ (Phi hm hk hkp a) (Phi hm hk hkp b) := Quotient.exact' hq
    rw [MulAction.orbitRel_apply] at h2
    obtain ⟨gb, hgb⟩ := h2
    obtain ⟨g, rfl⟩ := red_surj (n := n) hm gb
    change red p m n hm g • Phi hm hk hkp b = Phi hm hk hkp a at hgb
    rw [← Phi_smul] at hgb
    obtain ⟨g2, hg2⟩ := Phi_inj hm hk hkp _ _ hgb
    apply Quotient.sound'
    change a ∈ MulAction.orbit _ b
    exact ⟨g2 * g, by show (g2 * g) • b = a; rw [mul_smul]; exact hg2⟩
  · intro qb
    induction qb using Quotient.inductionOn' with | h b => ?_
    obtain ⟨xb, hxb, hb⟩ := b.2
    obtain ⟨x, hx, hxo⟩ := lift_ord hm hk hkp xb hxb
    refine ⟨Quotient.mk'' (⟨zpowers x, x, hxo, rfl⟩ : CyclicSub _ k), ?_⟩
    apply congrArg Quotient.mk''
    apply Subtype.ext
    change (zpowers x).map (red p m n hm) = b.1
    rw [MonoidHom.map_zpowers, hx, hb]

end GLsec

lemma part3 {p n k m : ℕ} [Fact p.Prime] (hk : 0 < k) (hkp : k.Coprime p) (hm : 0 < m) :
    classCount (matrixGroup n (p ^ m)) k = localAnswer p n k := by
  rw [localAnswer, burnside_count hk, Nat.mul_div_cancel_left]
  · exact classCount_eq hm hk hkp
  · exact Nat.mul_pos Fintype.card_pos (Nat.totient_pos.2 hk)

end W208

theorem OMA.solution : type_of% @OMA.S_mo_245325.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q n m _ _ _ _ _
    exact W208.part1 (Nat.mul_pos (Nat.Prime.pos Fact.out) (Nat.Prime.pos Fact.out))
  · intro p n k _ _ hk hc
    exact W208.part3 hk hc (orderOf_pos _)
  · intro p n k m _ hk hc hm
    exact W208.part3 hk hc hm

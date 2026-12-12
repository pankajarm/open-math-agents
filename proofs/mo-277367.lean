import OMAStatements.S_mo_277367
import Mathlib
-- Credit: @pankajarm

namespace OMA.P277367
open OMA.S_mo_277367

section
variable {G : Type} [Group G] {p : ℕ}

lemma conj_mem {x : G} (hx : x ∈ hughes G p) (g : G) : g * x * g⁻¹ ∈ hughes G p := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    apply Subgroup.subset_closure
    have := MulEquiv.orderOf_eq (MulAut.conj g) y
    rw [MulAut.conj_apply] at this
    show orderOf (g * y * g⁻¹) ≠ p
    rw [this]; exact hy
  | one => simp
  | mul y z _ _ hy hz =>
    have e : g * (y * z) * g⁻¹ = (g * y * g⁻¹) * (g * z * g⁻¹) := by group
    rw [e]; exact mul_mem hy hz
  | inv y _ hy =>
    have e : g * y⁻¹ * g⁻¹ = (g * y * g⁻¹)⁻¹ := by group
    rw [e]; exact inv_mem hy

lemma order_of_notin {g : G} (hg : g ∉ hughes G p) : orderOf g = p := by
  by_contra h; exact hg (Subgroup.subset_closure h)

lemma pow_notin {g : G} (hg : g ∉ hughes G p) : g ^ p = 1 := by
  rw [← order_of_notin hg]; exact pow_orderOf_eq_one g

/-- conjugation formula -/
lemma conj_pow_formula (g h : G) (a : ℤ) (ha : g * h * g⁻¹ = h ^ a) (i : ℕ) :
    g ^ i * h * (g ^ i)⁻¹ = h ^ (a ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : g ^ (i+1) * h * (g ^ (i+1))⁻¹ = g * (g ^ i * h * (g ^ i)⁻¹) * g⁻¹ := by group
    rw [this, ih]
    have h2 : g * h ^ (a ^ i) * g⁻¹ = (g * h * g⁻¹) ^ (a ^ i) := by
      rw [← MulAut.conj_apply, ← MulAut.conj_apply, map_zpow]
    rw [h2, ha, ← zpow_mul, pow_succ, mul_comm]

lemma prod_formula (g h : G) (a : ℤ) (ha : g * h * g⁻¹ = h ^ a) (n : ℕ) :
    (g * h) ^ n = h ^ (∑ i ∈ Finset.range n, a ^ (i+1)) * g ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_range_succ, zpow_add]
    have := conj_pow_formula g h a ha (n+1)
    rw [← this]; group

end

lemma core {R : Type} [CommRing R] (p k : ℕ) (hk : p = 2 * k + 1) (A b : R)
    (hbp : b * p = 0) (hbb : b * b = 0) (hA : A = 1 + b) :
    (∑ i ∈ Finset.range p, A ^ (i+1)) = p := by
  have hpow : ∀ i : ℕ, A ^ i = 1 + i * b := by
    intro i; induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ih, hA]; push_cast; linear_combination (i:R) * hbb
  have e1 : (∑ i ∈ Finset.range p, A ^ (i+1)) = A * ∑ i ∈ Finset.range p, A ^ i := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have e2 : (∑ i ∈ Finset.range p, A ^ i) = p + b * ∑ i ∈ Finset.range p, (i:R) := by
    simp only [hpow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
    rw [Finset.mul_sum]; simp [mul_comm]
  have e3 : (∑ i ∈ Finset.range p, (i:R)) = p * k := by
    have hs := Finset.sum_range_id_mul_two p
    have hpm : p - 1 = 2 * k := by omega
    rw [hpm] at hs
    have h' : (∑ i ∈ Finset.range p, i) = p * k := by
      have h3 : (∑ i ∈ Finset.range p, i) * 2 = (p * k) * 2 := by rw [hs]; ring
      exact Nat.eq_of_mul_eq_mul_right two_pos h3
    have h4 := congrArg (fun x : ℕ => (x:R)) h'
    simp only [Nat.cast_sum, Nat.cast_mul] at h4
    exact h4
  rw [e1, e2, e3, hA]
  linear_combination (k:R) * hbp + (p * k : R) * hbb + hbp

lemma numth (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (a : ℤ) (h1 : ((p:ℤ)^2) ∣ a ^ p - 1)
    (h2 : ((p:ℤ)^2) ∣ ∑ i ∈ Finset.range p, a ^ (i+1)) : False := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hap : ((a : ZMod p)) ^ p = 1 := by
    have : ((p:ℤ)) ∣ a ^ p - 1 := dvd_trans (dvd_pow_self (p:ℤ) two_ne_zero) h1
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 this
    push_cast at this
    exact sub_eq_zero.1 this
  have ha1 : (a : ZMod p) = 1 := by rw [ZMod.pow_card] at hap; exact hap
  have hdiv : (p:ℤ) ∣ a - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ha1]; simp
  obtain ⟨t, ht⟩ := hdiv
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hodd
  have hpp : ((p:ZMod (p^2))) * p = 0 := by
    have : ((p^2 : ℕ) : ZMod (p^2)) = 0 := ZMod.natCast_self _
    push_cast at this; rw [← this]; ring
  have hbb : ((p:ZMod (p^2)) * (t : ZMod (p^2))) * ((p:ZMod (p^2)) * (t : ZMod (p^2))) = 0 := by
    linear_combination ((t:ZMod (p^2)) * t) * hpp
  have hbp : ((p:ZMod (p^2)) * (t : ZMod (p^2))) * p = 0 := by
    linear_combination (t:ZMod (p^2)) * hpp
  have haR : (a : ZMod (p^2)) = 1 + (p:ZMod (p^2)) * (t : ZMod (p^2)) := by
    have : a = 1 + p * t := by linarith
    rw [this]; simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one]
  have hsum := core p k hk _ _ hbp hbb haR
  have h2' : ((∑ i ∈ Finset.range p, a ^ (i+1) : ℤ) : ZMod (p^2)) = 0 := by
    obtain ⟨m, hm⟩ := h2
    rw [hm]
    have : ((p:ZMod (p^2)))^2 = 0 := by linear_combination hpp
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, this, zero_mul]
  rw [Int.cast_sum] at h2'
  simp only [Int.cast_pow] at h2'
  rw [hsum] at h2'
  have := (ZMod.natCast_eq_zero_iff p (p^2)).1 h2'
  have hp2 := hp.two_le
  have := Nat.le_of_dvd hp.pos this
  nlinarith

end OMA.P277367

namespace OMA.P277367

section
variable {G : Type} [Group G]

lemma powP (h : G) (n : ℕ) [NeZero n] (hn : orderOf h = n) (i j : ZMod n) :
    h ^ ((i + j).val) = h ^ i.val * h ^ j.val := by
  have := pow_mod_orderOf h (i.val + j.val)
  rw [hn] at this
  rw [ZMod.val_add, this, pow_add]

lemma powS (h : G) (n : ℕ) [NeZero n] (hn : orderOf h = n) (i j : ZMod n) :
    h ^ ((j - i).val) = h ^ j.val * (h ^ i.val)⁻¹ := by
  have := powP h n hn (j - i) i
  rw [sub_add_cancel] at this
  rw [this]; group

lemma conjL (h g : G) (hinv : g * h * g⁻¹ = h⁻¹) (hg2 : g * g = 1) (m : ℕ) :
    h ^ m * g = g * (h ^ m)⁻¹ := by
  have hgi : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg2
  have h1 : g * h ^ m * g⁻¹ = (h ^ m)⁻¹ := by
    rw [← MulAut.conj_apply, map_pow, MulAut.conj_apply, hinv, inv_pow]
  rw [hgi] at h1
  calc h ^ m * g = g * (g * h ^ m * g) := by
        rw [← mul_assoc, ← mul_assoc, hg2, one_mul]
    _ = g * (h ^ m)⁻¹ := by rw [h1]

noncomputable def psi (h g : G) (n : ℕ) [NeZero n] (hn : orderOf h = n)
    (hinv : g * h * g⁻¹ = h⁻¹) (hg2 : g * g = 1) : DihedralGroup n →* G where
  toFun x := match x with
    | DihedralGroup.r i => h ^ i.val
    | DihedralGroup.sr i => g * h ^ i.val
  map_one' := by
    show h ^ (0 : ZMod n).val = 1
    simp
  map_mul' x y := by
    have hc : ∀ a b : ℕ, (h ^ a)⁻¹ * h ^ b = h ^ b * (h ^ a)⁻¹ := fun a b =>
      ((Commute.pow_pow_self h a b).inv_left).eq
    cases x with
    | r i => cases y with
      | r j =>
        show h ^ (i + j).val = h ^ i.val * h ^ j.val
        exact powP h n hn i j
      | sr j =>
        show g * h ^ (j - i).val = h ^ i.val * (g * h ^ j.val)
        rw [powS h n hn, ← mul_assoc (h ^ i.val), conjL h g hinv hg2, mul_assoc g, hc]
    | sr i => cases y with
      | r j =>
        show g * h ^ (i + j).val = g * h ^ i.val * h ^ j.val
        rw [powP h n hn, mul_assoc]
      | sr j =>
        show h ^ (j - i).val = g * h ^ i.val * (g * h ^ j.val)
        rw [powS h n hn, mul_assoc g, ← mul_assoc (h ^ i.val), conjL h g hinv hg2,
          ← mul_assoc, ← mul_assoc, hg2, one_mul]
        exact (hc _ _).symm

lemma dihedral_iso [Finite G] (H : Subgroup G) (h g : G) (n : ℕ) (hn : orderOf h = n)
    (hn0 : 0 < n) (hH : ∀ x ∈ H, ∃ k : ℤ, h ^ k = x) (hhH : h ∈ H) (hg : g ∉ H)
    (hinv : g * h * g⁻¹ = h⁻¹) (hg2 : g * g = 1) (hind : H.index = 2) :
    Nonempty (G ≃* DihedralGroup n) := by
  have : NeZero n := ⟨by omega⟩
  let ψ := psi h g n hn hinv hg2
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    cases x with
    | r i =>
      have hx' : h ^ i.val = 1 := hx
      have hd := orderOf_dvd_of_pow_eq_one hx'
      rw [hn] at hd
      have hl := ZMod.val_lt i
      have h0 : i.val = 0 := by
        rcases hd with ⟨c, hc⟩
        rcases c with _ | c
        · simpa using hc
        · nlinarith
      rw [ZMod.val_eq_zero] at h0
      rw [h0]; rfl
    | sr i =>
      have hx' : g * h ^ i.val = 1 := hx
      exfalso; apply hg
      have : g = (h ^ i.val)⁻¹ := eq_inv_of_mul_eq_one_left hx'
      rw [this]
      exact inv_mem (pow_mem hhH _)
  have hHz : H = Subgroup.zpowers h := by
    apply le_antisymm
    · intro x hx
      obtain ⟨k, hk⟩ := hH x hx
      exact Subgroup.mem_zpowers_iff.2 ⟨k, hk⟩
    · exact (Subgroup.zpowers_le).2 hhH
  have hcard : Nat.card G = 2 * n := by
    rw [← H.card_mul_index, hind, hHz, Nat.card_zpowers, hn]; ring
  have hbij : Function.Bijective ψ := hinj.bijective_of_nat_card_le (by
    rw [hcard, DihedralGroup.nat_card])
  exact ⟨(MulEquiv.ofBijective ψ hbij).symm⟩

end
end OMA.P277367

namespace OMA.P277367
open OMA.S_mo_277367

lemma backward (p : ℕ) (G : Type) [Group G]
    (hr : ((∀ g : G, g ^ p = 1) ∧ hughes G p = ⊥) ∨
        (p = 2 ∧ (∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃* DihedralGroup (2 ^ m))) ∧
          (hughes G p).index = 2)) : IsCyclic (hughes G p) := by
  rcases hr with ⟨-, hb⟩ | ⟨rfl, ⟨m, -, ⟨e⟩⟩, -⟩
  · rw [hb]; infer_instance
  · have : NeZero (2 ^ m) := ⟨by positivity⟩
    have hle : hughes G 2 ≤ Subgroup.zpowers (e.symm (DihedralGroup.r 1)) := by
      apply (Subgroup.closure_le _).2
      intro x hx
      have hx' : orderOf (e x) ≠ 2 := by rw [MulEquiv.orderOf_eq]; exact hx
      have hex : e.symm (e x) = x := e.symm_apply_apply x
      cases hy : e x with
      | sr i => rw [hy, DihedralGroup.orderOf_sr] at hx'; exact absurd rfl hx'
      | r i =>
        rw [hy] at hex
        rw [← hex]
        refine Subgroup.mem_zpowers_iff.2 ⟨(i.val : ℤ), ?_⟩
        rw [zpow_natCast, ← map_pow, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    exact Subgroup.isCyclic_of_le hle

lemma forward (p : ℕ) (G : Type) [Group G] [Finite G] (hp : p.Prime) (hG : IsPGroup p G)
    (hna : ∃ x y : G, x * y ≠ y * x) (hc : IsCyclic (hughes G p)) :
    ((∀ g : G, g ^ p = 1) ∧ hughes G p = ⊥) ∨
        (p = 2 ∧ (∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃* DihedralGroup (2 ^ m))) ∧
          (hughes G p).index = 2) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  by_cases hb : hughes G p = ⊥
  · left
    refine ⟨fun g => ?_, hb⟩
    by_cases hg : g ∈ hughes G p
    · rw [hb, Subgroup.mem_bot] at hg; simp [hg]
    · exact pow_notin hg
  right
  obtain ⟨h0, hgen⟩ := hc.exists_generator
  set h : G := (h0 : G) with hhdef
  have hhH : h ∈ hughes G p := h0.2
  have hmemH : ∀ x ∈ hughes G p, ∃ k : ℤ, h ^ k = x := by
    intro x hx
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨x, hx⟩)
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  have hx : ∃ x : G, orderOf x ≠ p ∧ x ≠ 1 := by
    by_contra hne
    push Not at hne
    apply hb
    rw [eq_bot_iff]
    apply (Subgroup.closure_le _).2
    intro x hx
    exact (Subgroup.mem_bot).2 (hne x hx)
  obtain ⟨x, hxp, hx1⟩ := hx
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 hG) x
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · exact absurd (orderOf_eq_one_iff.1 (by simpa using hk)) hx1
    · exact absurd (by simpa using hk) hxp
    · omega
  have hxH : x ∈ hughes G p := Subgroup.subset_closure hxp
  obtain ⟨j, hj⟩ := hmemH x hxH
  have hdvd : p ^ 2 ∣ orderOf h := by
    have h1 : orderOf x ∣ orderOf h :=
      orderOf_dvd_of_mem_zpowers (Subgroup.mem_zpowers_iff.2 ⟨j, hj⟩)
    rw [hk] at h1
    exact (pow_dvd_pow p hk2).trans h1
  have hout : ∃ g : G, g ∉ hughes G p := by
    by_contra hall
    push Not at hall
    obtain ⟨a, b, hab⟩ := hna
    obtain ⟨i1, rfl⟩ := hmemH a (hall a)
    obtain ⟨i2, rfl⟩ := hmemH b (hall b)
    exact hab (zpow_mul_comm h i1 i2)
  obtain ⟨g, hg⟩ := hout
  have hgh : g * h ∉ hughes G p := by
    intro hm; apply hg
    have : g = (g * h) * h⁻¹ := by group
    rw [this]; exact mul_mem hm (inv_mem hhH)
  obtain ⟨a, ha⟩ := hmemH _ (conj_mem hhH g)
  have hp2 : p = 2 := by
    by_contra hp2
    apply numth p hp hp2 a
    · have e1 := conj_pow_formula g h a ha.symm p
      rw [pow_notin hg] at e1
      simp only [one_mul, inv_one, mul_one] at e1
      have e2 : h ^ (a ^ p - 1) = 1 := by
        rw [zpow_sub, ← e1]; simp
      have e3 := orderOf_dvd_iff_zpow_eq_one.2 e2
      exact (Int.natCast_dvd_natCast.2 hdvd).trans (by exact_mod_cast e3)
    · have e1 := prod_formula g h a ha.symm p
      rw [pow_notin hg, pow_notin hgh, mul_one] at e1
      have e3 := orderOf_dvd_iff_zpow_eq_one.2 e1.symm
      exact (Int.natCast_dvd_natCast.2 hdvd).trans (by exact_mod_cast e3)
  subst hp2
  have hsq : ∀ y : G, y ∉ hughes G 2 → y * y = 1 := by
    intro y hy; rw [← sq]; exact pow_notin hy
  have hinvall : ∀ y : G, y ∉ hughes G 2 → y * h * y⁻¹ = h⁻¹ := by
    intro y hy
    have hyh : y * h ∉ hughes G 2 := by
      intro hm; apply hy
      have : y = (y * h) * h⁻¹ := by group
      rw [this]; exact mul_mem hm (inv_mem hhH)
    have h1 := hsq y hy
    have h2 := hsq _ hyh
    have hyi : y⁻¹ = y := inv_eq_of_mul_eq_one_right h1
    rw [hyi]
    apply eq_inv_of_mul_eq_one_left
    rw [← h2]; group
  have hh2 : h * h ≠ 1 := by
    intro hh
    have := orderOf_dvd_of_pow_eq_one (show h ^ 2 = 1 by rw [sq]; exact hh)
    have := Nat.le_of_dvd (by norm_num) ((dvd_trans (by norm_num : 4 ∣ 2 ^ 2) hdvd).trans this)
    omega
  have hprod : ∀ y z : G, y ∉ hughes G 2 → z ∉ hughes G 2 → y * z ∈ hughes G 2 := by
    intro y z hy hz
    by_contra hyz
    have e1 := hinvall _ hyz
    have e2 : y * z * h * (y * z)⁻¹ = y * (z * h * z⁻¹) * y⁻¹ := by group
    rw [e2, hinvall z hz] at e1
    have e3 : y * h⁻¹ * y⁻¹ = (y * h * y⁻¹)⁻¹ := by group
    rw [e3, hinvall y hy, inv_inv] at e1
    apply hh2
    calc h * h = h * h⁻¹ := by rw [← e1]
      _ = 1 := mul_inv_cancel h
  have hind : (hughes G 2).index = 2 := by
    rw [Subgroup.index_eq_two_iff]
    refine ⟨g, fun b => ?_⟩
    by_cases hb : b ∈ hughes G 2
    · have : b * g ∉ hughes G 2 := by
        intro hm; apply hg
        have : g = b⁻¹ * (b * g) := by group
        rw [this]; exact mul_mem (inv_mem hb) hm
      simp [Xor, hb, this]
    · have := hprod b g hb hg
      simp [Xor, hb, this]
  obtain ⟨m, hm⟩ := (IsPGroup.iff_orderOf.1 hG) h
  have hm2 : 2 ≤ m := by
    rw [hm] at hdvd
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 hdvd
  refine ⟨rfl, ⟨m, hm2, dihedral_iso (hughes G 2) h g (2 ^ m) hm (by positivity) hmemH hhH hg
    (hinvall g hg) (hsq g hg) hind⟩, hind⟩

end OMA.P277367

theorem OMA.solution : type_of% @OMA.S_mo_277367.main := by
  intro p G _ _ hp hG hna
  exact ⟨OMA.P277367.forward p G hp hG hna, OMA.P277367.backward p G⟩

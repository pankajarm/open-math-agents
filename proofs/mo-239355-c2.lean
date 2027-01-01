import OMAStatements.S_mo_239355_c2
import Mathlib

namespace P239355
open OMA.S_mo_239355_c2

private lemma inV_exp (q : ℕ) : ∀ (i : ℕ) (G : Type) [Group G], InV q i G → ∀ x : G, x ^ q ^ i = 1
  | 0, G, _, h, x => by
      have : Subsingleton G := h
      exact Subsingleton.elim _ _
  | i + 1, G, _, ⟨N, hN, h1, _, h3⟩, x => by
      have h := inV_exp q i (G ⧸ N) h3 (x : G ⧸ N)
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
      rw [pow_succ, pow_mul]
      exact h1 _ h

/-- The subgroup of elements killed by n in a commutative group. -/
private def tor {G : Type} [Group G] (hc : ∀ x y : G, x * y = y * x) (n : ℕ) : Subgroup G where
  carrier := {x | x ^ n = 1}
  one_mem' := one_pow n
  mul_mem' := by
    intro a b ha hb
    change (a * b) ^ n = 1
    rw [Commute.mul_pow (hc a b), show a ^ n = 1 from ha, show b ^ n = 1 from hb, one_mul]
  inv_mem' := by
    intro a ha
    change a⁻¹ ^ n = 1
    rw [inv_pow, show a ^ n = 1 from ha, inv_one]

private lemma tor_normal {G : Type} [Group G] (hc : ∀ x y : G, x * y = y * x) (N : Subgroup G) :
    N.Normal := ⟨fun n hn g => by rwa [hc g n, mul_assoc, mul_inv_cancel, mul_one]⟩

private lemma quot_comm {G : Type} [Group G] (hc : ∀ x y : G, x * y = y * x) (N : Subgroup G)
    [N.Normal] (x y : G ⧸ N) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_mul, hc a b, QuotientGroup.mk_mul]

private lemma inV_of (q : ℕ) : ∀ (i : ℕ) (G : Type) [Group G], (∀ x y : G, x * y = y * x) →
    (∀ x : G, x ^ q ^ i = 1) → InV q i G
  | 0, G, _, _, h => ⟨fun a b => by simpa using (h a).trans (h b).symm⟩
  | i + 1, G, _, hc, h => by
      have : (tor hc q).Normal := tor_normal hc _
      refine ⟨tor hc q, this, fun x hx => hx, fun x _ y _ => hc x y,
        inV_of q i _ (quot_comm hc _) ?_⟩
      intro x
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      change (a ^ q ^ i) ^ q = 1
      rw [← pow_mul, ← pow_succ]; exact h a

/-- Groups in G_p * V^i have exponent dividing p^s q^i. -/
private lemma gpvi_exp {p q i : ℕ} {G : Type} [Group G] (hp : p.Prime) (h : InGpVi p q i G) :
    ∃ s, ∀ x : G, x ^ (q ^ i * p ^ s) = 1 := by
  obtain ⟨hf, N, hN, h1, h2⟩ := h
  have := Fact.mk hp
  obtain ⟨s, hs⟩ := IsPGroup.iff_card.1 h1
  refine ⟨s, fun x => ?_⟩
  have h := inV_exp q i _ h2 (x : G ⧸ N)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
  rw [pow_mul, ← hs]
  have := pow_card_eq_one' (x := (⟨_, h⟩ : N))
  exact congrArg Subtype.val this

section
variable {A : Type} [Finite A] [Nonempty A]

/-- Exponent sum. -/
private noncomputable def phi (A : Type) : FreeGroup A →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd 1

/-- Words whose exponent sum is divisible by n. -/
private noncomputable def K (A : Type) (n : ℕ) : Subgroup (FreeGroup A) :=
  (Subgroup.zpowers (Multiplicative.ofAdd (n : ℤ))).comap (phi A)

private lemma mem_K {n : ℕ} {x : FreeGroup A} : x ∈ K A n ↔ (n : ℤ) ∣ (phi A x).toAdd := by
  rw [K, Subgroup.mem_comap, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← hk]; simp [mul_comm]⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [hk]; simp [mul_comm]

private lemma phi_gen (a : A) : phi A (FreeGroup.of a) = Multiplicative.ofAdd 1 := by simp [phi]

private lemma phi_surj : Function.Surjective (phi A) := by
  intro z
  obtain ⟨a⟩ := ‹Nonempty A›
  refine ⟨FreeGroup.of a ^ z.toAdd, ?_⟩
  rw [map_zpow, phi_gen, ← ofAdd_zsmul]; simp

private instance (n : ℕ) : (K A n).Normal := by unfold K; infer_instance

private lemma index_K (n : ℕ) : (K A n).index = n := by
  rw [K, Subgroup.index_comap_of_surjective _ phi_surj]
  have : Subgroup.zpowers (Multiplicative.ofAdd (n : ℤ)) =
      AddSubgroup.toSubgroup (AddSubgroup.zmultiples (n : ℤ)) := by
    ext x; rfl
  rw [this, AddSubgroup.index_toSubgroup, Int.index_zmultiples]; simp

private lemma quot_K_comm (n : ℕ) (x y : FreeGroup A ⧸ K A n) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, mem_K]
  have : (phi A ((a * b)⁻¹ * (b * a))).toAdd = 0 := by
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]; ring
  rw [this]; exact dvd_zero _

private lemma quot_K_pow (n : ℕ) (x : FreeGroup A ⧸ K A n) : x ^ n = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_K]
  simp

private lemma quot_K_finite {n : ℕ} (hn : n ≠ 0) : Finite (FreeGroup A ⧸ K A n) := by
  have : (K A n).FiniteIndex := ⟨by rwa [index_K]⟩
  infer_instance

private lemma K_le {m n : ℕ} (h : m ∣ n) : K A n ≤ K A m := fun x hx =>
  mem_K.2 ((Int.natCast_dvd_natCast.2 h).trans (mem_K.1 hx))

private lemma isPGroup_bot (p : ℕ) (G : Type) [Group G] : IsPGroup p (⊥ : Subgroup G) :=
  fun x => ⟨0, Subsingleton.elim _ _⟩

private lemma botq {G : Type} [Group G] (n : ℕ) (h : ∀ x : G, x ^ n = 1)
    (x : G ⧸ (⊥ : Subgroup G)) : x ^ n = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_pow, h a]; rfl

private lemma cl_le {C : ∀ (G : Type) [Group G], Prop} {F : Type} [Group F] (H N : Subgroup F)
    [hN : N.Normal] (h : C (F ⧸ N)) : Cl C H ≤ H ⊔ N :=
  iInf_le_of_le N (iInf_le_of_le hN (iInf_le _ h))

private lemma le_cl (C : ∀ (G : Type) [Group G], Prop) {F : Type} [Group F] (H : Subgroup F) :
    H ≤ Cl C H := le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_sup_left

private lemma cl_gpgq {p q : ℕ} (hq : q.Prime) (b : ℕ) : Cl (InGpGq p q) (K A (q ^ b)) = K A (q ^ b) := by
  refine le_antisymm ?_ (le_cl _ _)
  have h : InGpGq p q (FreeGroup A ⧸ K A (q ^ b)) :=
    ⟨quot_K_finite (pow_ne_zero _ hq.ne_zero), ⊥, inferInstance, isPGroup_bot _ _,
      fun x => ⟨b, botq _ (quot_K_pow _) x⟩⟩
  exact (cl_le _ _ h).trans (by rw [sup_idem])

private lemma cl_gpvi {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (b i : ℕ) :
    Cl (InGpVi p q i) (K A (q ^ b)) = K A (q ^ min i b) := by
  apply le_antisymm
  · have h : InGpVi p q i (FreeGroup A ⧸ K A (q ^ min i b)) := by
      refine ⟨quot_K_finite (pow_ne_zero _ hq.ne_zero), ⊥, inferInstance, isPGroup_bot _ _, ?_⟩
      refine inV_of q i _ (quot_comm (quot_K_comm _) _) (botq _ fun x => ?_)
      obtain ⟨c, hc⟩ := pow_dvd_pow q (min_le_left i b)
      rw [hc, pow_mul, quot_K_pow, one_pow]
    exact (cl_le _ _ h).trans (sup_le (K_le (pow_dvd_pow q (min_le_right i b))) le_rfl)
  · refine le_iInf fun N => le_iInf fun hN => le_iInf fun h => ?_
    obtain ⟨s, hs⟩ := gpvi_exp hp h
    intro x hx
    obtain ⟨k, hk⟩ := mem_K.1 hx
    obtain ⟨a⟩ := ‹Nonempty A›
    have hg : Nat.gcd (q ^ b) (q ^ i * p ^ s) = q ^ min i b := by
      rw [Nat.Coprime.gcd_mul_right_cancel_right]
      · rcases le_total i b with h | h
        · rw [min_eq_left h]; exact Nat.gcd_eq_right (pow_dvd_pow q h)
        · rw [min_eq_right h]; exact Nat.gcd_eq_left (pow_dvd_pow q h)
      · exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq)
    have hbez := Nat.gcd_eq_gcd_ab (q ^ b) (q ^ i * p ^ s)
    rw [hg] at hbez
    set u := Nat.gcdA (q ^ b) (q ^ i * p ^ s)
    set v := Nat.gcdB (q ^ b) (q ^ i * p ^ s)
    have hy : FreeGroup.of a ^ (((q ^ i * p ^ s : ℕ) : ℤ) * (v * k)) ∈ N := by
      rw [zpow_mul, zpow_natCast]
      refine N.zpow_mem ?_ _
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact hs _
    have hz : x * (FreeGroup.of a ^ (((q ^ i * p ^ s : ℕ) : ℤ) * (v * k)))⁻¹ ∈ K A (q ^ b) := by
      rw [mem_K, map_mul, map_inv, map_zpow, phi_gen, ← ofAdd_zsmul, toAdd_mul, toAdd_inv,
        toAdd_ofAdd, hk, hbez]
      exact ⟨u * k, by rw [smul_eq_mul]; ring⟩
    have := Subgroup.mul_mem_sup hz hy
    rwa [inv_mul_cancel_right] at this

end

end P239355

theorem OMA.solution : type_of% @OMA.S_mo_239355_c2.main := by
  intro p q hp hq hpq A _ _ b
  refine ⟨P239355.K A (q ^ b), ?_, P239355.index_K _, P239355.cl_gpgq hq b, fun i => ?_, fun i => ?_⟩
  · have : (P239355.K A (q ^ b)).FiniteIndex :=
      ⟨by rw [P239355.index_K]; exact pow_ne_zero _ hq.ne_zero⟩
    exact (Group.fg_iff_subgroup_fg _).1 inferInstance
  · rw [P239355.cl_gpvi hp hq hpq, P239355.index_K]
  · rw [P239355.cl_gpvi hp hq hpq, P239355.cl_gpgq hq]
    constructor
    · intro h
      have := congrArg Subgroup.index h
      rw [P239355.index_K, P239355.index_K] at this
      have := Nat.pow_right_injective hq.two_le this
      omega
    · intro h; rw [min_eq_right h]

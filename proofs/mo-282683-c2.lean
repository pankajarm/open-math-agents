import OMAStatements.S_mo_282683_c2
import Mathlib

namespace W4e282683
open OMA.S_mo_282683_c2

lemma eul_congr {L M : Type} [PartialOrder L] [PartialOrder M] (e : L ≃o M) (h : IsEulerian M) :
    IsEulerian L := by
  obtain ⟨r, h1, h2⟩ := h
  refine ⟨fun a => r (e a), fun a b hab => h1 _ _ ((apply_covBy_apply_iff e).2 hab), fun a b hab => ?_⟩
  have := h2 (e a) (e b) (e.lt_iff_lt.2 hab)
  rw [Nat.card_congr (e.toEquiv.subtypeEquiv (q := fun c => e a ≤ c ∧ c ≤ e b ∧ Even (r c))
      fun c => by simp), this]
  exact (Nat.card_congr (e.toEquiv.subtypeEquiv (q := fun c => e a ≤ c ∧ c ≤ e b ∧ Odd (r c))
      fun c => by simp)).symm

lemma bool_congr {L M : Type} [PartialOrder L] [PartialOrder M] (e : L ≃o M) (h : IsBoolean M) :
    IsBoolean L := by
  obtain ⟨n, ⟨f⟩⟩ := h
  exact ⟨n, ⟨e.trans f⟩⟩

lemma eul_set (n : ℕ) : IsEulerian (Set (Fin n)) := by
  classical
  refine ⟨Set.ncard, fun a b hab => ?_, fun a b hab => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Set.covBy_iff_exists_insert.1 hab
    exact Set.ncard_insert_of_notMem hx
  · obtain ⟨x, hxb, hxa⟩ := Set.exists_of_ssubset hab
    let t : Set (Fin n) → Set (Fin n) := fun c => if x ∈ c then c \ {x} else insert x c
    have tt : ∀ c, t (t c) = c := by
      intro c
      by_cases h : x ∈ c
      · simp [t, h]
      · simp [t, h]
    have tc : ∀ c, a ≤ c → c ≤ b → a ≤ t c ∧ t c ≤ b := by
      intro c h1 h2
      by_cases h : x ∈ c
      · simp only [t, h, if_true]
        exact ⟨fun y hy => ⟨h1 hy, fun e => hxa (e ▸ hy)⟩, fun y hy => h2 hy.1⟩
      · simp only [t, h, if_false]
        exact ⟨fun y hy => Or.inr (h1 hy), Set.insert_subset hxb h2⟩
    have tp : ∀ c, (Even (t c).ncard ↔ Odd c.ncard) := by
      intro c
      by_cases h : x ∈ c
      · simp only [t, h, if_true]
        have := Set.ncard_sdiff_singleton_add_one h
        rw [← this, Nat.odd_add_one, Nat.not_odd_iff_even]
      · simp only [t, h, if_false]
        rw [Set.ncard_insert_of_notMem h, Nat.even_add_one, Nat.not_even_iff_odd]
    have tp' : ∀ c, (Odd (t c).ncard ↔ Even c.ncard) := fun c => by
      have := tp (t c); rw [tt] at this; exact this.symm
    exact Nat.card_congr
      { toFun := fun c => ⟨t c.1, (tc _ c.2.1 c.2.2.1).1, (tc _ c.2.1 c.2.2.1).2, (tp' _).2 c.2.2.2⟩
        invFun := fun c => ⟨t c.1, (tc _ c.2.1 c.2.2.1).1, (tc _ c.2.1 c.2.2.1).2, (tp _).2 c.2.2.2⟩
        left_inv := fun c => Subtype.ext (tt _)
        right_inv := fun c => Subtype.ext (tt _) }

variable {A : Type} [Group A] [Finite A]

lemma card_mid {p : ℕ} (hp : p.Prime) {P R : Subgroup A} (hP : Nat.card P = p ^ 2)
    (h : R ≤ P) (h1 : R ≠ ⊥) (h2 : R ≠ P) : Nat.card R = p := by
  have hd := Subgroup.card_dvd_of_le h
  rw [hP] at hd
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp).1 hd
  interval_cases k
  · exact absurd (Subgroup.card_eq_one.1 (by simpa using hk')) h1
  · simpa using hk'
  · exact absurd (Subgroup.eq_of_le_of_card_ge h (by rw [hk', hP])) h2

lemma cov_bot {p : ℕ} (hp : p.Prime) {R : Subgroup A} (hR : Nat.card R = p) : ⊥ ⋖ R := by
  refine ⟨bot_lt_iff_ne_bot.2 fun e => ?_, fun S h1 h2 => ?_⟩
  · rw [e, Subgroup.card_bot] at hR
    exact hp.one_lt.ne hR
  · have hd := Subgroup.card_dvd_of_le h2.le
    rw [hR] at hd
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · exact h1.ne' (Subgroup.card_eq_one.1 h)
    · exact h2.ne (Subgroup.eq_of_le_of_card_ge h2.le (by rw [h, hR]))

lemma two_mid {p : ℕ} (hp : p.Prime) (h : IsEulerian (Subgroup A)) {P : Subgroup A}
    (hP : Nat.card P = p ^ 2) : ∃ Q R : Subgroup A, Q ≠ R ∧
      ∀ S : Subgroup A, (S ≤ P ∧ S ≠ ⊥ ∧ S ≠ P) ↔ (S = Q ∨ S = R) := by
  obtain ⟨r, h1, h2⟩ := h
  have := Fact.mk hp
  have hbP : (⊥ : Subgroup A) < P := bot_lt_iff_ne_bot.2 fun e => by
    rw [e, Subgroup.card_bot] at hP
    exact (Nat.one_lt_pow (by norm_num) hp.one_lt).ne hP
  have mid : ∀ S : Subgroup A, S ≤ P → S ≠ ⊥ → S ≠ P → r S = r ⊥ + 1 := fun S a b c =>
    h1 _ _ (cov_bot hp (card_mid hp hP a b c))
  have top : r P = r ⊥ + 2 := by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [hP]; exact dvd_pow_self p two_ne_zero)
    have hx' : Nat.card (Subgroup.zpowers (x : A)) = p := by
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]
    have hle : Subgroup.zpowers (x : A) ≤ P := by simp
    have hne : Subgroup.zpowers (x : A) ≠ P := fun e => by
      rw [e, hP] at hx'
      have := hp.one_lt
      nlinarith
    have hc : Subgroup.zpowers (x : A) ⋖ P := by
      refine ⟨lt_of_le_of_ne hle hne, fun S a b => ?_⟩
      have hSb : S ≠ ⊥ := fun e => by rw [e] at a; exact not_lt_bot a
      have := card_mid hp hP b.le hSb b.ne
      exact a.ne (Subgroup.eq_of_le_of_card_ge a.le (by rw [this, hx']))
    rw [h1 _ _ hc, h1 _ _ (cov_bot hp hx')]
  have key := h2 ⊥ P hbP
  let M : Set (Subgroup A) := {S | S ≤ P ∧ S ≠ ⊥ ∧ S ≠ P}
  have hD : ({⊥, P} : Set (Subgroup A)).ncard = 2 := Set.ncard_pair hbP.ne
  have cD : ∀ q : ℕ → Prop, q (r ⊥) → q (r ⊥ + 2) → ¬ q (r ⊥ + 1) →
      {c : Subgroup A | ⊥ ≤ c ∧ c ≤ P ∧ q (r c)} = {⊥, P} := by
    intro q a b c
    ext S
    simp only [Set.mem_ofPred_eq, bot_le, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, t⟩
      by_contra hh
      rw [not_or] at hh
      rw [mid S s hh.1 hh.2] at t
      exact c t
    · rintro (rfl | rfl)
      · exact ⟨bot_le, a⟩
      · exact ⟨le_rfl, top ▸ b⟩
  have cM : ∀ q : ℕ → Prop, ¬ q (r ⊥) → ¬ q (r ⊥ + 2) → q (r ⊥ + 1) →
      {c : Subgroup A | ⊥ ≤ c ∧ c ≤ P ∧ q (r c)} = M := by
    intro q a b c
    ext S
    simp only [Set.mem_ofPred_eq, bot_le, true_and, M]
    constructor
    · rintro ⟨s, t⟩
      refine ⟨s, ?_, ?_⟩
      · rintro rfl; exact a t
      · rintro rfl; exact b (top ▸ t)
    · rintro ⟨s, t, u⟩
      exact ⟨s, (mid S s t u).symm ▸ c⟩
  have key' : {c : Subgroup A | ⊥ ≤ c ∧ c ≤ P ∧ Even (r c)}.ncard =
      {c : Subgroup A | ⊥ ≤ c ∧ c ≤ P ∧ Odd (r c)}.ncard := key
  have hM : M.ncard = 2 := by
    rcases Nat.even_or_odd (r ⊥) with he | ho
    · rw [cD Even he (by simpa [Nat.even_add] using he) (by simpa [Nat.even_add_one] using he),
        cM Odd (by simpa using he) (by simpa [Nat.odd_add, parity_simps] using he) he.add_one, hD] at key'
      exact key'.symm
    · rw [cM Even (by simpa using ho) (by simpa [Nat.even_add] using ho) ho.add_one,
        cD Odd ho (by simpa [Nat.odd_add, parity_simps] using ho)
          (by rw [Nat.odd_add_one]; exact not_not.2 ho), hD] at key'
      exact key'
  obtain ⟨Q, R, hQR, hh⟩ := Set.ncard_eq_two.1 hM
  exact ⟨Q, R, hQR, fun S => by
    have := congrArg (S ∈ ·) hh
    simpa [M] using this⟩

lemma eul_sqf (h : IsEulerian (Subgroup A)) : Squarefree (Nat.card A) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have := Fact.mk hp
  obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime (G := A) p (n := 2) (by rwa [pow_two])
  obtain ⟨Q, R, hQR, hS⟩ := two_mid hp h hP
  have q := (hS Q).2 (Or.inl rfl)
  have r := (hS R).2 (Or.inr rfl)
  have cQ := card_mid hp hP q.1 q.2.1 q.2.2
  have cR := card_mid hp hP r.1 r.2.1 r.2.2
  by_cases hc : ∃ x, Subgroup.zpowers x = P
  · obtain ⟨x, rfl⟩ := hc
    rw [Nat.card_zpowers] at hP
    have hz : Nat.card (Subgroup.zpowers (x ^ p)) = p := by
      rw [Nat.card_zpowers, orderOf_pow_of_dvd hp.ne_zero (by rw [hP]; exact dvd_pow_self p two_ne_zero), hP,
        pow_two, Nat.mul_div_cancel _ hp.pos]
    have sub : ∀ S : Subgroup A, S ≤ Subgroup.zpowers x → Nat.card S = p →
        S = Subgroup.zpowers (x ^ p) := by
      intro S hS hc
      refine Subgroup.eq_of_le_of_card_ge (fun y hy => ?_) (by rw [hz, hc])
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hS hy)
      have h1 : (x ^ k) ^ p = 1 := by
        have := orderOf_dvd_iff_pow_eq_one.1 (hc ▸ Subgroup.orderOf_dvd_natCard S hy)
        exact this
      rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hP] at h1
      have h2 : (p : ℤ) ∣ k := by
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        refine Int.dvd_of_mul_dvd_mul_right hp0 ?_
        rw [← pow_two]; exact_mod_cast h1
      obtain ⟨j, rfl⟩ := h2
      rw [zpow_mul, zpow_natCast]
      exact Subgroup.zpow_mem_zpowers _ _
    exact hQR ((sub Q q.1 cQ).trans (sub R r.1 cR).symm)
  · have hsub : (P : Set A) ⊆ Q ∪ ((R : Set A) \ {1}) := by
      intro y hy
      by_cases hy1 : y = 1
      · exact Or.inl (hy1 ▸ Q.one_mem)
      · have := (hS (Subgroup.zpowers y)).1
          ⟨by simpa using hy, by simpa using hy1, fun e => hc ⟨y, e⟩⟩
        rcases this with e | e
        · exact Or.inl (e ▸ Subgroup.mem_zpowers y)
        · exact Or.inr ⟨e ▸ Subgroup.mem_zpowers y, hy1⟩
    have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h2 := Set.ncard_sdiff_singleton_add_one (s := (R : Set A)) R.one_mem
    have e1 : (P : Set A).ncard = p ^ 2 := hP
    have e2 : (Q : Set A).ncard = p := cQ
    have e3 : (R : Set A).ncard = p := cR
    rw [e1, e2] at h1
    rw [e3] at h2
    have := hp.two_le
    nlinarith

omit [Finite A] in
lemma mem_of_pow (hc : ∀ x y : A, x * y = y * x) (hs : Squarefree (Nat.card A)) (K : Subgroup A)
    {x : A} (hx : x ^ Nat.card K = 1) : x ∈ K := by
  have hn : K.Normal := ⟨fun n hn g => by rwa [hc g n, mul_assoc, mul_inv_cancel, mul_one]⟩
  rw [← K.card_mul_index] at hs
  have hco := Nat.coprime_of_squarefree_mul hs
  rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
  refine Nat.eq_one_of_dvd_coprimes hco ?_ ?_
  · rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, hx, QuotientGroup.mk_one]
  · exact orderOf_dvd_natCard _

lemma sqf_bool (hc : ∀ x y : A, x * y = y * x) (hs : Squarefree (Nat.card A)) :
    IsBoolean (Subgroup A) := by
  let T := {p // p ∈ (Nat.card A).primeFactors}
  let f : Subgroup A → Set T := fun K => {p | p.1 ∣ Nat.card K}
  have hf : ∀ K K' : Subgroup A, f K ⊆ f K' ↔ K ≤ K' := by
    intro K K'
    refine ⟨fun h x hx => mem_of_pow hc hs K' ?_, fun h p hp => dvd_trans hp (Subgroup.card_dvd_of_le h)⟩
    rw [← orderOf_dvd_iff_pow_eq_one]
    have h1 : orderOf x ∣ Nat.card K := Subgroup.orderOf_dvd_natCard K hx
    refine h1.trans ?_
    have hsK := hs.squarefree_of_dvd (Subgroup.card_subgroup_dvd_card K)
    rw [← Nat.prod_primeFactors_of_squarefree hsK]
    refine (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_).trans
      (Nat.prod_primeFactors_dvd (Nat.card K'))
    have hp' := Nat.mem_primeFactors.1 hp
    exact Nat.mem_primeFactors.2 ⟨hp'.1, h (a := ⟨p, Nat.mem_primeFactors.2
      ⟨hp'.1, hp'.2.1.trans (Subgroup.card_subgroup_dvd_card K), Nat.card_pos.ne'⟩⟩) hp'.2.1,
      Nat.card_pos.ne'⟩
  have hsurj : Function.Surjective f := by
    classical
    intro S
    let F : Finset T := Finset.univ.filter (· ∈ S)
    let d := ∏ p ∈ F, p.1
    let K : Subgroup A :=
      { carrier := {x | x ^ d = 1}
        one_mem' := one_pow _
        mul_mem' := fun {a b} ha hb => by
          change (a * b) ^ d = 1
          rw [(show Commute a b from hc a b).mul_pow, show a ^ d = 1 from ha, show b ^ d = 1 from hb, one_mul]
        inv_mem' := fun {a} ha => by
          change a⁻¹ ^ d = 1
          rw [inv_pow, show a ^ d = 1 from ha, inv_one] }
    refine ⟨K, ?_⟩
    ext ⟨p, hp⟩
    have hpp := (Nat.mem_primeFactors.1 hp).1
    have := Fact.mk hpp
    constructor
    · intro h
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) p h
      have h1 : (x : A) ^ d = 1 := x.2
      rw [← orderOf_dvd_iff_pow_eq_one, Subgroup.orderOf_coe, hx] at h1
      obtain ⟨⟨q, hq⟩, hqF, hpq⟩ := (Nat.Prime.prime hpp).exists_mem_finset_dvd h1
      have e := (Nat.prime_dvd_prime_iff_eq hpp (Nat.mem_primeFactors.1 hq).1).1 hpq
      subst e
      exact (Finset.mem_filter.1 hqF).2
    · intro h
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := A) p (Nat.mem_primeFactors.1 hp).2.1
      have h1 : x ∈ K := by
        change x ^ d = 1
        rw [← orderOf_dvd_iff_pow_eq_one, hx]
        exact Finset.dvd_prod_of_mem (fun p : T => p.1) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      change p ∣ Nat.card K
      rw [← hx]
      exact Subgroup.orderOf_dvd_natCard K h1
  have hinj : Function.Injective f := fun K K' h =>
    le_antisymm ((hf _ _).1 h.le) ((hf _ _).1 h.ge)
  let e1 : Subgroup A ≃o Set T :=
    { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
      map_rel_iff' := fun {a b} => hf a b }
  let g := Fintype.equivFin T
  let e2 : Set T ≃o Set (Fin (Fintype.card T)) :=
    { toEquiv := Equiv.Set.congr g
      map_rel_iff' := fun {a b} => Set.image_subset_image_iff g.injective }
  exact ⟨_, ⟨e1.trans e2⟩⟩

end W4e282683

open W4e282683 OMA.S_mo_282683_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_282683_c2.main := by
  intro G _ _ H _ hc
  let e0 : Set.Icc H (⊤ : Subgroup G) ≃o {K : Subgroup G // H ≤ K} :=
    { toFun := fun K => ⟨K.1, K.2.1⟩
      invFun := fun K => ⟨K.1, K.2, le_top⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let e : Set.Icc H (⊤ : Subgroup G) ≃o Subgroup (G ⧸ H) :=
    e0.trans (QuotientGroup.comapMk'OrderIso H).symm
  have a1 : IsEulerian (Set.Icc H (⊤ : Subgroup G)) → Squarefree H.index := fun h =>
    eul_sqf (eul_congr e.symm h)
  have a2 : Squarefree H.index → IsBoolean (Set.Icc H (⊤ : Subgroup G)) := fun h =>
    bool_congr e (sqf_bool hc h)
  have a3 : IsBoolean (Set.Icc H (⊤ : Subgroup G)) → IsEulerian (Set.Icc H (⊤ : Subgroup G)) := by
    rintro ⟨n, ⟨f⟩⟩
    exact eul_congr f (eul_set n)
  exact ⟨⟨fun h => a2 (a1 h), a3⟩, ⟨fun h => a1 (a3 h), a2⟩⟩

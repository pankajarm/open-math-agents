import OMAStatements.S_mo_209687
import Mathlib

namespace W283

open Multiplicative

theorem coatom_char {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [Finite Q]
    (hQ : IsPGroup p Q) (M : Subgroup Q) (hM : IsCoatom M) :
    ∃ χ : Q →* Multiplicative (ZMod p), M ≤ χ.ker ∧ χ ≠ 1 := by
  have := hQ.isNilpotent
  have hN : M.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff]
    have h1 := Group.normalizerCondition_of_isNilpotent (G := Q) M (lt_top_iff_ne_top.2 hM.1)
    exact hM.2 _ h1
  have hpq : IsPGroup p (Q ⧸ M) := hQ.to_quotient M
  have hcard : Nat.card (Q ⧸ M) = p := by
    have hnt : Nat.card (Q ⧸ M) ≠ 1 := by
      intro h1
      rw [← Subgroup.index, Subgroup.index_eq_one] at h1
      exact hM.1 h1
    rcases hpq.card_eq_or_dvd with h | h
    · exact absurd h hnt
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p h
    have hle : M ≤ (Subgroup.zpowers g).comap (QuotientGroup.mk' M) := by
      intro x hx
      simp only [Subgroup.mem_comap, QuotientGroup.mk'_apply]
      rw [(QuotientGroup.eq_one_iff x).2 hx]
      exact Subgroup.one_mem _
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective M g
      have hq : q ∈ M := by
        rw [heq]; exact Subgroup.mem_zpowers _
      have : (QuotientGroup.mk' M q) = 1 := (QuotientGroup.eq_one_iff q).2 hq
      rw [this, orderOf_one] at hg
      exact hp.out.one_lt.ne hg
    · have htop := hM.2 _ hlt
      have hz : Subgroup.zpowers g = ⊤ := by
        rw [eq_top_iff]
        intro y _
        obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective M y
        have : q ∈ (Subgroup.zpowers g).comap (QuotientGroup.mk' M) := by rw [htop]; trivial
        exact this
      rw [← hg, ← Nat.card_zpowers, hz, Subgroup.card_top]
  have hcard2 : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let e := mulEquivOfPrimeCardEq hcard hcard2
  refine ⟨(e : Q ⧸ M →* Multiplicative (ZMod p)).comp (QuotientGroup.mk' M), ?_, ?_⟩
  · intro x hx
    simp only [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_coe]
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx, map_one]
  · intro h
    apply hM.1
    rw [eq_top_iff]
    intro x _
    have := DFunLike.congr_fun h x
    simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_coe, MonoidHom.one_apply,
      MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
    exact this

end W283

namespace W283

open Multiplicative

def lin {p n : ℕ} (a : Fin n → ZMod p) :
    Multiplicative (Fin n → ZMod p) →* Multiplicative (ZMod p) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun v => ∑ i, a i * v i
      map_zero' := by simp
      map_add' := by intro v w; simp [mul_add, Finset.sum_add_distrib] }

def phi (n p : ℕ) : FreeGroup (Fin n) →* Multiplicative (Fin n → ZMod p) :=
  FreeGroup.lift (fun i => Multiplicative.ofAdd (Pi.single i 1))

theorem lin_single {p n : ℕ} (a : Fin n → ZMod p) (i : Fin n) :
    lin a (ofAdd (Pi.single i 1)) = ofAdd (a i) := by
  simp [lin, Pi.single_apply]

theorem factor {p n : ℕ} (χ : FreeGroup (Fin n) →* Multiplicative (ZMod p)) :
    χ = (lin (fun i => toAdd (χ (FreeGroup.of i)))).comp (phi n p) := by
  apply FreeGroup.ext_hom
  intro i
  simp [phi, lin_single]

theorem lin_zero {p n : ℕ} : lin (0 : Fin n → ZMod p) = 1 := by
  ext v; simp [lin]

end W283

namespace W283

open Multiplicative

theorem killK {p n : ℕ} (h : Fin n → FreeGroup (Fin n))
    (hh : ∀ i, phi n p (h i) = ofAdd (Pi.single i 1))
    (χ : FreeGroup (Fin n) →* Multiplicative (ZMod p))
    (hχ : ∀ x ∈ (FreeGroup.lift h).range, χ x = 1) : χ = 1 := by
  have ha : (fun i => toAdd (χ (FreeGroup.of i))) = 0 := by
    funext i
    have h1 := hχ (h i) ⟨FreeGroup.of i, by simp⟩
    rw [factor χ, MonoidHom.comp_apply, hh, lin_single] at h1
    simpa using h1
  rw [factor χ, ha, lin_zero]
  rfl

theorem main_thm (p : ℕ) (hp : p.Prime) (n : ℕ) (H : Subgroup (FreeGroup (Fin n)))
    (hdense : OMA.S_mo_209687.ProPDense p H) :
    ∃ K : Subgroup (FreeGroup (Fin n)), K ≤ H ∧ Nonempty (K ≃* FreeGroup (Fin n)) ∧
      OMA.S_mo_209687.ProPDense p K := by
  have : Fact p.Prime := ⟨hp⟩
  -- the mod p abelianization
  have hV : IsPGroup p (Multiplicative (Fin n → ZMod p)) := by
    apply IsPGroup.of_card (n := n)
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun]
    simp
  have hfin : Finite (FreeGroup (Fin n) ⧸ (phi n p).ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (phi n p)).symm.toEquiv
  have hpg : IsPGroup p (FreeGroup (Fin n) ⧸ (phi n p).ker) :=
    (hV.to_subgroup _).of_equiv (QuotientGroup.quotientKerEquivRange (phi n p)).symm
  have hsup := hdense (phi n p).ker hfin hpg
  have hex : ∀ i : Fin n, ∃ x ∈ H, phi n p x = ofAdd (Pi.single i 1) := by
    intro i
    have hm : FreeGroup.of i ∈ ((H ⊔ (phi n p).ker : Subgroup _) : Set (FreeGroup (Fin n))) := by
      rw [hsup]; trivial
    rw [Subgroup.mul_normal] at hm
    obtain ⟨x, hx, k, hk, hxk⟩ := hm
    refine ⟨x, hx, ?_⟩
    have := congrArg (phi n p) hxk
    rw [map_mul, (MonoidHom.mem_ker).1 hk, mul_one] at this
    rw [this]; simp [phi]
  choose h hH hh using hex
  set K := (FreeGroup.lift h).range with hK
  refine ⟨K, FreeGroup.range_lift_le (by rintro _ ⟨i, rfl⟩; exact hH i), ?_, ?_⟩
  · -- K is free of rank n
    classical
    let ι := IsFreeGroup.Generators K
    let A := K →* Multiplicative (ZMod p)
    let ψ : FreeGroup (Fin n) →* K := (FreeGroup.lift h).rangeRestrict
    have hψ : Function.Surjective ψ := MonoidHom.rangeRestrict_surjective _
    let inj1 : A → (FreeGroup (Fin n) →* Multiplicative (ZMod p)) := fun f => f.comp ψ
    have hinj1 : Function.Injective inj1 := by
      intro f g hfg
      ext x
      obtain ⟨y, rfl⟩ := hψ x
      exact DFunLike.congr_fun hfg y
    have hF : Nat.card (FreeGroup (Fin n) →* Multiplicative (ZMod p)) = p ^ n := by
      rw [← Nat.card_congr FreeGroup.lift, Nat.card_fun, Nat.card_congr Multiplicative.toAdd]
      simp
    have hFfin : Finite (FreeGroup (Fin n) →* Multiplicative (ZMod p)) := by
      apply Nat.finite_of_card_ne_zero
      rw [hF]; exact pow_ne_zero _ hp.ne_zero
    have hAfin : Finite A := Finite.of_injective _ hinj1
    have hAle : Nat.card A ≤ p ^ n := hF ▸ Nat.card_le_card_of_injective _ hinj1
    let inj2 : (Fin n → ZMod p) → A := fun a => ((lin a).comp (phi n p)).comp K.subtype
    have hinj2 : Function.Injective inj2 := by
      intro a b hab
      funext i
      have := DFunLike.congr_fun hab ⟨h i, ⟨FreeGroup.of i, by simp⟩⟩
      change lin a (phi n p (h i)) = lin b (phi n p (h i)) at this
      rw [hh, lin_single, lin_single] at this
      exact congrArg toAdd this
    have hAge : p ^ n ≤ Nat.card A := by
      have := Nat.card_le_card_of_injective _ hinj2
      rw [Nat.card_fun] at this
      simpa using this
    let eA : A ≃ (ι → Multiplicative (ZMod p)) := IsFreeGroup.lift.symm
    have hιfin : Finite ι := by
      have : Finite (ι → Multiplicative (ZMod p)) := Finite.of_equiv _ eA
      refine Finite.of_injective (fun i : ι => Pi.mulSingle i (ofAdd (1 : ZMod p))) ?_
      intro i j hij
      by_contra hne
      have := congrFun hij i
      simp only [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne] at this
      have h2 : (1 : ZMod p) = 0 := by simpa using congrArg toAdd this
      exact one_ne_zero h2
    have hcardA : Nat.card A = p ^ Nat.card ι := by
      rw [Nat.card_congr eA, Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hιn : Nat.card ι = n := by
      apply Nat.pow_right_injective hp.two_le
      simp only
      omega
    exact ⟨(IsFreeGroup.toFreeGroup K).trans
      (FreeGroup.freeGroupCongr ((Finite.equivFin ι).trans (finCongr hιn)))⟩
  · -- K is pro-p dense
    intro N _ hNfin hNp
    by_contra hne
    have hL : K.map (QuotientGroup.mk' N) ≠ ⊤ := by
      intro htop
      apply hne
      have := QuotientGroup.comap_map_mk' N K
      rw [htop, Subgroup.comap_top] at this
      rw [sup_comm, ← this]
    obtain ⟨M, hM, hLM⟩ := (eq_top_or_exists_le_coatom (K.map (QuotientGroup.mk' N))).resolve_left hL
    obtain ⟨χ0, hχ0M, hχ0⟩ := coatom_char hNp M hM
    apply hχ0
    have hk := killK h hh (χ0.comp (QuotientGroup.mk' N)) (by
      intro x hx
      exact hχ0M (hLM ⟨x, hx, rfl⟩))
    apply MonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact DFunLike.congr_fun hk x

end W283

theorem OMA.solution : type_of% @OMA.S_mo_209687.main := by
  intro p hp n H _ hd
  exact W283.main_thm p hp n H hd

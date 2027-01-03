import OMAStatements.S_mo_405126_c2
import Mathlib

/-
Corrected edition of mo-405126 (https://mathoverflow.net/questions/405126),
proving both Question 1 (all matrices B with AB = qBA) and Question 2
(nilpotent matrices B with AB = qBA) over any finite field F.

Credit: @pankajarm; extending @faddat (parent statement PR 95432), @CydeWeys
(first proof PR 99342), and @asieke (shortener and current proof on main, PR 145129).
-/

namespace OMA.Aux_mo_405126_c2

open Module

variable {F : Type} [Field F]

/-- For any nilpotent endomorphism `a` of a finite-dimensional vector space `V` and any
`q ≠ 0`, there exists an automorphism `d : V ≃ₗ[F] V` such that `a ∘ d = q • (d ∘ a)`
and `d` acts as multiplication by `q ^ r` on each filtration quotient `ker (a ^ (r + 1)) / ker (a ^ r)`. -/
private theorem exists_scaling_equiv :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      finrank F V = n → ∀ (a : Module.End F V), IsNilpotent a → ∀ (q : F), q ≠ 0 →
        ∃ d : V ≃ₗ[F] V,
          (∀ v, a (d v) = q • d (a v)) ∧
          (∀ r v, (a ^ (r + 1)) v = 0 → (a ^ r) (d v - q ^ r • v) = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ hn a ha q hq
    by_cases hU : finrank F (LinearMap.range a) < finrank F V
    · set U := LinearMap.range a
      set K := LinearMap.ker a
      set aU : Module.End F U := a.rangeRestrict.comp U.subtype
      have haU : ∀ u : U, (aU u).1 = a u.1 := fun _ => rfl
      have haU_pow : ∀ (m : ℕ) (u : U), ((aU ^ m) u).1 = (a ^ m) u.1 := by
        intro m
        induction m with
        | zero => intro u; rfl
        | succ m ihm =>
          intro u
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, haU, ihm]
      obtain ⟨k_nil, hk_nil⟩ := ha
      have haU_nil : IsNilpotent aU := by
        refine ⟨k_nil, ?_⟩
        ext u
        rw [haU_pow, hk_nil]
        rfl
      obtain ⟨dU, hdU_comm, hdU_filt⟩ :=
        ih (finrank F U) (hn ▸ hU) U rfl aU haU_nil q hq
      -- Split K as (U ⊓ K) ⊕ K' so that U and K' are disjoint with U ⊔ K' = U ⊔ K.
      let UK_sub : Submodule F K := U.comap K.subtype
      obtain ⟨K'_sub, hK'_compl⟩ := Submodule.exists_isCompl UK_sub
      let K' : Submodule F V := K'_sub.map K.subtype
      have hK'_le_K : K' ≤ K := by
        rintro _ ⟨x, _, rfl⟩
        exact x.2
      have hdisj_UK' : Disjoint U K' := by
        rw [Submodule.disjoint_def]
        rintro v hvU ⟨x, hxK', rfl⟩
        have hxUK : x ∈ UK_sub := hvU
        have hx0 : x = 0 := by
          have := Submodule.disjoint_def.mp hK'_compl.disjoint x hxUK hxK'
          exact this
        simp [hx0]
      have hsup_UK' : U ⊔ K' = U ⊔ K := by
        apply le_antisymm
        · exact sup_le le_sup_left (hK'_le_K.trans le_sup_right)
        · refine sup_le le_sup_left ?_
          intro v hvK
          have hmem : (⟨v, hvK⟩ : K) ∈ UK_sub ⊔ K'_sub := by
            rw [hK'_compl.sup_eq_top]
            trivial
          rcases Submodule.mem_sup.mp hmem with ⟨x, hx, y, hy, hxy⟩
          have hv_eq : v = x.1 + y.1 := congrArg Subtype.val hxy.symm
          rw [hv_eq]
          exact Submodule.add_mem_sup hx ⟨y, hy, rfl⟩
      -- Complement W of U ⊔ K' in V.
      obtain ⟨W, hW_compl⟩ := Submodule.exists_isCompl (U ⊔ K')
      -- Right inverse s of a.rangeRestrict.
      obtain ⟨s, hs⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
      have hs' : ∀ u : U, a (s u) = u.1 := fun u => congrArg Subtype.val (LinearMap.congr_fun hs u)
      -- Define d_UK' on U ⊔ K' as dU on U and id on K'.
      have h_UK'_top : IsCompl (U.comap (U ⊔ K').subtype) (K'.comap (U ⊔ K').subtype) := by
        constructor
        · rw [Submodule.disjoint_def]
          intro x hxU hxK'
          exact Subtype.ext (Submodule.disjoint_def.mp hdisj_UK' x.1 hxU hxK')
        · rw [codisjoint_iff, eq_top_iff]
          intro x _
          rcases Submodule.mem_sup.mp x.2 with ⟨u, hu, k', hk', huk⟩
          have hx_eq : x = ⟨u, Submodule.mem_sup_left hu⟩ + ⟨k', Submodule.mem_sup_right hk'⟩ :=
            Subtype.ext huk.symm
          rw [hx_eq]
          exact Submodule.add_mem_sup hu hk'
      let eUK' : ((U.comap (U ⊔ K').subtype) × (K'.comap (U ⊔ K').subtype)) ≃ₗ[F] ↥(U ⊔ K') :=
        Submodule.prodEquivOfIsCompl _ _ h_UK'_top
      let fU : (U.comap (U ⊔ K').subtype) →ₗ[F] V :=
        { toFun := fun x => (dU ⟨x.1.1, x.2⟩).1
          map_add' := fun x y => by
            have : (⟨(x + y).1.1, (x + y).2⟩ : U) = ⟨x.1.1, x.2⟩ + ⟨y.1.1, y.2⟩ := rfl
            rw [this, map_add]; rfl
          map_smul' := fun c x => by
            have : (⟨(c • x).1.1, (c • x).2⟩ : U) = c • ⟨x.1.1, x.2⟩ := rfl
            rw [this, map_smul]; rfl }
      let fK' : (K'.comap (U ⊔ K').subtype) →ₗ[F] V :=
        { toFun := fun x => x.1.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let d_UK' : ↥(U ⊔ K') →ₗ[F] V := (fU.coprod fK').comp eUK'.symm.toLinearMap
      have hd_U : ∀ (u : U), d_UK' ⟨u.1, Submodule.mem_sup_left u.2⟩ = (dU u).1 := by
        intro u
        let x : U.comap (U ⊔ K').subtype := ⟨⟨u.1, Submodule.mem_sup_left u.2⟩, u.2⟩
        have hx : eUK' (x, 0) = ⟨u.1, Submodule.mem_sup_left u.2⟩ := by
          apply Subtype.ext
          simp [eUK', x]
        rw [← hx]
        simp [d_UK', fU, fK', x]
      have hd_K' : ∀ (v : V) (hv : v ∈ K'), d_UK' ⟨v, Submodule.mem_sup_right hv⟩ = v := by
        intro v hv
        let y : K'.comap (U ⊔ K').subtype := ⟨⟨v, Submodule.mem_sup_right hv⟩, hv⟩
        have hy : eUK' (0, y) = ⟨v, Submodule.mem_sup_right hv⟩ := by
          apply Subtype.ext
          simp [eUK', y]
        rw [← hy]
        simp only [d_UK', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
          LinearMap.coprod_apply, map_zero, zero_add]
        rfl
      -- Combine d_UK' on U ⊔ K' and w ↦ s (q • dU (a.rangeRestrict w)) on W.
      let eV : (↥(U ⊔ K') × W) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl (U ⊔ K') W hW_compl
      let fW : W →ₗ[F] V :=
        s.comp ((q • dU.toLinearMap).comp (a.rangeRestrict.comp W.subtype))
      let dLin : Module.End F V := (d_UK'.coprod fW).comp eV.symm.toLinearMap
      have hdLin_U : ∀ u : U, dLin u.1 = (dU u).1 := by
        intro u
        have h1 : eV (⟨u.1, Submodule.mem_sup_left u.2⟩, 0) = u.1 := by simp [eV]
        rw [← h1]
        simp [dLin, hd_U]
      have hdLin_K' : ∀ v ∈ K', dLin v = v := by
        intro v hv
        have h1 : eV (⟨v, Submodule.mem_sup_right hv⟩, 0) = v := by simp [eV]
        conv_lhs => rw [← h1]
        simp [dLin, hd_K' v hv]
      have hdLin_W : ∀ w : W, dLin w.1 = s (q • dU (a.rangeRestrict w.1)) := by
        intro w
        have h1 : eV (0, w) = w.1 := by simp [eV]
        conv_lhs => rw [← h1]
        simp [dLin, fW]
        rfl
      -- Verify dLin = id on K = ker a.
      have hdLin_K : ∀ v ∈ K, dLin v = v := by
        intro v hvK
        have hv_mem : v ∈ U ⊔ K' := by rw [hsup_UK']; exact Submodule.mem_sup_right hvK
        rcases Submodule.mem_sup.mp hv_mem with ⟨u, huU, k', hk', rfl⟩
        have huK : u ∈ K := by
          have hk'K : k' ∈ K := hK'_le_K hk'
          have hsub : u + k' - k' ∈ K := K.sub_mem hvK hk'K
          simpa using hsub
        have hdU_id : dU ⟨u, huU⟩ = ⟨u, huU⟩ := by
          have h0 := hdU_filt 0 ⟨u, huU⟩ (by
            apply Subtype.ext
            rw [pow_one, haU]
            exact huK)
          simpa [sub_eq_zero] using h0
        rw [map_add, hdLin_U ⟨u, huU⟩, hdU_id, hdLin_K' k' hk']
      -- Verify a (dLin v) = q • dLin (a v) for all v.
      have hdLin_comm : ∀ v, a (dLin v) = q • dLin (a v) := by
        intro v
        obtain ⟨⟨uk, w⟩, rfl⟩ := eV.surjective v
        have hv : eV (uk, w) = uk.1 + w.1 := rfl
        rw [hv, map_add, map_add, map_add, map_add, smul_add]
        congr 1
        · rcases Submodule.mem_sup.mp uk.2 with ⟨u, huU, k', hk', huk⟩
          rw [← huk, map_add, map_add, map_add, map_add, smul_add]
          congr 1
          · rw [hdLin_U ⟨u, huU⟩]
            have h1 := congrArg Subtype.val (hdU_comm ⟨u, huU⟩)
            rw [haU] at h1
            rw [h1]
            have hau : a u ∈ U := LinearMap.mem_range_self a u
            rw [hdLin_U ⟨a u, hau⟩]
            rfl
          · have hk'K : a k' = 0 := hK'_le_K hk'
            rw [hdLin_K' k' hk', hk'K, map_zero, smul_zero]
        · rw [hdLin_W w, hs']
          have haw : a w.1 ∈ U := LinearMap.mem_range_self a w.1
          rw [hdLin_U ⟨a w.1, haw⟩]
          rfl
      -- Verify the filtration property on ker (a ^ (r + 1)).
      have hdLin_filt : ∀ r v, (a ^ (r + 1)) v = 0 → (a ^ r) (dLin v - q ^ r • v) = 0 := by
        intro r v hv
        cases r with
        | zero =>
          have hvK : v ∈ K := by simpa [K, LinearMap.mem_ker] using hv
          simp [hdLin_K v hvK]
        | succ m =>
          have hav_nil : (aU ^ (m + 1)) (a.rangeRestrict v) = 0 := by
            apply Subtype.ext
            rw [haU_pow]
            change (a ^ (m + 1)) (a v) = 0
            rw [← Module.End.mul_apply, ← pow_succ]
            exact hv
          have hih := congrArg Subtype.val (hdU_filt m (a.rangeRestrict v) hav_nil)
          rw [haU_pow] at hih
          simp only [Submodule.coe_sub, Submodule.coe_smul, ZeroMemClass.coe_zero] at hih
          have hdu : dLin (a v) = (dU (a.rangeRestrict v)).1 := hdLin_U (a.rangeRestrict v)
          have hstep : a (dLin v - q ^ (m + 1) • v) =
              q • ((dU (a.rangeRestrict v)).1 - q ^ m • (a.rangeRestrict v).1) := by
            rw [map_sub, map_smul, hdLin_comm, hdu, pow_succ', mul_smul, smul_sub]
            rfl
          rw [pow_succ, Module.End.mul_apply, hstep, map_smul, hih, smul_zero]
      -- Verify dLin is injective (hence a LinearEquiv).
      have hdLin_inj : Function.Injective dLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        have hker_step : ∀ r, (a ^ r) v = 0 → v = 0 := by
          intro r
          induction r with
          | zero => intro h0; simpa using h0
          | succ r ihr =>
            intro hr
            have hf := hdLin_filt r v hr
            rw [LinearMap.mem_ker.mp hv, zero_sub, map_neg, map_smul, neg_eq_zero,
              smul_eq_zero] at hf
            exact ihr (hf.resolve_left (pow_ne_zero r hq))
        exact hker_step k_nil (by rw [hk_nil]; rfl)
      exact ⟨LinearEquiv.ofInjectiveEndo dLin hdLin_inj, hdLin_comm, hdLin_filt⟩
    · -- Base case where range a = ⊤ and a is nilpotent, so V is Subsingleton.
      have htop : LinearMap.range a = ⊤ :=
        Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (not_lt.1 hU))
      obtain ⟨k, hk⟩ := ha
      have hsurj : Function.Surjective (a ^ k) := by
        rw [Module.End.coe_pow]
        exact (LinearMap.range_eq_top.1 htop).iterate k
      have hsub : Subsingleton V := by
        constructor
        intro x y
        obtain ⟨x', rfl⟩ := hsurj x
        obtain ⟨y', rfl⟩ := hsurj y
        rw [hk]; rfl
      refine ⟨LinearEquiv.refl F V, fun v => Subsingleton.elim _ _,
        fun _ _ _ => Subsingleton.elim _ _⟩

/-- On any `c` commuting with `a`, iterating `d ∘ c` differs from `q ^ (r * k) • c ^ k`
by an element of `ker (a ^ r)` on `ker (a ^ (r + 1))`. -/
private lemma iter_mul_comm_filt {V : Type} [AddCommGroup V] [Module F V]
    (a c : Module.End F V) (d : V ≃ₗ[F] V) (q : F)
    (hac : a * c = c * a)
    (hd_comm : ∀ v, a (d v) = q • d (a v))
    (hd_filt : ∀ r v, (a ^ (r + 1)) v = 0 → (a ^ r) (d v - q ^ r • v) = 0) :
    ∀ (k r : ℕ) (v : V), (a ^ (r + 1)) v = 0 →
      (a ^ r) (((d.toLinearMap * c) ^ k) v - (q ^ r) ^ k • (c ^ k) v) = 0 := by
  have hac_pow : ∀ m v, (a ^ m) (c v) = c ((a ^ m) v) := by
    intro m
    induction m with
    | zero => intro v; rfl
    | succ m ihm =>
      intro v
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihm]
      exact LinearMap.congr_fun hac ((a ^ m) v)
  have hd_pow : ∀ m v, (a ^ m) (d v) = q ^ m • d ((a ^ m) v) := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ihm =>
      intro v
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihm, map_smul, hd_comm,
        pow_succ', mul_smul, smul_comm]
  have hdc_pres : ∀ m v, (a ^ m) v = 0 → (a ^ m) ((d.toLinearMap * c) v) = 0 := by
    intro m v hv
    change (a ^ m) (d (c v)) = 0
    rw [hd_pow, hac_pow, hv, map_zero, map_zero, smul_zero]
  intro k
  induction k with
  | zero =>
    intro r v _
    simp
  | succ k ihk =>
    intro r v hv
    set w := ((d.toLinearMap * c) ^ k) v
    set z := (c ^ k) v
    have hih : (a ^ r) (w - (q ^ r) ^ k • z) = 0 := ihk r v hv
    have hz_ker : (a ^ (r + 1)) (c z) = 0 := by
      have hz0 : (a ^ (r + 1)) z = 0 := by
        dsimp only [z]
        clear hih w z ihk
        induction k with
        | zero => exact hv
        | succ m ihm =>
          rw [pow_succ' c m, Module.End.mul_apply, hac_pow, ihm, map_zero]
      rw [hac_pow, hz0, map_zero]
    have h1 : (a ^ r) ((d.toLinearMap * c) (w - (q ^ r) ^ k • z)) = 0 :=
      hdc_pres r _ hih
    have h2 : (a ^ r) (d (c z) - q ^ r • c z) = 0 := hd_filt r (c z) hz_ker
    have hdecomp : ((d.toLinearMap * c) ^ (k + 1)) v - (q ^ r) ^ (k + 1) • (c ^ (k + 1)) v =
        (d.toLinearMap * c) (w - (q ^ r) ^ k • z) +
          (q ^ r) ^ k • (d (c z) - q ^ r • c z) := by
      rw [pow_succ' (d.toLinearMap * c) k, pow_succ' c k, Module.End.mul_apply,
        Module.End.mul_apply, map_sub, map_smul, smul_sub, pow_succ (q ^ r) k, mul_smul]
      change d (c w) - (q ^ r) ^ k • q ^ r • c z =
        d (c w) - (q ^ r) ^ k • d (c z) + ((q ^ r) ^ k • d (c z) - (q ^ r) ^ k • q ^ r • c z)
      abel
    rw [hdecomp, map_add, h1, zero_add, map_smul, h2, smul_zero]

/-- If `d` is the scaling automorphism for `(a, q)` and `a * c = c * a`, then
`IsNilpotent (d * c) ↔ IsNilpotent c`. -/
private lemma isNilpotent_mul_iff {V : Type} [AddCommGroup V] [Module F V]
    (a c : Module.End F V) (d : V ≃ₗ[F] V) (q : F) (hq : q ≠ 0)
    (ha : IsNilpotent a) (hac : a * c = c * a)
    (hd_comm : ∀ v, a (d v) = q • d (a v))
    (hd_filt : ∀ r v, (a ^ (r + 1)) v = 0 → (a ^ r) (d v - q ^ r • v) = 0) :
    IsNilpotent (d.toLinearMap * c) ↔ IsNilpotent c := by
  obtain ⟨N, hN⟩ := ha
  have hiter := iter_mul_comm_filt a c d q hac hd_comm hd_filt
  constructor
  · rintro ⟨k, hk⟩
    have hstep : ∀ r v, (a ^ r) v = 0 → (c ^ (k * r)) v = 0 := by
      intro r
      induction r with
      | zero => intro v hv; simpa using hv
      | succ r ihr =>
        intro v hv
        have h1 := hiter k r v hv
        rw [hk, LinearMap.zero_apply, zero_sub, map_neg, map_smul, neg_eq_zero,
          smul_eq_zero] at h1
        have hck : (a ^ r) ((c ^ k) v) = 0 :=
          h1.resolve_left (pow_ne_zero k (pow_ne_zero r hq))
        have h2 := ihr ((c ^ k) v) hck
        rw [Nat.mul_succ, pow_add, Module.End.mul_apply]
        exact h2
    refine ⟨k * N, ?_⟩
    ext v
    exact hstep N v (by rw [hN]; rfl)
  · rintro ⟨k, hk⟩
    have hstep : ∀ r v, (a ^ r) v = 0 → ((d.toLinearMap * c) ^ (k * r)) v = 0 := by
      intro r
      induction r with
      | zero => intro v hv; simpa using hv
      | succ r ihr =>
        intro v hv
        have h1 := hiter k r v hv
        rw [hk, LinearMap.zero_apply, smul_zero, sub_zero] at h1
        have h2 := ihr (((d.toLinearMap * c) ^ k) v) h1
        rw [Nat.mul_succ, pow_add, Module.End.mul_apply]
        exact h2
    refine ⟨k * N, ?_⟩
    ext v
    exact hstep N v (by rw [hN]; rfl)

private theorem card_q_comm_eq_comm (F : Type) [Field F] [Finite F] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) F) (hA : IsNilpotent A) (q : F) (hq : q ≠ 0) :
    Nat.card {B : Matrix (Fin n) (Fin n) F // A * B = q • (B * A)} =
      Nat.card {C : Matrix (Fin n) (Fin n) F // A * C = C * A} := by
  let e : Matrix (Fin n) (Fin n) F ≃ₐ[F] Module.End F (Fin n → F) := Matrix.toLinAlgEquiv'
  let a : Module.End F (Fin n → F) := e A
  have ha : IsNilpotent a := hA.map e
  obtain ⟨d, hd_comm, _⟩ := exists_scaling_equiv (finrank F (Fin n → F)) (Fin n → F) rfl a ha q hq
  have hd_mul : a * d.toLinearMap = q • (d.toLinearMap * a) :=
    LinearMap.ext fun v => hd_comm v
  have hcard1 : Nat.card {B : Matrix (Fin n) (Fin n) F // A * B = q • (B * A)} =
      Nat.card {b : Module.End F (Fin n → F) // a * b = q • (b * a)} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv e.toEquiv fun B => ?_
    show A * B = q • (B * A) ↔ e A * e B = q • (e B * e A)
    rw [← map_mul, ← map_mul, ← map_smul, e.injective.eq_iff]
  have hcard2 : Nat.card {C : Matrix (Fin n) (Fin n) F // A * C = C * A} =
      Nat.card {c : Module.End F (Fin n → F) // a * c = c * a} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv e.toEquiv fun C => ?_
    show A * C = C * A ↔ e A * e C = e C * e A
    rw [← map_mul, ← map_mul, e.injective.eq_iff]
  rw [hcard1, hcard2]
  apply Nat.card_congr
  let mulD : Module.End F (Fin n → F) ≃ Module.End F (Fin n → F) :=
    { toFun := fun b => d.symm.toLinearMap * b
      invFun := fun c => d.toLinearMap * c
      left_inv := fun b => by ext v; simp [Module.End.mul_apply]
      right_inv := fun c => by ext v; simp [Module.End.mul_apply] }
  refine Equiv.subtypeEquiv mulD fun b => ?_
  dsimp only [mulD, Equiv.coe_fn_mk]
  have hdd : d.toLinearMap * d.symm.toLinearMap = 1 := by
    ext v; simp [Module.End.mul_apply]
  constructor
  · intro hb
    have h1 : q • (d.toLinearMap * (a * (d.symm.toLinearMap * b))) =
        q • (d.toLinearMap * ((d.symm.toLinearMap * b) * a)) := by
      calc q • (d.toLinearMap * (a * (d.symm.toLinearMap * b)))
          = (q • (d.toLinearMap * a)) * (d.symm.toLinearMap * b) := by
              rw [smul_mul_assoc, mul_assoc]
        _ = (a * d.toLinearMap) * (d.symm.toLinearMap * b) := by rw [← hd_mul]
        _ = a * ((d.toLinearMap * d.symm.toLinearMap) * b) := by simp [mul_assoc]
        _ = a * b := by rw [hdd, one_mul]
        _ = q • (b * a) := hb
        _ = q • (((d.toLinearMap * d.symm.toLinearMap) * b) * a) := by rw [hdd, one_mul]
        _ = q • (d.toLinearMap * ((d.symm.toLinearMap * b) * a)) := by simp [mul_assoc]
    have h2 : d.toLinearMap * (a * (d.symm.toLinearMap * b)) =
        d.toLinearMap * ((d.symm.toLinearMap * b) * a) := smul_right_injective _ hq h1
    exact LinearMap.ext fun v => d.injective (LinearMap.congr_fun h2 v)
  · intro hc
    calc a * b = a * ((d.toLinearMap * d.symm.toLinearMap) * b) := by rw [hdd, one_mul]
      _ = (a * d.toLinearMap) * (d.symm.toLinearMap * b) := by simp [mul_assoc]
      _ = (q • (d.toLinearMap * a)) * (d.symm.toLinearMap * b) := by rw [hd_mul]
      _ = q • (d.toLinearMap * (a * (d.symm.toLinearMap * b))) := by rw [smul_mul_assoc, mul_assoc]
      _ = q • (d.toLinearMap * ((d.symm.toLinearMap * b) * a)) := by rw [hc]
      _ = q • (((d.toLinearMap * d.symm.toLinearMap) * b) * a) := by simp [mul_assoc]
      _ = q • (b * a) := by rw [hdd, one_mul]

private theorem card_nilp_q_comm_eq_comm (F : Type) [Field F] [Finite F] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) F) (hA : IsNilpotent A) (q : F) (hq : q ≠ 0) :
    Nat.card {B : Matrix (Fin n) (Fin n) F // IsNilpotent B ∧ A * B = q • (B * A)} =
      Nat.card {C : Matrix (Fin n) (Fin n) F // IsNilpotent C ∧ A * C = C * A} := by
  let e : Matrix (Fin n) (Fin n) F ≃ₐ[F] Module.End F (Fin n → F) := Matrix.toLinAlgEquiv'
  let a : Module.End F (Fin n → F) := e A
  have ha : IsNilpotent a := hA.map e
  obtain ⟨d, hd_comm, hd_filt⟩ :=
    exists_scaling_equiv (finrank F (Fin n → F)) (Fin n → F) rfl a ha q hq
  have hd_mul : a * d.toLinearMap = q • (d.toLinearMap * a) :=
    LinearMap.ext fun v => hd_comm v
  have hnil_iff : ∀ M : Matrix (Fin n) (Fin n) F, IsNilpotent M ↔ IsNilpotent (e M) := by
    intro M
    constructor
    · exact fun h => h.map e
    · rintro ⟨k, hk⟩
      refine ⟨k, e.injective ?_⟩
      rw [map_pow, map_zero]
      exact hk
  have hcard1 : Nat.card {B : Matrix (Fin n) (Fin n) F // IsNilpotent B ∧ A * B = q • (B * A)} =
      Nat.card {b : Module.End F (Fin n → F) // IsNilpotent b ∧ a * b = q • (b * a)} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv e.toEquiv fun B => ?_
    rw [hnil_iff B]
    refine and_congr_right fun _ => ?_
    show A * B = q • (B * A) ↔ e A * e B = q • (e B * e A)
    rw [← map_mul, ← map_mul, ← map_smul, e.injective.eq_iff]
  have hcard2 : Nat.card {C : Matrix (Fin n) (Fin n) F // IsNilpotent C ∧ A * C = C * A} =
      Nat.card {c : Module.End F (Fin n → F) // IsNilpotent c ∧ a * c = c * a} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv e.toEquiv fun C => ?_
    rw [hnil_iff C]
    refine and_congr_right fun _ => ?_
    show A * C = C * A ↔ e A * e C = e C * e A
    rw [← map_mul, ← map_mul, e.injective.eq_iff]
  rw [hcard1, hcard2]
  apply Nat.card_congr
  let mulD : Module.End F (Fin n → F) ≃ Module.End F (Fin n → F) :=
    { toFun := fun b => d.symm.toLinearMap * b
      invFun := fun c => d.toLinearMap * c
      left_inv := fun b => by ext v; simp [Module.End.mul_apply]
      right_inv := fun c => by ext v; simp [Module.End.mul_apply] }
  refine Equiv.subtypeEquiv mulD fun b => ?_
  dsimp only [mulD, Equiv.coe_fn_mk]
  have hdd : d.toLinearMap * d.symm.toLinearMap = 1 := by
    ext v; simp [Module.End.mul_apply]
  have hcomm_iff : a * b = q • (b * a) ↔ a * (d.symm.toLinearMap * b) = (d.symm.toLinearMap * b) * a := by
    constructor
    · intro hb
      have h1 : q • (d.toLinearMap * (a * (d.symm.toLinearMap * b))) =
          q • (d.toLinearMap * ((d.symm.toLinearMap * b) * a)) := by
        calc q • (d.toLinearMap * (a * (d.symm.toLinearMap * b)))
            = (q • (d.toLinearMap * a)) * (d.symm.toLinearMap * b) := by
                rw [smul_mul_assoc, mul_assoc]
          _ = (a * d.toLinearMap) * (d.symm.toLinearMap * b) := by rw [← hd_mul]
          _ = a * ((d.toLinearMap * d.symm.toLinearMap) * b) := by simp [mul_assoc]
          _ = a * b := by rw [hdd, one_mul]
          _ = q • (b * a) := hb
          _ = q • (((d.toLinearMap * d.symm.toLinearMap) * b) * a) := by rw [hdd, one_mul]
          _ = q • (d.toLinearMap * ((d.symm.toLinearMap * b) * a)) := by simp [mul_assoc]
      have h2 : d.toLinearMap * (a * (d.symm.toLinearMap * b)) =
          d.toLinearMap * ((d.symm.toLinearMap * b) * a) := smul_right_injective _ hq h1
      exact LinearMap.ext fun v => d.injective (LinearMap.congr_fun h2 v)
    · intro hc
      calc a * b = a * ((d.toLinearMap * d.symm.toLinearMap) * b) := by rw [hdd, one_mul]
        _ = (a * d.toLinearMap) * (d.symm.toLinearMap * b) := by simp [mul_assoc]
        _ = (q • (d.toLinearMap * a)) * (d.symm.toLinearMap * b) := by rw [hd_mul]
        _ = q • (d.toLinearMap * (a * (d.symm.toLinearMap * b))) := by rw [smul_mul_assoc, mul_assoc]
        _ = q • (d.toLinearMap * ((d.symm.toLinearMap * b) * a)) := by rw [hc]
        _ = q • (((d.toLinearMap * d.symm.toLinearMap) * b) * a) := by simp [mul_assoc]
        _ = q • (b * a) := by rw [hdd, one_mul]
  have hb_eq : d.toLinearMap * (d.symm.toLinearMap * b) = b := by
    rw [← mul_assoc, hdd, one_mul]
  constructor
  · rintro ⟨hbnil, hbcomm⟩
    have hccomm := hcomm_iff.mp hbcomm
    refine ⟨?_, hccomm⟩
    rw [← isNilpotent_mul_iff a (d.symm.toLinearMap * b) d q hq ha hccomm hd_comm hd_filt, hb_eq]
    exact hbnil
  · rintro ⟨hcnil, hccomm⟩
    refine ⟨?_, hcomm_iff.mpr hccomm⟩
    rw [← hb_eq]
    exact (isNilpotent_mul_iff a (d.symm.toLinearMap * b) d q hq ha hccomm hd_comm hd_filt).mpr hcnil

end OMA.Aux_mo_405126_c2

theorem OMA.solution : type_of% @OMA.S_mo_405126_c2.main := by
  refine ⟨?_, ?_⟩
  · intro F _ _ n A hA q q' hq hq'
    rw [OMA.Aux_mo_405126_c2.card_q_comm_eq_comm F n A hA q hq,
      OMA.Aux_mo_405126_c2.card_q_comm_eq_comm F n A hA q' hq']
  · intro F _ _ n A hA q q' hq hq'
    rw [OMA.Aux_mo_405126_c2.card_nilp_q_comm_eq_comm F n A hA q hq,
      OMA.Aux_mo_405126_c2.card_nilp_q_comm_eq_comm F n A hA q' hq']

import OMAStatements.S_mo_427555

namespace OMA.S_mo_427555

open scoped RestrictedProduct

section General

variable {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)]
  (S : ι → Type*) [∀ i, SetLike (S i) (F i)] [∀ i, SubringClass (S i) (F i)]
  (O : ∀ i, S i)

private noncomputable def idem (s : Set ι) : Πʳ i, [F i, O i] :=
  ⟨fun i => by classical exact if i ∈ s then (1 : F i) else 0,
    Filter.Eventually.of_forall fun i => by
      classical
      by_cases h : i ∈ s
      · simp [h, one_mem]
      · simp [h, zero_mem]⟩

private lemma idem_apply (s : Set ι) (i : ι) :
    (idem F S O s : ∀ i, F i) i = (by classical exact if i ∈ s then (1 : F i) else 0) :=
  rfl

private lemma idem_mul_idem (s t : Set ι) :
    idem F S O s * idem F S O t = idem F S O (s ∩ t) := by
  ext i
  change idem F S O s i * idem F S O t i = idem F S O (s ∩ t) i
  simp only [idem]
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

private lemma idem_isIdempotent (s : Set ι) : IsIdempotentElem (idem F S O s) := by
  show idem F S O s * idem F S O s = idem F S O s
  rw [idem_mul_idem, Set.inter_self]

private lemma idem_compl (s : Set ι) :
    idem F S O sᶜ = 1 - idem F S O s := by
  ext i
  change idem F S O sᶜ i = 1 - idem F S O s i
  simp only [idem]
  by_cases hs : i ∈ s <;> simp [hs]

private lemma isReduced_restrictedProduct : IsReduced (Πʳ i, [F i, O i]) := by
  refine ⟨fun x hx => ?_⟩
  rcases hx with ⟨n, hn⟩
  ext i
  have hi : (x i) ^ n = 0 := by
    have h := congrArg (fun a : Πʳ j, [F j, O j] => a i) hn
    simpa [RestrictedProduct.pow_apply] using h
  exact IsReduced.eq_zero (x i) ⟨n, hi⟩

private lemma eq_idem_of_isIdempotent (e : Πʳ i, [F i, O i]) (he : IsIdempotentElem e) :
    e = idem F S O {i | (e : ∀ j, F j) i = 1} := by
  ext i
  classical
  have hi : (e : ∀ j, F j) i * (e : ∀ j, F j) i = (e : ∀ j, F j) i := by
    have := congrArg (fun a : Πʳ j, [F j, O j] => (a : ∀ j, F j) i) he
    simpa using this
  have h01 : (e : ∀ j, F j) i = 0 ∨ (e : ∀ j, F j) i = 1 := by
    have hsub : (e : ∀ j, F j) i * ((e : ∀ j, F j) i - 1) = 0 := by
      rw [mul_sub, mul_one, hi, sub_self]
    rcases mul_eq_zero.mp hsub with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  change (e : ∀ j, F j) i = if i ∈ {j | (e : ∀ k, F k) j = 1} then (1 : F i) else 0
  rcases h01 with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma ev_surjective (v : ι) :
    Function.Surjective
      (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v) := by
  intro x
  classical
  refine ⟨⟨fun i => if h : i = v then h ▸ x else 0, ?_⟩, ?_⟩
  · refine Filter.mem_cofinite.mpr ?_
    refine (Set.finite_singleton v).subset ?_
    intro i hi
    by_contra hne
    have hne' : i ≠ v := hne
    simp [hne', zero_mem] at hi
  · change (if h : v = v then h ▸ x else 0) = x
    simp

private lemma ev_ker_isMaximal (v : ι) :
    (RingHom.ker (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (ev_surjective F S O v)

private lemma basicOpen_idem_isClopen (s : Set ι) :
    IsClopen (PrimeSpectrum.basicOpen (idem F S O s) : Set (PrimeSpectrum (Πʳ i, [F i, O i]))) := by
  refine ⟨?_, (PrimeSpectrum.basicOpen (idem F S O s)).isOpen⟩
  have hcompl : (PrimeSpectrum.basicOpen (idem F S O s) : Set (PrimeSpectrum (Πʳ i, [F i, O i])))ᶜ =
      (PrimeSpectrum.basicOpen (idem F S O sᶜ) : Set (PrimeSpectrum (Πʳ i, [F i, O i]))) := by
    ext p
    simp only [Set.mem_compl_iff, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, not_not]
    constructor
    · intro hmem hmem'
      have h1 : (1 : Πʳ i, [F i, O i]) ∈ p.asIdeal := by
        have hsum : idem F S O s + idem F S O sᶜ = 1 := by
          rw [idem_compl, add_sub_cancel]
        rw [← hsum]
        exact p.asIdeal.add_mem hmem hmem'
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h1 isUnit_one)
    · intro hnot
      have hmul : idem F S O s * idem F S O sᶜ = 0 := by
        rw [idem_mul_idem, Set.inter_compl_self]
        ext i; simp [idem]
      have h0 : idem F S O s * idem F S O sᶜ ∈ p.asIdeal := by
        rw [hmul]; exact p.asIdeal.zero_mem
      exact (p.isPrime.mem_or_mem h0).resolve_right hnot
  rw [← isOpen_compl_iff, hcompl]
  exact (PrimeSpectrum.basicOpen (idem F S O sᶜ)).isOpen

private lemma basicOpen_singleton_eq (v : ι) :
    (PrimeSpectrum.basicOpen (idem F S O ({v} : Set ι)) :
      Set (PrimeSpectrum (Πʳ i, [F i, O i]))) =
    {⟨RingHom.ker (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v),
      (ev_ker_isMaximal F S O v).isPrime⟩} := by
  ext p
  simp only [PrimeSpectrum.mem_basicOpen, Set.mem_singleton_iff]
  constructor
  · intro hnot
    apply PrimeSpectrum.ext
    have hle : RingHom.ker (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v) ≤
        p.asIdeal := by
      intro x hx
      have hmul : x * idem F S O ({v} : Set ι) = 0 := by
        ext i
        classical
        change (x : ∀ j, F j) i * (if i ∈ ({v} : Set ι) then (1 : F i) else 0) = 0
        by_cases hi : i = v
        · subst hi
          have hxv : (x : ∀ j, F j) i = 0 := hx
          simp [hxv]
        · simp [hi]
      have h0 : x * idem F S O ({v} : Set ι) ∈ p.asIdeal := by
        rw [hmul]; exact p.asIdeal.zero_mem
      exact (p.isPrime.mem_or_mem h0).resolve_right hnot
    exact ((ev_ker_isMaximal F S O v).eq_of_le p.isPrime.ne_top hle).symm
  · intro hp
    subst hp
    change ¬ ((idem F S O ({v} : Set ι) : ∀ j, F j) v = 0)
    simp [idem]

private lemma isClopen_exists_idem
    (U : Set (PrimeSpectrum (Πʳ i, [F i, O i]))) (hU : IsClopen U) :
    ∃ s : Set ι,
      (PrimeSpectrum.basicOpen (idem F S O s) : Set (PrimeSpectrum (Πʳ i, [F i, O i]))) = U := by
  have hclosed1 : IsClosed U := hU.1
  have hclosed2 : IsClosed Uᶜ := hU.2.isClosed_compl
  rw [PrimeSpectrum.isClosed_iff_zeroLocus_ideal] at hclosed1 hclosed2
  rcases hclosed1 with ⟨I, hI⟩
  rcases hclosed2 with ⟨J, hJ⟩
  have htop : I ⊔ J = ⊤ := by
    by_contra hne
    rcases Ideal.exists_le_maximal (I ⊔ J) hne with ⟨M, hMmax, hMle⟩
    let p : PrimeSpectrum (Πʳ i, [F i, O i]) := ⟨M, hMmax.isPrime⟩
    have hpI : p ∈ PrimeSpectrum.zeroLocus (I : Set (Πʳ i, [F i, O i])) := by
      rw [PrimeSpectrum.mem_zeroLocus]
      exact Set.Subset.trans (le_sup_left : I ≤ I ⊔ J) hMle
    have hpJ : p ∈ PrimeSpectrum.zeroLocus (J : Set (Πʳ i, [F i, O i])) := by
      rw [PrimeSpectrum.mem_zeroLocus]
      exact Set.Subset.trans (le_sup_right : J ≤ I ⊔ J) hMle
    rw [← hI] at hpI
    rw [← hJ] at hpJ
    exact hpJ hpI
  have h1mem : (1 : Πʳ i, [F i, O i]) ∈ I ⊔ J := by rw [htop]; trivial
  rw [Submodule.mem_sup] at h1mem
  rcases h1mem with ⟨a, haI, b, hbJ, hab⟩
  have hab_zero : a * b = 0 := by
    haveI : IsReduced (Πʳ i, [F i, O i]) := isReduced_restrictedProduct F S O
    have hnil : a * b ∈ nilradical (Πʳ i, [F i, O i]) := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro P hP
      let p : PrimeSpectrum (Πʳ i, [F i, O i]) := ⟨P, hP⟩
      by_cases hp : p ∈ U
      · rw [hI, PrimeSpectrum.mem_zeroLocus] at hp
        exact P.mul_mem_right b (hp haI)
      · have hp' : p ∈ Uᶜ := hp
        rw [hJ, PrimeSpectrum.mem_zeroLocus] at hp'
        exact P.mul_mem_left a (hp' hbJ)
    exact IsReduced.eq_zero _ hnil
  have hb_idem : IsIdempotentElem b := by
    show b * b = b
    calc
      b * b = (a + b) * b := by rw [add_mul, hab_zero, zero_add]
      _ = 1 * b := by rw [hab]
      _ = b := one_mul b
  refine ⟨{i | (b : ∀ j, F j) i = 1}, ?_⟩
  rw [← eq_idem_of_isIdempotent F S O b hb_idem]
  ext p
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  constructor
  · intro hb_not
    rw [hI, PrimeSpectrum.mem_zeroLocus]
    intro x hxI
    have hxb : x * b ∈ nilradical (Πʳ i, [F i, O i]) := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro Q hQ
      let q : PrimeSpectrum (Πʳ i, [F i, O i]) := ⟨Q, hQ⟩
      by_cases hq : q ∈ U
      · rw [hI, PrimeSpectrum.mem_zeroLocus] at hq
        exact Q.mul_mem_right b (hq hxI)
      · have hq' : q ∈ Uᶜ := hq
        rw [hJ, PrimeSpectrum.mem_zeroLocus] at hq'
        exact Q.mul_mem_left x (hq' hbJ)
    haveI : IsReduced (Πʳ i, [F i, O i]) := isReduced_restrictedProduct F S O
    have hxb0 : x * b = 0 := IsReduced.eq_zero _ hxb
    have hmem : x * b ∈ p.asIdeal := by rw [hxb0]; exact p.asIdeal.zero_mem
    exact (p.isPrime.mem_or_mem hmem).resolve_right hb_not
  · intro hpU hb_mem
    rw [hI, PrimeSpectrum.mem_zeroLocus] at hpU
    have ha_mem : a ∈ p.asIdeal := hpU haI
    have h1 : (1 : Πʳ i, [F i, O i]) ∈ p.asIdeal := by
      rw [← hab]
      exact p.asIdeal.add_mem ha_mem hb_mem
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h1 isUnit_one)

private noncomputable def clopensOrderIso :
    Set ι ≃o TopologicalSpace.Clopens (PrimeSpectrum (Πʳ i, [F i, O i])) :=
  OrderIso.ofRelIsoLT
    { toFun := fun s =>
        ⟨(PrimeSpectrum.basicOpen (idem F S O s) : Set (PrimeSpectrum (Πʳ i, [F i, O i]))),
          basicOpen_idem_isClopen F S O s⟩
      invFun := fun U =>
        (isClopen_exists_idem F S O U.carrier U.isClopen).choose
      left_inv := fun s => by
        have hspec := (isClopen_exists_idem F S O
          (PrimeSpectrum.basicOpen (idem F S O s) : Set (PrimeSpectrum (Πʳ i, [F i, O i])))
          (basicOpen_idem_isClopen F S O s)).choose_spec
        ext i
        let p : PrimeSpectrum (Πʳ j, [F j, O j]) :=
          ⟨RingHom.ker (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) i),
            (ev_ker_isMaximal F S O i).isPrime⟩
        have hp := congrArg (fun T : Set (PrimeSpectrum (Πʳ j, [F j, O j])) => p ∈ T) hspec
        simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, p] at hp
        classical
        have hiff : ∀ t : Set ι,
            idem F S O t ∉ RingHom.ker
              (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) i) ↔ i ∈ t := by
          intro t
          change ¬ ((if i ∈ t then (1 : F i) else 0) = 0) ↔ i ∈ t
          by_cases hi : i ∈ t <;> simp [hi]
        rw [← hiff, ← hiff]
        exact iff_of_eq hp
      right_inv := fun U => by
        ext p
        exact iff_of_eq (congrArg (fun T : Set (PrimeSpectrum (Πʳ j, [F j, O j])) => p ∈ T)
          (isClopen_exists_idem F S O U.carrier U.isClopen).choose_spec)
      map_rel_iff' := by
        intro s t
        have hle : ∀ a b : Set ι,
            (PrimeSpectrum.basicOpen (idem F S O a) : Set (PrimeSpectrum (Πʳ i, [F i, O i]))) ⊆
              (PrimeSpectrum.basicOpen (idem F S O b) : Set (PrimeSpectrum (Πʳ i, [F i, O i]))) ↔
              a ⊆ b := by
          intro a b
          constructor
          · intro hsub i hi
            let p : PrimeSpectrum (Πʳ j, [F j, O j]) :=
              ⟨RingHom.ker (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) i),
                (ev_ker_isMaximal F S O i).isPrime⟩
            have hpa : p ∈ (PrimeSpectrum.basicOpen (idem F S O a) :
                Set (PrimeSpectrum (Πʳ j, [F j, O j]))) := by
              change ¬ ((idem F S O a : ∀ j, F j) i = 0)
              classical simp [idem, hi]
            have hpb := hsub hpa
            change ¬ ((idem F S O b : ∀ j, F j) i = 0) at hpb
            classical
            by_contra hnot
            exact hpb (by simp [idem, hnot])
          · intro hsub p hp
            rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hp ⊢
            intro hb
            have hmul : idem F S O a = idem F S O a * idem F S O b := by
              rw [idem_mul_idem, Set.inter_eq_left.mpr hsub]
            rw [hmul] at hp
            exact hp (p.asIdeal.mul_mem_left _ hb)
        change ((PrimeSpectrum.basicOpen (idem F S O s) : Set (PrimeSpectrum (Πʳ i, [F i, O i]))) ⊂
          (PrimeSpectrum.basicOpen (idem F S O t) : Set (PrimeSpectrum (Πʳ i, [F i, O i])))) ↔ s ⊂ t
        rw [Set.ssubset_iff_subset_ne, Set.ssubset_iff_subset_ne]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨(hle s t).mp h1, fun heq => h2 (by rw [heq])⟩
        · rintro ⟨h1, h2⟩
          refine ⟨(hle s t).mpr h1, fun heq => h2 ?_⟩
          exact Set.Subset.antisymm h1 ((hle t s).mp (le_of_eq heq.symm)) }

private lemma not_preconnected_of_nontrivial (hnt : Nontrivial ι) :
    ¬ PreconnectedSpace (PrimeSpectrum (Πʳ i, [F i, O i])) := by
  intro hpc
  rcases hnt with ⟨i, j, hij⟩
  have hcl : IsClopen (PrimeSpectrum.basicOpen (idem F S O ({i} : Set ι)) :
      Set (PrimeSpectrum (Πʳ k, [F k, O k]))) :=
    basicOpen_idem_isClopen F S O {i}
  rcases isClopen_iff.mp hcl with hempty | huniv
  · let pi : PrimeSpectrum (Πʳ k, [F k, O k]) :=
      ⟨RingHom.ker (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) i),
        (ev_ker_isMaximal F S O i).isPrime⟩
    have hpi : pi ∈ (PrimeSpectrum.basicOpen (idem F S O ({i} : Set ι)) :
        Set (PrimeSpectrum (Πʳ k, [F k, O k]))) := by
      change ¬ ((idem F S O ({i} : Set ι) : ∀ k, F k) i = 0)
      classical simp [idem]
    rw [hempty] at hpi
    exact hpi
  · let pj : PrimeSpectrum (Πʳ k, [F k, O k]) :=
      ⟨RingHom.ker (RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) j),
        (ev_ker_isMaximal F S O j).isPrime⟩
    have hpj : pj ∈ (PrimeSpectrum.basicOpen (idem F S O ({i} : Set ι)) :
        Set (PrimeSpectrum (Πʳ k, [F k, O k]))) := by
      rw [huniv]; trivial
    change ¬ ((idem F S O ({i} : Set ι) : ∀ k, F k) j = 0) at hpj
    classical
    exact hpj (by simp [idem, hij.symm])

private lemma splitCover_not_free_aux {A : Type*} [CommRing A] (e e' : A)
    (he_idem : IsIdempotentElem e) (he'_idem : e' * e' = e')
    (he_ne_zero : e ≠ 0) (he'_ne_zero : e' ≠ 0) (hee' : e * e' = 0)
    (n : ℕ) : IsEmpty (SplitCover e ≃ₗ[A] (Fin n → A)) := by
  refine ⟨fun φ => ?_⟩
  match n with
  | 0 =>
    have hsub : Subsingleton (SplitCover e) := φ.toEquiv.subsingleton
    have h10 : (Ideal.Quotient.mk (Ideal.span ({1 - e} : Set A)) (1 : A)) = 0 := by
      have h := Subsingleton.elim
        ((Ideal.Quotient.mk (Ideal.span ({1 - e} : Set A)) (1 : A), (0, 0)) : SplitCover e) 0
      exact congrArg Prod.fst h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h10
    rcases h10 with ⟨c, hc⟩
    have h0 : e = 0 := by
      calc
        e = e * 1 := (mul_one e).symm
        _ = e * ((1 - e) * c) := congrArg (e * ·) hc
        _ = (e - e * e) * c := by rw [← mul_assoc, mul_sub, mul_one]
        _ = 0 := by rw [he_idem.eq, sub_self, zero_mul]
    exact he_ne_zero h0
  | 1 =>
    let v0 : SplitCover e := (0, (Ideal.Quotient.mk (Ideal.span ({e} : Set A)) e', 0))
    let v1 : SplitCover e := (0, (0, Ideal.Quotient.mk (Ideal.span ({e} : Set A)) e'))
    have hv1_smul : e' • v1 = v1 := by
      apply Prod.ext
      · simp [v1]
      · apply Prod.ext
        · simp [v1]
        · change Ideal.Quotient.mk (Ideal.span ({e} : Set A)) (e' * e') =
            Ideal.Quotient.mk (Ideal.span ({e} : Set A)) e'
          rw [he'_idem]
    let b0 : A := φ v0 0
    let b1 : A := φ v1 0
    have hzero : φ (b1 • v0 - b0 • v1) = 0 := by
      ext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      simp [b0, b1, mul_comm]
    have hrel : b1 • v0 = b0 • v1 := sub_eq_zero.mp (φ.injective (by simpa using hzero))
    have hmk : Ideal.Quotient.mk (Ideal.span ({e} : Set A)) (b1 * e') = 0 := by
      have h := congrArg (fun p : SplitCover e => p.2.1) hrel
      simp only [Prod.smul_mk, v0, v1, smul_zero] at h
      exact h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk
    rcases hmk with ⟨c, hc⟩
    have hb1e' : b1 * e' = 0 := by
      calc
        b1 * e' = b1 * (e' * e') := by rw [he'_idem]
        _ = (b1 * e') * e' := by rw [mul_assoc]
        _ = (e * c) * e' := by rw [hc]
        _ = (e * e') * c := by ring
        _ = 0 := by rw [hee', zero_mul]
    have hb1_eq : e' * b1 = b1 := by
      have := congrArg (fun f : Fin 1 → A => f 0) (by rw [← map_smul, hv1_smul] : e' • φ v1 = φ v1)
      simpa [b1] using this
    have hb1_zero : b1 = 0 := by
      rw [← hb1_eq, mul_comm, hb1e']
    have hv1_zero : v1 = 0 := by
      apply φ.injective
      ext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      simpa [b1] using hb1_zero
    have he'_mem : e' ∈ Ideal.span ({e} : Set A) := by
      have h := congrArg (fun p : SplitCover e => p.2.2) hv1_zero
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [v1] using h)
    rw [Ideal.mem_span_singleton] at he'_mem
    rcases he'_mem with ⟨c, hc⟩
    have he'_zero : e' = 0 := by
      calc
        e' = e' * e' := he'_idem.symm
        _ = (e * c) * e' := by rw [hc]
        _ = (e * e') * c := by ring
        _ = 0 := by rw [hee', zero_mul]
    exact he'_ne_zero he'_zero
  | n + 2 =>
    let w0 : Fin (n + 2) → A := fun k => if k = 0 then e else 0
    let w1 : Fin (n + 2) → A := fun k => if k = 1 then e else 0
    have hw0_smul : e • w0 = w0 := by
      ext k; by_cases hk : k = 0 <;> simp [w0, hk, he_idem.eq]
    have hw1_smul : e • w1 = w1 := by
      ext k; by_cases hk : k = 1 <;> simp [w1, hk, he_idem.eq]
    let u0 : SplitCover e := φ.symm w0
    let u1 : SplitCover e := φ.symm w1
    have hu0_smul : e • u0 = u0 := by
      rw [← map_smul, hw0_smul]
    have hu1_smul : e • u1 = u1 := by
      rw [← map_smul, hw1_smul]
    have hkill : ∀ u : SplitCover e, e • u = u → u.2.1 = 0 ∧ u.2.2 = 0 := by
      intro u hu
      have h1 : e • u.2.1 = u.2.1 := congrArg (fun p : SplitCover e => p.2.1) hu
      have h2 : e • u.2.2 = u.2.2 := congrArg (fun p : SplitCover e => p.2.2) hu
      constructor
      · rw [← h1]
        induction u.2.1 using Quotient.inductionOn' with
        | h x =>
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton.mpr ⟨x, rfl⟩)
      · rw [← h2]
        induction u.2.2 using Quotient.inductionOn' with
        | h x =>
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton.mpr ⟨x, rfl⟩)
    obtain ⟨a0, ha0⟩ := Ideal.Quotient.mk_surjective u0.1
    obtain ⟨a1, ha1⟩ := Ideal.Quotient.mk_surjective u1.1
    have hcomb : a1 • u0 - a0 • u1 = 0 := by
      apply Prod.ext
      · change a1 • u0.1 - a0 • u1.1 = 0
        rw [← ha0, ← ha1]
        change Ideal.Quotient.mk (Ideal.span ({1 - e} : Set A)) (a1 * a0 - a0 * a1) = 0
        rw [mul_comm a1 a0, sub_self, map_zero]
      · apply Prod.ext
        · simp [(hkill u0 hu0_smul).1, (hkill u1 hu1_smul).1]
        · simp [(hkill u0 hu0_smul).2, (hkill u1 hu1_smul).2]
    have hmap : a1 • w0 - a0 • w1 = 0 := by
      have := congrArg φ hcomb
      simpa [u0, u1] using this
    have ha1e : a1 * e = 0 := by
      have := congrArg (fun f : Fin (n + 2) → A => f 0) hmap
      simpa [w0, w1] using this
    have hu1_fst : u1.1 = 0 := by
      rw [← ha1]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [Ideal.mem_span_singleton]
      refine ⟨a1, ?_⟩
      calc
        a1 = a1 * 1 := (mul_one a1).symm
        _ = a1 * (e + (1 - e)) := by ring
        _ = a1 * e + (1 - e) * a1 := by ring
        _ = (1 - e) * a1 := by rw [ha1e, zero_add]
    have hu1_zero : u1 = 0 :=
      Prod.ext hu1_fst (Prod.ext (hkill u1 hu1_smul).1 (hkill u1 hu1_smul).2)
    have hw1_zero : w1 = 0 := by
      have := congrArg φ hu1_zero
      simpa [u1] using this
    have he0 : e = 0 := by
      have := congrArg (fun f : Fin (n + 2) → A => f 1) hw1_zero
      simpa [w1] using this
    exact he_ne_zero he0

private lemma splitCover_not_free (hnt : Nontrivial ι) :
    ∃ e : Πʳ i, [F i, O i], IsIdempotentElem e ∧
      ∀ n : ℕ, IsEmpty (SplitCover e ≃ₗ[Πʳ i, [F i, O i]] (Fin n → Πʳ i, [F i, O i])) := by
  rcases hnt with ⟨i, j, hij⟩
  let e : Πʳ k, [F k, O k] := idem F S O {i}
  let e' : Πʳ k, [F k, O k] := idem F S O {j}
  have he_idem : IsIdempotentElem e := idem_isIdempotent F S O {i}
  have he_ne_zero : e ≠ 0 := by
    intro h0
    have h := congrArg (fun a : Πʳ k, [F k, O k] => a i) h0
    simp [e, idem] at h
  have he'_ne_zero : e' ≠ 0 := by
    intro h0
    have h := congrArg (fun a : Πʳ k, [F k, O k] => a j) h0
    simp [e', idem] at h
  have hee' : e * e' = 0 := by
    change idem F S O {i} * idem F S O {j} = 0
    rw [idem_mul_idem]
    ext k
    classical
    have hdisj : ({i} : Set ι) ∩ {j} = ∅ := by
      ext k; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, rfl⟩; exact hij rfl
    rw [hdisj]; simp [idem]
  have he'_idem : e' * e' = e' := idem_isIdempotent F S O {j}
  exact ⟨e, he_idem, splitCover_not_free_aux e e' he_idem he'_idem he_ne_zero he'_ne_zero hee'⟩

private lemma part1 :
    let A := Πʳ i, [F i, O i]
    Nonempty (Set ι ≃o TopologicalSpace.Clopens (PrimeSpectrum A)) ∧
    (Nontrivial ι → ¬ PreconnectedSpace (PrimeSpectrum A)) ∧
    (∀ v : ι,
      let ev : A →+* F v := RestrictedProduct.evalRingHom F (𝓕 := Filter.cofinite) (B := O) v
      Function.Surjective ev ∧
      (RingHom.ker ev).IsMaximal ∧
      Nonempty (A ⧸ RingHom.ker ev ≃+* F v) ∧
      ∃ hp : (RingHom.ker ev).IsPrime,
        IsClopen ({(⟨RingHom.ker ev, hp⟩ : PrimeSpectrum A)} : Set (PrimeSpectrum A))) ∧
    (Nontrivial ι →
      ∃ e : A, IsIdempotentElem e ∧
        ∀ n : ℕ, IsEmpty (SplitCover e ≃ₗ[A] (Fin n → A))) := by
  refine ⟨⟨clopensOrderIso F S O⟩, not_preconnected_of_nontrivial F S O, ?_,
    splitCover_not_free F S O⟩
  intro v
  have hsurj := ev_surjective F S O v
  have hmax := ev_ker_isMaximal F S O v
  refine ⟨hsurj, hmax, ⟨RingHom.quotientKerEquivOfSurjective hsurj⟩, hmax.isPrime, ?_⟩
  rw [← basicOpen_singleton_eq F S O v]
  exact basicOpen_idem_isClopen F S O {v}

end General

end OMA.S_mo_427555

theorem OMA.solution : type_of% @OMA.S_mo_427555.main := by
  refine ⟨?_, ?_⟩
  · intro ι F _ S _ _ O
    exact OMA.S_mo_427555.part1 F S O
  · intro R _ _ K _ _ _
    exact OMA.S_mo_427555.part1
      (fun w : IsDedekindDomain.HeightOneSpectrum R => w.adicCompletion K)
      (fun w : IsDedekindDomain.HeightOneSpectrum R => Subring (w.adicCompletion K))
      (fun w : IsDedekindDomain.HeightOneSpectrum R => (w.adicCompletionIntegers K).toSubring)

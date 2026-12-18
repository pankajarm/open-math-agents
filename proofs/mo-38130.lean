import OMAStatements.S_mo_38130

namespace OMA.S_mo_38130

universe u v

/-! ## Part 3: Two-Matrix Orbit Witness -/

private lemma part3 (R : Type u) [CommRing R] (n : ℕ)
    (P Q : Submodule R (Space R n)) (e : (Space R n ⧸ P) ≃ₗ[R] (Space R n ⧸ Q)) :
    ∃ (A B : Space R n →ₗ[R] Space R n)
      (g : (Space R n × Space R n) ≃ₗ[R] (Space R n × Space R n)),
      (stable P).map g.toLinearMap = stable Q ∧
      ∀ x y, g (x, y) = (A (x - B y) + y, x - B y) ∧
        Q.mkQ (g (x, y)).1 = e (P.mkQ x) := by
  let b := Pi.basisFun R (Fin n)
  have hA_ex : ∀ i : Fin n, ∃ w : Space R n, Q.mkQ w = e (P.mkQ (b i)) :=
    fun i => Submodule.Quotient.mk_surjective Q (e (P.mkQ (b i)))
  let A : Space R n →ₗ[R] Space R n := b.constr R (fun i => Classical.choose (hA_ex i))
  have hA : ∀ x : Space R n, Q.mkQ (A x) = e (P.mkQ x) := by
    have hcomp : Q.mkQ.comp A = e.toLinearMap.comp P.mkQ := by
      apply b.ext
      intro i
      simp only [LinearMap.comp_apply, A, Module.Basis.constr_basis]
      exact Classical.choose_spec (hA_ex i)
    intro x
    exact LinearMap.congr_fun hcomp x
  have hB_ex : ∀ i : Fin n, ∃ w : Space R n, P.mkQ w = e.symm (Q.mkQ (b i)) :=
    fun i => Submodule.Quotient.mk_surjective P (e.symm (Q.mkQ (b i)))
  let B : Space R n →ₗ[R] Space R n := b.constr R (fun i => Classical.choose (hB_ex i))
  have hB : ∀ y : Space R n, P.mkQ (B y) = e.symm (Q.mkQ y) := by
    have hcomp : P.mkQ.comp B = e.symm.toLinearMap.comp Q.mkQ := by
      apply b.ext
      intro i
      simp only [LinearMap.comp_apply, B, Module.Basis.constr_basis]
      exact Classical.choose_spec (hB_ex i)
    intro y
    exact LinearMap.congr_fun hcomp y
  let gFun : (Space R n × Space R n) →ₗ[R] (Space R n × Space R n) :=
    { toFun := fun p => (A (p.1 - B p.2) + p.2, p.1 - B p.2)
      map_add' := fun p q => by
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub]
          abel
        · simp only [Prod.fst_add, Prod.snd_add, map_add]
          abel
      map_smul' := fun r p => by
        apply Prod.ext
        · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, map_sub,
            smul_sub, smul_add]
        · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_sub] }
  let gInv : (Space R n × Space R n) →ₗ[R] (Space R n × Space R n) :=
    { toFun := fun p => (p.2 + B (p.1 - A p.2), p.1 - A p.2)
      map_add' := fun p q => by
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub]
          abel
        · simp only [Prod.fst_add, Prod.snd_add, map_add]
          abel
      map_smul' := fun r p => by
        apply Prod.ext
        · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, map_sub,
            smul_sub, smul_add]
        · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_sub] }
  let g : (Space R n × Space R n) ≃ₗ[R] (Space R n × Space R n) :=
    LinearEquiv.ofLinearMap gFun gInv
      (LinearMap.ext fun p => by
        apply Prod.ext
        · simp [gFun, gInv]
        · simp [gFun, gInv])
      (LinearMap.ext fun p => by
        apply Prod.ext
        · simp [gFun, gInv]
        · simp [gFun, gInv])
  have hQ : ∀ x y, Q.mkQ (g (x, y)).1 = e (P.mkQ x) := by
    intro x y
    change Q.mkQ (A (x - B y) + y) = e (P.mkQ x)
    rw [map_add, hA, map_sub, hB, map_sub, LinearEquiv.apply_symm_apply, sub_add_cancel]
  have hP : ∀ u v, P.mkQ (g.symm (u, v)).1 = e.symm (Q.mkQ u) := by
    intro u v
    change P.mkQ (v + B (u - A v)) = e.symm (Q.mkQ u)
    rw [map_add, hB, map_sub, hA, map_sub, LinearEquiv.symm_apply_apply, add_sub_cancel]
  refine ⟨A, B, g, ?_, fun x y => ⟨rfl, hQ x y⟩⟩
  ext ⟨u, v⟩
  simp only [Submodule.mem_map, stable, Submodule.mem_prod, Submodule.mem_top, and_true]
  constructor
  · rintro ⟨⟨x, y⟩, hx, hxy⟩
    have h1 : Q.mkQ u = e (P.mkQ x) := by
      have hu : (g (x, y)).1 = u := congrArg Prod.fst hxy
      rw [← hu]
      exact hQ x y
    have hx0 : P.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hx
    rw [hx0, map_zero] at h1
    exact (Submodule.Quotient.mk_eq_zero Q).mp h1
  · intro hu
    refine ⟨g.symm (u, v), ?_, g.apply_symm_apply (u, v)⟩
    have hu0 : Q.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr hu
    have h1 := hP u v
    rw [hu0, map_zero] at h1
    exact (Submodule.Quotient.mk_eq_zero P).mp h1

/-! ## Part 2: Quotient Isomorphism ↔ SameOrbit -/

private def quotStableEquiv {R : Type u} [CommRing R] {n : ℕ}
    (P : Submodule R (Space R n)) :
    ((Space R n × Space R n) ⧸ stable P) ≃ₗ[R] (Space R n ⧸ P) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ (stable P) (P.mkQ.comp (LinearMap.fst R _ _)) (by
      intro ⟨x, y⟩ hxy
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.fst_apply]
      exact (Submodule.Quotient.mk_eq_zero P).mpr hxy.1))
    (Submodule.liftQ P ((stable P).mkQ.comp (LinearMap.inl R _ _)) (by
      intro x hx
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.inl_apply]
      exact (Submodule.Quotient.mk_eq_zero (stable P)).mpr ⟨hx, trivial⟩))
    (Submodule.linearMap_qext P (LinearMap.ext fun x => rfl))
    (Submodule.linearMap_qext (stable P) (LinearMap.ext fun ⟨x, y⟩ => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
        Submodule.liftQ_apply, LinearMap.fst_apply, LinearMap.inl_apply]
      rw [Submodule.Quotient.eq]
      exact ⟨by simp, trivial⟩))

private lemma part2 (R : Type u) [CommRing R] (n : ℕ) (P Q : Submodule R (Space R n)) :
    Nonempty ((Space R n ⧸ P) ≃ₗ[R] (Space R n ⧸ Q)) ↔ SameOrbit P Q := by
  constructor
  · rintro ⟨e⟩
    rcases part3 R n P Q e with ⟨_, _, g, hg, _⟩
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    let e1 : ((Space R n × Space R n) ⧸ stable P) ≃ₗ[R] ((Space R n × Space R n) ⧸ stable Q) :=
      Submodule.Quotient.equiv (stable P) (stable Q) g hg
    exact ⟨(quotStableEquiv P).symm.trans (e1.trans (quotStableEquiv Q))⟩

/-! ## Part 1: Length n Modules ↔ Colength n Submodules of R^n -/

private lemma ltSeries_length_le_module_length {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] (s : LTSeries (Submodule R M)) :
    (s.length : ℕ∞) ≤ Module.length R M := by
  rw [Module.length, WithBot.le_unbot_iff]
  exact le_iSup (fun t : LTSeries (Submodule R M) => (t.length : WithBot ℕ∞)) s

private lemma module_length_le_of_forall {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ∞}
    (h : ∀ s : LTSeries (Submodule R M), (s.length : ℕ∞) ≤ k) :
    Module.length R M ≤ k := by
  rw [Module.length, WithBot.unbot_le_iff, Order.krullDim]
  refine iSup_le fun s => ?_
  exact_mod_cast h s

private lemma exists_max_sub_of_length_succ (R : Type u) [CommRing R] (n : ℕ)
    (M : Type v) [AddCommGroup M] [Module R M]
    (hlen : Module.length R M = ↑(n + 1)) :
    ∃ N : Submodule R M, N < ⊤ ∧ (∀ K : Submodule R M, N < K → K = ⊤) ∧
      Module.length R N = ↑n := by
  -- There exists an LTSeries of length n + 1
  have hex : ∃ s : LTSeries (Submodule R M), s.length = n + 1 := by
    by_contra hno
    push Not at hno
    have hle : Module.length R M ≤ ↑n := by
      refine module_length_le_of_forall fun s => ?_
      have hne_succ : s.length ≠ n + 1 := hno s
      have hle_succ : (s.length : ℕ∞) ≤ ↑(n + 1) := by
        rw [← hlen]
        exact ltSeries_length_le_module_length s
      have hlt : s.length ≤ n + 1 := by exact_mod_cast hle_succ
      exact_mod_cast (by omega : s.length ≤ n)
    rw [hlen] at hle
    have : n + 1 ≤ n := by exact_mod_cast hle
    omega
  rcases hex with ⟨s, hs⟩
  let N : Submodule R M := s ⟨n, by omega⟩
  have hN_lt : N < ⊤ :=
    lt_of_lt_of_le (s.strictMono (show (⟨n, by omega⟩ : Fin (s.length + 1)) < ⟨n + 1, by omega⟩ by
      simp [Fin.lt_def])) le_top
  have hN_max : ∀ K : Submodule R M, N < K → K = ⊤ := by
    intro K hK
    by_contra hK_ne
    have hK_lt : K < ⊤ := lt_of_le_of_ne le_top hK_ne
    -- Build an LTSeries of length n + 2: s_0 < ... < s_n = N < K < ⊤
    let s1 : LTSeries (Submodule R M) :=
      { length := n + 1
        toFun := fun i => if h : i.val ≤ n then s ⟨i.val, by omega⟩ else K
        step := fun i => by
          change (if h : i.castSucc.val ≤ n then s ⟨i.castSucc.val, by omega⟩ else K) <
            (if h : i.succ.val ≤ n then s ⟨i.succ.val, by omega⟩ else K)
          by_cases h1 : i.succ.val ≤ n
          · have h0 : i.castSucc.val ≤ n := by simp [Fin.val_castSucc]; simp [Fin.val_succ] at h1; omega
            rw [dif_pos h0, dif_pos h1]
            exact s.strictMono (show (⟨i.castSucc.val, by omega⟩ : Fin (s.length + 1)) < ⟨i.succ.val, by omega⟩ by
              simp [Fin.lt_def, Fin.val_castSucc, Fin.val_succ])
          · have h0 : i.castSucc.val = n := by simp [Fin.val_castSucc]; simp [Fin.val_succ] at h1; omega
            rw [dif_pos (le_of_eq h0), dif_neg h1]
            have hidx : (⟨i.castSucc.val, by omega⟩ : Fin (s.length + 1)) = ⟨n, by omega⟩ :=
              Fin.ext h0
            rw [hidx]
            exact hK }
    let s2 : LTSeries (Submodule R M) := s1.snoc ⊤ (by
      change (if h : n + 1 ≤ n then s ⟨n + 1, by omega⟩ else K) < ⊤
      rw [dif_neg (by omega)]
      exact hK_lt)
    have hle : (s2.length : ℕ∞) ≤ Module.length R M := ltSeries_length_le_module_length s2
    rw [hlen] at hle
    have hlen2 : s2.length = n + 2 := rfl
    rw [hlen2] at hle
    have : n + 2 ≤ n + 1 := by exact_mod_cast hle
    omega
  have hN_len : Module.length R N = ↑n := by
    apply le_antisymm
    · -- Any LTSeries in N extends by ⊤ to an LTSeries in M of length + 1
      refine module_length_le_of_forall fun t => ?_
      let tM0 : LTSeries (Submodule R M) :=
        { length := t.length
          toFun := fun i => Submodule.map N.subtype (t i)
          step := fun i => Submodule.map_strictMono_of_injective N.injective_subtype (t.step i) }
      let tM : LTSeries (Submodule R M) :=
        tM0.snoc ⊤ (lt_of_le_of_lt (Submodule.map_subtype_le N _) hN_lt)
      have hle : (tM.length : ℕ∞) ≤ Module.length R M := ltSeries_length_le_module_length tM
      rw [hlen] at hle
      have htM : tM.length = t.length + 1 := rfl
      rw [htM] at hle
      have : t.length + 1 ≤ n + 1 := by exact_mod_cast hle
      exact_mod_cast (by omega : t.length ≤ n)
    · -- Prefix s_0 < ... < s_n = N gives an LTSeries in N of length n
      let tN : LTSeries (Submodule R N) :=
        { length := n
          toFun := fun i => (s ⟨i.val, by omega⟩).comap N.subtype
          step := fun i => by
            have hlt : s ⟨i.val, by omega⟩ < s ⟨i.val + 1, by omega⟩ :=
              s.strictMono (show (⟨i.val, by omega⟩ : Fin (s.length + 1)) < ⟨i.val + 1, by omega⟩ by
                simp [Fin.lt_def])
            have hle1 : s ⟨i.val + 1, by omega⟩ ≤ N := by
              have : (⟨i.val + 1, by omega⟩ : Fin (s.length + 1)) ≤ ⟨n, by omega⟩ :=
                Nat.succ_le_of_lt i.isLt
              exact s.strictMono.monotone this
            refine lt_of_le_of_ne (Submodule.comap_mono hlt.le) fun heq => ?_
            obtain ⟨x, hx1, hx0⟩ := SetLike.exists_of_lt hlt
            have hxN : x ∈ N := hle1 hx1
            have hmem : (⟨x, hxN⟩ : N) ∈ (s ⟨i.val + 1, by omega⟩).comap N.subtype := hx1
            rw [← heq] at hmem
            exact hx0 hmem }
      exact ltSeries_length_le_module_length tN
  exact ⟨N, hN_lt, hN_max, hN_len⟩

private lemma exists_surj_of_length_eq (R : Type u) [CommRing R] :
    ∀ (n : ℕ) (M : Type v) [AddCommGroup M] [Module R M],
      Module.length R M = ↑n →
      ∃ f : Space R n →ₗ[R] M, Function.Surjective f := by
  intro n
  induction n with
  | zero =>
    intro M _ _ hlen
    simp only [Nat.cast_zero] at hlen
    have hsub : Subsingleton M := Module.length_eq_zero_iff.mp hlen
    refine ⟨0, fun m => ⟨0, Subsingleton.elim _ m⟩⟩
  | succ n ih =>
    intro M _ _ hlen
    obtain ⟨N, hN_lt, hN_max, hN_len⟩ := exists_max_sub_of_length_succ R n M hlen
    obtain ⟨fN, hfN⟩ := ih N hN_len
    obtain ⟨x, -, hxN⟩ := SetLike.exists_of_lt hN_lt
    let f : Space R (n + 1) →ₗ[R] M :=
      { toFun := fun w => (fN (fun i => w i.castSucc) : M) + w (Fin.last n) • x
        map_add' := fun w₁ w₂ => by
          simp only [Pi.add_apply, add_smul]
          have hadd : (fun i : Fin n => w₁ i.castSucc + w₂ i.castSucc) =
              (fun i : Fin n => w₁ i.castSucc) + (fun i : Fin n => w₂ i.castSucc) := rfl
          rw [hadd, map_add, Submodule.coe_add]
          abel
        map_smul' := fun r w => by
          simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, smul_add]
          have hsmul : (fun i : Fin n => r * w i.castSucc) =
              r • (fun i : Fin n => w i.castSucc) := rfl
          rw [hsmul, map_smul, Submodule.coe_smul_of_tower] }
    refine ⟨f, fun m => ?_⟩
    have hspan : N ⊔ Submodule.span R {x} = ⊤ := by
      apply hN_max
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      have hx_mem : x ∈ N ⊔ Submodule.span R {x} :=
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
      rw [← heq] at hx_mem
      exact hxN hx_mem
    have hm : m ∈ N ⊔ Submodule.span R {x} := by rw [hspan]; trivial
    rcases Submodule.mem_sup.mp hm with ⟨y, hyN, z, hz, rfl⟩
    rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
    rcases hfN ⟨y, hyN⟩ with ⟨v, hv⟩
    refine ⟨Fin.snoc (α := fun _ => R) v r, ?_⟩
    change (fN (fun i => Fin.snoc (α := fun _ => R) v r i.castSucc) : M) +
      Fin.snoc (α := fun _ => R) v r (Fin.last n) • x = y + r • x
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hv]

private lemma part1 (R : Type u) [CommRing R] (n : ℕ)
    (M : Type v) [AddCommGroup M] [Module R M] :
    Module.length R M = ↑n ↔
    ∃ P : Submodule R (Space R n), Module.length R (Space R n ⧸ P) = ↑n ∧
      Nonempty ((Space R n ⧸ P) ≃ₗ[R] M) := by
  constructor
  · intro hlen
    obtain ⟨f, hf⟩ := exists_surj_of_length_eq R n M hlen
    let e : (Space R n ⧸ LinearMap.ker f) ≃ₗ[R] M := LinearMap.quotKerEquivOfSurjective f hf
    refine ⟨LinearMap.ker f, ?_, ⟨e⟩⟩
    rw [e.length_eq]
    exact hlen
  · rintro ⟨P, hP, ⟨e⟩⟩
    rw [← e.length_eq]
    exact hP

end OMA.S_mo_38130

theorem OMA.solution : type_of% @OMA.S_mo_38130.main := fun R _ n =>
  ⟨OMA.S_mo_38130.part1 R n, OMA.S_mo_38130.part2 R n, OMA.S_mo_38130.part3 R n⟩

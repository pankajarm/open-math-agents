import OMAStatements.S_mo_362698_c2
import Mathlib.Tactic

namespace M362698

open Equiv OMA.S_mo_362698_c2 Representation

lemma idem {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Finite G]
    (c : MonoidAlgebra k G) : ∃ u, c = c * u * c := by
  have : NeZero (Nat.card G : k) := ⟨by simp [Nat.card_pos.ne']⟩
  obtain ⟨q, hq⟩ := MonoidAlgebra.Submodule.exists_isCompl
    (Ideal.span {c} : Submodule (MonoidAlgebra k G) (MonoidAlgebra k G))
  have h1 : (1 : MonoidAlgebra k G) ∈
      (Ideal.span {c} : Submodule (MonoidAlgebra k G) (MonoidAlgebra k G)) ⊔ q := by
    rw [hq.sup_eq_top]; trivial
  obtain ⟨e, he, e', he', hee⟩ := Submodule.mem_sup.1 h1
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 he
  refine ⟨u, ?_⟩
  have h2 : c * e' ∈ (Ideal.span {c} : Submodule (MonoidAlgebra k G) (MonoidAlgebra k G)) ⊓ q := by
    refine ⟨?_, q.smul_mem c he'⟩
    have : c * e' = (1 - c * u) * c := by
      rw [eq_sub_of_add_eq' hee]; noncomm_ring
    rw [this]
    exact Ideal.mem_span_singleton'.2 ⟨_, rfl⟩
  rw [hq.inf_eq_bot] at h2
  have h3 : c * e' = 0 := h2
  calc c = c * (u * c + e') := by rw [hee, mul_one]
    _ = c * u * c := by rw [mul_add, h3, add_zero, mul_assoc]

section
variable {n r : ℕ} (d : Fin r → ℕ) (h : ∑ i, d i = n)

def E : (Σ i, Fin (d i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr h)

def blk (x : Fin n) : Fin r := ((E d h).symm x).1

lemma emb_apply (u : ∀ i, Perm (Fin (d i))) (x : Fin n) :
    youngEmbedding d h u x =
      E d h ⟨((E d h).symm x).1, u _ ((E d h).symm x).2⟩ := rfl

lemma emb_apply' (u : ∀ i, Perm (Fin (d i))) (s : Σ i, Fin (d i)) :
    youngEmbedding d h u (E d h s) = E d h ⟨s.1, u s.1 s.2⟩ := by
  have := (E d h).symm_apply_apply s
  rw [emb_apply]
  generalize (E d h).symm (E d h s) = t at this ⊢
  subst this; rfl

lemma blk_emb (u : ∀ i, Perm (Fin (d i))) (x : Fin n) :
    blk d h (youngEmbedding d h u x) = blk d h x := by
  simp [blk, emb_apply]

lemma swap_mem (x y : Fin n) (hxy : blk d h x = blk d h y) :
    ∃ u, youngEmbedding d h u = swap x y := by
  rcases hx : (E d h).symm x with ⟨i, a⟩
  rcases hy : (E d h).symm y with ⟨j, b⟩
  have hij : i = j := by simpa [blk, hx, hy] using hxy
  subst hij
  refine ⟨Function.update 1 i (swap a b), ?_⟩
  have hx' : x = E d h ⟨i, a⟩ := by rw [← hx]; simp
  have hy' : y = E d h ⟨i, b⟩ := by rw [← hy]; simp
  refine Equiv.ext fun z => ?_
  obtain ⟨⟨j, c⟩, rfl⟩ := (E d h).surjective z
  rw [emb_apply', hx', hy']
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self, swap_apply_def, (E d h).injective.eq_iff]
    split_ifs <;> simp_all
  · have hne1 : (⟨j, c⟩ : Σ i, Fin (d i)) ≠ ⟨i, a⟩ := fun hh => hj (by cases hh; rfl)
    have hne2 : (⟨j, c⟩ : Σ i, Fin (d i)) ≠ ⟨i, b⟩ := fun hh => hj (by cases hh; rfl)
    simp only [Function.update_of_ne hj]
    rw [swap_apply_of_ne_of_ne
      ((E d h).injective.ne hne1) ((E d h).injective.ne hne2)]
    rfl

variable (k : Type*) [Field k]

noncomputable abbrev mk0 (g : Perm (Fin n)) :
    IndV (youngEmbedding d h) (Representation.trivial k (∀ i, Perm (Fin (d i))) k) :=
  IndV.mk (youngEmbedding d h) (Representation.trivial k (∀ i, Perm (Fin (d i))) k) g (1 : k)

lemma mk0_emb (u : ∀ i, Perm (Fin (d i))) (g : Perm (Fin n)) :
    mk0 d h k (youngEmbedding d h u * g) = mk0 d h k g := by
  have := Coinvariants.mk_self_apply
    (Representation.tprod ((leftRegular k (Perm (Fin n))).comp (youngEmbedding d h))
      (Representation.trivial k (∀ i, Perm (Fin (d i))) k)) u
    ((MonoidAlgebra.single g (1 : k)) ⊗ₜ[k] (1 : k))
  simpa [mk0, IndV.mk] using this

lemma rho_mk0 (s g : Perm (Fin n)) :
    tensorRows k d h s (mk0 d h k g) = mk0 d h k (g * s⁻¹) := by
  simp [tensorRows, mk0]

end

section
variable {k : Type*} [Field k] {n r : ℕ} {lam : YoungDiagram} (T : lam.cells ≃ Fin n)
  (d : Fin r → ℕ) (h : ∑ i, d i = n)

variable (k) in
noncomputable def aT : MonoidAlgebra k (Perm (Fin n)) :=
  ∑ p : Perm (Fin n) with ∀ x, row T (p x) = row T x, MonoidAlgebra.single p 1

variable (k) in
noncomputable def bT : MonoidAlgebra k (Perm (Fin n)) :=
  ∑ q : Perm (Fin n) with ∀ x, col T (q x) = col T x,
    MonoidAlgebra.single q ((Perm.sign q : ℤ) : k)

lemma ys_eq : youngSymmetrizer k T = aT k T * bT k T := rfl

lemma asb (g : Perm (Fin n)) :
    asAlgebraHom (tensorRows k d h) (bT k T) (mk0 d h k g) =
      ∑ q : Perm (Fin n) with ∀ x, col T (q x) = col T x,
        ((Perm.sign q : ℤ) : k) • mk0 d h k (g * q⁻¹) := by
  rw [bT, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [asAlgebraHom_single, LinearMap.smul_apply, rho_mk0]

lemma kill_b [CharZero k] (hr : r < lam.colLen 0) (g : Perm (Fin n)) :
    asAlgebraHom (tensorRows k d h) (bT k T) (mk0 d h k g) = 0 := by
  rw [asb]
  have hmem : ∀ i : Fin (lam.colLen 0), ((i : ℕ), 0) ∈ lam.cells := fun i =>
    (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_colLen.2 i.2)
  obtain ⟨i, j, hij, hb⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (lam.colLen 0) => blk d h (g (T ⟨((i : ℕ), 0), hmem i⟩))) (by simpa using hr)
  have hxy : T ⟨((i : ℕ), 0), hmem i⟩ ≠ T ⟨((j : ℕ), 0), hmem j⟩ := fun e => hij (by
    have := T.injective e
    simpa [Fin.ext_iff] using this)
  have hcx : col T (T ⟨((i : ℕ), 0), hmem i⟩) = 0 := by simp [col]
  have hcy : col T (T ⟨((j : ℕ), 0), hmem j⟩) = 0 := by simp [col]
  generalize T ⟨((i : ℕ), 0), hmem i⟩ = x at hxy hcx hb
  generalize T ⟨((j : ℕ), 0), hmem j⟩ = y at hxy hcy hb
  obtain ⟨u, hu⟩ := swap_mem d h (g x) (g y) hb
  have hsw : ∀ z, col T (swap x y z) = col T z := by
    intro z
    rw [swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hcx, hcy]
    · rw [h2, hcx, hcy]
    · rfl
  refine Finset.sum_involution (fun q _ => q * swap x y) ?_ ?_ ?_ ?_
  · intro q hq
    have : mk0 d h k (g * (q * swap x y)⁻¹) = mk0 d h k (g * q⁻¹) := by
      rw [mul_inv_rev, swap_inv, ← mul_assoc, Equiv.mul_swap_eq_swap_mul, ← hu, mul_assoc,
        mk0_emb]
    rw [this, Perm.sign_mul, Perm.sign_swap hxy]
    simp
  · intro q hq _ e
    have h2 : swap x y = 1 := by simpa using e
    exact hxy (swap_eq_one_iff.1 h2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    intro z
    rw [Perm.mul_apply, hq, hsw]
  · intro q hq
    simp [mul_assoc]

lemma kill_b' [CharZero k] (hr : r < lam.colLen 0) :
    asAlgebraHom (tensorRows k d h) (bT k T) = 0 := by
  apply IndV.hom_ext
  intro g
  apply LinearMap.ext_ring
  exact (kill_b T d h hr g).trans (by simp)

lemma smul_mem_specht (y z : MonoidAlgebra k (Perm (Fin n)))
    (hz : z ∈ (specht k T).toSubmodule) : y * z ∈ (specht k T).toSubmodule := by
  obtain ⟨x, rfl⟩ := hz
  exact ⟨y * x, by simp [mul_assoc]⟩

lemma leftReg_eq (g : Perm (Fin n)) (z : MonoidAlgebra k (Perm (Fin n))) :
    leftRegular k (Perm (Fin n)) g z = MonoidAlgebra.single g 1 * z := by
  have key : leftRegular k (Perm (Fin n)) g =
      LinearMap.mulLeft k (MonoidAlgebra.single g 1) := by ext; simp
  rw [key]; rfl

lemma inter_apply
    (f : IntertwiningMap (specht k T).toRepresentation (tensorRows k d h))
    (z : MonoidAlgebra k (Perm (Fin n))) (hz : z ∈ (specht k T).toSubmodule)
    (y : MonoidAlgebra k (Perm (Fin n))) :
    f ⟨y * z, smul_mem_specht T y z hz⟩ =
      asAlgebraHom (tensorRows k d h) y (f ⟨z, hz⟩) := by
  induction y using MonoidAlgebra.induction_on with
  | of g =>
    have e : (⟨MonoidAlgebra.of k _ g * z, smul_mem_specht T _ z hz⟩ :
        (specht k T).toSubmodule) = (specht k T).toRepresentation g ⟨z, hz⟩ :=
      Subtype.ext (leftReg_eq g z).symm
    rw [e, f.isIntertwining, asAlgebraHom_of]
  | add y1 y2 h1 h2 =>
    have e : (⟨(y1 + y2) * z, smul_mem_specht T _ z hz⟩ : (specht k T).toSubmodule) =
        ⟨y1 * z, smul_mem_specht T _ z hz⟩ + ⟨y2 * z, smul_mem_specht T _ z hz⟩ :=
      Subtype.ext (add_mul _ _ _)
    rw [e, map_add, h1, h2, map_add, LinearMap.add_apply]
  | smul c y hy =>
    have e : (⟨(c • y) * z, smul_mem_specht T _ z hz⟩ : (specht k T).toSubmodule) =
        c • ⟨y * z, smul_mem_specht T _ z hz⟩ :=
      Subtype.ext (smul_mul_assoc _ _ _)
    rw [e, map_smul, hy, map_smul, LinearMap.smul_apply]

lemma forward [CharZero k] (hr : r < lam.colLen 0)
    (f : IntertwiningMap (specht k T).toRepresentation (tensorRows k d h)) : f = 0 := by
  have hc0 : asAlgebraHom (tensorRows k d h) (youngSymmetrizer k T) = 0 := by
    rw [ys_eq, map_mul, kill_b' T d h hr, mul_zero]
  obtain ⟨u, hu⟩ := idem (youngSymmetrizer k T)
  have hz : u * youngSymmetrizer k T ∈ (specht k T).toSubmodule := ⟨u, rfl⟩
  refine DFunLike.ext _ _ ?_
  rintro ⟨v, hv⟩
  obtain ⟨x, hx⟩ := hv
  have e : (⟨v, ⟨x, hx⟩⟩ : (specht k T).toSubmodule) =
      ⟨(x * youngSymmetrizer k T) * (u * youngSymmetrizer k T), smul_mem_specht T _ _ hz⟩ := by
    apply Subtype.ext
    show v = _
    rw [← hx, LinearMap.mulRight_apply]
    calc x * youngSymmetrizer k T
        = x * (youngSymmetrizer k T * u * youngSymmetrizer k T) := by rw [← hu]
      _ = _ := by simp only [mul_assoc]
  rw [e, inter_apply T d h f _ hz, map_mul, hc0, mul_zero]
  rfl

def rowEquiv (hr : lam.colLen 0 ≤ r) : lam.cells ≃ Σ i : Fin r, Fin (lam.rowLen i) where
  toFun c := ⟨⟨c.1.1, lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1
      (lam.up_left_mem le_rfl (Nat.zero_le _) ((YoungDiagram.mem_cells _).1 c.2))) hr⟩,
    ⟨c.1.2, YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 c.2)⟩⟩
  invFun s := ⟨(s.1, s.2), (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 s.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def psi (P : Perm (Fin n) → Prop) [DecidablePred P] :
    MonoidAlgebra k (Perm (Fin n)) →ₗ[k] k :=
  (Finsupp.linearCombination k (fun g => if P g then (1 : k) else 0)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

lemma psi_single (P : Perm (Fin n) → Prop) [DecidablePred P] (g : Perm (Fin n)) (a : k) :
    psi P (MonoidAlgebra.single g a) = if P g then a else 0 := by
  simp [psi]

noncomputable def phi (P : Perm (Fin n) → Prop) [DecidablePred P]
    (hP : ∀ u g, P (youngEmbedding d h u * g) ↔ P g) :
    IndV (youngEmbedding d h) (Representation.trivial k (∀ i, Perm (Fin (d i))) k) →ₗ[k] k :=
  Coinvariants.lift _ (TensorProduct.lift ((LinearMap.lsmul k k).comp (psi P))) (fun u => by
    ext g
    simp [psi_single, hP])

lemma phi_mk0 (P : Perm (Fin n) → Prop) [DecidablePred P]
    (hP : ∀ u g, P (youngEmbedding d h u * g) ↔ P g) (g : Perm (Fin n)) :
    phi d h P hP (mk0 d h k g) = if P g then 1 else 0 := by
  simp [phi, mk0, psi_single]

lemma backward [CharZero k] (hr : lam.colLen 0 ≤ r) :
    ∃ (d : Fin r → ℕ) (h : ∑ i, d i = n), multiplicity k T d h ≠ 0 := by
  classical
  have h : ∑ i : Fin r, lam.rowLen i = n := by
    have := Fintype.card_congr (T.symm.trans (rowEquiv (lam := lam) hr))
    simpa using this.symm
  refine ⟨fun i => lam.rowLen i, h, ?_⟩
  let d : Fin r → ℕ := fun i => lam.rowLen i
  show multiplicity k T d h ≠ 0
  let g0 : Perm (Fin n) := T.symm.trans ((rowEquiv (lam := lam) hr).trans (E d h))
  have hg0 : ∀ x, (blk d h (g0 x) : ℕ) = row T x := fun x => by
    simp [blk, g0, rowEquiv, row]
  let P : Perm (Fin n) → Prop := fun g => ∀ x, (blk d h (g x) : ℕ) = row T x
  have hP : ∀ u g, P (youngEmbedding d h u * g) ↔ P g := fun u g => by
    simp [P, Perm.mul_apply, blk_emb]
  have hPq : ∀ p : Perm (Fin n), (∀ x, row T (p x) = row T x) → ∀ q : Perm (Fin n),
      (∀ x, col T (q x) = col T x) → P (g0 * q⁻¹ * p⁻¹) → q = 1 := by
    intro p hp q hq hPq
    have hrow : ∀ x, row T (q⁻¹ x) = row T x := fun x => by
      have := hPq (p x)
      simp only [Perm.mul_apply, hg0] at this
      rw [show p⁻¹ (p x) = x by simp] at this
      rw [this, hp]
    have : q⁻¹ = 1 := Equiv.ext fun x => by
      apply T.symm.injective
      apply Subtype.ext
      apply Prod.ext
      · exact hrow x
      · have := hq (q⁻¹ x)
        rw [show q (q⁻¹ x) = x by simp] at this
        exact this.symm
    simpa using this
  have hP1 : ∀ p : Perm (Fin n), (∀ x, row T (p x) = row T x) → P (g0 * 1⁻¹ * p⁻¹) := by
    intro p hp x
    simp only [inv_one, mul_one, Perm.mul_apply, hg0]
    have := hp (p⁻¹ x)
    simpa using this.symm
  have hne : asAlgebraHom (tensorRows k d h) (youngSymmetrizer k T) (mk0 d h k g0) ≠ 0 := by
    intro h0
    have hterm : ∀ p ∈ (Finset.univ.filter fun p : Perm (Fin n) => ∀ x, row T (p x) = row T x),
        phi d h P hP (asAlgebraHom (tensorRows k d h) (MonoidAlgebra.single p 1)
          (∑ q : Perm (Fin n) with ∀ x, col T (q x) = col T x,
            ((Perm.sign q : ℤ) : k) • mk0 d h k (g0 * q⁻¹))) = 1 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [asAlgebraHom_single_one, map_sum, map_sum]
      simp only [map_smul, rho_mk0, phi_mk0, smul_eq_mul]
      rw [Finset.sum_eq_single 1]
      · rw [if_pos (hP1 p hp)]; simp
      · intro q hq hq1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rw [if_neg (fun hh => hq1 (hPq p hp q hq hh))]; simp
      · intro hh
        exact absurd (by simp) hh
    have := congrArg (phi d h P hP) h0
    have hsplit : asAlgebraHom (tensorRows k d h) (aT k T) =
        ∑ p : Perm (Fin n) with ∀ x, row T (p x) = row T x,
          asAlgebraHom (tensorRows k d h) (MonoidAlgebra.single p 1) := by
      rw [aT, map_sum]
    rw [map_zero, ys_eq, map_mul, Module.End.mul_apply, asb, hsplit, LinearMap.sum_apply,
      map_sum, Finset.sum_congr rfl hterm] at this
    have hcard : ((Finset.univ.filter
        fun p : Perm (Fin n) => ∀ x, row T (p x) = row T x).card : k) = 0 := by
      simpa using this
    rw [Nat.cast_eq_zero, Finset.card_eq_zero] at hcard
    exact absurd hcard (Finset.ne_empty_of_mem (a := 1) (by simp))
  let F : IntertwiningMap (specht k T).toRepresentation (tensorRows k d h) :=
    ⟨((LinearMap.applyₗ (mk0 d h k g0)).comp
        (asAlgebraHom (tensorRows k d h)).toLinearMap).comp (specht k T).toSubmodule.subtype,
      fun g => by
        ext ⟨z, hz⟩
        show asAlgebraHom (tensorRows k d h) (leftRegular k (Perm (Fin n)) g z) (mk0 d h k g0) =
          tensorRows k d h g (asAlgebraHom (tensorRows k d h) z (mk0 d h k g0))
        rw [leftReg_eq, map_mul, asAlgebraHom_single_one]
        rfl⟩
  have hF : F ⟨youngSymmetrizer k T, ⟨1, by simp⟩⟩ =
      asAlgebraHom (tensorRows k d h) (youngSymmetrizer k T) (mk0 d h k g0) := rfl
  have hFne : F ≠ 0 := fun e => hne (by rw [← hF, e]; rfl)
  have : Nontrivial (IntertwiningMap (specht k T).toRepresentation (tensorRows k d h)) :=
    ⟨⟨F, 0, hFne⟩⟩
  have hfin : Module.Finite k
      (IntertwiningMap (specht k T).toRepresentation (tensorRows k d h)) := inferInstance
  exact (Module.finrank_pos (R := k)).ne'

end

end M362698

theorem OMA.solution : type_of% @OMA.S_mo_362698_c2.main := by
  intro k _ _ n r lam T
  constructor
  · rintro ⟨d, h, hm⟩
    by_contra hlt
    rw [not_le] at hlt
    apply hm
    have : Subsingleton (Representation.IntertwiningMap
        (OMA.S_mo_362698_c2.specht k T).toRepresentation (OMA.S_mo_362698_c2.tensorRows k d h)) :=
      ⟨fun f g => by rw [M362698.forward T d h hlt f, M362698.forward T d h hlt g]⟩
    exact Module.finrank_zero_of_subsingleton
  · exact M362698.backward T

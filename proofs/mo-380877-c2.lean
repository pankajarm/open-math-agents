import OMAStatements.S_mo_380877_c2
import Mathlib

namespace P380877
open OMA.S_mo_380877_c2

lemma aug_of (F G : Type) [Field F] [Group G] (g : G) : aug F G (MonoidAlgebra.of F G g) = 1 := by
  simp [aug]

lemma kill (A M : Type) [Ring A] [AddCommGroup M] [Module A M] [IsSimpleModule A M] (a : A)
    (ha : a ∈ Ring.jacobson A) (m : M) : a • m = 0 := by
  have h := Ring.jacobson_smul_top_le (R := A) (M := M) (Submodule.smul_mem_smul ha (Submodule.mem_top (x := m)))
  rw [IsSemisimpleModule.jacobson_eq_bot] at h
  simpa using h

lemma partA (F A : Type) [Field F] [Ring A] [Algebra F A] [Module.Finite F A] :
    ∃ (n : ℕ) (D : Fin n → Type) (k : Fin n → ℕ) (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, Algebra F (D i)),
        (∀ i, Module.Finite F (D i)) ∧ (∀ i, k i ≠ 0) ∧
        Nonempty ((A ⧸ Ring.jacobson A) ≃ₐ[F] ∀ i, Matrix (Fin (k i)) (Fin (k i)) (D i)) ∧
        (Finite F → ∀ i, ∀ x y : D i, x * y = y * x) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  have : Module.Finite F (A ⧸ Ring.jacobson A) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ F (Ring.jacobson A)).toLinearMap Ideal.Quotient.mk_surjective
  obtain ⟨n, D, k, i1, i2, i3, hk, e⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F (A ⧸ Ring.jacobson A)
  refine ⟨n, D, k, i1, i2, i3, fun i => (hk i).out, e, fun hF i x y => ?_⟩
  have : Finite (D i) := Module.finite_of_finite F
  exact (littleWedderburn (D i)).mul_comm x y

lemma partB (F G : Type) [Field F] [Group G] [Finite G] :
    IsSemisimpleRing (MonoidAlgebra F G) ↔ (Nat.card G : F) ≠ 0 := by
  constructor
  · intro hs h0
    have := Fintype.ofFinite G
    set N : MonoidAlgebra F G := ∑ g : G, MonoidAlgebra.of F G g with hN
    have h1 : ∀ g, MonoidAlgebra.of F G g * N = N := by
      intro g
      rw [hN, Finset.mul_sum]
      simp only [← map_mul]
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
    have h2 : ∀ g, N * MonoidAlgebra.of F G g = N := by
      intro g
      rw [hN, Finset.sum_mul]
      simp only [← map_mul]
      exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)
    have hc : ∀ a : MonoidAlgebra F G, N * a = a * N := by
      intro a
      induction a using MonoidAlgebra.induction_on with
      | of g => rw [h1, h2]
      | add a b ha hb => rw [mul_add, add_mul, ha, hb]
      | smul r a ha => rw [mul_smul_comm, smul_mul_assoc, ha]
    have hNN : N * N = 0 := by
      conv_lhs => enter [1]; rw [hN]
      rw [Finset.sum_mul, Finset.sum_congr rfl (fun g _ => h1 g), Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul F, ← Nat.card_eq_fintype_card, h0, zero_smul]
    obtain ⟨Q, hQ⟩ := exists_isCompl (Submodule.span (MonoidAlgebra F G) {N})
    obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.1 (hQ.sup_eq_top ▸ Submodule.mem_top (x := (1 : MonoidAlgebra F G)))
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 he
    have hNe : N * e = 0 := by rw [← ha, smul_eq_mul, ← mul_assoc, hc, mul_assoc, hNN, mul_zero]
    have hNf : N * f = N := by
      have : N * (e + f) = N := by rw [hef, mul_one]
      rwa [mul_add, hNe, zero_add] at this
    have hmem : N ∈ Q := by rw [← hNf]; exact Q.smul_mem N hf
    have hz : N = 0 := (Submodule.disjoint_def.1 hQ.disjoint) N (Submodule.mem_span_singleton_self N) hmem
    have hco := congrArg (fun x : MonoidAlgebra F G => x.coeff 1) hz
    simp [hN, Finsupp.single_apply] at hco
  · intro h
    have : NeZero (Nat.card G : F) := ⟨h⟩
    infer_instance

section
variable {F G : Type} [Field F] [Group G] {M : Type} [AddCommGroup M] [Module (MonoidAlgebra F G) M]

/-- The fixed vectors form a submodule. -/
def fixedSub : Submodule (MonoidAlgebra F G) M where
  carrier := {m | ∀ g : G, MonoidAlgebra.of F G g • m = m}
  add_mem' := by intro a b ha hb g; rw [smul_add, ha g, hb g]
  zero_mem' := by intro g; simp
  smul_mem' := by
    intro a m hm
    induction a using MonoidAlgebra.induction_on with
    | of h => intro g; rw [hm h, hm g]
    | add a b ha hb => intro g; rw [add_smul, smul_add, ha g, hb g]
    | smul r a ha =>
      intro g
      have e : MonoidAlgebra.of F G g * (r • a) = (r • 1) * (MonoidAlgebra.of F G g * a) := by
        rw [mul_smul_comm, smul_mul_assoc, one_mul]
      have e2 : r • a = (r • 1) * a := by rw [smul_mul_assoc, one_mul]
      rw [smul_smul, e, mul_smul, mul_smul, ha g, e2, mul_smul]

lemma act_aug (x : MonoidAlgebra F G) (m : M) (hm : ∀ g : G, MonoidAlgebra.of F G g • m = m) :
    x • m = (algebraMap F (MonoidAlgebra F G) (aug F G x)) • m := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [hm, aug_of, map_one, one_smul]
  | add a b ha hb => rw [add_smul, ha, hb, map_add, map_add, add_smul]
  | smul r a ha =>
    rw [map_smul, smul_eq_mul, map_mul, mul_smul, ← ha, ← mul_smul, ← Algebra.smul_def]

lemma fixed_exists [Finite G] (p : ℕ) [Fact p.Prime] [CharP F p] (hG : IsPGroup p G) (v : M) (hv : v ≠ 0) :
    ∃ w : M, w ≠ 0 ∧ ∀ g : G, MonoidAlgebra.of F G g • w = w := by
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  letI : Module F M := Module.compHom M (algebraMap F (MonoidAlgebra F G))
  letI : Module (ZMod p) M := Module.compHom M (algebraMap (ZMod p) F)
  have hsm : ∀ (c : ZMod p) (m : M), c • m = (algebraMap F (MonoidAlgebra F G) (algebraMap (ZMod p) F c)) • m :=
    fun _ _ => rfl
  have hcomm : ∀ (g : G) (c : ZMod p) (m : M), MonoidAlgebra.of F G g • (c • m) = c • (MonoidAlgebra.of F G g • m) := by
    intro g c m
    rw [hsm, hsm, smul_smul, smul_smul, Algebra.commutes]
  set V : Submodule (ZMod p) M := Submodule.span (ZMod p) (Set.range fun g : G => MonoidAlgebra.of F G g • v) with hV
  have hstab : ∀ (g : G) (x : M), x ∈ V → MonoidAlgebra.of F G g • x ∈ V := by
    intro g x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      refine Submodule.subset_span ⟨g * h, ?_⟩
      simp only [map_mul, mul_smul]
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [hcomm]; exact V.smul_mem c hx
  letI : MulAction G V :=
    { smul := fun g x => ⟨MonoidAlgebra.of F G g • (x : M), hstab g x x.2⟩
      one_smul := fun x => Subtype.ext (by change MonoidAlgebra.of F G 1 • (x : M) = x; rw [map_one, one_smul])
      mul_smul := fun g h x => Subtype.ext (by
        change MonoidAlgebra.of F G (g * h) • (x : M) = MonoidAlgebra.of F G g • (MonoidAlgebra.of F G h • (x : M))
        rw [map_mul, mul_smul]) }
  have : Module.Finite (ZMod p) V := Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Finite V := Module.finite_of_finite (ZMod p)
  have hvV : v ∈ V := Submodule.subset_span ⟨1, by simp only [map_one, one_smul]⟩
  have : Nontrivial V := ⟨⟨⟨v, hvV⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  have hdvd : p ∣ Nat.card V := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
    rw [Nat.card_zmod] at h1
    rw [h1]
    exact dvd_pow_self p (Module.finrank_pos (R := ZMod p) (M := V)).ne'
  have h0 : (0 : V) ∈ MulAction.fixedPoints G V := fun g => Subtype.ext (smul_zero _)
  obtain ⟨b, hb, hb0⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hdvd h0
  exact ⟨b, fun h => hb0 (Subtype.ext h.symm), fun g => congrArg Subtype.val (hb g)⟩

lemma triv [Finite G] [IsSimpleModule (MonoidAlgebra F G) M] (p : ℕ) [Fact p.Prime] [CharP F p] (hG : IsPGroup p G)
    (g : G) (m : M) : MonoidAlgebra.of F G g • m = m := by
  have : Nontrivial M := IsSimpleModule.nontrivial (MonoidAlgebra F G) M
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  obtain ⟨w, hw, hw'⟩ := fixed_exists (F := F) p hG v hv
  have h : (fixedSub : Submodule (MonoidAlgebra F G) M) = ⊤ := by
    refine (eq_bot_or_eq_top _).resolve_left fun h => hw ?_
    have : w ∈ (fixedSub : Submodule (MonoidAlgebra F G) M) := hw'
    rw [h] at this
    simpa using this
  have : m ∈ (fixedSub : Submodule (MonoidAlgebra F G) M) := h ▸ Submodule.mem_top
  exact this g
end

lemma rad (F G : Type) [Field F] [Group G] [Finite G] (p : ℕ) [Fact p.Prime] [CharP F p] (hG : IsPGroup p G)
    (x : MonoidAlgebra F G) : x ∈ Ring.jacobson (MonoidAlgebra F G) ↔ aug F G x = 0 := by
  have hs : Function.Surjective (aug F G) := fun r => ⟨algebraMap F _ r, (aug F G).commutes r⟩
  constructor
  · intro hx
    have : RingHomSurjective (aug F G : MonoidAlgebra F G →+* F) := ⟨hs⟩
    have h1 := Ring.le_comap_jacobson (aug F G : MonoidAlgebra F G →+* F) hx
    rw [Ideal.mem_comap, IsSemisimpleRing.jacobson_eq_bot] at h1
    simpa using h1
  · intro hx
    rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
    intro I hI
    have : IsSimpleModule (MonoidAlgebra F G) (MonoidAlgebra F G ⧸ I) := isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 hI)
    have h := act_aug x (Submodule.Quotient.mk (p := I) 1) (fun g => triv p hG g _)
    rw [hx, map_zero, zero_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at h
    exact h

end P380877

theorem OMA.solution : type_of% @OMA.S_mo_380877_c2.main := by
  refine ⟨fun F A _ _ _ _ => ⟨?_, fun M _ _ _ a ha m => P380877.kill A M a ha m, P380877.partA F A⟩,
    fun F G _ _ _ => P380877.partB F G, fun F G _ _ _ p _ _ hG => ⟨P380877.rad F G p hG, fun M _ _ _ g m => P380877.triv p hG g m⟩⟩
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  exact IsSemiprimaryRing.isNilpotent

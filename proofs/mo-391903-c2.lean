import OMAStatements.S_mo_391903_c2
import Mathlib

namespace JordanTKK

open OMA.S_mo_391903_c2

variable {K J : Type} [Field K] [NonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsScalarTower K J J]

private lemma jj [IsCommJordan J] (h2 : (2 : K) ≠ 0) (a b c d : J) :
    a * ((b * c) * d) + b * ((c * a) * d) + c * ((a * b) * d) =
      (b * c) * (a * d) + (c * a) * (b * d) + (a * b) * (c * d) := by
  have h := congrArg (fun f : AddMonoid.End J => f d) (two_nsmul_lie_lmul_lmul_add_add_eq_zero a b c)
  have h' : (2 : ℕ) • (a * ((b * c) * d) - (b * c) * (a * d) + (b * ((c * a) * d) - (c * a) * (b * d))
      + (c * ((a * b) * d) - (a * b) * (c * d))) = 0 := h
  rw [← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat] at h'
  have h3 := (smul_eq_zero.1 h').resolve_left h2
  rw [← sub_eq_zero, ← h3]; abel

private lemma der [IsCommJordan J] (h2 : (2 : K) ≠ 0) (x y z w : J) :
    x * (y * (z * w)) - y * (x * (z * w)) =
      (x * (y * z) - y * (x * z)) * w + z * (x * (y * w) - y * (x * w)) := by
  have h1 := jj (K := K) h2 x z w y
  have h3 := jj (K := K) h2 y z w x
  rw [sub_mul, mul_sub]
  have e1 : z * (w * x * y) + w * (x * z * y) + x * (z * w * y) =
      z * (w * y * x) + w * (y * z * x) + y * (z * w * x) := by
    have : (z * w) * (x * y) + (w * x) * (z * y) + (x * z) * (w * y) =
      (z * w) * (y * x) + (w * y) * (z * x) + (y * z) * (w * x) := by
      rw [mul_comm x y, mul_comm (w * x), mul_comm (x * z), mul_comm z y, mul_comm x z]; abel
    rw [this] at h1
    rw [← h3] at h1
    rw [← sub_eq_zero] at h1 ⊢
    rw [← h1]; abel
  have c1 : x * (y * (z * w)) = x * (z * w * y) := by rw [mul_comm y]
  have c2 : y * (x * (z * w)) = y * (z * w * x) := by rw [mul_comm x]
  have d1 : x * (y * z) * w = w * (y * z * x) := by rw [mul_comm _ w, mul_comm x]
  have d2 : y * (x * z) * w = w * (x * z * y) := by rw [mul_comm _ w, mul_comm y]
  have d3 : z * (x * (y * w)) = z * (w * y * x) := by rw [mul_comm x, mul_comm y w]
  have d4 : z * (y * (x * w)) = z * (w * x * y) := by rw [mul_comm y, mul_comm x w]
  rw [c1, c2, d1, d2, d3, d4, ← sub_eq_zero]
  rw [← sub_eq_zero] at e1
  rw [← e1]; abel

private lemma cadd (S T U : Module.End K J) : cmt (S + T) U = cmt S U + cmt T U := by
  unfold cmt; noncomm_ring
private lemma caddr (S T U : Module.End K J) : cmt U (S + T) = cmt U S + cmt U T := by
  unfold cmt; noncomm_ring
private lemma csm (c : K) (S T : Module.End K J) : cmt (c • S) T = c • cmt S T := by
  unfold cmt; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
private lemma csmr (c : K) (S T : Module.End K J) : cmt S (c • T) = c • cmt S T := by
  unfold cmt; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
private lemma cskew (S T : Module.End K J) : cmt S T = - cmt T S := by
  unfold cmt; abel
private lemma cjac (S T U : Module.End K J) : cmt S (cmt T U) = cmt (cmt S T) U + cmt T (cmt S U) := by
  unfold cmt; noncomm_ring

private lemma cM (x y : J) : cmt (LinearMap.mul K J x) (LinearMap.mul K J y) ∈ tSp K J :=
  Submodule.subset_span ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩

private lemma tder [IsCommJordan J] (h2 : (2 : K) ≠ 0) {D : Module.End K J} (hD : D ∈ tSp K J) (x y : J) :
    D (x * y) = D x * y + x * D y := by
  induction hD using Submodule.span_induction with
  | mem D h =>
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := h
    exact der (K := K) h2 a b x y
  | zero => simp
  | add S T _ _ h1 h3 => simp only [LinearMap.add_apply, h1, h3, add_mul, mul_add]; abel
  | smul c S _ h => simp only [LinearMap.smul_apply, h, smul_add, smul_mul_assoc, mul_smul_comm]

private lemma tone [IsCommJordan J] (h2 : (2 : K) ≠ 0) {D : Module.End K J} (hD : D ∈ tSp K J) : D 1 = 0 := by
  have := tder h2 hD 1 1
  simpa using this

private lemma cDM [IsCommJordan J] (h2 : (2 : K) ≠ 0) {D : Module.End K J} (hD : D ∈ tSp K J) (x : J) :
    cmt D (LinearMap.mul K J x) = LinearMap.mul K J (D x) := by
  ext y
  change D (x * y) - x * D y = D x * y
  rw [tder h2 hD]; abel

private lemma cDt [IsCommJordan J] (h2 : (2 : K) ≠ 0) {D E : Module.End K J} (hD : D ∈ tSp K J)
    (hE : E ∈ tSp K J) : cmt D E ∈ tSp K J := by
  induction hE using Submodule.span_induction with
  | mem E h =>
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := h
    change cmt D (cmt (LinearMap.mul K J a) (LinearMap.mul K J b)) ∈ _
    rw [cjac, cDM h2 hD, cDM h2 hD]
    exact add_mem (cM _ _) (cM _ _)
  | zero => simp [cmt]
  | add S T _ _ h1 h3 => rw [caddr]; exact add_mem h1 h3
  | smul c S _ h => rw [csmr]; exact Submodule.smul_mem _ _ h

private lemma gcases {T : Module.End K J} (h : T ∈ gSp K J) : ∃ D ∈ tSp K J, ∃ x, T = D + LinearMap.mul K J x := by
  obtain ⟨D, hD, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
  exact ⟨D, hD, x, rfl⟩

private lemma gof {D : Module.End K J} (hD : D ∈ tSp K J) (x : J) : D + LinearMap.mul K J x ∈ gSp K J :=
  Submodule.add_mem_sup hD ⟨x, rfl⟩

private lemma barof [IsCommJordan J] (h2 : (2 : K) ≠ 0) {D : Module.End K J} (hD : D ∈ tSp K J) (x : J) :
    bar (D + LinearMap.mul K J x) = D - LinearMap.mul K J x := by
  have : (D + LinearMap.mul K J x) 1 = x := by simp [tone h2 hD]
  unfold bar
  rw [this, two_smul]; abel

private lemma cexp [IsCommJordan J] (h2 : (2 : K) ≠ 0) {D E : Module.End K J} (hD : D ∈ tSp K J)
    (hE : E ∈ tSp K J) (x y : J) :
    cmt (D + LinearMap.mul K J x) (E + LinearMap.mul K J y) = (cmt D E + cmt (LinearMap.mul K J x) (LinearMap.mul K J y)) + LinearMap.mul K J (D y - E x) := by
  rw [cadd, caddr, caddr, cDM h2 hD, cskew (LinearMap.mul K J x) E, cDM h2 hE, map_sub]; abel

private lemma barc [IsCommJordan J] (h2 : (2 : K) ≠ 0) {S T : Module.End K J} (hS : S ∈ gSp K J)
    (hT : T ∈ gSp K J) : bar (cmt S T) = cmt (bar S) (bar T) := by
  obtain ⟨D, hD, x, rfl⟩ := gcases hS
  obtain ⟨E, hE, y, rfl⟩ := gcases hT
  rw [cexp h2 hD hE, barof h2 hD, barof h2 hE, barof h2 (add_mem (cDt h2 hD hE) (cM x y)),
    sub_eq_add_neg D, sub_eq_add_neg E, ← map_neg, ← map_neg, cexp h2 hD hE, map_neg, map_neg]
  simp only [map_neg, map_sub]
  have : cmt (-(LinearMap.mul K J x)) (-(LinearMap.mul K J y)) = cmt (LinearMap.mul K J x) (LinearMap.mul K J y) := by unfold cmt; noncomm_ring
  rw [this]; abel

private lemma vdec (a b : J) : (vOp a b : Module.End K J) = cmt (LinearMap.mul K J a) (LinearMap.mul K J b) + LinearMap.mul K J (a * b) := by
  unfold vOp; abel

private lemma vmem (a b : J) : (vOp a b : Module.End K J) ∈ gSp K J := by
  rw [vdec]; exact gof (cM a b) _

private lemma barv [IsCommJordan J] (h2 : (2 : K) ≠ 0) (a b : J) :
    bar (vOp a b : Module.End K J) = - vOp b a := by
  rw [vdec, vdec, barof h2 (cM a b), cskew (LinearMap.mul K J b), mul_comm b a]; abel

private lemma vsymm (a b c : J) : (vOp a b : Module.End K J) c = (vOp c b : Module.End K J) a := by
  change a * b * c + (a * (b * c) - b * (a * c)) = c * b * a + (c * (b * a) - b * (c * a))
  rw [mul_comm c a, mul_comm (a * b) c, mul_comm a b, mul_comm c b, mul_comm (b * c) a]; abel

private lemma jcyc [IsCommJordan J] (h2 : (2 : K) ≠ 0) (x a b : J) :
    cmt (LinearMap.mul K J x) (LinearMap.mul K J (a * b)) = cmt (LinearMap.mul K J (x * a)) (LinearMap.mul K J b) - cmt (LinearMap.mul K J a) (LinearMap.mul K J (x * b)) := by
  ext d
  have h := jj (K := K) h2 x a b d
  change x * ((a * b) * d) - (a * b) * (x * d) =
    (x * a) * (b * d) - b * ((x * a) * d) - (a * ((x * b) * d) - (x * b) * (a * d))
  rw [mul_comm b x] at h
  rw [← sub_eq_zero] at h ⊢
  rw [← h]; abel

private lemma vadd (a a' b : J) : (vOp (a + a') b : Module.End K J) = vOp a b + vOp a' b := by
  unfold vOp cmt; rw [add_mul, map_add, map_add]; noncomm_ring
private lemma vaddr (a b b' : J) : (vOp a (b + b') : Module.End K J) = vOp a b + vOp a b' := by
  unfold vOp cmt; rw [mul_add, map_add, map_add]; noncomm_ring
private lemma vsm (c : K) (a b : J) : (vOp (c • a) b : Module.End K J) = c • vOp a b := by
  unfold vOp; rw [smul_mul_assoc, map_smul, map_smul, csm, smul_add]
private lemma vsmr (c : K) (a b : J) : (vOp a (c • b) : Module.End K J) = c • vOp a b := by
  unfold vOp; rw [mul_smul_comm, map_smul, map_smul, csmr, smul_add]
private lemma vsub (a a' b : J) : (vOp (a - a') b : Module.End K J) = vOp a b - vOp a' b := by
  rw [eq_sub_iff_add_eq, ← vadd, sub_add_cancel]
private lemma vsubr (a b b' : J) : (vOp a (b - b') : Module.End K J) = vOp a b - vOp a b' := by
  rw [eq_sub_iff_add_eq, ← vaddr, sub_add_cancel]

private lemma cv [IsCommJordan J] (h2 : (2 : K) ≠ 0) {T : Module.End K J} (hT : T ∈ gSp K J) (a b : J) :
    cmt T (vOp a b) = vOp (T a) b + vOp a (bar T b) := by
  obtain ⟨D, hD, x, rfl⟩ := gcases hT
  rw [barof h2 hD]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.mul_apply']
  rw [vadd, vsubr, cadd]
  simp only [vdec]
  rw [caddr, caddr, cjac, cDM h2 hD, cDM h2 hD, cDM h2 hD, tder h2 hD, map_add, jcyc h2 x a b,
    cskew (LinearMap.mul K J x) (cmt _ _), cDM h2 (cM a b)]
  have : (cmt (LinearMap.mul K J a) (LinearMap.mul K J b)) x = a * (b * x) - b * (a * x) := rfl
  rw [this, map_sub, mul_comm b x, mul_comm a x, mul_comm b (x * a)]
  abel

private lemma baradd (S T : Module.End K J) : bar (S + T) = bar S + bar T := by
  unfold bar; rw [LinearMap.add_apply, map_add, smul_add]; abel
private lemma barsm (c : K) (S : Module.End K J) : bar (c • S) = c • bar S := by
  unfold bar; rw [LinearMap.smul_apply, map_smul, smul_sub, smul_comm]
private lemma barneg (S : Module.End K J) : bar (-S) = - bar S := by
  rw [← neg_one_smul K, barsm, neg_one_smul]
private lemma barsub (S T : Module.End K J) : bar (S - T) = bar S - bar T := by
  rw [sub_eq_add_neg, baradd, barneg, sub_eq_add_neg]

private lemma cmem [IsCommJordan J] (h2 : (2 : K) ≠ 0) {S T : Module.End K J} (hS : S ∈ gSp K J)
    (hT : T ∈ gSp K J) : cmt S T ∈ gSp K J := by
  obtain ⟨D, hD, x, rfl⟩ := gcases hS
  obtain ⟨E, hE, y, rfl⟩ := gcases hT
  rw [cexp h2 hD hE]
  exact gof (add_mem (cDt h2 hD hE) (cM x y)) _

private lemma cap (S T : Module.End K J) (x : J) : cmt S T x = S (T x) - T (S x) := rfl

private lemma jacobi [IsCommJordan J] (h2 : (2 : K) ≠ 0) (a1 a2 a3 b1 b2 b3 : J) (T1 T2 T3 : Module.End K J)
    (h1 : T1 ∈ gSp K J) (h3 : T2 ∈ gSp K J) (h4 : T3 ∈ gSp K J) :
    tkkBr (tkkBr (a1, T1, b1) (a2, T2, b2)) (a3, T3, b3) + tkkBr (tkkBr (a2, T2, b2) (a3, T3, b3)) (a1, T1, b1)
      + tkkBr (tkkBr (a3, T3, b3) (a1, T1, b1)) (a2, T2, b2) = 0 := by
  have cs : ∀ S T U : Module.End K J, cmt (S - T) U = cmt S U - cmt T U := by
    intro S T U; unfold cmt; noncomm_ring
  have vc : ∀ (a b : J) {T : Module.End K J}, T ∈ gSp K J →
      cmt (vOp a b) T = -(vOp (T a) b + vOp a (bar T b)) := by
    intro a b T hT; rw [cskew, cv h2 hT]
  ext1
  · simp only [tkkBr, Prod.fst_add, Prod.fst_zero, LinearMap.add_apply, LinearMap.sub_apply, cap, map_sub]
    rw [vsymm (K := K) a1 b2 a3, vsymm (K := K) a2 b1 a3, vsymm (K := K) a2 b3 a1]
    abel
  ext1
  · simp only [tkkBr, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    simp only [cadd, cs, vc _ _ h1, vc _ _ h3, vc _ _ h4, vsub, vsubr]
    have hj : cmt (cmt T1 T2) T3 + cmt (cmt T2 T3) T1 + cmt (cmt T3 T1) T2 = 0 := by unfold cmt; noncomm_ring
    rw [← hj]; abel
  · simp only [tkkBr, Prod.snd_add, Prod.snd_zero, baradd, barsub, barv h2, barc h2 h1 h3, barc h2 h3 h4,
      barc h2 h4 h1, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, cap, map_sub]
    rw [vsymm (K := K) b2 a1 b3, vsymm (K := K) b1 a2 b3, vsymm (K := K) b3 a2 b1, vsymm (K := K) b2 a3 b1]
    abel

private lemma gspan (h2 : (2 : K) ≠ 0) :
    gSp K J = Submodule.span K {T | ∃ a b : J, T = vOp a b} := by
  apply le_antisymm
  · have hp : ∀ x : J, LinearMap.mul K J x ∈ Submodule.span K {T | ∃ a b : J, T = (vOp a b : Module.End K J)} := by
      intro x
      refine Submodule.subset_span ⟨x, 1, ?_⟩
      unfold vOp cmt
      have : LinearMap.mul K J (1 : J) = 1 := by ext; simp
      rw [this]; simp
    refine sup_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      have : cmt (LinearMap.mul K J a) (LinearMap.mul K J b) = vOp a b - LinearMap.mul K J (a * b) := by unfold vOp; abel
      change cmt (LinearMap.mul K J a) (LinearMap.mul K J b) ∈ _
      rw [this]
      exact sub_mem (Submodule.subset_span ⟨a, b, rfl⟩) (hp _)
    · rintro _ ⟨x, rfl⟩; exact hp x
  · rw [Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩; exact vmem a b

end JordanTKK

open OMA.S_mo_391903_c2 JordanTKK in
theorem OMA.solution : type_of% @OMA.S_mo_391903_c2.main := by
  intro K J _ _ _ _ _ _ h2
  refine ⟨fun D hD => tder h2 hD, fun S hS T hT => cDt h2 hS hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gspan h2⟩
  · rintro S hS _ ⟨x, rfl⟩; exact ⟨S x, (cDM h2 hS x).symm⟩
  · rintro S hS T hT; exact Submodule.subset_span ⟨S, hS, T, hT, rfl⟩
  · rw [Submodule.eq_bot_iff]
    rintro _ ⟨hD, ⟨x, rfl⟩⟩
    have := tone h2 hD
    have hx : x = 0 := by simpa using this
    rw [hx, map_zero]
  · intro T hT
    refine ⟨fun h => tone h2 h, fun h => ?_⟩
    obtain ⟨D, hD, x, rfl⟩ := gcases hT
    have hx : x = 0 := by simpa [tone h2 hD] using h
    rw [hx, map_zero, add_zero]; exact hD
  · rintro ⟨a, S, b⟩ ⟨-, hS, -⟩ ⟨a', T, b'⟩ ⟨-, hT, -⟩
    exact ⟨trivial, sub_mem (add_mem (cmem h2 hS hT) (vmem _ _)) (vmem _ _), trivial⟩
  · rintro c ⟨a, S, b⟩ ⟨a', T, b'⟩ ⟨a'', U, b''⟩
    refine ⟨?_, ?_, ?_⟩
    · ext1
      · simp only [tkkBr, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, LinearMap.add_apply,
          LinearMap.smul_apply, map_add, map_smul, smul_sub]; abel
      ext1
      · simp only [tkkBr, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, cadd, csm, vadd, vsm,
          vaddr, vsmr, smul_add, smul_sub]; abel
      · simp only [tkkBr, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, baradd, barsm, LinearMap.add_apply,
          LinearMap.smul_apply, map_add, map_smul, smul_sub]; abel
    · simp [tkkBr, cmt]
    · ext1
      · simp [tkkBr]
      ext1
      · simp only [tkkBr, Prod.snd_neg, Prod.fst_neg]; rw [cskew S T]; abel
      · simp [tkkBr]
  · rintro ⟨a1, T1, b1⟩ ⟨-, h1, -⟩ ⟨a3, T2, b2⟩ ⟨-, h3, -⟩ ⟨a5, T3, b3⟩ ⟨-, h4, -⟩
    exact jacobi h2 _ _ _ _ _ _ _ _ _ h1 h3 h4
  · intro a b
    simp [tkkBr, cmt, bar]
    unfold vOp cmt; simp

import OMAStatements.S_mo_371724
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_371724.Pf

universe u

theorem dl_apply {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]
    (a : B) (q : Module.Dual K B) (x : B) : dualLeftAct a q x = q (x * a) := rfl

theorem dr_apply {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]
    (q : Module.Dual K B) (a : B) (x : B) : dualRightAct q a x = q (a * x) := rfl

theorem te_eq {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]
    (u v : TrivExt K B) (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v := by
  cases u; cases v; simp only at h1 h2; subst h1; subst h2; rfl

theorem part1 (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B] :
      (∀ u v w : TrivExt K B,
        trivExtMul (trivExtMul u v) w = trivExtMul u (trivExtMul v w)) ∧
      (∀ u : TrivExt K B, trivExtMul ⟨1, 0⟩ u = u ∧ trivExtMul u ⟨1, 0⟩ = u) ∧
      (∀ q q' : Module.Dual K B, trivExtMul ⟨0, q⟩ ⟨0, q'⟩ = ⟨0, 0⟩) := by
  refine ⟨fun u v w => ?_, fun u => ⟨?_, ?_⟩, fun q q' => ?_⟩
  · apply te_eq
    · simp only [trivExtMul, mul_assoc]
    · apply LinearMap.ext
      intro x
      simp only [trivExtMul, LinearMap.add_apply, dl_apply, dr_apply, mul_assoc]
      abel
  · apply te_eq
    · simp only [trivExtMul, one_mul]
    · apply LinearMap.ext
      intro x
      simp [trivExtMul, dl_apply, dr_apply]
  · apply te_eq
    · simp only [trivExtMul, mul_one]
    · apply LinearMap.ext
      intro x
      simp [trivExtMul, dl_apply, dr_apply]
  · apply te_eq
    · simp only [trivExtMul, mul_zero]
    · apply LinearMap.ext
      intro x
      simp [trivExtMul, dl_apply, dr_apply]

theorem trace_mul {K : Type u} [Field K] {B : Type u} [Ring B] [Algebra K B]
    (u v : TrivExt K B) : trivExtTrace (trivExtMul u v) = v.snd u.fst + u.snd v.fst := by
  simp [trivExtTrace, trivExtMul, dl_apply, dr_apply]

theorem part2 (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B] :
      (∀ u v : TrivExt K B,
        trivExtTrace (trivExtMul u v) = trivExtTrace (trivExtMul v u)) ∧
      (∀ u : TrivExt K B,
        (∀ v : TrivExt K B, trivExtTrace (trivExtMul u v) = 0) → u = ⟨0, 0⟩) := by
  refine ⟨fun u v => ?_, fun u hu => ?_⟩
  · rw [trace_mul, trace_mul, add_comm]
  · have h1 : u.fst = 0 := by
      rw [← Module.forall_dual_apply_eq_zero_iff K]
      intro φ
      have := hu ⟨0, φ⟩
      rw [trace_mul] at this
      simpa using this
    have h2 : u.snd = 0 := by
      apply LinearMap.ext
      intro x
      have := hu ⟨x, 0⟩
      rw [trace_mul] at this
      simpa using this
    exact te_eq _ _ h1 h2

theorem part3 (K : Type u) [Field K] :
      ∃ (f : DualNumbers K → TrivExt K K) (g : TrivExt K K → DualNumbers K),
        IsDualNumTrivExtIso K f g := by
  refine ⟨fun x => ⟨x.a0, x.a1 • LinearMap.id⟩, fun y => ⟨y.fst, y.snd 1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    cases x
    simp
  · intro y
    apply te_eq
    · rfl
    · apply LinearMap.ext
      intro t
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  · intro x y
    apply te_eq
    · rfl
    · apply LinearMap.ext
      intro t
      simp only [dualNumMul, trivExtMul, LinearMap.add_apply, dl_apply, dr_apply,
        LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      ring
  · intro c x
    apply te_eq
    · rfl
    · simp only [smul_smul]
  · intro x y
    apply te_eq
    · rfl
    · simp only [add_smul]

theorem no_equiv (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B]
    (f : TruncPoly3 K → TrivExt K B) (g : TrivExt K B → TruncPoly3 K) :
    ¬ IsTruncPoly3LinearEquiv f g := by
  rintro ⟨hgf, hfg, hadd, hsmul⟩
  let L : (Fin 3 → K) →ₗ[K] B × Module.Dual K B :=
    { toFun := fun v => ((f ⟨v 0, v 1, v 2⟩).fst, (f ⟨v 0, v 1, v 2⟩).snd)
      map_add' := fun v w => by
        have := hadd ⟨v 0, v 1, v 2⟩ ⟨w 0, w 1, w 2⟩
        simp only [Pi.add_apply]
        rw [this]
        rfl
      map_smul' := fun c v => by
        have := hsmul c ⟨v 0, v 1, v 2⟩
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [this]
        rfl }
  have hinj : Function.Injective L := by
    intro v w h
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h
    have h' : f ⟨v 0, v 1, v 2⟩ = f ⟨w 0, w 1, w 2⟩ := te_eq _ _ h.1 h.2
    have h'' := congrArg g h'
    rw [hgf, hgf] at h''
    simp only [TruncPoly3.mk.injEq] at h''
    funext i
    fin_cases i
    · exact h''.1
    · exact h''.2.1
    · exact h''.2.2
  have hsurj : Function.Surjective L := by
    rintro ⟨b, q⟩
    refine ⟨![(g ⟨b, q⟩).a0, (g ⟨b, q⟩).a1, (g ⟨b, q⟩).a2], ?_⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    have : f ⟨(g ⟨b, q⟩).a0, (g ⟨b, q⟩).a1, (g ⟨b, q⟩).a2⟩ = ⟨b, q⟩ := hfg ⟨b, q⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [this]
  let E := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  have : Module.Finite K (B × Module.Dual K B) := Module.Finite.equiv E
  have : Module.Finite K B :=
    Module.Finite.of_surjective (LinearMap.fst K B (Module.Dual K B)) (fun b => ⟨(b, 0), rfl⟩)
  have h1 := E.finrank_eq
  rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at h1
  omega

theorem part4 (K : Type u) [Field K] :
      (∀ u v : TruncPoly3 K, (truncPoly3Mul u v).a2 = (truncPoly3Mul v u).a2) ∧
      (∀ u : TruncPoly3 K, (∀ v : TruncPoly3 K, (truncPoly3Mul u v).a2 = 0) → u = ⟨0, 0, 0⟩) ∧
      (∀ (B : Type u) [Ring B] [Algebra K B]
        (f : TruncPoly3 K → TrivExt K B) (g : TrivExt K B → TruncPoly3 K),
        ¬ IsTruncPoly3LinearEquiv f g) := by
  refine ⟨fun u v => ?_, fun u hu => ?_, fun B _ _ f g => no_equiv K B f g⟩
  · simp only [truncPoly3Mul]
    ring
  · have h0 := hu ⟨0, 0, 1⟩
    have h1 := hu ⟨0, 1, 0⟩
    have h2 := hu ⟨1, 0, 0⟩
    simp only [truncPoly3Mul] at h0 h1 h2
    cases u
    simp only [TruncPoly3.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> simp_all

theorem part5 (r : ℕ) (C : Fin r → Fin r → ℤ) (v : Fin r → ℤ) :
      Even (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) ∧
      (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) ≠ 3 := by
  have h : (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) =
      (∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j) + ∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j := by
    have e : (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) =
        (∑ i : Fin r, ∑ j : Fin r, v i * C i j * v j) +
          ∑ i : Fin r, ∑ j : Fin r, v j * C j i * v i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [e, Finset.sum_comm (f := fun i j => v j * C j i * v i)]
  have hev : Even (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) := ⟨_, h⟩
  refine ⟨hev, fun h3 => ?_⟩
  obtain ⟨k, hk⟩ := hev
  omega

theorem full :
    (∀ (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B],
      (∀ u v w : TrivExt K B,
        trivExtMul (trivExtMul u v) w = trivExtMul u (trivExtMul v w)) ∧
      (∀ u : TrivExt K B, trivExtMul ⟨1, 0⟩ u = u ∧ trivExtMul u ⟨1, 0⟩ = u) ∧
      (∀ q q' : Module.Dual K B, trivExtMul ⟨0, q⟩ ⟨0, q'⟩ = ⟨0, 0⟩)) ∧
    (∀ (K : Type u) [Field K] (B : Type u) [Ring B] [Algebra K B],
      (∀ u v : TrivExt K B,
        trivExtTrace (trivExtMul u v) = trivExtTrace (trivExtMul v u)) ∧
      (∀ u : TrivExt K B,
        (∀ v : TrivExt K B, trivExtTrace (trivExtMul u v) = 0) → u = ⟨0, 0⟩)) ∧
    (∀ (K : Type u) [Field K],
      ∃ (f : DualNumbers K → TrivExt K K) (g : TrivExt K K → DualNumbers K),
        IsDualNumTrivExtIso K f g) ∧
    (∀ (K : Type u) [Field K],
      (∀ u v : TruncPoly3 K, (truncPoly3Mul u v).a2 = (truncPoly3Mul v u).a2) ∧
      (∀ u : TruncPoly3 K, (∀ v : TruncPoly3 K, (truncPoly3Mul u v).a2 = 0) → u = ⟨0, 0, 0⟩) ∧
      (∀ (B : Type u) [Ring B] [Algebra K B]
        (f : TruncPoly3 K → TrivExt K B) (g : TrivExt K B → TruncPoly3 K),
        ¬ IsTruncPoly3LinearEquiv f g)) ∧
    (∀ (r : ℕ) (C : Fin r → Fin r → ℤ) (v : Fin r → ℤ),
      Even (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) ∧
      (∑ i : Fin r, ∑ j : Fin r, v i * (C i j + C j i) * v j) ≠ 3) :=
  ⟨fun K _ B _ _ => part1 K B, fun K _ B _ _ => part2 K B, fun K _ => part3 K,
    fun K _ => part4 K, part5⟩

end OMA.S_mo_371724.Pf

theorem OMA.solution : type_of% @OMA.S_mo_371724.main := OMA.S_mo_371724.Pf.full

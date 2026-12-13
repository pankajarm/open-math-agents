import OMAStatements.S_mo_35309
import Mathlib
-- Credit: @pankajarm

namespace OMA.X35309

open OMA.S_mo_35309

/-- Turn an action into a family of additive endomorphisms. -/
def toEnd {X M : Type} [AddCommGroup M] (smul : X → M → M)
    (hadd : ∀ (x : X) (m1 m2 : M), smul x (m1 + m2) = smul x m1 + smul x m2) (x : X) :
    AddMonoid.End M :=
  AddMonoidHom.mk' (smul x) (hadd x)

theorem toEnd_apply {X M : Type} [AddCommGroup M] (smul : X → M → M)
    (hadd : ∀ (x : X) (m1 m2 : M), smul x (m1 + m2) = smul x m1 + smul x m2) (x : X) (m : M) :
    toEnd smul hadd x m = smul x m := rfl

theorem toEnd_ringHom {X M : Type} [Ring X] [AddCommGroup M] (smul : X → M → M)
    (h : IsModuleAction smul) : IsRingHom (toEnd smul h.2.2.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · ext m; exact h1 m
  · intro x y; ext m; exact h3 x y m
  · intro x y; ext m; exact h2 x y m

theorem action_of_ringHom {X M : Type} [Ring X] [AddCommGroup M] (u : X → AddMonoid.End M)
    (hu : IsRingHom u) : IsModuleAction (fun x m => u x m) := by
  obtain ⟨h1, h2, h3⟩ := hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m; beta_reduce; rw [h1]; rfl
  · intro r s m; beta_reduce; rw [h3]; rfl
  · intro r s m; beta_reduce; rw [h2]; rfl
  · intro r m1 m2; exact (u r).map_add m1 m2

theorem ringHom_comp {X Y Z : Type} [Ring X] [Ring Y] [Ring Z] (f : X → Y) (g : Y →+* Z)
    (hf : IsRingHom f) : IsRingHom (fun x => g (f x)) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · simp [h1]
  · intro x y; simp [h2]
  · intro x y; simp [h3]

section Push

variable {R A B P : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing P]
  {ιA : R → A} {ιB : R → B} {inA : A → P} {inB : B → P}

/-- Uniqueness of maps out of the pushout. -/
theorem push_uniq (hP : IsRingPushout ιA ιB inA inB) (E : Type) [Ring E] (u₁ u₂ : P → E)
    (h₁ : IsRingHom u₁) (h₂ : IsRingHom u₂) (eA : ∀ a, u₁ (inA a) = u₂ (inA a))
    (eB : ∀ b, u₁ (inB b) = u₂ (inB b)) : ∀ p, u₁ p = u₂ p := by
  obtain ⟨-, -, hA, hB, hR, hU⟩ := hP
  have fA := ringHom_comp inA (RingHom.id P) hA
  have fB := ringHom_comp inB (RingHom.id P) hB
  obtain ⟨u, -, hu⟩ := hU E (fun a => u₂ (inA a)) (fun b => u₂ (inB b))
    (by
      obtain ⟨a1, a2, a3⟩ := h₂
      obtain ⟨b1, b2, b3⟩ := hA
      exact ⟨by beta_reduce; rw [b1, a1], fun x y => by beta_reduce; rw [b2, a2],
        fun x y => by beta_reduce; rw [b3, a3]⟩)
    (by
      obtain ⟨a1, a2, a3⟩ := h₂
      obtain ⟨b1, b2, b3⟩ := hB
      exact ⟨by beta_reduce; rw [b1, a1], fun x y => by beta_reduce; rw [b2, a2],
        fun x y => by beta_reduce; rw [b3, a3]⟩)
    (fun r => by rw [hR])
    (fun a b => by rw [← h₂.2.2, ← h₂.2.2, mul_comm])
  intro p
  rw [hu u₁ h₁ eA eB p, hu u₂ h₂ (fun _ => rfl) (fun _ => rfl) p]

theorem part1a (hP : IsRingPushout ιA ιB inA inB) (M : Type) [AddCommGroup M]
    (smulA : A → M → M) (smulB : B → M → M)
    (hA : IsModuleAction smulA) (hB : IsModuleAction smulB)
    (hR : ∀ r m, smulA (ιA r) m = smulB (ιB r) m)
    (hC : ∀ a b m, smulA a (smulB b m) = smulB b (smulA a m)) :
    ∃ smulP : P → M → M,
      (IsModuleAction smulP ∧
        (∀ a m, smulP (inA a) m = smulA a m) ∧
        (∀ b m, smulP (inB b) m = smulB b m)) ∧
      (∀ smulP' : P → M → M, IsModuleAction smulP' →
        (∀ a m, smulP' (inA a) m = smulA a m) →
        (∀ b m, smulP' (inB b) m = smulB b m) →
        ∀ p m, smulP' p m = smulP p m) := by
  obtain ⟨u, ⟨hu, huA, huB⟩, -⟩ := hP.2.2.2.2.2 (AddMonoid.End M)
    (toEnd smulA hA.2.2.2) (toEnd smulB hB.2.2.2) (toEnd_ringHom smulA hA)
    (toEnd_ringHom smulB hB) (fun r => by ext m; exact hR r m)
    (fun a b => by ext m; exact hC a b m)
  refine ⟨fun p m => u p m, ⟨action_of_ringHom u hu, fun a m => by beta_reduce; rw [huA]; rfl,
    fun b m => by beta_reduce; rw [huB]; rfl⟩, ?_⟩
  intro smulP' h' eA eB p m
  have := push_uniq hP (AddMonoid.End M) (toEnd smulP' h'.2.2.2) u (toEnd_ringHom smulP' h') hu
    (fun a => by ext m; rw [huA]; exact eA a m) (fun b => by ext m; rw [huB]; exact eB b m) p
  exact congrArg (fun f : AddMonoid.End M => f m) this

theorem part1b (hP : IsRingPushout ιA ιB inA inB) (M : Type) [AddCommGroup M]
    (smulP : P → M → M) (h : IsModuleAction smulP) :
    IsModuleAction (fun a m => smulP (inA a) m) ∧
      IsModuleAction (fun b m => smulP (inB b) m) ∧
      (∀ r m, smulP (inA (ιA r)) m = smulP (inB (ιB r)) m) ∧
      (∀ a b m, smulP (inA a) (smulP (inB b) m) = smulP (inB b) (smulP (inA a) m)) := by
  obtain ⟨-, -, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hR, -⟩ := hP
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro m; simp only; rw [a1, h1]
  · intro r s m; simp only; rw [a3, h2]
  · intro r s m; simp only; rw [a2, h3]
  · intro r m1 m2; exact h4 _ m1 m2
  · intro m; simp only; rw [b1, h1]
  · intro r s m; simp only; rw [b3, h2]
  · intro r s m; simp only; rw [b2, h3]
  · intro r m1 m2; exact h4 _ m1 m2
  · intro r m; rw [hR]
  · intro a b m; rw [← h2, ← h2, mul_comm]

theorem part2 (hP : IsRingPushout ιA ιB inA inB) (M N : Type) [AddCommGroup M] [AddCommGroup N]
    (smulPM : P → M → M) (smulPN : P → N → N) (f : M → N)
    (hM : IsModuleAction smulPM) (hN : IsModuleAction smulPN) :
    (IsLinearMap smulPM smulPN f ↔
      IsLinearMap (fun a m => smulPM (inA a) m) (fun a n => smulPN (inA a) n) f ∧
      IsLinearMap (fun b m => smulPM (inB b) m) (fun b n => smulPN (inB b) n) f) := by
  constructor
  · rintro ⟨hf, hl⟩
    exact ⟨⟨hf, fun a m => hl _ m⟩, ⟨hf, fun b m => hl _ m⟩⟩
  rintro ⟨⟨hf, lA⟩, ⟨-, lB⟩⟩
  refine ⟨hf, ?_⟩
  let fh : M →+ N := AddMonoidHom.mk' f hf
  let S : Subring (AddMonoid.End M × AddMonoid.End N) :=
    { carrier := {x | ∀ m, f (x.1 m) = x.2 (f m)}
      mul_mem' := by
        intro x y hx hy m
        show f (x.1 (y.1 m)) = x.2 (y.2 (f m))
        rw [hx, hy]
      one_mem' := by intro m; rfl
      add_mem' := by
        intro x y hx hy m
        show f (x.1 m + y.1 m) = x.2 (f m) + y.2 (f m)
        rw [hf, hx, hy]
      zero_mem' := by
        intro m
        show f 0 = 0
        exact fh.map_zero
      neg_mem' := by
        intro x hx m
        show f (-(x.1 m)) = -(x.2 (f m))
        rw [← hx]; exact fh.map_neg _ }
  let uM := toEnd smulPM hM.2.2.2
  let uN := toEnd smulPN hN.2.2.2
  have huM := toEnd_ringHom smulPM hM
  have huN := toEnd_ringHom smulPN hN
  have hiA := hP.2.2.1
  have hiB := hP.2.2.2.1
  have hR := hP.2.2.2.2.1
  have hU := hP.2.2.2.2.2
  let gA : A → S := fun a => ⟨(uM (inA a), uN (inA a)), fun m => lA a m⟩
  let gB : B → S := fun b => ⟨(uM (inB b), uN (inB b)), fun m => lB b m⟩
  have rhs : ∀ (X : Type) [CommRing X] (x : X → P) (hx : IsRingHom x)
      (hxm : ∀ a m, f (smulPM (x a) m) = smulPN (x a) (f m)),
      IsRingHom (fun a => (⟨(uM (x a), uN (x a)), fun m => hxm a m⟩ : S)) := by
    intro X _ x hx hxm
    obtain ⟨x1, x2, x3⟩ := hx
    obtain ⟨m1, m2, m3⟩ := huM
    obtain ⟨n1, n2, n3⟩ := huN
    refine ⟨?_, ?_, ?_⟩
    · apply Subtype.ext; simp only [x1]; exact Prod.ext m1 n1
    · intro a a'; apply Subtype.ext; simp only [x2]; exact Prod.ext (m2 _ _) (n2 _ _)
    · intro a a'; apply Subtype.ext; simp only [x3]; exact Prod.ext (m3 _ _) (n3 _ _)
  obtain ⟨u, ⟨hu, huA, huB⟩, -⟩ := hU S gA gB (rhs A inA hiA lA) (rhs B inB hiB lB)
    (fun r => by apply Subtype.ext; simp only [gA, gB, hR])
    (fun a b => by
      apply Subtype.ext
      show (uM (inA a) * uM (inB b), uN (inA a) * uN (inB b)) =
        (uM (inB b) * uM (inA a), uN (inB b) * uN (inA a))
      rw [← huM.2.2, ← huM.2.2, ← huN.2.2, ← huN.2.2, mul_comm])
  have hfst := ringHom_comp u ((RingHom.fst _ _).comp S.subtype) hu
  have hsnd := ringHom_comp u ((RingHom.snd _ _).comp S.subtype) hu
  have eM := push_uniq hP (AddMonoid.End M) _ _ hfst huM
    (fun a => by simp only [RingHom.coe_comp, Function.comp_apply, huA]; rfl)
    (fun b => by simp only [RingHom.coe_comp, Function.comp_apply, huB]; rfl)
  have eN := push_uniq hP (AddMonoid.End N) _ _ hsnd huN
    (fun a => by simp only [RingHom.coe_comp, Function.comp_apply, huA]; rfl)
    (fun b => by simp only [RingHom.coe_comp, Function.comp_apply, huB]; rfl)
  intro p m
  have k := (u p).2 m
  have e1 := congrArg (fun g : AddMonoid.End M => g m) (eM p)
  have e2 := congrArg (fun g : AddMonoid.End N => g (f m)) (eN p)
  simp only [RingHom.coe_comp, Function.comp_apply, Subring.coe_subtype, RingHom.coe_fst,
    RingHom.coe_snd] at e1 e2
  rw [e1, e2] at k
  exact k

end Push

section Tens

variable {R M N T : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
  {smulM : R → M → M} {smulN : R → N → N} {tmul : M → N → T}

theorem tensor_ext (hT : IsRTensorProduct smulM smulN tmul) {K : Type} [AddCommGroup K]
    (h1 h2 : T → K) (a1 : IsAddHom h1) (a2 : IsAddHom h2)
    (e : ∀ m n, h1 (tmul m n) = h2 (tmul m n)) : ∀ t, h1 t = h2 t := by
  obtain ⟨⟨b1, b2, b3⟩, hU⟩ := hT
  obtain ⟨h, -, hu⟩ := hU K (fun m n => h1 (tmul m n))
    ⟨fun m1 m2 n => by simp only; rw [b1, a1], fun m n1 n2 => by simp only; rw [b2, a1],
      fun r m n => by simp only; rw [b3]⟩
  intro t
  rw [hu h1 a1 (fun _ _ => rfl) t, hu h2 a2 (fun m n => (e m n).symm) t]

theorem tensor_lift (hT : IsRTensorProduct smulM smulN tmul) {K : Type} [AddCommGroup K]
    (φ : M → N → K) (hφ : IsRBilinear smulM smulN φ) :
    ∃ h : T → K, IsAddHom h ∧ ∀ m n, h (tmul m n) = φ m n := by
  obtain ⟨h, ⟨ha, hb⟩, -⟩ := hT.2 K φ hφ
  exact ⟨h, ha, hb⟩

theorem tmul_zero_left (hT : IsRTensorProduct smulM smulN tmul) (n : N) : tmul 0 n = 0 :=
  (AddMonoidHom.mk' (fun m => tmul m n) (fun a b => hT.1.1 a b n)).map_zero

theorem tmul_zero_right (hT : IsRTensorProduct smulM smulN tmul) (m : M) : tmul m 0 = 0 :=
  (AddMonoidHom.mk' (fun n => tmul m n) (fun a b => hT.1.2.1 m a b)).map_zero

theorem tmul_neg_left (hT : IsRTensorProduct smulM smulN tmul) (m : M) (n : N) :
    tmul (-m) n = -tmul m n :=
  (AddMonoidHom.mk' (fun m => tmul m n) (fun a b => hT.1.1 a b n)).map_neg m

theorem tmul_neg_right (hT : IsRTensorProduct smulM smulN tmul) (m : M) (n : N) :
    tmul m (-n) = -tmul m n :=
  (AddMonoidHom.mk' (fun n => tmul m n) (fun a b => hT.1.2.1 m a b)).map_neg n

theorem add_comp {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : Y → Z) (g : X → Y) (hf : IsAddHom f) (hg : IsAddHom g) : IsAddHom (fun x => f (g x)) := by
  intro x y; simp only; rw [hg, hf]

theorem addHom_map_zero {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X → Y)
    (hf : IsAddHom f) : f 0 = 0 := (AddMonoidHom.mk' f hf).map_zero

end Tens

section Main3

variable {R A B P : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing P]
  {ιA : R → A} {ιB : R → B} {inA : A → P} {inB : B → P}

theorem part34 (hP : IsRingPushout ιA ιB inA inB)
    (M N T : Type) [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
    (smulA : A → M → M) (smulB : B → N → N) (tmul : M → N → T)
    (hA : IsModuleAction smulA) (hB : IsModuleAction smulB)
    (hT : IsRTensorProduct (fun r m => smulA (ιA r) m) (fun r n => smulB (ιB r) n) tmul) :
    ∃ smulPT : P → T → T,
      (IsModuleAction smulPT ∧
        (∀ a m n, smulPT (inA a) (tmul m n) = tmul (smulA a m) n) ∧
        (∀ b m n, smulPT (inB b) (tmul m n) = tmul m (smulB b n))) ∧
      (∀ smulPT' : P → T → T, IsModuleAction smulPT' →
        (∀ a m n, smulPT' (inA a) (tmul m n) = tmul (smulA a m) n) →
        (∀ b m n, smulPT' (inB b) (tmul m n) = tmul m (smulB b n)) →
        ∀ p t, smulPT' p t = smulPT p t) ∧
      (∀ (K : Type) [AddCommGroup K] (smulPK : P → K → K),
        IsModuleAction smulPK →
        (∀ h : T → K, IsLinearMap smulPT smulPK h →
          (∀ m, IsLinearMap smulB (fun b k => smulPK (inB b) k) (fun n => h (tmul m n))) ∧
          (∀ m1 m2 n, h (tmul (m1 + m2) n) = h (tmul m1 n) + h (tmul m2 n)) ∧
          (∀ a m n, h (tmul (smulA a m) n) = smulPK (inA a) (h (tmul m n)))) ∧
        (∀ ψ : M → N → K,
          (∀ m, IsLinearMap smulB (fun b k => smulPK (inB b) k) (ψ m)) →
          (∀ m1 m2 n, ψ (m1 + m2) n = ψ m1 n + ψ m2 n) →
          (∀ a m n, ψ (smulA a m) n = smulPK (inA a) (ψ m n)) →
          ∃ h : T → K,
            (IsLinearMap smulPT smulPK h ∧ ∀ m n, h (tmul m n) = ψ m n) ∧
            (∀ h' : T → K, IsLinearMap smulPT smulPK h' →
              (∀ m n, h' (tmul m n) = ψ m n) → ∀ t, h' t = h t))) ∧
      (∀ (dM εM : M → M) (dN εN : N → N),
        IsDGModule smulA dM εM → IsDGModule smulB dN εN →
        ∃ (dT εT : T → T),
          IsDGModule smulPT dT εT ∧
          (∀ m n, dT (tmul m n) = tmul (dM m) n + tmul (εM m) (dN n)) ∧
          (∀ m n, εT (tmul m n) = tmul (εM m) (εN n)) ∧
          (∀ dT' εT' : T → T,
            IsAddHom dT' → IsAddHom εT' →
            (∀ m n, dT' (tmul m n) = tmul (dM m) n + tmul (εM m) (dN n)) →
            (∀ m n, εT' (tmul m n) = tmul (εM m) (εN n)) →
            (∀ t, dT' t = dT t) ∧ (∀ t, εT' t = εT t))) := by
  have t1 := hT.1.1
  have t2 := hT.1.2.1
  have t3 := hT.1.2.2
  obtain ⟨hA1, hA2, hA3, hA4⟩ := hA
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hB
  have hRP : ∀ r, inA (ιA r) = inB (ιB r) := hP.2.2.2.2.1
  -- A-action on T
  have exA : ∀ a : A, ∃ h : T → T, IsAddHom h ∧ ∀ m n, h (tmul m n) = tmul (smulA a m) n := by
    intro a
    refine tensor_lift hT (fun m n => tmul (smulA a m) n) ⟨?_, ?_, ?_⟩
    · intro m1 m2 n; (try simp only); rw [hA4, t1]
    · intro m n1 n2; (try simp only); rw [t2]
    · intro r m n; simp only
      (try simp only); rw [← hA2, mul_comm, hA2, t3]
  have exB : ∀ b : B, ∃ h : T → T, IsAddHom h ∧ ∀ m n, h (tmul m n) = tmul m (smulB b n) := by
    intro b
    refine tensor_lift hT (fun m n => tmul m (smulB b n)) ⟨?_, ?_, ?_⟩
    · intro m1 m2 n; (try simp only); rw [t1]
    · intro m n1 n2; (try simp only); rw [hB4, t2]
    · intro r m n; simp only
      (try simp only); rw [t3, ← hB2, mul_comm, hB2]
  choose fA fAa fAt using exA
  choose fB fBa fBt using exB
  have actA : IsModuleAction fA := by
    refine ⟨?_, ?_, ?_, fun a => fAa a⟩
    · exact tensor_ext hT _ id (fAa 1) (fun _ _ => rfl) (fun m n => by (try simp only); rw [fAt, hA1]; rfl)
    · intro r s
      exact tensor_ext hT _ _ (fAa _) (add_comp _ _ (fAa r) (fAa s))
        (fun m n => by (try simp only); rw [fAt, fAt, fAt, hA2])
    · intro r s
      refine tensor_ext hT _ (fun t => fA r t + fA s t) (fAa _)
        (fun x y => by (try simp only); rw [fAa, fAa]; abel) (fun m n => ?_)
      (try simp only); rw [fAt, fAt, fAt, hA3, t1]
  have actB : IsModuleAction fB := by
    refine ⟨?_, ?_, ?_, fun a => fBa a⟩
    · exact tensor_ext hT _ id (fBa 1) (fun _ _ => rfl) (fun m n => by (try simp only); rw [fBt, hB1]; rfl)
    · intro r s
      exact tensor_ext hT _ _ (fBa _) (add_comp _ _ (fBa r) (fBa s))
        (fun m n => by (try simp only); rw [fBt, fBt, fBt, hB2])
    · intro r s
      refine tensor_ext hT _ (fun t => fB r t + fB s t) (fBa _)
        (fun x y => by (try simp only); rw [fBa, fBa]; abel) (fun m n => ?_)
      (try simp only); rw [fBt, fBt, fBt, hB3, t2]
  have agR : ∀ r t, fA (ιA r) t = fB (ιB r) t := by
    intro r
    exact tensor_ext hT _ _ (fAa _) (fBa _) (fun m n => by (try simp only); rw [fAt, fBt, t3])
  have comm : ∀ a b t, fA a (fB b t) = fB b (fA a t) := by
    intro a b
    exact tensor_ext hT _ _ (add_comp _ _ (fAa a) (fBa b)) (add_comp _ _ (fBa b) (fAa a))
      (fun m n => by (try simp only); rw [fBt, fAt, fAt, fBt])
  obtain ⟨smulPT, ⟨hPT, ePA, ePB⟩, uPT⟩ := part1a hP T fA fB actA actB agR comm
  have pA : ∀ a m n, smulPT (inA a) (tmul m n) = tmul (smulA a m) n := by
    intro a m n; (try simp only); rw [ePA, fAt]
  have pB : ∀ b m n, smulPT (inB b) (tmul m n) = tmul m (smulB b n) := by
    intro b m n; (try simp only); rw [ePB, fBt]
  have PTadd : ∀ p, IsAddHom (smulPT p) := fun p => hPT.2.2.2 p
  -- linearity criterion on T
  have linT : ∀ (K : Type) [AddCommGroup K] (smulPK : P → K → K), IsModuleAction smulPK →
      ∀ h : T → K, IsAddHom h →
      (∀ a m n, h (tmul (smulA a m) n) = smulPK (inA a) (h (tmul m n))) →
      (∀ b m n, h (tmul m (smulB b n)) = smulPK (inB b) (h (tmul m n))) →
      IsLinearMap smulPT smulPK h := by
    intro K _ smulPK hK h ha eA eB
    refine (part2 hP T K smulPT smulPK h hPT hK).mpr ⟨⟨ha, fun a t => ?_⟩, ⟨ha, fun b t => ?_⟩⟩
    · exact tensor_ext hT (fun t => h (smulPT (inA a) t)) (fun t => smulPK (inA a) (h t))
        (add_comp _ _ ha (PTadd _)) (add_comp _ _ (hK.2.2.2 _) ha)
        (fun m n => by (try simp only); rw [pA, eA]) t
    · exact tensor_ext hT (fun t => h (smulPT (inB b) t)) (fun t => smulPK (inB b) (h t))
        (add_comp _ _ ha (PTadd _)) (add_comp _ _ (hK.2.2.2 _) ha)
        (fun m n => by (try simp only); rw [pB, eB]) t
  refine ⟨smulPT, ⟨hPT, pA, pB⟩, ?_, ?_, ?_⟩
  · intro smulPT' h' eA eB
    refine uPT smulPT' h' (fun a t => ?_) (fun b t => ?_)
    · exact tensor_ext hT _ _ (h'.2.2.2 _) (fAa a) (fun m n => by (try simp only); rw [eA, fAt]) t
    · exact tensor_ext hT _ _ (h'.2.2.2 _) (fBa b) (fun m n => by (try simp only); rw [eB, fBt]) t
  · intro K _ smulPK hK
    refine ⟨?_, ?_⟩
    · rintro h ⟨ha, hl⟩
      refine ⟨fun m => ⟨fun n1 n2 => by (try simp only); rw [t2, ha], fun b n => ?_⟩,
        fun m1 m2 n => by (try simp only); rw [t1, ha], fun a m n => by (try simp only); rw [← pA, hl]⟩
      (try simp only); rw [← pB, hl]
    · intro ψ hψ hψa hψA
      obtain ⟨h, ha, ht⟩ := tensor_lift hT ψ ⟨hψa, fun m n1 n2 => (hψ m).1 n1 n2,
        fun r m n => by (try simp only); rw [hψA, hRP, (hψ m).2]⟩
      refine ⟨h, ⟨linT K smulPK hK h ha (fun a m n => by (try simp only); rw [ht, ht, hψA])
        (fun b m n => by (try simp only); rw [ht, ht, (hψ m).2]), ht⟩, ?_⟩
      intro h' ⟨ha', _⟩ ht' t
      exact tensor_ext hT h' h ha' ha (fun m n => by (try simp only); rw [ht, ht']) t
  · intro dM εM dN εN hDM hDN
    obtain ⟨-, ⟨dMa, dMl⟩, ⟨εMa, εMl⟩, dMd, εMe, dεM⟩ := hDM
    obtain ⟨-, ⟨dNa, dNl⟩, ⟨εNa, εNl⟩, dNd, εNe, dεN⟩ := hDN
    obtain ⟨dT, dTa, dTt⟩ := tensor_lift hT (fun m n => tmul (dM m) n + tmul (εM m) (dN n))
      ⟨fun m1 m2 n => by (try simp only); rw [dMa, εMa, t1, t1]; abel,
       fun m n1 n2 => by (try simp only); rw [dNa, t2, t2]; abel,
       fun r m n => by (try simp only); rw [dMl, εMl, t3, t3, dNl]⟩
    obtain ⟨εT, εTa, εTt⟩ := tensor_lift hT (fun m n => tmul (εM m) (εN n))
      ⟨fun m1 m2 n => by (try simp only); rw [εMa, t1],
       fun m n1 n2 => by (try simp only); rw [εNa, t2],
       fun r m n => by (try simp only); rw [εMl, t3, εNl]⟩
    refine ⟨dT, εT, ⟨hPT, ?_, ?_, ?_, ?_, ?_⟩, dTt, εTt, ?_⟩
    · refine linT T smulPT hPT dT dTa (fun a m n => ?_) (fun b m n => ?_)
      · rw [dTt, dTt, PTadd, pA, pA, dMl, εMl]
      · rw [dTt, dTt, PTadd, pB, pB, dNl]
    · refine linT T smulPT hPT εT εTa (fun a m n => ?_) (fun b m n => ?_)
      · rw [εTt, εTt, pA, εMl]
      · rw [εTt, εTt, pB, εNl]
    · intro t
      refine tensor_ext hT (fun t => dT (dT t)) (fun _ => 0) (add_comp _ _ dTa dTa)
        (fun _ _ => by simp) (fun m n => ?_) t
      try simp only
      (try simp only); rw [dTt, dTa, dTt, dTt, dMd, dNd, εMe, dεM, tmul_zero_left hT, tmul_zero_right hT,
        tmul_neg_left hT]
      abel
    · intro t
      exact tensor_ext hT (fun t => εT (εT t)) id (add_comp _ _ εTa εTa) (fun _ _ => rfl)
        (fun m n => by (try simp only); rw [εTt, εTt, εMe, εNe]; rfl) t
    · intro t
      refine tensor_ext hT (fun t => dT (εT t)) (fun t => -εT (dT t)) (add_comp _ _ dTa εTa)
        (fun x y => by (try simp only); rw [dTa, εTa, neg_add]) (fun m n => ?_) t
      try simp only
      (try simp only); rw [εTt, dTt, dTt, εTa, εTt, εTt, dεM, dεN, εMe, tmul_neg_left hT, ← tmul_neg_left hT]
      (try simp only); rw [tmul_neg_left hT, tmul_neg_right hT, neg_add]
    · intro dT' εT' ha hb hd he
      exact ⟨tensor_ext hT dT' dT ha dTa (fun m n => by (try simp only); rw [hd, dTt]),
        tensor_ext hT εT' εT hb εTa (fun m n => by (try simp only); rw [he, εTt])⟩

end Main3

theorem solution' : type_of% @OMA.S_mo_35309.main := by
  intro R A B P _ _ _ _ ιA ιB inA inB hP
  exact ⟨⟨fun M _ smulA smulB hA hB hR hC => part1a hP M smulA smulB hA hB hR hC,
    fun M _ smulP h => part1b hP M smulP h⟩,
    fun M N _ _ smulPM smulPN f hM hN => part2 hP M N smulPM smulPN f hM hN,
    fun M N T _ _ _ smulA smulB tmul hA hB hT => part34 hP M N T smulA smulB tmul hA hB hT⟩

end OMA.X35309

theorem OMA.solution : type_of% @OMA.S_mo_35309.main := OMA.X35309.solution'

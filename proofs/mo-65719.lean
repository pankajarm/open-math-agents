import OMAStatements.S_mo_65719
import Mathlib
-- Credit: @pankajarm

namespace X211W4A

open OMA.S_mo_65719

theorem swap4 {A : Type} [AddCommMonoid A] {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (P : ι → Type) (Q : κ → Type) [∀ i, Fintype (P i)] [∀ k, Fintype (Q k)]
    (F : ∀ i, P i → ∀ k, Q k → A) :
    ∑ i ∈ s, ∑ p : P i, ∑ k ∈ t, ∑ q : Q k, F i p k q =
      ∑ k ∈ t, ∑ q : Q k, ∑ i ∈ s, ∑ p : P i, F i p k q := by
  calc ∑ i ∈ s, ∑ p : P i, ∑ k ∈ t, ∑ q : Q k, F i p k q
      = ∑ i ∈ s, ∑ k ∈ t, ∑ p : P i, ∑ q : Q k, F i p k q := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Finset.sum_comm
    _ = ∑ i ∈ s, ∑ k ∈ t, ∑ q : Q k, ∑ p : P i, F i p k q := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        exact Finset.sum_comm
    _ = ∑ k ∈ t, ∑ i ∈ s, ∑ q : Q k, ∑ p : P i, F i p k q := Finset.sum_comm
    _ = ∑ k ∈ t, ∑ q : Q k, ∑ i ∈ s, ∑ p : P i, F i p k q := by
        refine Finset.sum_congr rfl fun k _ => ?_
        exact Finset.sum_comm

section Gpd

variable {V : Type} {Hom : V → V → Type} {gid : ∀ x : V, Hom x x}
  {gcomp : ∀ {x y z : V}, Hom x y → Hom y z → Hom x z}
  {ginv : ∀ {x y : V}, Hom x y → Hom y x}

theorem ax1 (hG : IsGroupoid Hom gid gcomp ginv) {x y : V} (α : Hom x y) :
    gcomp (gid x) α = α := hG.1 α
theorem ax2 (hG : IsGroupoid Hom gid gcomp ginv) {x y : V} (α : Hom x y) :
    gcomp α (gid y) = α := hG.2.1 α
theorem ax3 (hG : IsGroupoid Hom gid gcomp ginv) {w x y z : V} (α : Hom w x) (β : Hom x y)
    (γ : Hom y z) : gcomp (gcomp α β) γ = gcomp α (gcomp β γ) := hG.2.2.1 α β γ
theorem ax4 (hG : IsGroupoid Hom gid gcomp ginv) {x y : V} (α : Hom x y) :
    gcomp (ginv α) α = gid y := hG.2.2.2.1 α
theorem ax5 (hG : IsGroupoid Hom gid gcomp ginv) {x y : V} (α : Hom x y) :
    gcomp α (ginv α) = gid x := hG.2.2.2.2 α

theorem g_inv_cancel_left (hG : IsGroupoid Hom gid gcomp ginv) {x y z : V}
    (β : Hom x y) (δ : Hom y z) : gcomp (ginv β) (gcomp β δ) = δ := by
  rw [← ax3 hG, ax4 hG, ax1 hG]

theorem g_cancel_left (hG : IsGroupoid Hom gid gcomp ginv) {x y z : V}
    (β : Hom x y) (δ : Hom x z) : gcomp β (gcomp (ginv β) δ) = δ := by
  rw [← ax3 hG, ax5 hG, ax1 hG]

theorem g_inv_inv (hG : IsGroupoid Hom gid gcomp ginv) {x y : V} (α : Hom x y) :
    ginv (ginv α) = α := by
  have h1 : ginv (ginv α) = gcomp (ginv (ginv α)) (gcomp (ginv α) α) := by
    rw [ax4 hG, ax2 hG]
  rw [h1, ← ax3 hG, ax4 hG, ax1 hG]

theorem g_inv_comp (hG : IsGroupoid Hom gid gcomp ginv) {x y z : V}
    (α : Hom x y) (β : Hom y z) : ginv (gcomp α β) = gcomp (ginv β) (ginv α) := by
  have h1 : gcomp (gcomp α β) (gcomp (ginv β) (ginv α)) = gid x := by
    rw [ax3 hG, g_cancel_left hG, ax5 hG]
  have h2 := congrArg (gcomp (ginv (gcomp α β))) h1
  rw [ax2 hG, g_inv_cancel_left hG] at h2
  exact h2.symm

theorem g_inv_id (hG : IsGroupoid Hom gid gcomp ginv) (x : V) : ginv (gid x) = gid x := by
  have := ax4 hG (gid x)
  rwa [ax2 hG] at this

end Gpd

theorem part1 :
    (∀ {V : Type} [Fintype V] [DecidableEq V]
      {Hom : V → V → Type} [∀ x y, Fintype (Hom x y)] [∀ x y, DecidableEq (Hom x y)]
      {gid : ∀ x : V, Hom x x}
      {gcomp : ∀ {x y z : V}, Hom x y → Hom y z → Hom x z}
      {ginv : ∀ {x y : V}, Hom x y → Hom y x},
      IsGroupoid Hom gid gcomp ginv →
      ∀ {R : Type} [Ring R] {st : R → R}, IsStarOp st →
        ∀ (f g h : ∀ x y : V, Hom x y → R),
          gconvMul (V := V) (Hom := Hom) gcomp ginv (gconvMul (V := V) (Hom := Hom) gcomp ginv f g) h =
            gconvMul (V := V) (Hom := Hom) gcomp ginv f (gconvMul (V := V) (Hom := Hom) gcomp ginv g h) ∧
          gconvMul (V := V) (Hom := Hom) gcomp ginv (gconvOne (V := V) (Hom := Hom) gid) f = f ∧
          gconvMul (V := V) (Hom := Hom) gcomp ginv f (gconvOne (V := V) (Hom := Hom) gid) = f ∧
          gconvStar (V := V) (Hom := Hom) ginv st (gconvStar (V := V) (Hom := Hom) ginv st f) = f ∧
          gconvStar (V := V) (Hom := Hom) ginv st (gconvMul (V := V) (Hom := Hom) gcomp ginv f g) =
            gconvMul (V := V) (Hom := Hom) gcomp ginv (gconvStar (V := V) (Hom := Hom) ginv st g)
              (gconvStar (V := V) (Hom := Hom) ginv st f)) := by
  intro V _ _ Hom _ _ gid gcomp ginv hG R _ st hst f g h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext x z α
    simp only [gconvMul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [swap4]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun γ _ =>
      Finset.sum_congr rfl fun y _ => ?_
    let e : Hom w y ≃ Hom x y :=
      { toFun := fun δ => gcomp γ δ
        invFun := fun β => gcomp (ginv γ) β
        left_inv := fun δ => g_inv_cancel_left hG γ δ
        right_inv := fun β => g_cancel_left hG γ β }
    symm
    refine Fintype.sum_equiv e _ _ fun δ => ?_
    show _ = f x w γ * (g w y (gcomp (ginv γ) (gcomp γ δ)) * h y z (gcomp (ginv (gcomp γ δ)) α))
    rw [g_inv_cancel_left hG, g_inv_comp hG, ax3 hG]
  · funext x z α
    simp only [gconvMul]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single (gid x)]
      · simp [gconvOne, g_inv_id hG, ax1 hG]
      · intro b _ hb
        simp [gconvOne, hb]
      · simp
    · intro y _ hy
      refine Finset.sum_eq_zero fun β _ => ?_
      simp [gconvOne, Ne.symm hy]
    · simp
  · funext x z α
    simp only [gconvMul]
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single α]
      · simp [gconvOne, ax4 hG]
      · intro b _ hb
        have hne : gcomp (ginv b) α ≠ gid z := by
          intro heq
          apply hb
          have := g_cancel_left hG b α
          rw [heq, ax2 hG] at this
          exact this
        simp [gconvOne, hne]
      · simp
    · intro y _ hy
      refine Finset.sum_eq_zero fun β _ => ?_
      simp [gconvOne, hy]
    · simp
  · funext x y α
    simp only [gconvStar]
    rw [g_inv_inv hG, hst.1]
  · funext x y α
    have hsum : ∀ (s : Finset V) (F : V → R), st (∑ i ∈ s, F i) = ∑ i ∈ s, st (F i) :=
      fun s F => map_sum (AddMonoidHom.mk' st hst.2.1) F s
    have hsum2 : ∀ (w : V) (F : Hom y w → R), st (∑ i, F i) = ∑ i, st (F i) :=
      fun w F => map_sum (AddMonoidHom.mk' st hst.2.1) F Finset.univ
    simp only [gconvStar, gconvMul]
    rw [hsum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hsum2]
    let e : Hom y w ≃ Hom x w :=
      { toFun := fun β => gcomp α β
        invFun := fun γ => gcomp (ginv α) γ
        left_inv := fun β => g_inv_cancel_left hG α β
        right_inv := fun γ => g_cancel_left hG α γ }
    refine Fintype.sum_equiv e _ _ fun β => ?_
    show _ = st (g w x (ginv (gcomp α β))) * st (f y w (ginv (gcomp (ginv (gcomp α β)) α)))
    rw [hst.2.2, g_inv_comp hG α β, ax3 hG, ax4 hG, ax2 hG, g_inv_inv hG]

theorem part2 :
    (∀ (n : Nat) {R : Type} [Ring R] (st : R → R),
      ∃ e : (∀ _ _ : Fin n, Unit → R) ≃ Matrix (Fin n) (Fin n) R,
        (∀ f g, e (gconvMul (V := Fin n) (Hom := fun _ _ => Unit) (fun _ _ => ()) (fun _ => ()) f g) = e f * e g) ∧
        e (gconvOne (V := Fin n) (Hom := fun _ _ => Unit) (fun _ => ())) = 1 ∧
        (∀ f i j, e (gconvStar (V := Fin n) (Hom := fun _ _ => Unit) (fun _ => ()) st f) i j = st (e f j i))) := by
  intro n R _ st
  refine ⟨{ toFun := fun f => Matrix.of fun i j => f i j ()
            invFun := fun M i j _ => M i j
            left_inv := fun f => rfl
            right_inv := fun M => rfl }, ?_, ?_, ?_⟩
  · intro f g
    ext i k
    show (∑ y : Fin n, ∑ β : Unit, f i y β * g y k ()) = ∑ j, f i j () * g j k ()
    simp
  · ext i j
    show gconvOne (V := Fin n) (Hom := fun _ _ => Unit) (R := R) (fun _ => ()) i j () =
      (1 : Matrix (Fin n) (Fin n) R) i j
    by_cases hij : i = j
    · subst hij; simp [gconvOne]
    · simp [gconvOne, hij, Matrix.one_apply_ne hij]
  · intro f i j
    rfl

theorem part3 :
    (∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] {R : Type} [Semiring R]
      (f g : G → R) (x : G),
      gconvMul (V := Unit) (Hom := fun _ _ => G) (fun a b => a * b) (fun a => a⁻¹)
        (fun _ _ => f) (fun _ _ => g) () () x = groupConvMul f g x ∧
      gconvOne (V := Unit) (Hom := fun _ _ => G) (R := R) (fun _ => (1 : G)) () () x =
        groupConvOne x) := by
  intro G _ _ _ R _ f g x
  refine ⟨?_, ?_⟩
  · simp [gconvMul, groupConvMul]
  · simp [gconvOne, groupConvOne]

theorem part4 :
    (∀ {R : Type} [CommRing R] [Nontrivial R],
      IsEmpty (Matrix (Fin 2) (Fin 2) R →+* R)) := by
  intro R _ _
  refine ⟨fun φ => ?_⟩
  have h1 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 0; 1, 0] = !![1, 0; 0, 0] := by
    rw [Matrix.mul_fin_two]; simp
  have h2 : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 1; 0, 0] = !![0, 0; 0, 1] := by
    rw [Matrix.mul_fin_two]; simp
  have h3 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 0; 0, 1] = 0 := by
    rw [Matrix.mul_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have h4 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) R) + !![0, 0; 0, 1] = 1 := by
    rw [Matrix.one_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have e1 := congrArg φ h1
  have e2 := congrArg φ h2
  have e3 := congrArg φ h3
  have e4 := congrArg φ h4
  rw [map_mul] at e1 e2 e3
  rw [map_add, map_one] at e4
  rw [map_zero] at e3
  have hab : φ !![1, 0; 0, 0] = φ !![0, 0; 0, 1] := by
    rw [← e1, ← e2, mul_comm]
  set a := φ !![1, 0; 0, 0]
  rw [← hab] at e3 e4
  have ha : a = 0 := by
    calc a = a * (a + a) := by rw [e4, mul_one]
      _ = 0 := by rw [mul_add, e3, add_zero]
  rw [ha, add_zero] at e4
  exact zero_ne_one e4

theorem part5 :
    (∀ {R A X : Type} [CommRing R] [Ring A] [Algebra R A],
      Nonempty ((A →ₐ[R] (X → R)) ≃ (X → (A →ₐ[R] R)))) := by
  intro R A X _ _ _
  exact ⟨{ toFun := fun φ x => (Pi.evalAlgHom R (fun _ : X => R) x).comp φ
           invFun := fun g => AlgHom.pi g
           left_inv := fun φ => by ext a x; rfl
           right_inv := fun g => by funext x; ext a; rfl }⟩

section GA

variable {R G A : Type} [CommRing R] [Group G] [Fintype G] [DecidableEq G]
  [Ring A] [Algebra R A]

/-- delta function -/
def dlt (R : Type) [CommRing R] (g : G) : G → R := fun x => if x = g then 1 else 0

theorem conv_dlt (a b : G) : groupConvMul (dlt R a) (dlt R b) = dlt R (a * b) := by
  funext x
  simp only [groupConvMul, dlt]
  rw [Finset.sum_eq_single a]
  · simp only [if_true, one_mul]
    by_cases hx : x = a * b
    · subst hx; simp
    · have : ¬ a⁻¹ * x = b := by
        intro h; apply hx; rw [← h, mul_inv_cancel_left]
      simp [this, hx]
  · intro y _ hy; simp [hy]
  · simp

theorem one_eq_dlt : (groupConvOne : G → R) = dlt R 1 := rfl

theorem phi_zero {Φ : (G → R) → A} (hΦ : IsGroupConvAlgHom R G A Φ) :
    Φ (fun _ => 0) = 0 := by
  have := hΦ.1 (fun _ => 0) (fun _ => 0)
  simp only [add_zero] at this
  exact left_eq_add.mp this

theorem phi_sum {Φ : (G → R) → A} (hΦ : IsGroupConvAlgHom R G A Φ) (f : G → R)
    (s : Finset G) :
    Φ (fun x => ∑ g ∈ s, f g * dlt R g x) = ∑ g ∈ s, f g • Φ (dlt R g) := by
  induction s using Finset.induction_on with
  | empty => simpa using phi_zero hΦ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, ← hΦ.2.1 (f a) (dlt R a), ← hΦ.1]
    congr 1
    funext x
    rw [Finset.sum_insert ha]

theorem phi_eq {Φ : (G → R) → A} (hΦ : IsGroupConvAlgHom R G A Φ) (f : G → R) :
    Φ f = ∑ g, f g • Φ (dlt R g) := by
  rw [← phi_sum hΦ]
  congr 1
  funext x
  rw [Finset.sum_eq_single x]
  · simp [dlt]
  · intro b _ hb; simp [dlt, Ne.symm hb]
  · simp

/-- unit from Φ -/
def unitOf {Φ : (G → R) → A} (hΦ : IsGroupConvAlgHom R G A Φ) (g : G) : Aˣ where
  val := Φ (dlt R g)
  inv := Φ (dlt R g⁻¹)
  val_inv := by rw [← hΦ.2.2.1, conv_dlt, mul_inv_cancel, ← one_eq_dlt, hΦ.2.2.2]
  inv_val := by rw [← hΦ.2.2.1, conv_dlt, inv_mul_cancel, ← one_eq_dlt, hΦ.2.2.2]

/-- monoid hom from Φ -/
def homOf {Φ : (G → R) → A} (hΦ : IsGroupConvAlgHom R G A Φ) : G →* Aˣ where
  toFun := unitOf hΦ
  map_one' := by
    ext; show Φ (dlt R 1) = 1
    rw [← one_eq_dlt, hΦ.2.2.2]
  map_mul' a b := by
    ext; show Φ (dlt R (a * b)) = Φ (dlt R a) * Φ (dlt R b)
    rw [← hΦ.2.2.1, conv_dlt]

/-- inverse map -/
def psiOf (ρ : G →* Aˣ) : (G → R) → A := fun f => ∑ g, f g • (ρ g : A)

theorem psi_isHom (ρ : G →* Aˣ) : IsGroupConvAlgHom R G A (psiOf ρ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g
    simp [psiOf, add_smul, Finset.sum_add_distrib]
  · intro r f
    simp [psiOf, mul_smul, Finset.smul_sum]
  · intro f g
    simp only [psiOf, groupConvMul, Finset.sum_smul, Finset.sum_mul, Finset.mul_sum]
    calc ∑ x, ∑ y, (f y * g (y⁻¹ * x)) • (ρ x : A)
        = ∑ y, ∑ x, (f y * g (y⁻¹ * x)) • (ρ x : A) := Finset.sum_comm
      _ = ∑ y, ∑ z, f y • (ρ y : A) * g z • (ρ z : A) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun x => ?_
        simp only [Equiv.coe_mulLeft]
        rw [smul_mul_smul_comm, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]
      _ = _ := Finset.sum_comm
  · simp only [psiOf, groupConvOne]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb; simp [hb]
    · simp

end GA

theorem part6 :
    (∀ {R G A : Type} [CommRing R] [Group G] [Fintype G] [DecidableEq G]
      [Ring A] [Algebra R A],
      Nonempty ({Φ : (G → R) → A // IsGroupConvAlgHom R G A Φ} ≃ (G →* Aˣ))) := by
  intro R G A _ _ _ _ _ _
  refine ⟨{ toFun := fun Φ => homOf Φ.2
            invFun := fun ρ => ⟨psiOf ρ, psi_isHom ρ⟩
            left_inv := ?_
            right_inv := ?_ }⟩
  · intro Φ
    apply Subtype.ext
    funext f
    show ∑ g, f g • Φ.1 (dlt R g) = Φ.1 f
    rw [phi_eq Φ.2 f]
  · intro ρ
    ext g
    show ∑ x, dlt R g x • (ρ x : A) = (ρ g : A)
    rw [Finset.sum_eq_single g]
    · simp [dlt]
    · intro b _ hb; simp [dlt, hb]
    · simp

end X211W4A

theorem OMA.solution : type_of% @OMA.S_mo_65719.main :=
  ⟨X211W4A.part1, X211W4A.part2, X211W4A.part3, X211W4A.part4, X211W4A.part5, X211W4A.part6⟩

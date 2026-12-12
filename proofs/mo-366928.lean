import OMAStatements.S_mo_366928
import Mathlib
namespace OMA.W2665
open OMA.S_mo_366928

variable {k : Type} [Field k]

instance instACG (G : GradedVect k) (p : Int) : AddCommGroup (G.V p) :=
  letI : Add (G.V p) := ⟨G.add⟩
  letI : Zero (G.V p) := ⟨G.zero⟩
  letI : Neg (G.V p) := ⟨G.neg⟩
  { AddGroup.ofLeftAxioms (fun a b c => G.add_assoc a b c) (fun a => G.zero_add a)
      (fun a => by show G.add (G.neg a) a = G.zero; rw [G.add_comm, G.add_neg_cancel]) with
    add_comm := G.add_comm }

instance instMod (G : GradedVect k) (p : Int) : Module k (G.V p) :=
  letI : SMul k (G.V p) := ⟨G.smul⟩
  Module.ofMinimalAxioms (fun c x y => G.smul_add c x y) (fun a b x => G.add_smul a b x)
    (fun a b x => G.smul_smul a b x) (fun x => G.one_smul x)

theorem gv_add (G : GradedVect k) {p : Int} (x y : G.V p) : G.add x y = x + y := rfl
theorem gv_zero (G : GradedVect k) {p : Int} : (G.zero : G.V p) = 0 := rfl
theorem gv_neg (G : GradedVect k) {p : Int} (x : G.V p) : G.neg x = -x := rfl
theorem gv_smul (G : GradedVect k) {p : Int} (c : k) (x : G.V p) : G.smul c x = c • x := rfl

/-- cast along a degree equality -/
def gc {X : Int → Type} {p q : Int} (h : p = q) (x : X p) : X q := h ▸ x

theorem gc_eq {X : Int → Type} {p q : Int} (h : p = q) (x : X p) : h ▸ x = gc h x := rfl

theorem sig_of_cast {X : Int → Type} {p q : Int} (h : p = q) {x : X p} {y : X q} (e : gc h x = y) :
    (⟨p, x⟩ : Sigma X) = ⟨q, y⟩ := by subst h; subst e; rfl

theorem sig_smul (G : GradedVect k) {p q : Int} (h : p = q) {x : G.V p} {y : G.V q}
    (e : gc h x = y) (r : k) : (⟨p, r • x⟩ : Sigma G.V) = ⟨q, r • y⟩ := by
  subst h; subst e; rfl

theorem of_gc (X : Int → Type) [∀ i, AddCommMonoid (X i)] {p q : Int} (h : p = q) (x : X p) :
    DirectSum.of X q (gc h x) = DirectSum.of X p x := by subst h; rfl

theorem sign_succ (p : Int) : (sign (p + 1) : k) = - sign p := by
  unfold sign; split_ifs <;> first | omega | simp
theorem sign_add (p q : Int) : (sign (p + q) : k) = sign p * sign q := by
  unfold sign; split_ifs <;> first | omega | simp
theorem sign_zero : (sign 0 : k) = 1 := by simp [sign]
theorem sign_sq (p : Int) : (sign p : k) * sign p = 1 := by
  unfold sign; split_ifs <;> simp

section Bar
variable (A : DGAlg k)

theorem A_mul_zero {p q : Int} (a : A.V p) : A.mul a (0 : A.V q) = 0 := by
  have h : A.mul a (0 + 0 : A.V q) = A.mul a 0 + A.mul a 0 := A.mul_add_right a 0 0
  rw [add_zero] at h; simpa using h
theorem A_zero_mul {p q : Int} (b : A.V q) : A.mul (0 : A.V p) b = 0 := by
  have h : A.mul (0 + 0 : A.V p) b = A.mul 0 b + A.mul 0 b := A.mul_add_left 0 0 b
  rw [add_zero] at h; simpa using h

instance instGMul : GradedMonoid.GMul A.V := ⟨fun a b => A.mul a b⟩
instance instGOne : GradedMonoid.GOne A.V := ⟨A.one⟩
instance instGMonoid : GradedMonoid.GMonoid A.V :=
  { instGMul A, instGOne A with
    one_mul := fun ⟨p, a⟩ => sig_of_cast (Int.zero_add p) (A.one_mul a)
    mul_one := fun ⟨p, a⟩ => sig_of_cast (Int.add_zero p) (A.mul_one a)
    mul_assoc := fun ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩ => sig_of_cast (Int.add_assoc p q r) (A.mul_assoc a b c) }

instance instGRing : DirectSum.GRing A.V :=
  { instGMonoid A with
    mul_zero := fun a => A_mul_zero A a
    zero_mul := fun b => A_zero_mul A b
    mul_add := fun a b c => A.mul_add_right a b c
    add_mul := fun a b c => A.mul_add_left a b c
    natCast := fun n => n • A.one
    natCast_zero := zero_nsmul _
    natCast_succ := fun _ => succ_nsmul _ _
    intCast := fun n => n • A.one
    intCast_ofNat := fun _ => natCast_zsmul _ _
    intCast_negSucc_ofNat := fun _ => negSucc_zsmul _ _ }

theorem sigL (r : k) {p : Int} (x : A.V p) :
    (⟨0 + p, A.mul (r • A.one) x⟩ : Sigma A.V) = ⟨p, r • x⟩ := by
  rw [show A.mul (r • A.one) x = r • A.mul A.one x from A.mul_smul_left r _ _]
  exact sig_smul _ (Int.zero_add p) (A.one_mul x) r
theorem sigR (r : k) {p : Int} (x : A.V p) :
    (⟨p + 0, A.mul x (r • A.one)⟩ : Sigma A.V) = ⟨p, r • x⟩ := by
  rw [show A.mul x (r • A.one) = r • A.mul x A.one from A.mul_smul_right r _ _]
  exact sig_smul _ (Int.add_zero p) (A.mul_one x) r

instance instGAlg : DirectSum.GAlgebra k A.V where
  toFun := { toFun := fun c => c • A.one, map_zero' := zero_smul _ _, map_add' := fun a b => add_smul a b _ }
  map_one := one_smul _ _
  map_mul := fun r s => by
    refine Eq.symm ?_
    show (⟨0 + 0, A.mul (r • A.one) (s • A.one)⟩ : Sigma A.V) = ⟨0, (r * s) • A.one⟩
    rw [mul_smul]; exact sigL A r _
  commutes := fun r ⟨p, x⟩ => (sigL A r x).trans (sigR A r x).symm
  smul_def := fun r ⟨p, x⟩ => (sigL A r x).symm

abbrev RT := DirectSum Int A.V

def dLin (p : Int) : A.V p →ₗ[k] A.V (p + 1) :=
  { toFun := fun a => A.d a, map_add' := A.d_add, map_smul' := A.d_smul }
def dR : RT A →ₗ[k] RT A :=
  DirectSum.toModule k Int _ (fun p => (DirectSum.lof k Int A.V (p + 1)) ∘ₗ dLin A p)
def tauR : RT A →ₗ[k] RT A :=
  DirectSum.toModule k Int _ (fun p => (sign p : k) • DirectSum.lof k Int A.V p)

theorem dR_of (p : Int) (a : A.V p) :
    dR A (DirectSum.of A.V p a) = DirectSum.of A.V (p + 1) (A.d a) := by
  rw [← DirectSum.lof_eq_of k, dR, DirectSum.toModule_lof]; rfl
theorem tauR_of (p : Int) (a : A.V p) :
    tauR A (DirectSum.of A.V p a) = (sign p : k) • DirectSum.of A.V p a := by
  rw [← DirectSum.lof_eq_of k, tauR, DirectSum.toModule_lof]; rfl

theorem A_d_zero {p : Int} : A.d (0 : A.V p) = 0 := (dLin A p).map_zero

theorem dR_mul (a b : RT A) : dR A (a * b) = dR A a * b + tauR A a * dR A b := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]; abel
  | of p x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]; abel
    | of q y =>
      rw [DirectSum.of_mul_of, dR_of, dR_of, dR_of, tauR_of, smul_mul_assoc, DirectSum.of_mul_of,
        DirectSum.of_mul_of]
      have h : A.d (A.mul x y) = gc (by omega : (p + 1) + q = p + q + 1) (A.mul (A.d x) y) +
          (sign p : k) • gc (by omega : p + (q + 1) = p + q + 1) (A.mul x (A.d y)) := A.d_mul x y
      show DirectSum.of A.V (p + q + 1) (A.d (A.mul x y)) =
        DirectSum.of A.V (p + 1 + q) (A.mul (A.d x) y) +
          (sign p : k) • DirectSum.of A.V (p + (q + 1)) (A.mul x (A.d y))
      rw [h, map_add, DirectSum.of_smul, of_gc, of_gc]

theorem tauR_mul (a b : RT A) : tauR A (a * b) = tauR A a * tauR A b := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | of p x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | of q y =>
      rw [DirectSum.of_mul_of, tauR_of, tauR_of, tauR_of, smul_mul_assoc, mul_smul_comm,
        DirectSum.of_mul_of, sign_add, mul_smul]

theorem tauR_dR (a : RT A) : tauR A (dR A a) = - dR A (tauR A a) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | of p x => rw [dR_of, tauR_of, tauR_of, map_smul, dR_of, sign_succ, neg_smul]

theorem dR_dR (a : RT A) : dR A (dR A a) = 0 := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | of p x => rw [dR_of, dR_of, show A.d (A.d x) = 0 from A.d_sq x, map_zero]

theorem tauR_tauR (a : RT A) : tauR A (tauR A a) = a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of p x => rw [tauR_of, map_smul, tauR_of, smul_smul, sign_sq, one_smul]

theorem dR_one : dR A 1 = 0 := by
  rw [DirectSum.one_def, dR_of]
  show DirectSum.of A.V (0 + 1) (A.d A.one) = 0
  rw [A.d_one]; exact map_zero _
theorem tauR_one : tauR A 1 = 1 := by
  rw [DirectSum.one_def, tauR_of, sign_zero, one_smul]

variable (M : DGMod A)

abbrev MT := DirectSum Int M.V

def dMLin (q : Int) : M.V q →ₗ[k] M.V (q + 1) :=
  { toFun := fun a => M.d a, map_add' := M.d_add, map_smul' := M.d_smul }
def dM : MT A M →ₗ[k] MT A M :=
  DirectSum.toModule k Int _ (fun p => (DirectSum.lof k Int M.V (p + 1)) ∘ₗ dMLin A M p)
theorem dM_of (p : Int) (a : M.V p) :
    dM A M (DirectSum.of M.V p a) = DirectSum.of M.V (p + 1) (M.d a) := by
  rw [← DirectSum.lof_eq_of k, dM, DirectSum.toModule_lof]; rfl

def actL (p q : Int) : A.V p →ₗ[k] M.V q →ₗ[k] M.V (p + q) :=
  LinearMap.mk₂ k (fun a m => M.act a m) M.act_add_left M.act_smul_left M.act_add_right
    M.act_smul_right

def actT : RT A →ₗ[k] MT A M →ₗ[k] MT A M :=
  DirectSum.toModule k Int _ (fun p => LinearMap.flip (DirectSum.toModule k Int _
    (fun q => LinearMap.flip ((actL A M p q).compr₂ (DirectSum.lof k Int M.V (p + q))))))

theorem actT_of (p q : Int) (a : A.V p) (m : M.V q) :
    actT A M (DirectSum.of A.V p a) (DirectSum.of M.V q m) = DirectSum.of M.V (p + q) (M.act a m) := by
  simp only [actT, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof, LinearMap.flip_apply,
    LinearMap.compr₂_apply]
  rfl

theorem actT_mul (a b : RT A) (m : MT A M) : actT A M (a * b) m = actT A M a (actT A M b m) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy, LinearMap.add_apply]
  | of p x =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, LinearMap.add_apply]
    | of q y =>
      induction m using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | of r m =>
        rw [DirectSum.of_mul_of, actT_of, actT_of, actT_of]
        have h : gc (Int.add_assoc p q r) (M.act (A.mul x y) m) = M.act x (M.act y m) :=
          M.act_assoc x y m
        rw [← h, of_gc]; rfl

theorem actT_one (m : MT A M) : actT A M 1 m = m := by
  induction m using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of r m =>
    rw [DirectSum.one_def, actT_of]
    have h : gc (Int.zero_add r) (M.act A.one m) = m := M.one_act m
    exact (of_gc M.V (Int.zero_add r) _).symm.trans (congrArg _ h)

theorem dM_actT (a : RT A) (m : MT A M) :
    dM A M (actT A M a m) = actT A M (dR A a) m + actT A M (tauR A a) (dM A M m) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, LinearMap.add_apply]; abel
  | of p x =>
    induction m using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | of q m =>
      rw [actT_of, dM_of, dM_of, dR_of, tauR_of, actT_of, map_smul, LinearMap.smul_apply, actT_of]
      have h : M.d (M.act x m) = gc (by omega : (p + 1) + q = p + q + 1) (M.act (A.d x) m) +
          (sign p : k) • gc (by omega : p + (q + 1) = p + q + 1) (M.act x (M.d m)) := M.d_act x m
      rw [h, map_add, DirectSum.of_smul, of_gc, of_gc]

theorem dM_dM (m : MT A M) : dM A M (dM A M m) = 0 := by
  induction m using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | of p x => rw [dM_of, dM_of, show M.d (M.d x) = 0 from M.d_sq x, map_zero]


abbrev IA := Σ p : Int, (Module.Basis.ofVectorSpaceIndex k (A.V p))
abbrev IM := Σ q : Int, (Module.Basis.ofVectorSpaceIndex k (M.V q))
abbrev Wd := List (IA A) × IM A M
abbrev BT := Wd A M →₀ RT A

noncomputable def eA (i : IA A) : RT A :=
  DirectSum.of A.V i.1 (Module.Basis.ofVectorSpace k (A.V i.1) i.2)
noncomputable def eM (j : IM A M) : MT A M :=
  DirectSum.of M.V j.1 (Module.Basis.ofVectorSpace k (M.V j.1) j.2)

theorem lof_eA (p : Int) (i : Module.Basis.ofVectorSpaceIndex k (A.V p)) :
    DirectSum.lof k Int A.V p (Module.Basis.ofVectorSpace k (A.V p) i) = eA A ⟨p, i⟩ := by
  rw [DirectSum.lof_eq_of]; rfl
theorem lof_eM (p : Int) (i : Module.Basis.ofVectorSpaceIndex k (M.V p)) :
    DirectSum.lof k Int M.V p (Module.Basis.ofVectorSpace k (M.V p) i) = eM A M ⟨p, i⟩ := by
  rw [DirectSum.lof_eq_of]; rfl

noncomputable def iotaT : MT A M →ₗ[k] BT A M :=
  DirectSum.toModule k Int _ (fun q => (Module.Basis.ofVectorSpace k (M.V q)).constr k
    (fun j => Finsupp.single ((([] : List (IA A)), (⟨q, j⟩ : IM A M)) : Wd A M) (1 : RT A)))

theorem iotaT_eM (j : IM A M) : iotaT A M (eM A M j) = Finsupp.single ([], j) 1 := by
  obtain ⟨q, j⟩ := j
  rw [← lof_eM, iotaT, DirectSum.toModule_lof, Module.Basis.constr_basis]

noncomputable def sW (w : Wd A M) : RT A →ₗ[k] BT A M :=
  DirectSum.toModule k Int _ (fun p => (Module.Basis.ofVectorSpace k (A.V p)).constr k
    (fun i => Finsupp.single (((⟨p, i⟩ : IA A) :: w.1, w.2) : Wd A M) (1 : RT A)))
noncomputable def sT : BT A M →ₗ[k] BT A M := Finsupp.lsum k (sW A M)

theorem sT_single (w : Wd A M) (r : RT A) : sT A M (Finsupp.single w r) = sW A M w r := by
  simp [sT]
theorem sW_eA (w : Wd A M) (i : IA A) :
    sW A M w (eA A i) = Finsupp.single (i :: w.1, w.2) 1 := by
  obtain ⟨p, i⟩ := i
  rw [← lof_eA, sW, DirectSum.toModule_lof, Module.Basis.constr_basis]

noncomputable def epsW (w : Wd A M) : RT A →ₗ[k] MT A M :=
  match w.1 with
  | [] => (actT A M).flip (eM A M w.2)
  | _ :: _ => 0
noncomputable def epsT : BT A M →ₗ[k] MT A M := Finsupp.lsum k (epsW A M)

theorem epsT_single_nil (j : IM A M) (r : RT A) :
    epsT A M (Finsupp.single ([], j) r) = actT A M r (eM A M j) := by
  simp [epsT, epsW]
theorem epsT_single_cons (i : IA A) (l : List (IA A)) (j : IM A M) (r : RT A) :
    epsT A M (Finsupp.single (i :: l, j) r) = 0 := by
  simp [epsT, epsW]

noncomputable def D : List (IA A) → IM A M → BT A M
  | [], j => iotaT A M (dM A M (eM A M j))
  | i :: l, j => Finsupp.single (l, j) (eA A i)
      - iotaT A M (epsT A M (Finsupp.single (l, j) (eA A i)))
      - sT A M (Finsupp.single (l, j) (dR A (eA A i)) + tauR A (eA A i) • D l j)

noncomputable def dW (w : Wd A M) : RT A →ₗ[k] BT A M :=
  { toFun := fun r => Finsupp.single w (dR A r) + tauR A r • D A M w.1 w.2
    map_add' := fun r s => by simp only [map_add, Finsupp.single_add, add_smul]; abel
    map_smul' := fun c r => by
      simp only [map_smul, RingHom.id_apply, smul_add, Finsupp.smul_single, smul_assoc] }
noncomputable def dB : BT A M →ₗ[k] BT A M := Finsupp.lsum k (dW A M)

theorem dB_single (w : Wd A M) (r : RT A) :
    dB A M (Finsupp.single w r) = Finsupp.single w (dR A r) + tauR A r • D A M w.1 w.2 := by
  simp [dB, dW]

theorem D_nil (j : IM A M) : D A M [] j = iotaT A M (dM A M (eM A M j)) := by rw [D]
theorem D_cons (i : IA A) (l : List (IA A)) (j : IM A M) :
    D A M (i :: l) j = Finsupp.single (l, j) (eA A i)
      - iotaT A M (epsT A M (Finsupp.single (l, j) (eA A i)))
      - sT A M (dB A M (Finsupp.single (l, j) (eA A i))) := by
  rw [D, dB_single]

theorem dB_smul (r : RT A) (x : BT A M) :
    dB A M (r • x) = dR A r • x + tauR A r • dB A M x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel
  | single w s =>
    rw [Finsupp.smul_single, dB_single, dB_single, smul_eq_mul, dR_mul, tauR_mul,
      Finsupp.single_add, smul_add, mul_smul, Finsupp.smul_single, Finsupp.smul_single,
      smul_eq_mul, smul_eq_mul]
    abel

theorem dB_iotaT (m : MT A M) : dB A M (iotaT A M m) = iotaT A M (dM A M m) := by
  have h : dB A M ∘ₗ iotaT A M = iotaT A M ∘ₗ dM A M := by
    apply DirectSum.linearMap_ext; intro q
    apply Module.Basis.ext (Module.Basis.ofVectorSpace k (M.V q)); intro j
    show dB A M (iotaT A M (DirectSum.lof k Int M.V q _)) =
      iotaT A M (dM A M (DirectSum.lof k Int M.V q _))
    rw [lof_eM, iotaT_eM, dB_single, dR_one, tauR_one, one_smul, Finsupp.single_zero, zero_add,
      D_nil]
  exact LinearMap.congr_fun h m

theorem contr (x : BT A M) :
    dB A M (sT A M x) + sT A M (dB A M x) = x - iotaT A M (epsT A M x) := by
  have h : dB A M ∘ₗ sT A M + sT A M ∘ₗ dB A M = LinearMap.id - iotaT A M ∘ₗ epsT A M := by
    apply Finsupp.lhom_ext'; intro w
    apply DirectSum.linearMap_ext; intro p
    apply Module.Basis.ext (Module.Basis.ofVectorSpace k (A.V p)); intro i
    obtain ⟨l, j⟩ := w
    show dB A M (sT A M (Finsupp.single (l, j) (DirectSum.lof k Int A.V p _))) +
      sT A M (dB A M (Finsupp.single (l, j) (DirectSum.lof k Int A.V p _))) =
      Finsupp.single (l, j) (DirectSum.lof k Int A.V p _) -
        iotaT A M (epsT A M (Finsupp.single (l, j) (DirectSum.lof k Int A.V p _)))
    rw [lof_eA, sT_single, sW_eA, dB_single, dR_one, tauR_one, one_smul, Finsupp.single_zero,
      zero_add, D_cons]
    abel
  exact LinearMap.congr_fun h x

theorem epsT_sT (x : BT A M) : epsT A M (sT A M x) = 0 := by
  have h : epsT A M ∘ₗ sT A M = 0 := by
    apply Finsupp.lhom_ext'; intro w
    apply DirectSum.linearMap_ext; intro p
    apply Module.Basis.ext (Module.Basis.ofVectorSpace k (A.V p)); intro i
    show epsT A M (sT A M (Finsupp.single w (DirectSum.lof k Int A.V p _))) = 0
    rw [lof_eA, sT_single, sW_eA, epsT_single_cons]
  exact LinearMap.congr_fun h x

theorem epsT_iotaT (m : MT A M) : epsT A M (iotaT A M m) = m := by
  have h : epsT A M ∘ₗ iotaT A M = LinearMap.id := by
    apply DirectSum.linearMap_ext; intro q
    apply Module.Basis.ext (Module.Basis.ofVectorSpace k (M.V q)); intro j
    show epsT A M (iotaT A M (DirectSum.lof k Int M.V q _)) = DirectSum.lof k Int M.V q _
    rw [lof_eM, iotaT_eM, epsT_single_nil, actT_one]
  exact LinearMap.congr_fun h m

theorem epsT_smul (r : RT A) (x : BT A M) : epsT A M (r • x) = actT A M r (epsT A M x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | single w s =>
    obtain ⟨l, j⟩ := w
    cases l with
    | nil => rw [Finsupp.smul_single, epsT_single_nil, epsT_single_nil, smul_eq_mul, actT_mul]
    | cons i l => rw [Finsupp.smul_single, epsT_single_cons, epsT_single_cons, map_zero]

theorem Q_of_P (l : List (IA A)) (j : IM A M)
    (h : dB A M (D A M l j) = 0 ∧
      epsT A M (D A M l j) = dM A M (epsT A M (Finsupp.single (l, j) 1))) (r : RT A) :
    dB A M (dB A M (Finsupp.single (l, j) r)) = 0 ∧
      epsT A M (dB A M (Finsupp.single (l, j) r)) = dM A M (epsT A M (Finsupp.single (l, j) r)) := by
  have e1 : ∀ s : RT A, (Finsupp.single (l, j) s : BT A M) = s • Finsupp.single (l, j) 1 := by
    intro s; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  constructor
  · rw [dB_single, map_add, dB_single, dB_smul, h.1, dR_dR, tauR_dR, smul_zero,
      Finsupp.single_zero, neg_smul]
    abel
  · rw [dB_single, map_add, epsT_smul, h.2, e1 (dR A r), epsT_smul, e1 r, epsT_smul, dM_actT]

theorem D_props (l : List (IA A)) (j : IM A M) :
    dB A M (D A M l j) = 0 ∧
      epsT A M (D A M l j) = dM A M (epsT A M (Finsupp.single (l, j) 1)) := by
  induction l with
  | nil =>
    rw [D_nil, dB_iotaT, dM_dM, map_zero, epsT_iotaT, epsT_single_nil, actT_one]
    exact ⟨rfl, rfl⟩
  | cons i l ih =>
    have q := Q_of_P A M l j ih (eA A i)
    have c := contr A M (dB A M (Finsupp.single (l, j) (eA A i)))
    rw [q.1, map_zero, add_zero, q.2] at c
    constructor
    · rw [D_cons, map_sub, map_sub, c, dB_iotaT]; abel
    · rw [D_cons, map_sub, map_sub, epsT_sT, epsT_iotaT, epsT_single_cons, map_zero]; abel

theorem dB_dB (x : BT A M) : dB A M (dB A M x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single w s => exact (Q_of_P A M w.1 w.2 (D_props A M w.1 w.2) s).1

theorem epsT_dB (x : BT A M) : epsT A M (dB A M x) = dM A M (epsT A M x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w s => exact (Q_of_P A M w.1 w.2 (D_props A M w.1 w.2) s).2

def degW (w : Wd A M) : Int := (w.1.map (fun i => i.1 - 1)).sum + w.2.1

theorem degW_nil (j : IM A M) : degW A M ([], j) = j.1 := by simp [degW]
theorem degW_cons (i : IA A) (l : List (IA A)) (j : IM A M) :
    degW A M (i :: l, j) = i.1 - 1 + degW A M (l, j) := by simp [degW]; ring

def Rdeg (p : Int) : Submodule k (RT A) := LinearMap.range (DirectSum.lof k Int A.V p)
def Mdeg (p : Int) : Submodule k (MT A M) := LinearMap.range (DirectSum.lof k Int M.V p)

theorem of_mem (p : Int) (a : A.V p) : DirectSum.of A.V p a ∈ Rdeg A p :=
  ⟨a, by rw [DirectSum.lof_eq_of]⟩
theorem ofM_mem (p : Int) (a : M.V p) : DirectSum.of M.V p a ∈ Mdeg A M p :=
  ⟨a, by rw [DirectSum.lof_eq_of]⟩
theorem Rdeg_cast {p q : Int} (h : p = q) {r : RT A} (hr : r ∈ Rdeg A p) : r ∈ Rdeg A q := h ▸ hr
theorem Mdeg_cast {p q : Int} (h : p = q) {r : MT A M} (hr : r ∈ Mdeg A M p) :
    r ∈ Mdeg A M q := h ▸ hr
theorem mul_mem_Rdeg {p q : Int} {r s : RT A} (hr : r ∈ Rdeg A p) (hs : s ∈ Rdeg A q) :
    r * s ∈ Rdeg A (p + q) := by
  obtain ⟨a, rfl⟩ := hr; obtain ⟨b, rfl⟩ := hs
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of]; exact of_mem A _ _
theorem dR_mem {p : Int} {r : RT A} (hr : r ∈ Rdeg A p) : dR A r ∈ Rdeg A (p + 1) := by
  obtain ⟨a, rfl⟩ := hr
  rw [DirectSum.lof_eq_of, dR_of]; exact of_mem A _ _
theorem tauR_mem {p : Int} {r : RT A} (hr : r ∈ Rdeg A p) : tauR A r ∈ Rdeg A p := by
  obtain ⟨a, rfl⟩ := hr
  rw [DirectSum.lof_eq_of, tauR_of]; exact Submodule.smul_mem _ _ (of_mem A _ _)
theorem one_mem_Rdeg : (1 : RT A) ∈ Rdeg A 0 := by
  rw [DirectSum.one_def]; exact of_mem A _ _
theorem eA_mem (i : IA A) : eA A i ∈ Rdeg A i.1 := of_mem A _ _

def Bdeg (d : Int) : Submodule k (BT A M) where
  carrier := {x | ∀ w, x w ∈ Rdeg A (d - degW A M w)}
  add_mem' := fun hx hy w => by rw [Finsupp.add_apply]; exact Submodule.add_mem _ (hx w) (hy w)
  zero_mem' := fun w => by rw [Finsupp.zero_apply]; exact Submodule.zero_mem _
  smul_mem' := fun c x hx w => by rw [Finsupp.smul_apply]; exact Submodule.smul_mem _ c (hx w)

theorem single_mem {d : Int} {w : Wd A M} {r : RT A} (hr : r ∈ Rdeg A (d - degW A M w)) :
    Finsupp.single w r ∈ Bdeg A M d := by
  intro w'
  classical
  rw [Finsupp.single_apply]
  split_ifs with h
  · subst h; exact hr
  · exact Submodule.zero_mem _
theorem smul_mem_Bdeg {p d : Int} {r : RT A} {x : BT A M} (hr : r ∈ Rdeg A p)
    (hx : x ∈ Bdeg A M d) : r • x ∈ Bdeg A M (p + d) := by
  intro w
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact Rdeg_cast A (by ring) (mul_mem_Rdeg A hr (hx w))
theorem Bdeg_cast {d d' : Int} (h : d = d') {x : BT A M} (hx : x ∈ Bdeg A M d) :
    x ∈ Bdeg A M d' := h ▸ hx

theorem iotaT_mem (q : Int) (m : M.V q) : iotaT A M (DirectSum.of M.V q m) ∈ Bdeg A M q := by
  rw [← DirectSum.lof_eq_of k, iotaT, DirectSum.toModule_lof]
  have h : LinearMap.range ((Module.Basis.ofVectorSpace k (M.V q)).constr k
      (fun j => Finsupp.single ((([] : List (IA A)), (⟨q, j⟩ : IM A M)) : Wd A M) (1 : RT A)))
      ≤ Bdeg A M q := by
    rw [Module.Basis.constr_range, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact single_mem A M (Rdeg_cast A (by rw [degW_nil]; ring) (one_mem_Rdeg A))
  exact h (LinearMap.mem_range_self _ m)

theorem sW_mem (w : Wd A M) {p : Int} {r : RT A} (hr : r ∈ Rdeg A p) :
    sW A M w r ∈ Bdeg A M (p + degW A M w - 1) := by
  obtain ⟨a, rfl⟩ := hr
  rw [sW, DirectSum.toModule_lof]
  have h : LinearMap.range ((Module.Basis.ofVectorSpace k (A.V p)).constr k
      (fun i => Finsupp.single (((⟨p, i⟩ : IA A) :: w.1, w.2) : Wd A M) (1 : RT A)))
      ≤ Bdeg A M (p + degW A M w - 1) := by
    rw [Module.Basis.constr_range, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact single_mem A M (Rdeg_cast A (by rw [degW_cons]; ring) (one_mem_Rdeg A))
  exact h (LinearMap.mem_range_self _ a)

theorem sT_mem {d : Int} {x : BT A M} (hx : x ∈ Bdeg A M d) : sT A M x ∈ Bdeg A M (d - 1) := by
  show (x.sum fun w r => sW A M w r) ∈ _
  exact Submodule.sum_mem _ (fun w _ => Bdeg_cast A M (by ring) (sW_mem A M w (hx w)))

theorem epsT_mem {d : Int} {x : BT A M} (hx : x ∈ Bdeg A M d) : epsT A M x ∈ Mdeg A M d := by
  show (x.sum fun w r => epsW A M w r) ∈ _
  refine Submodule.sum_mem _ (fun w _ => ?_)
  obtain ⟨l, j⟩ := w
  cases l with
  | nil =>
    obtain ⟨a, ha⟩ := hx ([], j)
    show actT A M (x ([], j)) (eM A M j) ∈ _
    rw [← ha, DirectSum.lof_eq_of, eM, actT_of]
    exact Mdeg_cast A M (by rw [degW_nil]; ring) (ofM_mem A M _ _)
  | cons i l => exact Submodule.zero_mem _

theorem D_mem (l : List (IA A)) (j : IM A M) : D A M l j ∈ Bdeg A M (degW A M (l, j) + 1) := by
  induction l with
  | nil =>
    rw [D_nil, eM, dM_of]
    exact Bdeg_cast A M (by rw [degW_nil]) (iotaT_mem A M _ _)
  | cons i l ih =>
    rw [D]
    have h1 : (Finsupp.single (l, j) (eA A i) : BT A M) ∈ Bdeg A M (degW A M (i :: l, j) + 1) :=
      single_mem A M (Rdeg_cast A (by rw [degW_cons]; ring) (eA_mem A i))
    refine Submodule.sub_mem _ (Submodule.sub_mem _ h1 ?_) ?_
    · obtain ⟨m, hm⟩ := epsT_mem A M h1
      rw [← hm, DirectSum.lof_eq_of]
      exact iotaT_mem A M _ _
    · refine Bdeg_cast A M (by rw [degW_cons]; ring)
        (sT_mem A M (d := i.1 + degW A M (l, j) + 1) (Submodule.add_mem _ ?_ ?_))
      · exact single_mem A M (Rdeg_cast A (by ring) (dR_mem A (eA_mem A i)))
      · exact Bdeg_cast A M (by ring) (smul_mem_Bdeg A M (tauR_mem A (eA_mem A i)) ih)

theorem dB_mem {d : Int} {x : BT A M} (hx : x ∈ Bdeg A M d) : dB A M x ∈ Bdeg A M (d + 1) := by
  show (x.sum fun w r => dW A M w r) ∈ _
  refine Submodule.sum_mem _ (fun w _ => ?_)
  show Finsupp.single w (dR A (x w)) + tauR A (x w) • D A M w.1 w.2 ∈ _
  refine Submodule.add_mem _ ?_ ?_
  · exact single_mem A M (Rdeg_cast A (by ring) (dR_mem A (hx w)))
  · exact Bdeg_cast A M (by ring) (smul_mem_Bdeg A M (tauR_mem A (hx w)) (D_mem A M w.1 w.2))

abbrev BV (d : Int) : Type := ↥(Bdeg A M d)

theorem val_gc {d d' : Int} (h : d = d') (x : BV A M d) :
    ((gc (X := BV A M) h x : BV A M d') : BT A M) = (x : BT A M) := by subst h; rfl

noncomputable def bAct {p q : Int} (a : A.V p) (x : BV A M q) : BV A M (p + q) :=
  ⟨DirectSum.of A.V p a • x.1, smul_mem_Bdeg A M (of_mem A p a) x.2⟩
noncomputable def bD {p : Int} (x : BV A M p) : BV A M (p + 1) := ⟨dB A M x.1, dB_mem A M x.2⟩

noncomputable def barMod : DGMod A where
  V := BV A M
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  smul := fun c x => c • x
  add_assoc := fun x y z => add_assoc x y z
  add_comm := fun x y => add_comm x y
  zero_add := fun x => zero_add x
  add_neg_cancel := fun x => add_neg_cancel x
  smul_add := fun c x y => smul_add c x y
  add_smul := fun a b x => add_smul a b x
  smul_smul := fun a b x => mul_smul a b x
  one_smul := fun x => one_smul k x
  act := fun a x => bAct A M a x
  act_add_left := fun a b m => Subtype.ext (by
    show DirectSum.of A.V _ (a + b) • m.1 = DirectSum.of A.V _ a • m.1 + DirectSum.of A.V _ b • m.1
    rw [map_add, add_smul])
  act_add_right := fun a m n => Subtype.ext (smul_add _ _ _)
  act_smul_left := fun c a m => Subtype.ext (by
    show DirectSum.of A.V _ (c • a) • m.1 = c • (DirectSum.of A.V _ a • m.1)
    rw [DirectSum.of_smul, smul_assoc])
  act_smul_right := fun c a m => Subtype.ext (smul_comm _ _ _)
  act_assoc := fun {p q r} a b m => Subtype.ext ((val_gc A M _ _).trans (by
    show DirectSum.of A.V (p + q) (A.mul a b) • m.1 =
      DirectSum.of A.V p a • (DirectSum.of A.V q b • m.1)
    rw [smul_smul, DirectSum.of_mul_of]; rfl))
  one_act := fun m => Subtype.ext ((val_gc A M _ _).trans
    ((congrArg (· • m.1) (DirectSum.one_def A.V).symm).trans (one_smul _ _)))
  d := fun x => bD A M x
  d_add := fun m n => Subtype.ext (map_add _ _ _)
  d_smul := fun c m => Subtype.ext (map_smul _ _ _)
  d_sq := fun m => Subtype.ext (dB_dB A M _)
  d_act := fun {p q} a m => Subtype.ext (by
    refine (dB_smul A M _ _).trans ?_
    rw [dR_of, tauR_of, smul_assoc]
    exact congrArg₂ (· + ·) (val_gc A M _ (bAct A M (A.d a) m)).symm
      (congrArg ((sign p : k) • ·) (val_gc A M _ (bAct A M a (bD A M m))).symm))

theorem epsT_val {d : Int} (x : BV A M d) :
    epsT A M x.1 = DirectSum.of M.V d (DirectSum.component k Int M.V d (epsT A M x.1)) := by
  obtain ⟨m, hm⟩ := epsT_mem A M x.2
  rw [← hm, DirectSum.component.lof_self, DirectSum.lof_eq_of]

noncomputable def bEps {d : Int} (x : BV A M d) : M.V d :=
  DirectSum.component k Int M.V d (epsT A M x.1)

theorem comp_of (d : Int) (m : M.V d) :
    DirectSum.component k Int M.V d (DirectSum.of M.V d m) = m := by
  rw [← DirectSum.lof_eq_of k, DirectSum.component.lof_self]

noncomputable def barEps : DGModHom (barMod A M) M where
  f := fun x => bEps A M x
  map_add := fun x y => by
    show DirectSum.component k Int M.V _ (epsT A M (x.1 + y.1)) = bEps A M x + bEps A M y
    rw [map_add, map_add]; rfl
  map_smul := fun c x => by
    show DirectSum.component k Int M.V _ (epsT A M (c • x.1)) = c • bEps A M x
    rw [map_smul, map_smul]; rfl
  map_act := fun {p q} a x => by
    show DirectSum.component k Int M.V _ (epsT A M (DirectSum.of A.V p a • x.1)) =
      M.act a (bEps A M x)
    rw [epsT_smul, epsT_val A M (d := q) x, actT_of, comp_of]; rfl
  map_d := fun {p} x => by
    show DirectSum.component k Int M.V _ (epsT A M (dB A M x.1)) = M.d (bEps A M x)
    rw [epsT_dB, epsT_val A M (d := p) x, dM_of, comp_of]; rfl

noncomputable def bIota {d : Int} (x : M.V d) : BV A M d :=
  ⟨iotaT A M (DirectSum.of M.V d x), iotaT_mem A M d x⟩
noncomputable def bS {d : Int} (x : BV A M d) : BV A M (d - 1) := ⟨sT A M x.1, sT_mem A M x.2⟩

abbrev VW (q : Int) : Type := {w : Wd A M // degW A M w = q} →₀ k

def gvOf (X : Int → Type) [∀ p, AddCommGroup (X p)] [∀ p, Module k (X p)] : GradedVect k where
  V := X
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  smul := fun c x => c • x
  add_assoc := fun x y z => add_assoc x y z
  add_comm := fun x y => add_comm x y
  zero_add := fun x => zero_add x
  add_neg_cancel := fun x => add_neg_cancel x
  smul_add := fun c x y => smul_add c x y
  add_smul := fun a b x => add_smul a b x
  smul_smul := fun a b x => mul_smul a b x
  one_smul := fun x => one_smul k x

theorem gc_add (G : GradedVect k) {p q : Int} (h : p = q) (x y : G.V p) :
    gc (X := G.V) h (x + y) = gc (X := G.V) h x + gc (X := G.V) h y := by subst h; rfl
theorem gc_zero (G : GradedVect k) {p q : Int} (h : p = q) :
    gc (X := G.V) h (0 : G.V p) = 0 := by subst h; rfl
theorem gc_smul (G : GradedVect k) {p q : Int} (h : p = q) (c : k) (x : G.V p) :
    gc (X := G.V) h (c • x) = c • gc (X := G.V) h x := by subst h; rfl
theorem gc_neg (G : GradedVect k) {p q : Int} (h : p = q) (x : G.V p) :
    gc (X := G.V) h (-x) = -gc (X := G.V) h x := by subst h; rfl

noncomputable def tT (r : RT A) {q : Int} (v : VW A M q) : BT A M :=
  v.sum (fun w c => Finsupp.single w.1 (c • r))

theorem tT_add_left (r s : RT A) {q : Int} (v : VW A M q) :
    tT A M (r + s) v = tT A M r v + tT A M s v := by
  simp [tT, Finsupp.sum, smul_add, Finsupp.single_add, Finset.sum_add_distrib]
theorem tT_add_right (r : RT A) {q : Int} (v v' : VW A M q) :
    tT A M r (v + v') = tT A M r v + tT A M r v' := by
  unfold tT
  exact Finsupp.sum_add_index' (fun w => by simp) (fun w c c' => by rw [add_smul, Finsupp.single_add])
theorem tT_smul_left (c : k) (r : RT A) {q : Int} (v : VW A M q) :
    tT A M (c • r) v = c • tT A M r v := by
  unfold tT
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr (fun w _ => ?_)
  rw [Finsupp.smul_single, smul_comm]
theorem tT_smul_right (c : k) (r : RT A) {q : Int} (v : VW A M q) :
    tT A M r (c • v) = c • tT A M r v := by
  unfold tT
  rw [Finsupp.sum_smul_index' (fun w => by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr (fun w _ => ?_)
  rw [Finsupp.smul_single, smul_eq_mul, mul_smul]
theorem tT_mul (r s : RT A) {q : Int} (v : VW A M q) :
    tT A M (r * s) v = r • tT A M s v := by
  unfold tT
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr (fun w _ => ?_)
  rw [Finsupp.smul_single, smul_eq_mul, mul_smul_comm]
theorem tT_single (r : RT A) {q : Int} (w : {w : Wd A M // degW A M w = q}) (c : k) :
    tT A M r (Finsupp.single w c) = Finsupp.single w.1 (c • r) := by
  unfold tT
  exact Finsupp.sum_single_index (by simp)
theorem tT_mem {p : Int} {r : RT A} (hr : r ∈ Rdeg A p) {q : Int} (v : VW A M q) :
    tT A M r v ∈ Bdeg A M (p + q) := by
  refine Submodule.sum_mem _ (fun w _ => ?_)
  exact single_mem A M (Rdeg_cast A (by rw [w.2]; ring) (Submodule.smul_mem _ _ hr))

noncomputable def bT {p q : Int} (a : A.V p) (v : VW A M q) : BV A M (p + q) :=
  ⟨tT A M (DirectSum.of A.V p a) v, tT_mem A M (of_mem A p a) v⟩

noncomputable def liftT (W : GradedVect k) (φ : ∀ {p q : Int}, A.V p → VW A M q → W.V (p + q))
    (d : Int) (y : BT A M) : W.V d :=
  y.sum (fun w r => gc (X := W.V) (Int.sub_add_cancel d (degW A M w))
    (φ (DirectSum.component k Int A.V (d - degW A M w) r) (Finsupp.single ⟨w, rfl⟩ 1)))

theorem liftT_add (W : GradedVect k) (φ : ∀ {p q : Int}, A.V p → VW A M q → W.V (p + q))
    (h1 : ∀ {p q : Int} (a₁ a₂ : A.V p) (v : VW A M q), φ (a₁ + a₂) v = φ a₁ v + φ a₂ v)
    (d : Int) (y y' : BT A M) :
    liftT A M W @φ d (y + y') = liftT A M W @φ d y + liftT A M W @φ d y' := by
  have h0 : ∀ {p q : Int} (v : VW A M q), φ (0 : A.V p) v = 0 := by
    intro p q v
    have h := h1 (0 : A.V p) 0 v
    rw [add_zero] at h; simpa using h
  unfold liftT
  refine Finsupp.sum_add_index' (fun w => ?_) (fun w r s => ?_)
  · rw [map_zero, h0, gc_zero]
  · rw [map_add, h1, gc_add]

theorem liftT_smul (W : GradedVect k) (φ : ∀ {p q : Int}, A.V p → VW A M q → W.V (p + q))
    (h1 : ∀ {p q : Int} (a₁ a₂ : A.V p) (v : VW A M q), φ (a₁ + a₂) v = φ a₁ v + φ a₂ v)
    (h3 : ∀ {p q : Int} (c : k) (a : A.V p) (v : VW A M q), φ (c • a) v = c • φ a v)
    (d : Int) (c : k) (y : BT A M) :
    liftT A M W @φ d (c • y) = c • liftT A M W @φ d y := by
  have h0 : ∀ {p q : Int} (v : VW A M q), φ (0 : A.V p) v = 0 := by
    intro p q v
    have h := h1 (0 : A.V p) 0 v
    rw [add_zero] at h; simpa using h
  unfold liftT
  rw [Finsupp.sum_smul_index' (fun w => by rw [map_zero, h0, gc_zero]), Finsupp.smul_sum]
  refine Finsupp.sum_congr (fun w _ => ?_)
  rw [map_smul, h3, gc_smul]

theorem comp_gc {p p' : Int} (h : p = p') (a : A.V p) :
    DirectSum.component k Int A.V p' (DirectSum.of A.V p a) = gc (X := A.V) h a := by
  subst h
  rw [← DirectSum.lof_eq_of k, DirectSum.component.lof_self]; rfl

theorem phi_gc (W : GradedVect k) (φ : ∀ {p q : Int}, A.V p → VW A M q → W.V (p + q))
    {p p' q : Int} (h : p = p') (h' : p' + q = p + q) (a : A.V p) (v : VW A M q) :
    gc (X := W.V) h' (φ (gc (X := A.V) h a) v) = φ a v := by subst h; rfl

theorem liftT_t (W : GradedVect k) (φ : ∀ {p q : Int}, A.V p → VW A M q → W.V (p + q))
    (h1 : ∀ {p q : Int} (a₁ a₂ : A.V p) (v : VW A M q), φ (a₁ + a₂) v = φ a₁ v + φ a₂ v)
    (h2 : ∀ {p q : Int} (a : A.V p) (v₁ v₂ : VW A M q), φ a (v₁ + v₂) = φ a v₁ + φ a v₂)
    (h3 : ∀ {p q : Int} (c : k) (a : A.V p) (v : VW A M q), φ (c • a) v = c • φ a v)
    (h4 : ∀ {p q : Int} (c : k) (a : A.V p) (v : VW A M q), φ a (c • v) = c • φ a v)
    {p q : Int} (a : A.V p) (v : VW A M q) :
    liftT A M W @φ (p + q) (tT A M (DirectSum.of A.V p a) v) = φ a v := by
  have h0 : ∀ {p q : Int} (v : VW A M q), φ (0 : A.V p) v = 0 := by
    intro p q v
    have h := h1 (0 : A.V p) 0 v
    rw [add_zero] at h; simpa using h
  induction v using Finsupp.induction_linear with
  | zero =>
    have h := h2 a (0 : VW A M q) 0
    rw [add_zero] at h
    have e : φ a (0 : VW A M q) = 0 := by simpa using h
    rw [e]; simp [tT, liftT]
  | add v v' hv hv' => rw [tT_add_right, liftT_add A M W @φ h1, hv, hv', h2]
  | single w c =>
    obtain ⟨w0, hw⟩ := w
    subst hw
    rw [tT_single]
    unfold liftT
    rw [Finsupp.sum_single_index (by rw [map_zero, h0, gc_zero])]
    rw [map_smul, comp_gc A (by ring : p = p + degW A M w0 - degW A M w0), h3, gc_smul, phi_gc]
    refine (h4 c a _).symm.trans (congrArg (φ a) ?_)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem g_transfer (W : GradedVect k) (g₁ g₂ : ∀ {d : Int}, BV A M d → W.V d) {d' d : Int}
    (h : d' = d) (z : BV A M d') (z' : BV A M d) (hz : z.1 = z'.1) (e : g₁ z = g₂ z) :
    g₁ z' = g₂ z' := by
  subst h
  have : z = z' := Subtype.ext hz
  subst this; exact e

theorem uniq_aux (W : GradedVect k) (g₁ g₂ : ∀ {d : Int}, BV A M d → W.V d)
    (ha1 : ∀ {d : Int} (x y : BV A M d), g₁ (x + y) = g₁ x + g₁ y)
    (ha2 : ∀ {d : Int} (x y : BV A M d), g₂ (x + y) = g₂ x + g₂ y)
    (hg : ∀ {p q : Int} (a : A.V p) (v : VW A M q), g₁ (bT A M a v) = g₂ (bT A M a v)) :
    ∀ (y : BT A M) (d : Int) (hy : y ∈ Bdeg A M d), g₁ ⟨y, hy⟩ = g₂ ⟨y, hy⟩ := by
  intro y
  induction y using Finsupp.induction with
  | zero =>
    intro d hy
    have z1 : g₁ (0 : BV A M d) = 0 := by
      have h := ha1 (0 : BV A M d) 0
      rw [add_zero] at h; simpa using h
    have z2 : g₂ (0 : BV A M d) = 0 := by
      have h := ha2 (0 : BV A M d) 0
      rw [add_zero] at h; simpa using h
    exact z1.trans z2.symm
  | single_add w r y' hw hr ih =>
    intro d hy
    have hr' : r ∈ Rdeg A (d - degW A M w) := by
      have h := hy w
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hw,
        add_zero] at h
      exact h
    have h1 : Finsupp.single w r ∈ Bdeg A M d := single_mem A M hr'
    have h2 : y' ∈ Bdeg A M d := by
      have h := Submodule.sub_mem _ hy h1
      rwa [add_sub_cancel_left] at h
    have e : (⟨Finsupp.single w r + y', hy⟩ : BV A M d) = ⟨Finsupp.single w r, h1⟩ + ⟨y', h2⟩ := rfl
    rw [e, ha1, ha2, ih d h2]
    congr 1
    obtain ⟨a, ha⟩ := hr'
    refine g_transfer A M W g₁ g₂ (Int.sub_add_cancel d (degW A M w))
      (bT A M a (Finsupp.single ⟨w, rfl⟩ 1)) _ ?_ (hg a _)
    show tT A M (DirectSum.of A.V _ a) (Finsupp.single ⟨w, rfl⟩ 1) = Finsupp.single w r
    rw [tT_single, one_smul, ← ha, DirectSum.lof_eq_of]

noncomputable def barTF : IsTensorFree A (barMod A M) where
  V := gvOf (VW A M)
  t := fun a v => bT A M a v
  t_add_left := fun a₁ a₂ v => Subtype.ext (by
    show tT A M (DirectSum.of A.V _ (a₁ + a₂)) v = _ + _
    rw [map_add]; exact tT_add_left A M _ _ v)
  t_add_right := fun a v₁ v₂ => Subtype.ext (tT_add_right A M _ v₁ v₂)
  t_smul_left := fun c a v => Subtype.ext (by
    show tT A M (DirectSum.of A.V _ (c • a)) v = c • tT A M (DirectSum.of A.V _ a) v
    rw [DirectSum.of_smul]; exact tT_smul_left A M c _ v)
  t_smul_right := fun c a v => Subtype.ext (tT_smul_right A M c _ v)
  t_act := fun {p q r} a b v => Subtype.ext ((val_gc A M _ _).trans (by
    show tT A M (DirectSum.of A.V (p + q) (A.mul a b)) v =
      DirectSum.of A.V p a • tT A M (DirectSum.of A.V q b) v
    exact (congrArg (fun r => tT A M r v) (DirectSum.of_mul_of a b).symm).trans
      (tT_mul A M _ _ v)))
  lift := fun W φ _ _ _ _ {d} x => liftT A M W @φ d x.1
  lift_add := fun W φ h1 _ _ _ {d} x y => liftT_add A M W @φ h1 d x.1 y.1
  lift_smul := fun W φ h1 _ h3 _ {d} c x => liftT_smul A M W @φ h1 h3 d c x.1
  lift_t := fun W φ h1 h2 h3 h4 {p q} a v => liftT_t A M W @φ h1 h2 h3 h4 a v
  lift_uniq := fun W g₁ g₂ ha1 _ ha2 _ hg {d} x =>
    uniq_aux A M W g₁ g₂ ha1 ha2 hg x.1 d x.2

noncomputable def barRes : BarResolution A M where
  B := barMod A M
  eps := barEps A M
  iota := fun x => bIota A M x
  iota_add := fun x y => Subtype.ext (by
    show iotaT A M (DirectSum.of M.V _ (x + y)) = _ + _
    rw [map_add, map_add]; rfl)
  iota_smul := fun c x => Subtype.ext (by
    show iotaT A M (DirectSum.of M.V _ (c • x)) = c • iotaT A M (DirectSum.of M.V _ x)
    rw [DirectSum.of_smul, map_smul])
  eps_iota := fun x => by
    show DirectSum.component k Int M.V _ (epsT A M (iotaT A M (DirectSum.of M.V _ x))) = x
    rw [epsT_iotaT, comp_of]
  s := fun x => bS A M x
  s_add := fun x y => Subtype.ext (map_add _ _ _)
  s_smul := fun c x => Subtype.ext (map_smul _ _ _)
  eps_s := fun x => by
    show DirectSum.component k Int M.V _ (epsT A M (sT A M x.1)) = 0
    rw [epsT_sT, map_zero]
  contracting := fun {d} x => Subtype.ext (by
    refine (congrArg₂ (· + ·) (val_gc A M _ (bD A M (bS A M x)))
      (val_gc A M _ (bS A M (bD A M x)))).trans ?_
    show dB A M (sT A M x.1) + sT A M (dB A M x.1) = x.1 +
      -(iotaT A M (DirectSum.of M.V d (DirectSum.component k Int M.V d (epsT A M x.1))))
    rw [← epsT_val A M (d := d) x, ← sub_eq_add_neg]; exact contr A M x.1)
  barStage := fun _ _ _ => True
  barStage_zero_mem := by intros; trivial
  barStage_add := by intros; trivial
  barStage_neg := by intros; trivial
  barStage_smul := by intros; trivial
  barStage_act := by intros; trivial
  barStage_d := by intros; trivial
  barStage_mono := by intros; trivial
  iota_mem_zero := by intros; trivial
  s_mem_succ := by intros; trivial
  tensorFree := barTF A M

theorem part1 (A : DGAlg k) (M : DGMod A) : Nonempty (BarResolution A M) := ⟨barRes A M⟩

end Bar

section Gen
variable {A : DGAlg k}

theorem gc_gc {X : Int → Type} {p q r : Int} (h1 : p = q) (h2 : q = r) (x : X p) :
    gc h2 (gc h1 x) = gc (h1.trans h2) x := by subst h1; subst h2; rfl
theorem gc_rfl {X : Int → Type} {p : Int} (h : p = p) (x : X p) : gc h x = x := rfl
theorem gc_inj0 (G : GradedVect k) {p q : Int} (h : p = q) (x : G.V p)
    (e : gc (X := G.V) h x = 0) : x = 0 := by subst h; exact e
theorem gc_fun {X Y : Int → Type} (f : ∀ d, X d → Y d) {p q : Int} (h : p = q) (x : X p) :
    f q (gc h x) = gc h (f p x) := by subst h; rfl
theorem gc_sum (G : GradedVect k) {p q : Int} (h : p = q) {ι : Type} (s : Finset ι)
    (f : ι → G.V p) : gc (X := G.V) h (∑ j ∈ s, f j) = ∑ j ∈ s, gc (X := G.V) h (f j) := by
  subst h; rfl

theorem finSum_eq (G : GradedVect k) {d : Int} : ∀ {r : Nat} (f : Fin r → G.V d),
    finSum G f = ∑ j, f j
  | 0, f => by simp [finSum]; rfl
  | r + 1, f => by
    rw [Fin.sum_univ_succ, ← finSum_eq G (fun j => f j.succ)]; rfl

variable (N : DGMod A)

theorem act_add_l {p q : Int} (a b : A.V p) (m : N.V q) :
    N.act (a + b) m = N.act a m + N.act b m := N.act_add_left a b m
theorem act_add_r {p q : Int} (a : A.V p) (m n : N.V q) :
    N.act a (m + n) = N.act a m + N.act a n := N.act_add_right a m n
theorem act_smul_l {p q : Int} (c : k) (a : A.V p) (m : N.V q) :
    N.act (c • a) m = c • N.act a m := N.act_smul_left c a m
theorem act_smul_r {p q : Int} (c : k) (a : A.V p) (m : N.V q) :
    N.act a (c • m) = c • N.act a m := N.act_smul_right c a m
theorem act_zero_l {p q : Int} (m : N.V q) : N.act (0 : A.V p) m = 0 := by
  have h := act_add_l N (0 : A.V p) 0 m
  rw [add_zero] at h; simpa using h
theorem act_zero_r {p q : Int} (a : A.V p) : N.act a (0 : N.V q) = 0 := by
  have h := act_add_r N a (0 : N.V q) 0
  rw [add_zero] at h; simpa using h
def actHom {p : Int} (a : A.V p) (q : Int) : N.V q →+ N.V (p + q) :=
  AddMonoidHom.mk' (fun m => N.act a m) (fun m n => N.act_add_right a m n)
theorem act_sum {p q : Int} (a : A.V p) {ι : Type} (s : Finset ι) (f : ι → N.V q) :
    N.act a (∑ j ∈ s, f j) = ∑ j ∈ s, N.act a (f j) := map_sum (actHom N a q) f s
theorem act_neg_r {p q : Int} (a : A.V p) (m : N.V q) : N.act a (-m) = -N.act a m :=
  map_neg (actHom N a q) m
def dHom (q : Int) : N.V q →+ N.V (q + 1) :=
  AddMonoidHom.mk' (fun m => N.d m) (fun m n => N.d_add m n)
theorem d_add' {q : Int} (m n : N.V q) : N.d (m + n) = N.d m + N.d n := N.d_add m n
theorem d_zero' {q : Int} : N.d (0 : N.V q) = 0 := map_zero (dHom N q)
theorem d_neg' {q : Int} (m : N.V q) : N.d (-m) = -N.d m := map_neg (dHom N q) m
theorem d_sub' {q : Int} (m n : N.V q) : N.d (m - n) = N.d m - N.d n := map_sub (dHom N q) m n
theorem d_smul' {q : Int} (c : k) (m : N.V q) : N.d (c • m) = c • N.d m := N.d_smul c m
theorem d_sum {q : Int} {ι : Type} (s : Finset ι) (f : ι → N.V q) :
    N.d (∑ j ∈ s, f j) = ∑ j ∈ s, N.d (f j) := map_sum (dHom N q) f s
theorem d_sq' {q : Int} (m : N.V q) : N.d (N.d m) = 0 := N.d_sq m

theorem act_gc_r {p q q' : Int} (h : q = q') (a : A.V p) (m : N.V q) :
    N.act a (gc (X := N.V) h m) = gc (X := N.V) (congrArg (p + ·) h) (N.act a m) := by
  subst h; rfl
theorem act_gc_l {p p' q : Int} (h : p = p') (a : A.V p) (m : N.V q) :
    N.act (gc (X := A.V) h a) m = gc (X := N.V) (congrArg (· + q) h) (N.act a m) := by
  subst h; rfl
theorem d_gc {q q' : Int} (h : q = q') (m : N.V q) :
    N.d (gc (X := N.V) h m) = gc (X := N.V) (congrArg (· + 1) h) (N.d m) := by
  subst h; rfl
theorem act_assoc' {p q r : Int} (a : A.V p) (b : A.V q) (m : N.V r) :
    N.act a (N.act b m) = gc (X := N.V) (Int.add_assoc p q r) (N.act (A.mul a b) m) :=
  (N.act_assoc a b m).symm
theorem one_act' {p : Int} (m : N.V p) : gc (X := N.V) (Int.zero_add p) (N.act A.one m) = m :=
  N.one_act m
theorem d_act' {p q : Int} (a : A.V p) (m : N.V q) :
    N.d (N.act a m) = gc (X := N.V) (by omega : (p + 1) + q = p + q + 1) (N.act (A.d a) m) +
      (sign p : k) • gc (X := N.V) (by omega : p + (q + 1) = p + q + 1) (N.act a (N.d m)) :=
  N.d_act a m

end Gen

section NotSF
variable {A : DGAlg k}

theorem not_sf (M : DGMod A) (c : A.V 0) (hc : c ≠ 0)
    (hact : ∀ {p q : Int} (h : 0 = p) (x : M.V q), M.act (gc (X := A.V) h c) x = 0)
    (d0 : Int) (x0 : M.V d0) (hx0 : x0 ≠ 0) : ¬ IsFiniteSemiFree M := by
  rintro ⟨p, ⟨F⟩⟩
  have hrank : ∀ i : Fin p, F.rank i = 0 := by
    intro i
    by_contra hne
    let j0 : Fin (F.rank i) := ⟨0, Nat.pos_of_ne_zero hne⟩
    classical
    let c₁ : ∀ j : Fin (F.rank i), A.V (F.genDeg i j0 - F.genDeg i j) := fun j =>
      if h : j = j0 then gc (X := A.V) (by rw [h]; ring) c else 0
    have key := F.decomp_uniq i (F.genDeg i j0) M.zero M.zero c₁ (fun _ => 0)
      (F.stage_zero_mem _ _) (F.stage_zero_mem _ _)
      (congrArg (fun f => M.add M.zero (finSum M.toGradedVect f)) (funext fun j => by
        show gc (X := M.V) _ (M.act (c₁ j) (F.gen i j)) = gc (X := M.V) _ (M.act 0 (F.gen i j))
        rw [act_zero_l]
        by_cases h : j = j0
        · simp only [c₁, dif_pos h]; rw [hact]
        · simp only [c₁, dif_neg h]; rw [act_zero_l]))
    have h2 := key.2 j0
    simp only [c₁, dif_pos] at h2
    exact hc (gc_inj0 A.toGradedVect _ _ h2)
  have hz : ∀ n (hn : n < p + 1) d x, F.stage ⟨n, hn⟩ d x → x = 0 := by
    intro n
    induction n with
    | zero => intro hn d x hx; exact (F.stage_bot d x).mp hx
    | succ n ih =>
      intro hn d x hx
      have hi : n < p := by omega
      have e := F.decomp_eq ⟨n, hi⟩ d x hx
      have y0 := ih (by omega) d _ (F.decompY_mem ⟨n, hi⟩ d x hx)
      have hr : F.rank ⟨n, hi⟩ = 0 := hrank _
      rw [e, y0, finSum_eq]
      show (0 : M.V d) + _ = 0
      rw [zero_add]
      exact Finset.sum_eq_zero (fun j _ => absurd j.2 (by omega))
  exact hx0 (hz p (Nat.lt_succ_self p) d0 x0 (F.stage_top d0 x0))

end NotSF

theorem part4a : IsFinDimDegZero (dualNumbersTrivMod k) := by
  refine ⟨fun d hd x => funext fun h => absurd h hd, 1, fun x _ => x rfl, fun v _ => v 0,
    fun x y i => rfl, fun c x i => rfl, fun x => rfl, fun v => ?_⟩
  funext i
  exact congrArg v (Subsingleton.elim _ _)

theorem part4b : ¬ IsFiniteSemiFree (dualNumbersTrivMod k) := by
  refine not_sf (dualNumbersTrivMod k) (fun _ => ((0 : k), (1 : k))) ?_ ?_ 0 (fun _ => (1 : k)) ?_
  · intro h
    have h2 := congrArg Prod.snd (congrFun h rfl)
    exact one_ne_zero h2
  · intro p q h x
    subst h
    funext hq
    show (if hp : (0 : Int) = 0 then ((0 : k), (1 : k)).1 * x _ else 0) = 0
    simp
  · intro h
    exact one_ne_zero (congrFun h rfl)

theorem part5b : ¬ IsFiniteSemiFree (prodFieldLeftMod k) := by
  refine not_sf (prodFieldLeftMod k) (fun _ => ((0 : k), (1 : k))) ?_ ?_ 0 (fun _ => (1 : k)) ?_
  · intro h
    have h2 := congrArg Prod.snd (congrFun h rfl)
    exact one_ne_zero h2
  · intro p q h x
    subst h
    funext hq
    show (if hp : (0 : Int) = 0 then ((0 : k), (1 : k)).1 * x _ else 0) = 0
    simp
  · intro h
    exact one_ne_zero (congrFun h rfl)

section BRGen
variable {A : DGAlg k} {M : DGMod A}

theorem gc_symm {X : Int → Type} {p q : Int} (h : p = q) {x : X p} {y : X q} (e : gc h x = y) :
    x = gc h.symm y := by subst h; exact e

section Hom
variable {N : DGMod A} (φ : DGModHom M N)
def homHom (d : Int) : M.V d →+ N.V d :=
  AddMonoidHom.mk' (fun m => φ.f m) (fun m n => φ.map_add m n)
theorem hom_add {d : Int} (x y : M.V d) : φ.f (x + y) = φ.f x + φ.f y := φ.map_add x y
theorem hom_zero {d : Int} : φ.f (0 : M.V d) = 0 := map_zero (homHom φ d)
theorem hom_neg {d : Int} (x : M.V d) : φ.f (-x) = -φ.f x := map_neg (homHom φ d) x
theorem hom_sub {d : Int} (x y : M.V d) : φ.f (x - y) = φ.f x - φ.f y := map_sub (homHom φ d) x y
theorem hom_smul {d : Int} (c : k) (x : M.V d) : φ.f (c • x) = c • φ.f x := φ.map_smul c x
theorem hom_gc {d d' : Int} (h : d = d') (x : M.V d) :
    φ.f (gc (X := M.V) h x) = gc (X := N.V) h (φ.f x) := by subst h; rfl
end Hom

variable (BR : BarResolution A M)

def iotaHom (d : Int) : M.V d →+ BR.B.V d :=
  AddMonoidHom.mk' (fun m => BR.iota m) (fun m n => BR.iota_add m n)
def sHom (d : Int) : BR.B.V d →+ BR.B.V (d - 1) :=
  AddMonoidHom.mk' (fun m => BR.s m) (fun m n => BR.s_add m n)
theorem iota_add' {d : Int} (x y : M.V d) : BR.iota (x + y) = BR.iota x + BR.iota y :=
  BR.iota_add x y
theorem iota_smul' {d : Int} (c : k) (x : M.V d) : BR.iota (c • x) = c • BR.iota x :=
  BR.iota_smul c x
theorem iota_zero {d : Int} : BR.iota (0 : M.V d) = 0 := map_zero (iotaHom BR d)
theorem iota_gc {d d' : Int} (h : d = d') (x : M.V d) :
    BR.iota (gc (X := M.V) h x) = gc (X := BR.B.V) h (BR.iota x) := by subst h; rfl
theorem s_zero {d : Int} : BR.s (0 : BR.B.V d) = 0 := map_zero (sHom BR d)
theorem bar_gc (n : Nat) {d d' : Int} (h : d = d') (y : BR.B.V d) (hy : BR.barStage n d y) :
    BR.barStage n d' (gc (X := BR.B.V) h y) := by subst h; exact hy
theorem bar_le {n m : Nat} (h : n ≤ m) {d : Int} (y : BR.B.V d) (hy : BR.barStage n d y) :
    BR.barStage m d y := by
  induction h with
  | refl => exact hy
  | step _ ih => exact BR.barStage_mono _ _ _ ih
theorem contr' {d : Int} (x : BR.B.V d) :
    gc (X := BR.B.V) (by omega : (d - 1) + 1 = d) (BR.B.d (BR.s x)) +
      gc (X := BR.B.V) (by omega : (d + 1) - 1 = d) (BR.s (BR.B.d x)) =
      x + -(BR.iota (BR.eps.f x)) := BR.contracting x

theorem d_iota {d : Int} (x : M.V d) : BR.B.d (BR.iota x) = BR.iota (M.d x) := by
  have C1 := contr' BR (BR.iota x)
  rw [BR.eps_iota, add_neg_cancel] at C1
  have e1 := eq_neg_of_add_eq_zero_right C1
  have e2 := congrArg (fun y => BR.B.d y) e1
  simp only [d_gc, d_neg', d_sq', gc_zero, neg_zero] at e2
  have e3 : BR.B.d (BR.s (BR.B.d (BR.iota x))) = 0 := gc_inj0 _ _ _ e2
  have C2 := contr' BR (BR.B.d (BR.iota x))
  rw [e3, d_sq', s_zero, gc_zero, gc_zero, add_zero] at C2
  have e4 := add_neg_eq_zero.mp C2.symm
  rw [e4, BR.eps.map_d, BR.eps_iota]

end BRGen

section PF

def eL : (prodFieldAlg k).V 0 := fun _ => ((1 : k), (0 : k))

theorem pf_act_eq {q : Int} (a : (prodFieldAlg k).V 0) (x : (prodFieldLeftMod k).V q) :
    (prodFieldLeftMod k).act a x = (a rfl).1 • (prodFieldLeftMod k).act (prodFieldAlg k).one x := by
  funext h
  show (if hp : (0 : Int) = 0 then (a hp).1 * x _ else 0) =
    (a rfl).1 * (if hp : (0 : Int) = 0 then ((1 : k), (1 : k)).1 * x _ else 0)
  simp

theorem pf_mul_eq (a : (prodFieldAlg k).V 0) :
    (prodFieldAlg k).mul a eL = (a rfl).1 • (prodFieldAlg k).mul (prodFieldAlg k).one eL := by
  funext h
  show (if hp : (0 : Int) = 0 then ((a hp).1 * ((1 : k), (0 : k)).1, (a hp).2 * ((1 : k), (0 : k)).2)
      else (0, 0)) =
    ((a rfl).1 * (if hp : (0 : Int) = 0 then (((1 : k), (1 : k)).1 * ((1 : k), (0 : k)).1,
      ((1 : k), (1 : k)).2 * ((1 : k), (0 : k)).2) else (0, 0)).1,
     (a rfl).1 * (if hp : (0 : Int) = 0 then (((1 : k), (1 : k)).1 * ((1 : k), (0 : k)).1,
      ((1 : k), (1 : k)).2 * ((1 : k), (0 : k)).2) else (0, 0)).2)
  simp

theorem pf_act_eL {q : Int} (x : (prodFieldLeftMod k).V q) :
    (prodFieldLeftMod k).act eL x = (prodFieldLeftMod k).act (prodFieldAlg k).one x := by
  funext h
  show (if hp : (0 : Int) = 0 then ((1 : k), (0 : k)).1 * x _ else 0) =
    (if hp : (0 : Int) = 0 then ((1 : k), (1 : k)).1 * x _ else 0)
  simp

variable (BR : BarResolution (prodFieldAlg k) (prodFieldLeftMod k))

noncomputable def secPF : DGModHom (prodFieldLeftMod k) BR.B where
  f := fun {p} x => gc (X := BR.B.V) (Int.zero_add p) (BR.B.act eL (BR.iota x))
  map_add := fun x y => by
    show gc (X := BR.B.V) _ (BR.B.act eL (BR.iota (x + y))) = gc (X := BR.B.V) _ _ + gc (X := BR.B.V) _ _
    rw [iota_add', act_add_r, gc_add]
  map_smul := fun c x => by
    show gc (X := BR.B.V) _ (BR.B.act eL (BR.iota (c • x))) = c • gc (X := BR.B.V) _ _
    rw [iota_smul', act_smul_r, gc_smul]
  map_act := fun {p q} a x => by
    show gc (X := BR.B.V) _ (BR.B.act eL (BR.iota ((prodFieldLeftMod k).act a x))) =
      BR.B.act a (gc (X := BR.B.V) _ (BR.B.act eL (BR.iota x)))
    by_cases hp : p = 0
    · subst hp
      have h1 : (prodFieldLeftMod k).act (prodFieldAlg k).one x = gc (Int.zero_add q).symm x :=
        gc_symm _ (one_act' (prodFieldLeftMod k) x)
      have h2 : (prodFieldAlg k).mul (prodFieldAlg k).one eL = gc (Int.zero_add 0).symm eL :=
        gc_symm (Int.zero_add 0) ((prodFieldAlg k).one_mul eL)
      rw [pf_act_eq a x, h1, iota_smul', act_smul_r, gc_smul, iota_gc, act_gc_r, act_gc_r,
        act_assoc', pf_mul_eq, act_smul_l, h2, act_gc_l]
      simp only [gc_gc, gc_smul, gc_rfl]
    · have ha : a = 0 := funext fun h => absurd h hp
      rw [ha, act_zero_l, act_zero_l, iota_zero, act_zero_r, gc_zero]
  map_d := fun {p} x => by
    show gc (X := BR.B.V) _ (BR.B.act eL (BR.iota ((prodFieldLeftMod k).d x))) =
      BR.B.d (gc (X := BR.B.V) _ (BR.B.act eL (BR.iota x)))
    have h1 : (prodFieldLeftMod k).d x = 0 := rfl
    have h2 : (prodFieldAlg k).d eL = 0 := rfl
    rw [d_gc, d_act', d_iota, h1, h2, iota_zero, act_zero_r, act_zero_l]
    simp only [gc_zero, smul_zero, add_zero]

theorem part5a : ∃ σ : DGModHom (prodFieldLeftMod k) BR.B,
    (∀ d (x : (prodFieldLeftMod k).V d), BR.eps.f (σ.f x) = x) ∧
    (∀ d (x : (prodFieldLeftMod k).V d), BR.barStage 0 d (σ.f x)) := by
  refine ⟨secPF BR, fun d x => ?_, fun d x => ?_⟩
  · show BR.eps.f (gc (X := BR.B.V) _ (BR.B.act eL (BR.iota x))) = x
    rw [hom_gc, BR.eps.map_act, BR.eps_iota, pf_act_eL]
    exact one_act' _ x
  · exact bar_gc BR 0 _ _ (BR.barStage_act 0 eL _ (BR.iota_mem_zero x))

end PF

section Comb
variable {A : DGAlg k}

noncomputable def comb (N : DGMod A) {r : Nat} (e : Fin r → Int) (d : Int)
    (c : ∀ j, A.V (d - e j)) (g : ∀ j, N.V (e j)) : N.V d :=
  ∑ j, gc (X := N.V) (Int.sub_add_cancel d (e j)) (N.act (c j) (g j))

theorem comb_add (N : DGMod A) {r : Nat} (e : Fin r → Int) (d : Int)
    (c1 c2 : ∀ j, A.V (d - e j)) (g : ∀ j, N.V (e j)) :
    comb N e d (fun j => c1 j + c2 j) g = comb N e d c1 g + comb N e d c2 g := by
  unfold comb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [act_add_l, gc_add]

theorem comb_smul (N : DGMod A) {r : Nat} (e : Fin r → Int) (d : Int) (a : k)
    (c : ∀ j, A.V (d - e j)) (g : ∀ j, N.V (e j)) :
    comb N e d (fun j => a • c j) g = a • comb N e d c g := by
  unfold comb
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [act_smul_l, gc_smul]

theorem act_comb (N : DGMod A) {r : Nat} (e : Fin r → Int) (d : Int)
    (c : ∀ j, A.V (d - e j)) (g : ∀ j, N.V (e j)) {q : Int} (a : A.V q) :
    N.act a (comb N e d c g) = comb N e (q + d)
      (fun j => gc (X := A.V) (by ring : q + (d - e j) = q + d - e j) (A.mul a (c j))) g := by
  unfold comb
  rw [act_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [act_gc_r, act_assoc', act_gc_l]
  simp only [gc_gc]

theorem d_comb (N : DGMod A) {r : Nat} (e : Fin r → Int) (d : Int)
    (c : ∀ j, A.V (d - e j)) (g : ∀ j, N.V (e j)) :
    N.d (comb N e d c g) =
      comb N e (d + 1)
        (fun j => gc (X := A.V) (by ring : d - e j + 1 = d + 1 - e j) (A.d (c j))) g +
      comb N (fun j => e j + 1) (d + 1)
        (fun j => (sign (d - e j) : k) •
          gc (X := A.V) (by ring : d - e j = d + 1 - (e j + 1)) (c j)) (fun j => N.d (g j)) := by
  unfold comb
  rw [d_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [d_gc, d_act', gc_add, gc_smul, act_gc_l, act_smul_l, gc_smul, act_gc_l]
  simp only [gc_gc]

theorem S_gc {X : Int → Type} (S : ∀ d, X d → Prop) {d d' : Int} (h : d = d') {x : X d}
    (hx : S d x) : S d' (gc h x) := by subst h; exact hx

theorem S_sum (N : DGMod A) (S : ∀ d, N.V d → Prop) (S0 : ∀ d, S d 0)
    (Sadd : ∀ d x y, S d x → S d y → S d (x + y)) {d : Int} {ι : Type} (s : Finset ι)
    (f : ι → N.V d) (hf : ∀ j ∈ s, S d (f j)) : S d (∑ j ∈ s, f j) :=
  Finset.sum_induction f (S d) (Sadd d) (S0 d) hf

theorem S_comb (N : DGMod A) (S : ∀ d, N.V d → Prop) (S0 : ∀ d, S d 0)
    (Sadd : ∀ d x y, S d x → S d y → S d (x + y))
    (Sact : ∀ {q d : Int} (a : A.V q) (x : N.V d), S d x → S (q + d) (N.act a x))
    {r : Nat} (e : Fin r → Int) (d : Int) (c : ∀ j, A.V (d - e j)) (g : ∀ j, N.V (e j))
    (hg : ∀ j, S (e j) (g j)) : S d (comb N e d c g) :=
  S_sum N S S0 Sadd _ _ (fun j _ => S_gc S _ (Sact _ _ (hg j)))

theorem t_sum {M N : DGMod A} (S : ∀ d, M.V d → Prop) (t : ∀ d, M.V d → N.V d)
    (S0 : ∀ d, S d 0) (Sadd : ∀ d x y, S d x → S d y → S d (x + y))
    (t_add : ∀ d x y, S d x → S d y → t d (x + y) = t d x + t d y) {d : Int} {ι : Type}
    (s : Finset ι) (f : ι → M.V d) (hf : ∀ j ∈ s, S d (f j)) :
    t d (∑ j ∈ s, f j) = ∑ j ∈ s, t d (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := t_add d 0 0 (S0 d) (S0 d)
    rw [add_zero] at h
    simpa using h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      t_add _ _ _ (hf a (Finset.mem_insert_self a s))
        (S_sum M S S0 Sadd s f (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem t_comb {M N : DGMod A} (S : ∀ d, M.V d → Prop) (t : ∀ d, M.V d → N.V d)
    (S0 : ∀ d, S d 0) (Sadd : ∀ d x y, S d x → S d y → S d (x + y))
    (Sact : ∀ {q d : Int} (a : A.V q) (x : M.V d), S d x → S (q + d) (M.act a x))
    (t_add : ∀ d x y, S d x → S d y → t d (x + y) = t d x + t d y)
    (t_act : ∀ {q d : Int} (a : A.V q) (x : M.V d), S d x → t (q + d) (M.act a x) = N.act a (t d x))
    {r : Nat} (e : Fin r → Int) (d : Int) (c : ∀ j, A.V (d - e j)) (g : ∀ j, M.V (e j))
    (hg : ∀ j, S (e j) (g j)) :
    t d (comb M e d c g) = comb N e d c (fun j => t (e j) (g j)) := by
  unfold comb
  rw [t_sum S t S0 Sadd t_add _ _ (fun j _ => S_gc S _ (Sact _ _ (hg j)))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [gc_fun t, t_act _ _ (hg j)]

variable {M : DGMod A} {p : Nat} (F : SemiFreeFiltration M p) (BR : BarResolution A M)

structure Good (S : ∀ d, M.V d → Prop) (t : ∀ d, M.V d → BR.B.V d) (m : Nat) : Prop where
  t_add : ∀ d x y, S d x → S d y → t d (x + y) = t d x + t d y
  t_smul : ∀ d (c : k) x, S d x → t d (c • x) = c • t d x
  t_act : ∀ {q d : Int} (a : A.V q) (x : M.V d), S d x → t (q + d) (M.act a x) = BR.B.act a (t d x)
  t_d : ∀ d x, S d x → t (d + 1) (M.d x) = BR.B.d (t d x)
  t_eps : ∀ d x, S d x → BR.eps.f (t d x) = x
  t_bar : ∀ d x, S d x → BR.barStage m d (t d x)

noncomputable def bgen (t : ∀ d, M.V d → BR.B.V d) (i : Fin p) (j : Fin (F.rank i)) :
    BR.B.V (F.genDeg i j) :=
  BR.iota (F.gen i j) + gc (X := BR.B.V) (by omega : F.genDeg i j + 1 - 1 = F.genDeg i j)
    (BR.s (t (F.genDeg i j + 1) (M.d (F.gen i j)) - BR.B.d (BR.iota (F.gen i j))))

theorem eps_s' {d : Int} (x : BR.B.V d) : BR.eps.f (BR.s x) = 0 := BR.eps_s x

section BG
variable (t : ∀ d, M.V d → BR.B.V d) (i : Fin p) (m : Nat)
  (hG : Good BR (F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩) t m)
include hG

theorem t_zero (d : Int) : t d 0 = 0 := by
  have h := hG.t_add d 0 0 (F.stage_zero_mem _ _) (F.stage_zero_mem _ _)
  rw [add_zero] at h
  simpa using h

theorem bgen_key (j : Fin (F.rank i)) :
    gc (X := BR.B.V) (by omega : (F.genDeg i j + 1 - 1) + 1 = F.genDeg i j + 1)
      (BR.B.d (BR.s (t (F.genDeg i j + 1) (M.d (F.gen i j)) - BR.B.d (BR.iota (F.gen i j))))) =
    t (F.genDeg i j + 1) (M.d (F.gen i j)) - BR.B.d (BR.iota (F.gen i j)) := by
  have hS := F.gen_d_mem i j
  have w_eps : BR.eps.f (t (F.genDeg i j + 1) (M.d (F.gen i j)) - BR.B.d (BR.iota (F.gen i j))) = 0 := by
    rw [hom_sub, hG.t_eps _ _ hS, BR.eps.map_d, BR.eps_iota, sub_self]
  have w_d : BR.B.d (t (F.genDeg i j + 1) (M.d (F.gen i j)) - BR.B.d (BR.iota (F.gen i j))) = 0 := by
    rw [d_sub', ← hG.t_d _ _ hS, d_sq' BR.B, d_sq' M, t_zero F BR t i m hG, sub_zero]
  have C := contr' BR (t (F.genDeg i j + 1) (M.d (F.gen i j)) - BR.B.d (BR.iota (F.gen i j)))
  rw [w_d, s_zero, gc_zero, add_zero, w_eps, iota_zero, neg_zero, add_zero] at C
  exact C

theorem bgen_d (j : Fin (F.rank i)) :
    BR.B.d (bgen F BR t i j) = t (F.genDeg i j + 1) (M.d (F.gen i j)) := by
  unfold bgen
  rw [d_add', d_gc, bgen_key F BR t i m hG j]
  abel

theorem bgen_eps (j : Fin (F.rank i)) : BR.eps.f (bgen F BR t i j) = F.gen i j := by
  unfold bgen
  rw [hom_add, hom_gc, BR.eps_iota, eps_s', gc_zero, add_zero]

theorem bgen_bar (j : Fin (F.rank i)) : BR.barStage (m + 1) (F.genDeg i j) (bgen F BR t i j) := by
  have hS := F.gen_d_mem i j
  have hw : BR.barStage m _
      (t (F.genDeg i j + 1) (M.d (F.gen i j)) + -(BR.B.d (BR.iota (F.gen i j)))) :=
    BR.barStage_add m _ _ _ (hG.t_bar _ _ hS) (BR.barStage_neg m _ _ (BR.barStage_d m _
      (bar_le BR (Nat.zero_le m) _ (BR.iota_mem_zero (F.gen i j)))))
  rw [← sub_eq_add_neg] at hw
  exact BR.barStage_add _ _ _ _ (bar_le BR (Nat.zero_le _) _ (BR.iota_mem_zero (F.gen i j)))
    (bar_gc BR _ _ _ (BR.s_mem_succ m _ hw))

end BG

theorem decomp_eq' (i : Fin p) (d : Int) (x : M.V d)
    (hx : F.stage ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ d x) :
    x = F.decompY i d x hx + comb M (F.genDeg i) d (F.decompC i d x hx) (F.gen i) := by
  have e := F.decomp_eq i d x hx
  rw [finSum_eq] at e
  exact e

theorem decomp_uniq' (i : Fin p) {d : Int} {y₁ y₂ : M.V d}
    {c₁ c₂ : ∀ j : Fin (F.rank i), A.V (d - F.genDeg i j)}
    (h1 : F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d y₁)
    (h2 : F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d y₂)
    (e : y₁ + comb M (F.genDeg i) d c₁ (F.gen i) = y₂ + comb M (F.genDeg i) d c₂ (F.gen i)) :
    y₁ = y₂ ∧ ∀ j, c₁ j = c₂ j :=
  F.decomp_uniq i d y₁ y₂ c₁ c₂ h1 h2 (by rw [finSum_eq, finSum_eq]; exact e)

open Classical in
noncomputable def stepT (t : ∀ d, M.V d → BR.B.V d) (i : Fin p)
    (b : ∀ j : Fin (F.rank i), BR.B.V (F.genDeg i j)) : ∀ d, M.V d → BR.B.V d := fun d x =>
  if hx : F.stage ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ d x then
    t d (F.decompY i d x hx) + comb BR.B (F.genDeg i) d (F.decompC i d x hx) b
  else 0

theorem stepT_rep (t : ∀ d, M.V d → BR.B.V d) (i : Fin p)
    (b : ∀ j : Fin (F.rank i), BR.B.V (F.genDeg i j)) {d : Int} {y : M.V d}
    (c : ∀ j : Fin (F.rank i), A.V (d - F.genDeg i j))
    (hy : F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d y) :
    stepT F BR t i b d (y + comb M (F.genDeg i) d c (F.gen i)) =
      t d y + comb BR.B (F.genDeg i) d c b := by
  have hx : F.stage ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ d (y + comb M (F.genDeg i) d c (F.gen i)) :=
    F.stage_add _ _ _ _ (F.stage_mono i d y hy)
      (S_comb M (F.stage ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (F.stage_zero_mem _) (F.stage_add _)
        (fun a x h => F.stage_act _ a x h) _ _ _ _ (F.gen_mem i))
  unfold stepT
  rw [dif_pos hx]
  obtain ⟨h1, h2⟩ := decomp_uniq' F i (F.decompY_mem i d _ hx) hy (decomp_eq' F i d _ hx).symm
  rw [h1, funext h2]

theorem good_step (t : ∀ d, M.V d → BR.B.V d) (i : Fin p) (m : Nat)
    (hG : Good BR (F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩) t m) :
    Good BR (F.stage ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (stepT F BR t i (bgen F BR t i)) (m + 1) := by
  have rep : ∀ d x, F.stage ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ d x →
      ∃ (y : M.V d) (c : ∀ j : Fin (F.rank i), A.V (d - F.genDeg i j)),
        F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d y ∧ x = y + comb M (F.genDeg i) d c (F.gen i) :=
    fun d x hx => ⟨_, _, F.decompY_mem i d x hx, decomp_eq' F i d x hx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d x x' hx hx'
    obtain ⟨y1, c1, hy1, rfl⟩ := rep d x hx
    obtain ⟨y2, c2, hy2, rfl⟩ := rep d x' hx'
    have e1 : (y1 + comb M (F.genDeg i) d c1 (F.gen i)) + (y2 + comb M (F.genDeg i) d c2 (F.gen i))
        = (y1 + y2) + comb M (F.genDeg i) d (fun j => c1 j + c2 j) (F.gen i) := by
      rw [comb_add]; abel
    rw [e1, stepT_rep F BR t i _ _ (show F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d (y1 + y2) from F.stage_add _ _ _ _ hy1 hy2), stepT_rep F BR t i _ _ hy1,
      stepT_rep F BR t i _ _ hy2, hG.t_add _ _ _ hy1 hy2, comb_add]
    abel
  · intro d c' x hx
    obtain ⟨y, c, hy, rfl⟩ := rep d x hx
    have e1 : c' • (y + comb M (F.genDeg i) d c (F.gen i))
        = c' • y + comb M (F.genDeg i) d (fun j => c' • c j) (F.gen i) := by
      rw [comb_smul, smul_add]
    rw [e1, stepT_rep F BR t i _ _ (show F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d (c' • y) from F.stage_smul _ _ _ _ hy), stepT_rep F BR t i _ _ hy,
      hG.t_smul _ _ _ hy, comb_smul, smul_add]
  · intro q d a x hx
    obtain ⟨y, c, hy, rfl⟩ := rep d x hx
    rw [act_add_r, act_comb, stepT_rep F BR t i _ _ (F.stage_act _ a y hy),
      stepT_rep F BR t i _ _ hy, hG.t_act a y hy, act_add_r, act_comb]
  · intro d x hx
    obtain ⟨y, c, hy, rfl⟩ := rep d x hx
    have hS0' := F.stage_zero_mem ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    have hSa : ∀ d (x y : M.V d), F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d x → F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d y → F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d (x + y) :=
      F.stage_add ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    have hS0 : ∀ d, F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩ d (0 : M.V d) := hS0'
    have hc2 := S_comb M (F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩) hS0 hSa
        (fun a x h => F.stage_act _ a x h) (fun j => F.genDeg i j + 1) (d + 1)
        (fun j => (sign (d - F.genDeg i j) : k) •
          gc (X := A.V) (by ring : d - F.genDeg i j = d + 1 - (F.genDeg i j + 1)) (c j))
        (fun j => M.d (F.gen i j)) (fun j => F.gen_d_mem i j)
    have e1 : M.d (y + comb M (F.genDeg i) d c (F.gen i)) =
        (M.d y + comb M (fun j => F.genDeg i j + 1) (d + 1)
          (fun j => (sign (d - F.genDeg i j) : k) •
            gc (X := A.V) (by ring : d - F.genDeg i j = d + 1 - (F.genDeg i j + 1)) (c j))
          (fun j => M.d (F.gen i j))) +
        comb M (F.genDeg i) (d + 1)
          (fun j => gc (X := A.V) (by ring : d - F.genDeg i j + 1 = d + 1 - F.genDeg i j)
            (A.d (c j))) (F.gen i) := by
      rw [d_add', d_comb]; abel
    rw [e1, stepT_rep F BR t i _ _ (hSa _ _ _ (F.stage_d _ y hy) hc2),
      hG.t_add _ _ _ (F.stage_d _ y hy) hc2, hG.t_d _ _ hy,
      t_comb (F.stage ⟨i.1, Nat.lt_succ_of_lt i.2⟩) t hS0 hSa (fun a x h => F.stage_act _ a x h)
        hG.t_add hG.t_act _ _ _ _ (fun j => F.gen_d_mem i j),
      stepT_rep F BR t i _ _ hy, d_add', d_comb,
      show (fun j => BR.B.d (bgen F BR t i j)) =
        fun j => t (F.genDeg i j + 1) (M.d (F.gen i j)) from
        funext (fun j => bgen_d F BR t i m hG j)]
    abel
  · intro d x hx
    obtain ⟨y, c, hy, rfl⟩ := rep d x hx
    have h : BR.eps.f (comb BR.B (F.genDeg i) d c (bgen F BR t i)) =
        comb M (F.genDeg i) d c (fun j => BR.eps.f (bgen F BR t i j)) :=
      t_comb (fun _ _ => True) (fun d x => BR.eps.f x) (fun _ => trivial)
        (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun d x y _ _ => hom_add BR.eps x y)
        (fun a x _ => BR.eps.map_act a x) _ _ _ _ (fun _ => trivial)
    rw [stepT_rep F BR t i _ _ hy, hom_add, hG.t_eps _ _ hy, h,
      show (fun j => BR.eps.f (bgen F BR t i j)) = F.gen i from
        funext (fun j => bgen_eps F BR t i m hG j)]
  · intro d x hx
    obtain ⟨y, c, hy, rfl⟩ := rep d x hx
    rw [stepT_rep F BR t i _ _ hy]
    exact BR.barStage_add _ _ _ _ (BR.barStage_mono _ _ _ (hG.t_bar _ _ hy))
      (S_comb BR.B (BR.barStage (m + 1)) (BR.barStage_zero_mem _) (BR.barStage_add _)
        (fun a x h => BR.barStage_act _ a x h) _ _ _ _ (fun j => bgen_bar F BR t i m hG j))

noncomputable def tau : Nat → ∀ d, M.V d → BR.B.V d
  | 0 => fun _ _ => 0
  | n + 1 => if hn : n < p then stepT F BR (tau n) ⟨n, hn⟩ (bgen F BR (tau n) ⟨n, hn⟩)
      else fun _ _ => 0

theorem good_all : ∀ n (hn : n < p + 1), Good BR (F.stage ⟨n, hn⟩) (tau F BR n) n
  | 0, hn =>
    { t_add := fun d x y _ _ => (add_zero (0 : BR.B.V d)).symm
      t_smul := fun d c x _ => (smul_zero c).symm
      t_act := fun a x _ => (act_zero_r BR.B a).symm
      t_d := fun d x _ => (d_zero' BR.B).symm
      t_eps := fun d x hx => by
        rw [(F.stage_bot d x).mp hx]; exact hom_zero BR.eps
      t_bar := fun d x _ => BR.barStage_zero_mem 0 d }
  | n + 1, hn => by
    have hn' : n < p := by omega
    have h := good_step F BR (tau F BR n) ⟨n, hn'⟩ n (good_all n (by omega))
    have e : tau F BR (n + 1) =
        stepT F BR (tau F BR n) ⟨n, hn'⟩ (bgen F BR (tau F BR n) ⟨n, hn'⟩) := by
      rw [tau]; exact dif_pos hn'
    rw [e]; exact h

theorem part2 (M : DGMod A) (BR : BarResolution A M) (p : Nat) (h : IsFiniteSemiFreeLen M p) :
    ∃ σ : DGModHom M BR.B,
      (∀ d (x : M.V d), BR.eps.f (σ.f x) = x) ∧ (∀ d (x : M.V d), BR.barStage p d (σ.f x)) := by
  obtain ⟨F⟩ := h
  have G := good_all F BR p (Nat.lt_succ_self p)
  have top : ∀ d x, F.stage ⟨p, Nat.lt_succ_self p⟩ d x := F.stage_top
  exact ⟨{ f := fun {d} x => tau F BR p d x
           map_add := fun x y => G.t_add _ x y (top _ _) (top _ _)
           map_smul := fun c x => G.t_smul _ c x (top _ _)
           map_act := fun a x => G.t_act a x (top _ _)
           map_d := fun x => G.t_d _ x (top _ _) },
    fun d x => G.t_eps d x (top d x), fun d x => G.t_bar d x (top d x)⟩

end Comb

section LA

theorem la_lemma {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (E : V →ₗ[k] V)
    (h1 : ∀ x, E (E x) = 0) (h2 : ∀ x, E x = 0 → ∃ v, E v = x) :
    ∃ (r : Nat) (g : Fin r → V),
      (∀ x, ∃ a b : Fin r → k, x = ∑ j, (a j • g j + b j • E (g j))) ∧
      (∀ a b a' b' : Fin r → k, ∑ j, (a j • g j + b j • E (g j)) =
        ∑ j, (a' j • g j + b' j • E (g j)) → a = a' ∧ b = b') := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker E)
  let bas := Module.finBasis k C
  have hsplit : ∀ x : V, ∃ z c, E z = 0 ∧ c ∈ C ∧ x = z + c := by
    intro x
    have hx : x ∈ LinearMap.ker E ⊔ C := by rw [hC.sup_eq_top]; trivial
    obtain ⟨z, hz, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨z, c, LinearMap.mem_ker.mp hz, hc, rfl⟩
  have hrep : ∀ c ∈ C, ∃ a : Fin (Module.finrank k C) → k, c = ∑ j, a j • (bas j : V) := by
    intro c hc
    refine ⟨fun j => bas.repr ⟨c, hc⟩ j, ?_⟩
    have h := congrArg Subtype.val (bas.sum_repr ⟨c, hc⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    exact h.symm
  have hli : LinearIndependent k (fun j => (bas j : V)) :=
    bas.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
  have hcv : ∀ a : Fin (Module.finrank k C) → k, (∑ j, a j • (bas j : V)) ∈ C :=
    fun a => Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (bas j).2)
  have hform : ∀ a b : Fin (Module.finrank k C) → k,
      ∑ j, (a j • (bas j : V) + b j • E (bas j : V)) =
        (∑ j, a j • (bas j : V)) + E (∑ j, b j • (bas j : V)) := by
    intro a b
    rw [Finset.sum_add_distrib, map_sum]
    simp
  have hzero : ∀ a b : Fin (Module.finrank k C) → k,
      ∑ j, (a j • (bas j : V) + b j • E (bas j : V)) = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    rw [hform] at h
    have hE := congrArg E h
    rw [map_add, h1, add_zero, map_zero] at hE
    have ha0 : ∑ j, a j • (bas j : V) = 0 :=
      Submodule.disjoint_def.mp hC.disjoint _ (LinearMap.mem_ker.mpr hE) (hcv a)
    rw [ha0, zero_add] at h
    have hb0 : ∑ j, b j • (bas j : V) = 0 :=
      Submodule.disjoint_def.mp hC.disjoint _ (LinearMap.mem_ker.mpr h) (hcv b)
    exact ⟨funext (Fintype.linearIndependent_iff.mp hli a ha0),
      funext (Fintype.linearIndependent_iff.mp hli b hb0)⟩
  refine ⟨Module.finrank k C, fun j => (bas j : V), ?_, ?_⟩
  · intro x
    obtain ⟨z, c, hz, hc, rfl⟩ := hsplit x
    obtain ⟨v, rfl⟩ := h2 z hz
    obtain ⟨z', c', hz', hc', rfl⟩ := hsplit v
    obtain ⟨a, rfl⟩ := hrep c hc
    obtain ⟨b, rfl⟩ := hrep c' hc'
    refine ⟨a, b, ?_⟩
    rw [hform, map_add, hz', zero_add, add_comm]
  · intro a b a' b' h
    have h0 : ∑ j, ((a - a') j • (bas j : V) + (b - b') j • E (bas j : V)) = 0 := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
      rw [← h]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Pi.sub_apply, sub_smul]
      abel
    obtain ⟨ha, hb⟩ := hzero _ _ h0
    exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩

end LA

section DN

def epsEl : (dualNumbersAlg k).V 0 := fun _ => ((0 : k), (1 : k))

noncomputable def eAct {N : DGMod (dualNumbersAlg k)} {d : Int} (x : N.V d) : N.V d :=
  gc (X := N.V) (Int.zero_add d) (N.act epsEl x)

theorem eAct_add {N : DGMod (dualNumbersAlg k)} {d : Int} (x y : N.V d) :
    eAct (x + y) = eAct x + eAct y := by
  unfold eAct; rw [act_add_r, gc_add]
theorem eAct_smul {N : DGMod (dualNumbersAlg k)} {d : Int} (c : k) (x : N.V d) :
    eAct (c • x) = c • eAct x := by
  unfold eAct; rw [act_smul_r, gc_smul]
theorem eAct_zero {N : DGMod (dualNumbersAlg k)} {d : Int} : eAct (0 : N.V d) = 0 := by
  unfold eAct; rw [act_zero_r, gc_zero]

theorem dn_mul_eps_eps :
    (dualNumbersAlg k).mul (epsEl (k := k)) epsEl = 0 := by
  funext h
  show (if hp : (0 : Int) = 0 then (((0 : k), (1 : k)).1 * ((0 : k), (1 : k)).1,
      ((0 : k), (1 : k)).1 * ((0 : k), (1 : k)).2 + ((0 : k), (1 : k)).2 * ((0 : k), (1 : k)).1)
      else (0, 0)) = (0, 0)
  simp

theorem eAct_eAct {N : DGMod (dualNumbersAlg k)} {d : Int} (x : N.V d) : eAct (eAct x) = 0 := by
  unfold eAct
  rw [act_gc_r, act_assoc', dn_mul_eps_eps, act_zero_l]
  simp only [gc_zero]

noncomputable def Eop (M : DGMod (dualNumbersAlg k)) : M.V 0 →ₗ[k] M.V 0 where
  toFun := fun m => eAct m
  map_add' := fun x y => eAct_add x y
  map_smul' := fun c x => eAct_smul c x

theorem dn_decomp (c0 : (dualNumbersAlg k).V 0) :
    c0 = (c0 rfl).1 • (dualNumbersAlg k).one + (c0 rfl).2 • epsEl := by
  funext h
  show c0 h = ((c0 rfl).1 * ((1 : k), (0 : k)).1 + (c0 rfl).2 * ((0 : k), (1 : k)).1,
    (c0 rfl).1 * ((1 : k), (0 : k)).2 + (c0 rfl).2 * ((0 : k), (1 : k)).2)
  exact Prod.ext (by simp) (by simp)

theorem actform (M : DGMod (dualNumbersAlg k)) (p : Int) (hp : p = 0)
    (c0 : (dualNumbersAlg k).V p) (g : M.V 0) (h : p + 0 = 0) :
    gc (X := M.V) h (M.act c0 g) = (c0 hp).1 • g + (c0 hp).2 • Eop M g := by
  subst hp
  conv_lhs => rw [dn_decomp c0]
  rw [act_add_l, act_smul_l, act_smul_l, gc_add, gc_smul, gc_smul, one_act' M g]
  rfl

def rho {p : Int} (a : (dualNumbersAlg k).V p) : (dualNumbersAlg k).V p := fun h => ((a h).2, 0)
def epsStar {p : Int} (a : (dualNumbersAlg k).V p) : (dualNumbersAlg k).V p :=
  fun h => (0, (a h).1)

theorem rho_add {p : Int} (a b : (dualNumbersAlg k).V p) : rho (a + b) = rho a + rho b :=
  funext fun _ => Prod.ext rfl (add_zero (0 : k)).symm
theorem rho_smul {p : Int} (c : k) (a : (dualNumbersAlg k).V p) : rho (c • a) = c • rho a :=
  funext fun _ => Prod.ext rfl (mul_zero c).symm
theorem rho_eps_add {p : Int} (a : (dualNumbersAlg k).V p) :
    rho (epsStar a) + epsStar (rho a) = a :=
  funext fun h => Prod.ext (add_zero (a h).1) (zero_add (a h).2)

theorem gc_app_dn {a b : Int} (e : a = b) (u : (dualNumbersAlg k).V a) (hb : b = 0) :
    (gc (X := (dualNumbersAlg k).V) e u) hb = u (e.trans hb) := by subst e; rfl

theorem mul_eps {p : Int} (a : (dualNumbersAlg k).V p) :
    gc (X := (dualNumbersAlg k).V) (Int.zero_add p) ((dualNumbersAlg k).mul epsEl a) = epsStar a := by
  funext h
  rw [gc_app_dn]
  show (if hp : (0 : Int) = 0 then (((0 : k), (1 : k)).1 * (a _).1,
      ((0 : k), (1 : k)).1 * (a _).2 + ((0 : k), (1 : k)).2 * (a _).1) else (0, 0)) = (0, (a h).1)
  simp

variable {M : DGMod (dualNumbersAlg k)} (BR : BarResolution (dualNumbersAlg k) M)

noncomputable def Psi {d : Int} (x : BR.B.V d) : BR.B.V d :=
  BR.tensorFree.lift BR.B.toGradedVect (fun {_ _} a v => BR.tensorFree.t (rho a) v)
    (fun a₁ a₂ v => (congrArg (fun z => BR.tensorFree.t z v) (rho_add a₁ a₂)).trans
      (BR.tensorFree.t_add_left _ _ v))
    (fun a v₁ v₂ => BR.tensorFree.t_add_right (rho a) v₁ v₂)
    (fun c a v => (congrArg (fun z => BR.tensorFree.t z v) (rho_smul c a)).trans
      (BR.tensorFree.t_smul_left c _ v))
    (fun c a v => BR.tensorFree.t_smul_right c (rho a) v) x

theorem Psi_add {d : Int} (x y : BR.B.V d) : Psi BR (x + y) = Psi BR x + Psi BR y :=
  BR.tensorFree.lift_add _ _ _ _ _ _ x y
theorem Psi_smul {d : Int} (c : k) (x : BR.B.V d) : Psi BR (c • x) = c • Psi BR x :=
  BR.tensorFree.lift_smul _ _ _ _ _ _ c x
theorem Psi_zero {d : Int} : Psi BR (0 : BR.B.V d) = 0 := by
  have h := Psi_add BR (0 : BR.B.V d) 0
  rw [add_zero] at h; simpa using h
theorem Psi_t {p q : Int} (a : (dualNumbersAlg k).V p) (v : BR.tensorFree.V.V q) :
    Psi BR (BR.tensorFree.t a v) = BR.tensorFree.t (rho a) v :=
  BR.tensorFree.lift_t _ _ _ _ _ _ a v

theorem t_gc_l {p p' q : Int} (h : p = p') (a : (dualNumbersAlg k).V p)
    (v : BR.tensorFree.V.V q) :
    BR.tensorFree.t (gc (X := (dualNumbersAlg k).V) h a) v =
      gc (X := BR.B.V) (congrArg (· + q) h) (BR.tensorFree.t a v) := by subst h; rfl

theorem eAct_t {p q : Int} (a : (dualNumbersAlg k).V p) (v : BR.tensorFree.V.V q) :
    eAct (BR.tensorFree.t a v) = BR.tensorFree.t (epsStar a) v := by
  have h1 : BR.B.act epsEl (BR.tensorFree.t a v) =
      gc (X := BR.B.V) (Int.add_assoc 0 p q) (BR.tensorFree.t ((dualNumbersAlg k).mul epsEl a) v) :=
    (BR.tensorFree.t_act epsEl a v).symm
  have h2 : (dualNumbersAlg k).mul epsEl a = gc (Int.zero_add p).symm (epsStar a) :=
    gc_symm (Int.zero_add p) (mul_eps a)
  unfold eAct
  rw [h1, h2, t_gc_l]
  simp only [gc_gc, gc_rfl]

theorem Psi_main {d : Int} (x : BR.B.V d) : x = Psi BR (eAct x) + eAct (Psi BR x) :=
  BR.tensorFree.lift_uniq BR.B.toGradedVect (fun {d} x => x)
    (fun {d} x => Psi BR (eAct x) + eAct (Psi BR x))
    (fun x y => rfl) (fun c x => rfl)
    (fun x y => by
      show Psi BR (eAct (x + y)) + eAct (Psi BR (x + y)) =
        (Psi BR (eAct x) + eAct (Psi BR x)) + (Psi BR (eAct y) + eAct (Psi BR y))
      rw [eAct_add, Psi_add, Psi_add, eAct_add]; abel)
    (fun c x => by
      show Psi BR (eAct (c • x)) + eAct (Psi BR (c • x)) =
        c • (Psi BR (eAct x) + eAct (Psi BR x))
      rw [eAct_smul, Psi_smul, Psi_smul, eAct_smul, smul_add])
    (fun a v => by
      show BR.tensorFree.t a v = Psi BR (eAct (BR.tensorFree.t a v)) +
        eAct (Psi BR (BR.tensorFree.t a v))
      rw [eAct_t, Psi_t, Psi_t, eAct_t]
      exact ((congrArg (fun z => BR.tensorFree.t z v) (rho_eps_add a)).symm.trans
        (BR.tensorFree.t_add_left _ _ v))) x

theorem ker_sub_range (σ : DGModHom M BR.B) (hσ : ∀ d (x : M.V d), BR.eps.f (σ.f x) = x)
    (m : M.V 0) (hm : Eop M m = 0) : ∃ v, Eop M v = m := by
  have hm' : eAct m = 0 := hm
  have hb : eAct (σ.f m) = 0 := by
    unfold eAct
    rw [← σ.map_act, ← hom_gc]
    have h3 : gc (X := M.V) (Int.zero_add 0) (M.act epsEl m) = 0 := hm'
    rw [h3, hom_zero]
  have hmain := Psi_main BR (σ.f m)
  rw [hb, Psi_zero, zero_add] at hmain
  refine ⟨BR.eps.f (Psi BR (σ.f m)), ?_⟩
  show gc (X := M.V) (Int.zero_add 0) (M.act epsEl (BR.eps.f (Psi BR (σ.f m)))) = m
  rw [← BR.eps.map_act, ← hom_gc]
  have h4 : gc (X := BR.B.V) (Int.zero_add 0) (BR.B.act epsEl (Psi BR (σ.f m))) = σ.f m :=
    hmain.symm
  rw [h4, hσ]

end DN

section P3
variable (M : DGMod (dualNumbersAlg k))

theorem hex' (hdeg : ∀ d : Int, d ≠ 0 → ∀ x : M.V d, x = M.zero) (r : Nat) (g : Fin r → M.V 0)
    (ex : ∀ x : M.V 0, ∃ a b : Fin r → k, x = ∑ j, (a j • g j + b j • Eop M (g j)))
    (d : Int) (x : M.V d) :
    ∃ c : ∀ _ : Fin r, (dualNumbersAlg k).V (d - 0), x = comb M (fun _ => 0) d c g := by
  by_cases hd : d = 0
  · subst hd
    obtain ⟨a, b, hx⟩ := ex x
    refine ⟨fun j _ => (a j, b j), ?_⟩
    rw [hx]
    unfold comb
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (actform M (0 - 0) (by norm_num) (fun _ => (a j, b j)) (g j) (Int.sub_add_cancel 0 0)).symm
  · exact ⟨fun j h => absurd (by omega) hd, (hdeg d hd x).trans (hdeg d hd _).symm⟩

theorem huniq' (r : Nat) (g : Fin r → M.V 0)
    (uq : ∀ a b a' b' : Fin r → k, ∑ j, (a j • g j + b j • Eop M (g j)) =
        ∑ j, (a' j • g j + b' j • Eop M (g j)) → a = a' ∧ b = b')
    (d : Int) (c₁ c₂ : ∀ _ : Fin r, (dualNumbersAlg k).V (d - 0))
    (h : comb M (fun _ => 0) d c₁ g = comb M (fun _ => 0) d c₂ g) : ∀ j, c₁ j = c₂ j := by
  by_cases hd : d = 0
  · subst hd
    intro j
    have e1 : ∀ c : (∀ _ : Fin r, (dualNumbersAlg k).V (0 - 0)),
        comb M (fun _ => 0) 0 c g =
          ∑ j, ((c j (by norm_num)).1 • g j + (c j (by norm_num)).2 • Eop M (g j)) :=
      fun c => Finset.sum_congr rfl (fun j _ => actform M (0 - 0) (by norm_num) _ (g j) _)
    rw [e1, e1] at h
    obtain ⟨ha, hb⟩ := uq _ _ _ _ h
    funext hh
    exact Prod.ext (congrFun ha j) (congrFun hb j)
  · intro j
    funext h
    exact absurd (by omega) hd

noncomputable def sfOfBasis (hdeg : ∀ d : Int, d ≠ 0 → ∀ x : M.V d, x = M.zero) (r : Nat)
    (g : Fin r → M.V 0)
    (hex : ∀ (d : Int) (x : M.V d),
      ∃ c : ∀ _ : Fin r, (dualNumbersAlg k).V (d - 0), x = comb M (fun _ => 0) d c g)
    (huq : ∀ (d : Int) (c₁ c₂ : ∀ _ : Fin r, (dualNumbersAlg k).V (d - 0)),
      comb M (fun _ => 0) d c₁ g = comb M (fun _ => 0) d c₂ g → ∀ j, c₁ j = c₂ j) :
    SemiFreeFiltration M 1 where
  stage := fun i d x => i.1 = 0 → x = 0
  stage_zero_mem := fun i d _ => rfl
  stage_add := by
    intro i d x y hx hy h
    rw [hx h, hy h]; exact add_zero (0 : M.V d)
  stage_neg := by
    intro i d x hx h
    rw [hx h]; exact neg_zero
  stage_smul := by
    intro i d c x hx h
    rw [hx h]; exact smul_zero c
  stage_act := by
    intro i q d a x hx h
    rw [hx h]; exact act_zero_r M a
  stage_d := by
    intro i d x hx h
    rw [hx h]; exact d_zero' M
  stage_bot := fun d x => ⟨fun h => h rfl, fun h _ => h⟩
  stage_mono := by
    intro i d x _ h
    exact absurd h (Nat.succ_ne_zero _)
  stage_top := by
    intro d x h
    exact absurd h (by decide)
  rank := fun _ => r
  genDeg := fun _ _ => 0
  gen := fun _ j => g j
  gen_mem := by
    intro i j h
    exact absurd h (Nat.succ_ne_zero _)
  gen_d_mem := by
    intro i j _
    exact hdeg (0 + 1) (by decide) _
  decompY := fun _ _ _ _ => 0
  decompC := fun _ d x _ => Classical.choose (hex d x)
  decompY_mem := by
    intro i d x hx _
    rfl
  decomp_eq := by
    intro i d x hx
    have h := Classical.choose_spec (hex d x)
    rw [finSum_eq]
    exact h.trans (zero_add _).symm
  decomp_uniq := by
    intro i d y₁ y₂ c₁ c₂ h1 h2 e
    have hi : i.1 = 0 := by omega
    rw [h1 hi, h2 hi, finSum_eq, finSum_eq] at e
    have e2 : (0 : M.V d) + comb M (fun _ => 0) d c₁ g = 0 + comb M (fun _ => 0) d c₂ g := e
    rw [zero_add, zero_add] at e2
    exact ⟨(h1 hi).trans (h2 hi).symm, huq d c₁ c₂ e2⟩

theorem part3 (hM : IsFinDimDegZero M) :
    IsFiniteSemiFree M ↔
      ∀ (BR : BarResolution (dualNumbersAlg k) M),
        ∃ σ : DGModHom M BR.B, ∀ d (x : M.V d), BR.eps.f (σ.f x) = x := by
  constructor
  · rintro ⟨p, hp⟩ BR
    obtain ⟨σ, h1, _⟩ := part2 M BR p hp
    exact ⟨σ, h1⟩
  · intro hsec
    obtain ⟨hdeg, n, toC, ofC, hadd, hsmul, hl, hr⟩ := hM
    let eqv : M.V 0 ≃ₗ[k] (Fin n → k) :=
      { toFun := toC
        map_add' := fun x y => funext (hadd x y)
        map_smul' := fun c x => funext (hsmul c x)
        invFun := ofC
        left_inv := hl
        right_inv := hr }
    have : FiniteDimensional k (M.V 0) := LinearEquiv.finiteDimensional eqv.symm
    obtain ⟨σ, hσ⟩ := hsec (barRes (dualNumbersAlg k) M)
    obtain ⟨r, g, ex, uq⟩ := la_lemma (Eop M) (fun x => eAct_eAct x)
      (ker_sub_range (barRes (dualNumbersAlg k) M) σ hσ)
    exact ⟨1, ⟨sfOfBasis M hdeg r g (hex' M hdeg r g ex) (huniq' M r g uq)⟩⟩

end P3

theorem main_aux (k : Type) [Field k] [DecidableEq k] :
      (∀ (A : DGAlg k) (M : DGMod A), Nonempty (BarResolution A M)) ∧
      (∀ (A : DGAlg k) (M : DGMod A) (BR : BarResolution A M) (p : Nat),
        IsFiniteSemiFreeLen M p →
        ∃ σ : DGModHom M BR.B,
          (∀ d (x : M.V d), BR.eps.f (σ.f x) = x) ∧
          (∀ d (x : M.V d), BR.barStage p d (σ.f x))) ∧
      (∀ (M : DGMod (dualNumbersAlg k)),
        IsFinDimDegZero M →
        (IsFiniteSemiFree M ↔
          ∀ (BR : BarResolution (dualNumbersAlg k) M),
            ∃ σ : DGModHom M BR.B, ∀ d (x : M.V d), BR.eps.f (σ.f x) = x)) ∧
      (IsFinDimDegZero (dualNumbersTrivMod k) ∧ ¬ IsFiniteSemiFree (dualNumbersTrivMod k)) ∧
      ((∀ (BR : BarResolution (prodFieldAlg k) (prodFieldLeftMod k)),
          ∃ σ : DGModHom (prodFieldLeftMod k) BR.B,
            (∀ d (x : (prodFieldLeftMod k).V d), BR.eps.f (σ.f x) = x) ∧
            (∀ d (x : (prodFieldLeftMod k).V d), BR.barStage 0 d (σ.f x))) ∧
        ¬ IsFiniteSemiFree (prodFieldLeftMod k)) :=
  ⟨fun A M => part1 A M, fun _ M BR p h => part2 M BR p h, fun M hM => part3 M hM,
    ⟨part4a, part4b⟩, fun BR => part5a BR, part5b⟩

end OMA.W2665

theorem OMA.solution : type_of% @OMA.S_mo_366928.main := fun k _ _ => OMA.W2665.main_aux k

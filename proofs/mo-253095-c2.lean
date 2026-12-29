import OMAStatements.S_mo_253095_c2
import Mathlib
namespace RH
open Module

theorem two_dvd {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (J : Module.End ℝ V) (hJ : J * J = -1) : 2 ∣ finrank ℝ V := by
  let φ : ℂ →ₐ[ℝ] Module.End ℝ V := Complex.lift ⟨J, hJ⟩
  let _ : Module ℂ V := Module.compHom V φ.toRingHom
  have _ : IsScalarTower ℝ ℂ V := ⟨fun r z v => by
    change φ (r • z) v = r • φ z v
    rw [map_smul]; rfl⟩
  have h := Module.finrank_mul_finrank ℝ ℂ V
  rw [Complex.finrank_real_complex] at h
  exact ⟨_, h.symm⟩

theorem four_dvd {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (I J : Module.End ℝ V) (hI : I * I = -1) (hJ : J * J = -1) (hIJ : J * I = -(I * J)) :
    4 ∣ finrank ℝ V := by
  let q : QuaternionAlgebra.Basis (Module.End ℝ V) (-1 : ℝ) 0 (-1) :=
    { i := I, j := J, k := I * J
      i_mul_i := by simp [hI]
      j_mul_j := by simp [hJ]
      i_mul_j := rfl
      j_mul_i := by simp [hIJ] }
  let φ : Quaternion ℝ →ₐ[ℝ] Module.End ℝ V := QuaternionAlgebra.lift q
  let _ : Module (Quaternion ℝ) V := Module.compHom V φ.toRingHom
  have _ : IsScalarTower ℝ (Quaternion ℝ) V := ⟨fun r z v => by
    change φ (r • z) v = r • φ z v
    rw [map_smul]; rfl⟩
  have h := Module.finrank_mul_finrank ℝ (Quaternion ℝ) V
  rw [Quaternion.finrank_eq_four] at h
  exact ⟨_, h.symm⟩

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The projection onto the `+1` eigenspace of an involution. -/
noncomputable def pr (D : Module.End ℝ V) : Module.End ℝ V := (1 / 2 : ℝ) • (1 + D)

theorem pr_idem {D : Module.End ℝ V} (hD : D * D = 1) : IsIdempotentElem (pr D) := by
  unfold IsIdempotentElem pr
  rw [smul_mul_smul_comm, mul_add, add_mul, add_mul, hD]
  simp only [mul_one, one_mul]
  module

theorem comm_pr {D u : Module.End ℝ V} (h : Commute u D) : Commute u (pr D) := by
  unfold pr
  exact ((Commute.one_right u).add_right h).smul_right _

theorem trace_step (Q D u : Module.End ℝ V) (hu : u * u = -1 ∨ u * u = 1) (hQ : Commute u Q)
    (hD : u * D = -(D * u)) : LinearMap.trace ℝ V (Q * pr D) = LinearMap.trace ℝ V Q / 2 := by
  have h0 : LinearMap.trace ℝ V (Q * D) = 0 := by
    have h1 : u * (Q * D) = -(Q * D * u) := by
      rw [← mul_assoc, hQ.eq, mul_assoc, hD, mul_neg, mul_assoc]
    have h2 : LinearMap.trace ℝ V (u * (Q * D * u)) = LinearMap.trace ℝ V (Q * D * u * u) :=
      LinearMap.trace_mul_comm _ _ _
    have h3 : u * (Q * D * u) = -(Q * D * u * u) := by
      rw [← mul_assoc, h1, neg_mul]
    rw [h3, mul_assoc] at h2
    rcases hu with hu | hu <;> simp only [hu, mul_neg, mul_one, map_neg, neg_neg] at h2 <;> linarith
  unfold pr
  rw [mul_smul_comm, mul_add, mul_one, map_smul, map_add, h0]
  simp; ring

theorem finrank_range {P : Module.End ℝ V} (hP : IsIdempotentElem P) :
    (finrank ℝ (LinearMap.range P) : ℝ) = LinearMap.trace ℝ V P :=
  ((LinearMap.IsIdempotentElem.isProj_range P hP).trace).symm

theorem maps_range {P T : Module.End ℝ V} (h : Commute T P) :
    ∀ x ∈ LinearMap.range P, T x ∈ LinearMap.range P := by
  rintro _ ⟨y, rfl⟩
  exact ⟨T y, by rw [← Module.End.mul_apply, ← h.eq, Module.End.mul_apply]⟩
end

/-- `k` anticommuting maps with square `-1`. -/
def Cl {V : Type} [AddCommGroup V] [Module ℝ V] (k : ℕ) (e : ℕ → Module.End ℝ V) : Prop :=
  (∀ i < k, e i * e i = -1) ∧ ∀ i j, j < i → i < k → e i * e j = -(e j * e i)

section
variable {R : Type} [Ring R] {e : ℕ → R} {k : ℕ}

theorem mul_sw (h : ∀ i j, j < i → i < k → e i * e j = -(e j * e i)) (i j : ℕ) (h1 : j < i)
    (h2 : i < k) (x : R) : e i * (e j * x) = -(e j * (e i * x)) := by
  rw [← mul_assoc, h i j h1 h2, neg_mul, mul_assoc]

theorem mul_sq (h : ∀ i < k, e i * e i = -1) (i : ℕ) (h1 : i < k) (x : R) :
    e i * (e i * x) = -x := by
  rw [← mul_assoc, h i h1, neg_mul, one_mul]
end

theorem eight_dvd {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (e : ℕ → Module.End ℝ V) (h : Cl 4 e) : 8 ∣ finrank ℝ V := by
  obtain ⟨h1, h2⟩ := h
  have h3 := mul_sw h2
  have h4 := mul_sq h1
  let A := e 0 * e 1 * e 2 * e 3
  have hA : A * A = 1 := by simp [A, mul_assoc, h1, h2, h3, h4]
  have hu : e 0 * A = -(A * e 0) := by simp [A, mul_assoc, h1, h2, h3, h4]
  have cI : Commute (e 0 * e 1) A := by
    change _ * _ = _ * _
    simp [A, mul_assoc, h1, h2, h3, h4]
  have cJ : Commute (e 0 * e 2) A := by
    change _ * _ = _ * _
    simp [A, mul_assoc, h1, h2, h3, h4]
  have hP := pr_idem hA
  have ht := trace_step 1 A (e 0) (Or.inl (h1 0 (by norm_num))) (Commute.one_right _) hu
  rw [one_mul, ← finrank_range hP, LinearMap.trace_one] at ht
  have hd := four_dvd ((e 0 * e 1).restrict (maps_range (comm_pr cI)))
    ((e 0 * e 2).restrict (maps_range (comm_pr cJ)))
    (by ext x
        have : (e 0 * e 1) * (e 0 * e 1) = -1 := by simp [mul_assoc, h1, h2, h3, h4]
        exact congrArg (fun f : Module.End ℝ V => f x) this)
    (by ext x
        have : (e 0 * e 2) * (e 0 * e 2) = -1 := by simp [mul_assoc, h1, h2, h3, h4]
        exact congrArg (fun f : Module.End ℝ V => f x) this)
    (by ext x
        have : (e 0 * e 2) * (e 0 * e 1) = -((e 0 * e 1) * (e 0 * e 2)) := by
          simp [mul_assoc, h1, h2, h3, h4]
        exact congrArg (fun f : Module.End ℝ V => f x) this)
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, ?_⟩
  rw [hc] at ht
  have : ((finrank ℝ V : ℕ) : ℝ) = ((8 * c : ℕ) : ℝ) := by push_cast at ht ⊢; linarith
  exact_mod_cast this

theorem step {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (k : ℕ)
    (e : ℕ → Module.End ℝ V) (h : Cl (k + 8) e) :
    ∃ (W : Submodule ℝ V) (f : ℕ → Module.End ℝ W), Cl k f ∧ finrank ℝ V = 16 * finrank ℝ W := by
  obtain ⟨g1, g2⟩ := h
  have h1 : ∀ i < 8, e i * e i = -1 := fun i hi => g1 i (by omega)
  have h2 : ∀ i j, j < i → i < 8 → e i * e j = -(e j * e i) := fun i j hi hj => g2 i j hi (by omega)
  have h3 := mul_sw h2
  have h4 := mul_sq h1
  let A := e 0 * e 1 * e 2 * e 3
  let B := e 0 * e 1 * e 4 * e 5
  let C := e 0 * e 1 * e 6 * e 7
  let D := e 0 * e 2 * e 4 * e 6
  have hA : A * A = 1 := by simp [A, mul_assoc, h1, h2, h3, h4]
  have hB : B * B = 1 := by simp [B, mul_assoc, h1, h2, h3, h4]
  have hC : C * C = 1 := by simp [C, mul_assoc, h1, h2, h3, h4]
  have hD : D * D = 1 := by simp [D, mul_assoc, h1, h2, h3, h4]
  have AB : Commute A B := by change _ * _ = _ * _; simp [A, B, mul_assoc, h1, h2, h3, h4]
  have AC : Commute A C := by change _ * _ = _ * _; simp [A, C, mul_assoc, h1, h2, h3, h4]
  have AD : Commute A D := by change _ * _ = _ * _; simp [A, D, mul_assoc, h1, h2, h3, h4]
  have BC : Commute B C := by change _ * _ = _ * _; simp [B, C, mul_assoc, h1, h2, h3, h4]
  have BD : Commute B D := by change _ * _ = _ * _; simp [B, D, mul_assoc, h1, h2, h3, h4]
  have CD : Commute C D := by change _ * _ = _ * _; simp [C, D, mul_assoc, h1, h2, h3, h4]
  have uA : e 0 * A = -(A * e 0) := by simp [A, mul_assoc, h1, h2, h3, h4]
  have uB : e 4 * B = -(B * e 4) := by simp [B, mul_assoc, h1, h2, h3, h4]
  have uC : e 6 * C = -(C * e 6) := by simp [C, mul_assoc, h1, h2, h3, h4]
  have uD : e 0 * e 1 * D = -(D * (e 0 * e 1)) := by simp [D, mul_assoc, h1, h2, h3, h4]
  have c4A : Commute (e 4) A := by change _ * _ = _ * _; simp [A, mul_assoc, h1, h2, h3, h4]
  have c6A : Commute (e 6) A := by change _ * _ = _ * _; simp [A, mul_assoc, h1, h2, h3, h4]
  have c6B : Commute (e 6) B := by change _ * _ = _ * _; simp [B, mul_assoc, h1, h2, h3, h4]
  have cA : Commute (e 0 * e 1) A := by
    change _ * _ = _ * _; simp [A, mul_assoc, h1, h2, h3, h4]
  have cB : Commute (e 0 * e 1) B := by
    change _ * _ = _ * _; simp [B, mul_assoc, h1, h2, h3, h4]
  have cC : Commute (e 0 * e 1) C := by
    change _ * _ = _ * _; simp [C, mul_assoc, h1, h2, h3, h4]
  have hs : e 0 * e 1 * (e 0 * e 1) = -1 := by simp [mul_assoc, h1, h2, h3, h4]
  let P := pr A * pr B * pr C * pr D
  have pc : ∀ {S T : Module.End ℝ V}, Commute S T → Commute (pr S) (pr T) :=
    fun h => comm_pr (comm_pr h.symm).symm
  have hP : IsIdempotentElem P := by
    refine IsIdempotentElem.mul_of_commute ?_ (IsIdempotentElem.mul_of_commute ?_
      (IsIdempotentElem.mul_of_commute (pc AB) (pr_idem hA) (pr_idem hB)) (pr_idem hC)) (pr_idem hD)
    · exact ((pc AD).mul_left (pc BD)).mul_left (pc CD)
    · exact (pc AC).mul_left (pc BC)
  have t1 := trace_step 1 A (e 0) (Or.inl (h1 0 (by norm_num))) (Commute.one_right _) uA
  have t2 := trace_step (pr A) B (e 4) (Or.inl (h1 4 (by norm_num))) (comm_pr c4A) uB
  have t3 := trace_step (pr A * pr B) C (e 6) (Or.inl (h1 6 (by norm_num)))
    ((comm_pr c6A).mul_right (comm_pr c6B)) uC
  have t4 := trace_step (pr A * pr B * pr C) D (e 0 * e 1) (Or.inl hs)
    (((comm_pr cA).mul_right (comm_pr cB)).mul_right (comm_pr cC)) uD
  rw [one_mul, LinearMap.trace_one] at t1
  rw [t3, t2, t1, ← finrank_range hP] at t4
  have key : ∀ i < k, Commute (e (i + 8)) P := by
    intro i hi
    have s : ∀ j < 8, e (i + 8) * e j = -(e j * e (i + 8)) :=
      fun j hj => g2 _ _ (by omega) (by omega)
    have s' : ∀ j < 8, ∀ x, e (i + 8) * (e j * x) = -(e j * (e (i + 8) * x)) := fun j hj x => by
      rw [← mul_assoc, s j hj, neg_mul, mul_assoc]
    have kA : Commute (e (i + 8)) A := by change _ * _ = _ * _; simp [A, mul_assoc, s, s']
    have kB : Commute (e (i + 8)) B := by change _ * _ = _ * _; simp [B, mul_assoc, s, s']
    have kC : Commute (e (i + 8)) C := by change _ * _ = _ * _; simp [C, mul_assoc, s, s']
    have kD : Commute (e (i + 8)) D := by change _ * _ = _ * _; simp [D, mul_assoc, s, s']
    exact (((comm_pr kA).mul_right (comm_pr kB)).mul_right (comm_pr kC)).mul_right (comm_pr kD)
  refine ⟨LinearMap.range P, fun i => if hi : i < k then
    (e (i + 8)).restrict (maps_range (key i hi)) else 0, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    simp only [hi, dif_pos]
    ext x
    exact congrArg (fun f : Module.End ℝ V => f x) (g1 (i + 8) (by omega))
  · intro i j hij hi
    have hj : j < k := by omega
    simp only [hi, hj, dif_pos]
    ext x
    exact congrArg (fun f : Module.End ℝ V => f x) (g2 (i + 8) (j + 8) (by omega) (by omega))
  · have : ((finrank ℝ V : ℕ) : ℝ) = ((16 * finrank ℝ (LinearMap.range P) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this

/-- `h(0..7) = 0,1,2,2,3,3,3,3`. -/
def hh (j : ℕ) : ℕ := if j = 0 then 0 else if j = 1 then 1 else if j ≤ 3 then 2 else 3

theorem dvd_all (j : ℕ) (hj : j < 8) (q : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (e : ℕ → Module.End ℝ V), Cl (8 * q + j) e →
    2 ^ (4 * q + hh j) ∣ finrank ℝ V := by
  induction q with
  | zero =>
    intro V _ _ _ e h
    unfold hh
    split_ifs with a b c
    · simp
    · simpa using two_dvd (e 0) (h.1 0 (by omega))
    · simpa using four_dvd (e 0) (e 1) (h.1 0 (by omega)) (h.1 1 (by omega))
        (h.2 1 0 (by omega) (by omega))
    · simpa using eight_dvd e ⟨fun i hi => h.1 i (by omega), fun i j h1 h2 => h.2 i j h1 (by omega)⟩
  | succ q ih =>
    intro V _ _ _ e h
    obtain ⟨W, f, hf, hd⟩ := step (8 * q + j) e (by convert h using 1; ring)
    rw [hd, show 4 * (q + 1) + hh j = 4 + (4 * q + hh j) by ring, pow_add]
    exact Nat.mul_dvd_mul (by norm_num) (ih W f hf)

theorem arith (a b c k : ℕ) (hb : b ≤ 3) (hc : Odd c)
    (h : ∀ q j, j < 8 → k = 8 * q + j → 2 ^ (4 * q + hh j) ∣ 2 ^ (4 * a + b) * c) :
    k + 1 ≤ 8 * a + 2 ^ b := by
  have h1 := h (k / 8) (k % 8) (Nat.mod_lt _ (by norm_num)) (Nat.div_add_mod _ _).symm
  have h2 : 2 ^ (4 * (k / 8) + hh (k % 8)) ∣ 2 ^ (4 * a + b) :=
    (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hc)).dvd_of_dvd_mul_right h1
  have h3 := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h2
  unfold hh at h3
  interval_cases b <;> split_ifs at h3 <;> omega


/- Lower bound: signed maps -/

/-- A map of `ι` with a sign at each point, i.e. one row of a design. -/
structure SM (ι : Type) where
  s : ι → ι
  g : ι → ℤ

/-- The rows `f`, `h` pair up column by column with sign `ε`. -/
def Rel {ι : Type} (ε : ℤ) (f h : SM ι) : Prop :=
  ∀ x, ∃ y, f.s y = h.s x ∧ h.s y = f.s x ∧ f.g y * h.g y = ε * (f.g x * h.g x)

theorem Rel.refl {ι : Type} (f : SM ι) : Rel 1 f f := fun x => ⟨x, rfl, rfl, by ring⟩

theorem Rel.symm {ι : Type} {ε : ℤ} {f h : SM ι} (r : Rel ε f h) : Rel ε h f := fun x => by
  obtain ⟨y, a, b, c⟩ := r x
  exact ⟨y, b, a, by rw [mul_comm, c, mul_comm (h.g x)]⟩

/-- Product of signed maps (Kronecker product). -/
def SM.prod {ι κ : Type} (f : SM ι) (h : SM κ) : SM (ι × κ) :=
  ⟨fun x => (f.s x.1, h.s x.2), fun x => f.g x.1 * h.g x.2⟩

theorem Rel.prod {ι κ : Type} {ε δ η : ℤ} {f f' : SM ι} {h h' : SM κ} (r : Rel ε f f')
    (t : Rel δ h h') (e : ε * δ = η) : Rel η (f.prod h) (f'.prod h') := by
  rintro ⟨x, z⟩
  obtain ⟨y, a, b, c⟩ := r x
  obtain ⟨y', a', b', c'⟩ := t z
  refine ⟨(y, y'), by simp [SM.prod, a, a'], by simp [SM.prod, b, b'], ?_⟩
  simp only [SM.prod]
  subst e
  linear_combination (h.g y' * h'.g y') * c + (ε * (f.g x * f'.g x)) * c'

/-- Injective with signs `±1`. -/
def SM.Ok {ι : Type} (f : SM ι) : Prop := Function.Injective f.s ∧ ∀ x, f.g x = 1 ∨ f.g x = -1

theorem SM.Ok.prod {ι κ : Type} {f : SM ι} {h : SM κ} (a : f.Ok) (b : h.Ok) : (f.prod h).Ok := by
  refine ⟨fun x y e => ?_, fun x => ?_⟩
  · simp only [SM.prod, Prod.mk.injEq] at e
    exact Prod.ext (a.1 e.1) (b.1 e.2)
  · rcases a.2 x.1 with h1 | h1 <;> rcases b.2 x.2 with h2 | h2 <;> simp [SM.prod, h1, h2]

/-- `m` pairwise anti-paired rows. -/
def Fam {ι : Type} (m : ℕ) (M : ℕ → SM ι) : Prop :=
  (∀ i < m, (M i).Ok) ∧ ∀ i < m, ∀ j < m, i ≠ j → Rel (-1) (M i) (M j)

/-- Transport along a bijection. -/
def SM.conj {ι κ : Type} (e : ι ≃ κ) (f : SM ι) : SM κ :=
  ⟨fun x => e (f.s (e.symm x)), fun x => f.g (e.symm x)⟩

theorem Fam.conj {ι κ : Type} (e : ι ≃ κ) {m : ℕ} {M : ℕ → SM ι} (h : Fam m M) :
    Fam m (fun i => (M i).conj e) := by
  refine ⟨fun i hi => ⟨fun x y t => ?_, fun x => (h.1 i hi).2 _⟩, fun i hi j hj hij x => ?_⟩
  · exact e.symm.injective ((h.1 i hi).1 (e.injective t))
  · obtain ⟨y, a, b, c⟩ := h.2 i hi j hj hij (e.symm x)
    exact ⟨e y, by simp [SM.conj, a], by simp [SM.conj, b], by simpa [SM.conj] using c⟩

/-- Index shift by `a` (bitwise sum) with sign the parity of `x AND b`. -/
def pauli (N : ℕ) [NeZero N] (a b : ℕ) : SM (Fin N) :=
  ⟨fun x => Fin.ofNat N (x.1 ^^^ a), fun x =>
    let t := x.1 &&& b
    if (t % 2 + t / 2 % 2 + t / 4 % 2 + t / 8 % 2) % 2 = 0 then 1 else -1⟩

/-- Row data on 2, 4, 8 and 16 columns. -/
def L4 : ℕ → ℕ × ℕ := fun i => [(0, 0), (1, 1), (2, 3), (3, 2)].getD i (0, 0)
def L8 : ℕ → ℕ × ℕ := fun i =>
  [(0, 0), (1, 1), (2, 3), (3, 6), (4, 7), (5, 4), (6, 5), (7, 2)].getD i (0, 0)
def L16 : ℕ → ℕ × ℕ := fun i =>
  [(0, 0), (1, 1), (2, 3), (3, 6), (4, 7), (5, 4), (6, 5), (7, 10), (15, 2)].getD i (0, 0)

theorem fam1 : Fam 1 (fun _ => pauli 1 0 0) := by
  unfold Fam SM.Ok Rel Function.Injective; decide +kernel
theorem fam2 : Fam 2 (fun i => pauli 2 (L4 i).1 (L4 i).2) := by
  unfold Fam SM.Ok Rel Function.Injective; decide +kernel
theorem fam4 : Fam 4 (fun i => pauli 4 (L4 i).1 (L4 i).2) := by
  unfold Fam SM.Ok Rel Function.Injective; decide +kernel
theorem fam8 : Fam 8 (fun i => pauli 8 (L8 i).1 (L8 i).2) := by
  unfold Fam SM.Ok Rel Function.Injective; decide +kernel
theorem fam16 : Fam 9 (fun i => pauli 16 (L16 i).1 (L16 i).2) := by
  unfold Fam SM.Ok Rel Function.Injective; decide +kernel
theorem w_ok : (pauli 16 15 10).Ok := by
  unfold SM.Ok Function.Injective; decide +kernel
theorem w_rel : ∀ i < 9, Rel 1 (pauli 16 (L16 i).1 (L16 i).2) (pauli 16 15 10) := by
  unfold Rel; decide +kernel

theorem Fam.step {ι : Type} {m : ℕ} {M : ℕ → SM ι} (h : Fam (m + 1) M) :
    Fam (m + 9) (fun i => if i < 9 then (M 0).prod (pauli 16 (L16 i).1 (L16 i).2)
      else (M (i - 8)).prod (pauli 16 15 10)) := by
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · dsimp only
    split_ifs with h9
    · exact (h.1 0 (by omega)).prod (fam16.1 i h9)
    · exact (h.1 _ (by omega)).prod w_ok
  · dsimp only
    split_ifs with h1 h2 h2
    · exact (Rel.refl _).prod (fam16.2 i h1 j h2 hij) (by norm_num)
    · exact (h.2 0 (by omega) (j - 8) (by omega) (by omega)).prod (w_rel i h1) (by norm_num)
    · exact (h.2 (i - 8) (by omega) 0 (by omega) (by omega)).prod (w_rel j h2).symm (by norm_num)
    · exact (h.2 (i - 8) (by omega) (j - 8) (by omega) (by omega)).prod (Rel.refl _) (by norm_num)

/-- `m` rows on `n` columns. -/
def Has (m n : ℕ) : Prop := ∃ M : ℕ → SM (Fin n), Fam m M

theorem Has.step {m n : ℕ} (h : Has (m + 1) n) : Has (m + 9) (n * 16) := by
  obtain ⟨M, h⟩ := h
  exact ⟨_, h.step.conj finProdFinEquiv⟩

theorem Has.pad {m n : ℕ} (c : ℕ) (h : Has m n) : Has m (n * c) := by
  obtain ⟨M, h⟩ := h
  let o : SM (Fin c) := ⟨id, fun _ => 1⟩
  have ho : o.Ok := ⟨Function.injective_id, fun _ => Or.inl rfl⟩
  have : Fam m (fun i => (M i).prod o) :=
    ⟨fun i hi => (h.1 i hi).prod ho, fun i hi j hj hij =>
      (h.2 i hi j hj hij).prod (Rel.refl o) (by norm_num)⟩
  exact ⟨_, this.conj finProdFinEquiv⟩

theorem has_all (a b : ℕ) (hb : b ≤ 3) : Has (8 * a + 2 ^ b) (2 ^ (4 * a + b)) := by
  induction a with
  | zero =>
    interval_cases b
    · exact ⟨_, fam1⟩
    · exact ⟨_, fam2⟩
    · exact ⟨_, fam4⟩
    · exact ⟨_, fam8⟩
  | succ a ih =>
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ b = t + 1 := ⟨2 ^ b - 1, by have := Nat.two_pow_pos b; omega⟩
    rw [ht] at ih ⊢
    have := Has.step (m := 8 * a + t) ih
    convert this using 1
    · ring
    · rw [show 4 * (a + 1) + b = 4 * a + b + 4 by ring, pow_add]; norm_num

/- Designs -/

open MvPolynomial OMA.S_mo_253095_c2

theorem design_of_has {m n : ℕ} (h : Has m n) : m ∈ designRows n := by
  obtain ⟨M, h1, h2⟩ := h
  refine ⟨Matrix.of fun i j => (((M i).g j : ℤ) : MvPolynomial (Fin n) ℝ) * X ((M i).s j), ?_, ?_⟩
  · intro i j
    refine ⟨(M i).s j, ?_⟩
    rcases (h1 i i.2).2 j with h | h <;> simp [h]
  · ext1 i k
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hik : i = k
    · subst hik
      rw [Matrix.one_apply_eq, mul_one]
      have hb : Function.Bijective (M i).s := Finite.injective_iff_bijective.1 (h1 i i.2).1
      rw [← hb.sum_comp (fun k => (X k ^ 2 : MvPolynomial (Fin n) ℝ))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases (h1 i i.2).2 j with h | h <;> simp [h] <;> ring
    · rw [Matrix.one_apply_ne hik, mul_zero]
      have r := h2 i i.2 k k.2 (fun h => hik (Fin.ext h))
      choose τ a b c using r
      have hτ : Function.Bijective τ := by
        refine Finite.injective_iff_bijective.1 fun x y e => ?_
        exact (h1 k k.2).1 (by rw [← a x, ← a y, e])
      let F : Fin n → MvPolynomial (Fin n) ℝ := fun j =>
        (((M i).g j : ℤ) : MvPolynomial (Fin n) ℝ) * X ((M i).s j) *
          ((((M k).g j : ℤ) : MvPolynomial (Fin n) ℝ) * X ((M k).s j))
      have hF : ∀ j, F (τ j) = -F j := by
        intro j
        have c' := congrArg (fun z : ℤ => (z : MvPolynomial (Fin n) ℝ)) (c j)
        push_cast at c'
        simp only [F, a, b]
        linear_combination (X ((M k).s j) * X ((M i).s j)) * c'
      have hS : ∑ j, F j = -∑ j, F j := by
        rw [← Finset.sum_neg_distrib, ← hτ.sum_comp F]
        exact Finset.sum_congr rfl fun j _ => hF j
      exact self_eq_neg.1 hS

theorem polar {n : ℕ} {B C : Matrix (Fin n) (Fin n) ℝ} {d : ℝ}
    (h : ∀ x : Fin n → ℝ, (B.mulVec x) ⬝ᵥ (C.mulVec x) = d * (x ⬝ᵥ x)) :
    B.transpose * C + C.transpose * B = (2 * d) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have e : ∀ x y : Fin n → ℝ, (B.mulVec x) ⬝ᵥ (C.mulVec y) + (B.mulVec y) ⬝ᵥ (C.mulVec x)
      = 2 * d * (x ⬝ᵥ y) := by
    intro x y
    have h1 := h (x + y)
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, h] at h1
    rw [dotProduct_comm y x] at h1
    linarith
  ext p q
  have h1 := e (Pi.single p 1) (Pi.single q 1)
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [Matrix.mulVec_single_one, dotProduct, Matrix.col_apply, Matrix.transpose_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h1 ⊢
  rw [Finset.sum_congr rfl fun j _ => mul_comm (C j p) (B j q), h1]
  by_cases hpq : p = q
  · simp [hpq]
  · simp [hpq, Ne.symm hpq]

theorem mats_of_design {m n : ℕ} {A : Matrix (Fin m) (Fin n) (MvPolynomial (Fin n) ℝ)}
    (h : IsDesign A) : ∃ B : Fin m → Matrix (Fin n) (Fin n) ℝ, ∀ i k,
      (B i).transpose * B k + (B k).transpose * B i =
        (2 * if i = k then 1 else 0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  obtain ⟨h1, h2⟩ := h
  have h3 : ∀ i j, ∃ c : Fin n → ℝ, ∀ x : Fin n → ℝ, eval x (A i j) = c ⬝ᵥ x := by
    intro i j
    obtain ⟨k, hk | hk⟩ := h1 i j
    · exact ⟨Pi.single k 1, fun x => by simp [hk]⟩
    · exact ⟨-Pi.single k 1, fun x => by simp [hk]⟩
  choose c hc using h3
  refine ⟨fun i => Matrix.of (c i), fun i k => polar fun x => ?_⟩
  have h4 := congrArg (eval x) (congrFun (congrFun h2 i) k)
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_sum, map_sum] at h4
  simp only [Matrix.transpose_apply, map_mul, hc, map_pow, eval_X] at h4
  change ∑ j, (c i j ⬝ᵥ x) * (c k j ⬝ᵥ x) = _
  rw [h4, mul_comm, dotProduct, Matrix.one_apply]
  simp only [← pow_two]
  split_ifs <;> simp

theorem upper (a b c m : ℕ) (hb : b ≤ 3) (hc : Odd c)
    (h : m ∈ designRows (2 ^ (4 * a + b) * c)) : m ≤ 8 * a + 2 ^ b := by
  obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ (4 * a + b) * c := ⟨_, rfl⟩
  rw [← hn] at h
  obtain ⟨A, hA⟩ := h
  rcases m with _ | k
  · exact Nat.zero_le _
  obtain ⟨B, hB⟩ := mats_of_design hA
  let L := B (Fin.last k)
  have hL : L.transpose * L = 1 := by
    have h := hB (Fin.last k) (Fin.last k)
    rw [if_pos rfl, ← two_smul ℝ, mul_one] at h
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) h
  have hL' : L * L.transpose = 1 := mul_eq_one_comm.1 hL
  have an : ∀ i j : Fin (k + 1), i ≠ j →
      (B i).transpose * B j = -((B j).transpose * B i) := fun i j hij => by
    have h := hB i j
    rw [if_neg hij, mul_zero, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have sq : ∀ i, (B i).transpose * B i = 1 := fun i => by
    have h := hB i i
    rw [if_pos rfl, ← two_smul ℝ, mul_one] at h
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) h
  have pm : ∀ i j : Fin (k + 1), i ≠ Fin.last k →
      (L.transpose * B i) * (L.transpose * B j) = -((B i).transpose * B j) := fun i j hi => by
    rw [an _ _ (Ne.symm hi), neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L, hL', Matrix.one_mul]
  let φ := Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin n)
  let e : ℕ → Module.End ℝ (Fin n → ℝ) := fun i =>
    if hi : i < k then φ (L.transpose * B ⟨i, by omega⟩) else 0
  have hne : ∀ i (hi : i < k), (⟨i, by omega⟩ : Fin (k + 1)) ≠ Fin.last k := fun i hi h => by
    have := congrArg Fin.val h
    simp at this; omega
  have hCl : Cl k e := by
    refine ⟨fun i hi => ?_, fun i j hij hi => ?_⟩
    · simp only [e, hi, dif_pos]
      rw [← map_mul, pm _ _ (hne i hi), sq, map_neg, map_one]
    · have hj : j < k := by omega
      simp only [e, hi, hj, dif_pos]
      rw [← map_mul, ← map_mul, pm _ _ (hne i hi), pm _ _ (hne j hj), ← map_neg,
        an ⟨i, _⟩ ⟨j, _⟩ (fun h => by have := congrArg Fin.val h; simp at this; omega)]
  refine arith a b c k hb hc fun q j hj hk => ?_
  have := dvd_all j hj q (Fin n → ℝ) e (hk ▸ hCl)
  rw [← hn]; simpa using this

theorem rho_eq (a b c : ℕ) (hb : b ≤ 3) (hc : Odd c) :
    radonHurwitz (2 ^ (4 * a + b) * c) = 8 * a + 2 ^ b := by
  have h : padicValNat 2 (2 ^ (4 * a + b) * c) = 4 * a + b := by
    rw [padicValNat.mul (by positivity) hc.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero]
  unfold radonHurwitz
  rw [h, show (4 * a + b) / 4 = a by omega, show (4 * a + b) % 4 = b by omega]

theorem greatest (a b c : ℕ) (hb : b ≤ 3) (hc : Odd c) :
    IsGreatest (designRows (2 ^ (4 * a + b) * c)) (8 * a + 2 ^ b) :=
  ⟨design_of_has ((has_all a b hb).pad c), fun _ h => upper a b c _ hb hc h⟩

theorem form (n : ℕ) (hn : 1 ≤ n) : ∃ a b c, b ≤ 3 ∧ Odd c ∧ n = 2 ^ (4 * a + b) * c := by
  obtain ⟨v, c, hc, h⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  exact ⟨v / 4, v % 4, c, by omega, hc, by rw [Nat.div_add_mod]; exact h⟩

theorem small (a b : ℕ) (hb : b ≤ 3) (h : 5 ≤ 4 * a + b) :
    8 * a + 2 ^ b < 2 ^ (4 * a + b) / 2 + 1 := by
  have h2 : 2 ≤ a ∨ a = 1 := by omega
  rcases h2 with h2 | rfl
  swap
  · interval_cases b <;> first | omega | norm_num
  have h1 : 16 * a + 16 ≤ 2 ^ (4 * a) := by
    clear h
    induction a, h2 using Nat.le_induction with
    | base => norm_num
    | succ a _ ih => rw [show 4 * (a + 1) = 4 * a + 4 by ring, pow_add]; omega
  rw [pow_add]
  interval_cases b <;> omega

theorem square_small (a b c : ℕ) (hb : b ≤ 3) (hc : Odd c)
    (h : 2 ^ (4 * a + b) * c ≤ 8 * a + 2 ^ b) : a = 0 ∧ c = 1 := by
  have h1 : ∀ a : ℕ, 8 * a + 1 ≤ 2 ^ (4 * a) := fun a => by
    induction a with
    | zero => norm_num
    | succ a ih => rw [show 4 * (a + 1) = 4 * a + 4 by ring, pow_add]; omega
  have hb' := Nat.two_pow_pos b
  have h0 : a = 0 := by
    by_contra ha
    have h3 : 8 * a + 8 ≤ 2 ^ (4 * a) := by
      obtain ⟨t, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
      have := h1 t
      rw [show 4 * (t + 1) = 4 * t + 4 by ring, pow_add]; omega
    have h4 : 2 ^ (4 * a + b) ≤ 2 ^ (4 * a + b) * c := Nat.le_mul_of_pos_right _ hc.pos
    rw [pow_add] at h4 h
    interval_cases b <;> omega
  subst h0
  refine ⟨rfl, ?_⟩
  have h5 : 2 ^ b * c ≤ 2 ^ b * 1 := by simpa using h
  have := Nat.le_of_mul_le_mul_left h5 hb'
  have := hc.pos
  omega

end RH

theorem OMA.solution : type_of% @OMA.S_mo_253095_c2.main := by
  refine ⟨RH.rho_eq, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨a, b, c, hb, hc, rfl⟩ := RH.form n hn
    rw [RH.rho_eq a b c hb hc]
    exact RH.greatest a b c hb hc
  · intro n hn
    constructor
    · intro h
      obtain ⟨a, b, c, hb, hc, rfl⟩ := RH.form n hn
      obtain ⟨rfl, rfl⟩ := RH.square_small a b c hb hc ((RH.greatest a b c hb hc).2 h)
      interval_cases b <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact (RH.greatest 0 0 1 (by norm_num) odd_one).1
      · exact (RH.greatest 0 1 1 (by norm_num) odd_one).1
      · exact (RH.greatest 0 2 1 (by norm_num) odd_one).1
      · exact (RH.greatest 0 3 1 (by norm_num) odd_one).1
  · exact RH.greatest 1 0 1 (by norm_num) odd_one
  · intro k hk
    have hb : k % 4 ≤ 3 := by omega
    have e : 2 ^ k = 2 ^ (4 * (k / 4) + k % 4) * 1 := by rw [Nat.div_add_mod, mul_one]
    have hs := RH.small (k / 4) (k % 4) hb (by omega)
    rw [Nat.div_add_mod] at hs
    refine ⟨?_, fun h => ?_⟩
    · have := RH.rho_eq (k / 4) (k % 4) 1 hb odd_one
      rw [← e] at this
      rw [this]; exact hs
    · have := RH.greatest (k / 4) (k % 4) 1 hb odd_one
      rw [← e] at this
      exact absurd (this.2 h) (by omega)

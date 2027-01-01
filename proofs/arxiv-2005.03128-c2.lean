import OMAStatements.S_arxiv_2005_03128_c2
import Mathlib

namespace C2005
open OMA.S_arxiv_2005_03128_c2
open MvPolynomial TensorProduct

section gen
variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

lemma leibn (μ : M →+ N →+ P) (T1 : M →+ M) (T2 : N →+ N) (T : P →+ P)
    (h : ∀ m n, T (μ m n) = μ (T1 m) n + μ m (T2 n)) (r : ℕ) (m : M) (n : N) :
    T^[r] (μ m n) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal r, r.choose q.1 • μ (T1^[q.1] m) (T2^[q.2] n) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_sum,
      Finset.sum_antidiagonal_choose_succ_nsmul (fun a b => μ (T1^[a] m) (T2^[b] n)) r, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [map_nsmul, h, nsmul_add, Function.iterate_succ_apply', Function.iterate_succ_apply', add_comm]
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    rw [Nat.choose_symm_of_eq_add (show r = q.1 + q.2 by omega)]

lemma frob (μ : M →+ N →+ P) (T1 : M →+ M) (T2 : N →+ N) (T : P →+ P)
    (h : ∀ m n, T (μ m n) = μ (T1 m) n + μ m (T2 n)) {p : ℕ} (hp : p.Prime) (hP : ∀ z : P, p • z = 0) (m : M) (n : N) :
    T^[p] (μ m n) = μ (T1^[p] m) n + μ m (T2^[p] n) := by
  rw [leibn μ T1 T2 T h]
  have h0 : ((p, 0) : ℕ × ℕ) ≠ (0, p) := by simp [hp.ne_zero]
  rw [← Finset.sum_subset (s₁ := {(p, 0), (0, p)}) (by
      intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp) (by
      intro q hq hq'
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h2 : q.1 ≠ 0 := by
        intro h3; apply hq'; simp; right; ext <;> simp <;> omega
      have h4 : q.1 ≠ p := by
        intro h3; apply hq'; simp; left; ext <;> simp <;> omega
      obtain ⟨c, hc⟩ := hp.dvd_choose_self h2 (by omega)
      rw [hc, mul_smul, hP]), Finset.sum_pair h0]
  simp
end gen

/-- An operator on a tensor product from two operators which are compatible with the scalars. -/
lemma tens {A : Type*} [CommRing A] {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    (δ : A → A) (T1 : M →+ M) (T2 : N →+ N) (h1 : ∀ (a : A) m, T1 (a • m) = a • T1 m + δ a • m)
    (h2 : ∀ (a : A) m, T2 (a • m) = a • T2 m + δ a • m) :
    ∃ T : M ⊗[A] N →+ M ⊗[A] N, ∀ m n, T (m ⊗ₜ n) = T1 m ⊗ₜ n + m ⊗ₜ T2 n := by
  let μ : M →+ N →+ M ⊗[A] N := AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun n => T1 m ⊗ₜ n + m ⊗ₜ T2 n)
    (fun x y => by rw [map_add, tmul_add, tmul_add]; abel)) (fun x y => by
      ext z; simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_tmul]; abel)
  refine ⟨TensorProduct.liftAddHom μ fun a m n => ?_, fun m n => rfl⟩
  change T1 (a • m) ⊗ₜ n + (a • m) ⊗ₜ T2 n = T1 m ⊗ₜ (a • n) + m ⊗ₜ T2 (a • n)
  rw [h1, h2, add_tmul, tmul_add, smul_tmul, smul_tmul, smul_tmul]; abel


section abs
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] (x : R) (d : R →+ R)

/-- twisted differential -/
def dt : R →+ R := d - AddMonoidHom.mulLeft x

lemma dt_app (f : R) : dt x d f = d f - x * f := rfl

variable {x d}

lemma ops {dl : A → A} (a2 : ∀ (a : A) m, d (a • m) = a • d m + dl a • m) :
    ∃ (D : R ⊗[A] R →+ R ⊗[A] R) (D₂ : R ⊗[A] (R ⊗[A] R) →+ R ⊗[A] (R ⊗[A] R)),
      (∀ f h, D (f ⊗ₜ h) = dt x d f ⊗ₜ h + f ⊗ₜ d h) ∧ (∀ f z, D₂ (f ⊗ₜ z) = dt x d f ⊗ₜ z + f ⊗ₜ D z) := by
  have a1 : ∀ (a : A) m, dt x d (a • m) = a • dt x d m + dl a • m := by
    intro a m; rw [dt_app, dt_app, a2, mul_smul_comm, smul_sub]; abel
  obtain ⟨D, hD⟩ := tens dl (dt x d) d a1 a2
  have a3 : ∀ (a : A) (z : R ⊗[A] R), D (a • z) = a • D z + dl a • z := by
    intro a z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add, smul_add]; abel
    | tmul f h => rw [smul_tmul', hD, hD, a1, add_tmul, smul_add, smul_tmul', smul_tmul', smul_tmul']; abel
  obtain ⟨D₂, hD₂⟩ := tens dl (dt x d) D a1 a3
  exact ⟨D, D₂, hD, hD₂⟩

variable {D : R ⊗[A] R →+ R ⊗[A] R} {D₂ : R ⊗[A] (R ⊗[A] R) →+ R ⊗[A] (R ⊗[A] R)}
    (hD : ∀ f h, D (f ⊗ₜ h) = dt x d f ⊗ₜ h + f ⊗ₜ d h) (hD₂ : ∀ f z, D₂ (f ⊗ₜ z) = dt x d f ⊗ₜ z + f ⊗ₜ D z)
include hD

lemma ff1 (f h : R) : D (f ⊗ₜ h) = d f ⊗ₜ h + f ⊗ₜ d h - (x * f) ⊗ₜ h := by
  rw [hD, dt_app, sub_tmul]; abel

include hD₂

lemma ff2 (f g h : R) : D₂ (f ⊗ₜ (g ⊗ₜ h)) = d f ⊗ₜ (g ⊗ₜ h) + f ⊗ₜ (d g ⊗ₜ h) + f ⊗ₜ (g ⊗ₜ d h)
          - (x * f) ⊗ₜ (g ⊗ₜ h) - f ⊗ₜ ((x * g) ⊗ₜ h) := by
  rw [hD₂, dt_app, sub_tmul, ff1 hD, tmul_sub, tmul_add]; abel

lemma nilp {p : ℕ} (hp : p.Prime) (c1 : ∀ z : R, p • z = 0) (b1 : ∀ g, d^[p] g = 0) (b2 : ∀ g, (dt x d)^[p] g = 0) :
    (∀ z, D^[p] z = 0) ∧ ∀ z, D₂^[p] z = 0 := by
  have c2 : ∀ z : R ⊗[A] R, p • z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
    | tmul f h => rw [smul_tmul', c1, zero_tmul]
  have c3 : ∀ z : R ⊗[A] (R ⊗[A] R), p • z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
    | tmul f h => rw [smul_tmul', c1, zero_tmul]
  have b3 : ∀ z, D^[p] z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact iterate_map_zero D p
    | add x y hx hy => rw [iterate_map_add, hx, hy, add_zero]
    | tmul f h =>
      let μ : R →+ R →+ R ⊗[A] R := AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun n => m ⊗ₜ n)
        (fun x y => tmul_add _ _ _)) (fun x y => by ext z; exact add_tmul _ _ _)
      have := frob μ (dt x d) d D (fun m n => hD m n) hp c2 f h
      rw [b2, b1, map_zero, map_zero, add_zero] at this
      exact this
  refine ⟨b3, fun z => ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => exact iterate_map_zero D₂ p
  | add x y hx hy => rw [iterate_map_add, hx, hy, add_zero]
  | tmul f h =>
    let μ : R →+ R ⊗[A] R →+ R ⊗[A] (R ⊗[A] R) := AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun n => m ⊗ₜ n)
      (fun x y => tmul_add _ _ _)) (fun x y => by ext z; exact add_tmul _ _ _)
    have := frob μ (dt x d) D D₂ (fun m n => hD₂ m n) hp c3 f h
    rw [b2, b3, map_zero, map_zero, add_zero] at this
    exact this

omit hD hD₂ in
lemma filt {dl : A → A} (a2 : ∀ (a : A) m, d (a • m) = a • d m + dl a • m) (hx : d x = x ^ 2) (h1 : d 1 = 0)
    {α β : R →ₗ[A] A} (hαβ : ∀ g : R, g = α g • (1 : R) + β g • x) (hα1 : α 1 = 1) (hαX : α x = 0) (hβX : β x = 1)
    (f1 : ∀ f h, D (f ⊗ₜ h) = d f ⊗ₜ h + f ⊗ₜ d h - (x * f) ⊗ₜ h)
    (f2 : ∀ f g h, D₂ (f ⊗ₜ (g ⊗ₜ h)) = d f ⊗ₜ (g ⊗ₜ h) + f ⊗ₜ (d g ⊗ₜ h) + f ⊗ₜ (g ⊗ₜ d h)
          - (x * f) ⊗ₜ (g ⊗ₜ h) - f ⊗ₜ ((x * g) ⊗ₜ h)) :
    ∃ (ι : R ⊗[A] R →+ R ⊗[A] (R ⊗[A] R)) (π : R ⊗[A] (R ⊗[A] R) →+ R ⊗[A] R),
        (∀ f h z, ι ((f ⊗ₜ h) * z) = (f ⊗ₜ (1 ⊗ₜ h)) * ι z) ∧
        (∀ f h z, π ((f ⊗ₜ (1 ⊗ₜ h)) * z) = (f ⊗ₜ h) * π z) ∧
        (∀ z, ι (D z) = D₂ (ι z)) ∧ (∀ z, π (D₂ z) = D (π z)) ∧
        Function.Injective ι ∧ Function.Surjective π ∧ (∀ z, π z = 0 ↔ ∃ w, ι w = z) ∧
        ι (1 ⊗ₜ 1) = 1 ⊗ₜ (x ⊗ₜ 1) ∧ π (1 ⊗ₜ (1 ⊗ₜ 1)) = 1 ⊗ₜ 1 := by
  let m0 : R →ₗ[A] R ⊗[A] R := (TensorProduct.mk (A) _ _) (x)
  let m1 : R →ₗ[A] R ⊗[A] R := (TensorProduct.mk (A) _ _) 1
  let pa : R ⊗[A] R →ₗ[A] R := TensorProduct.lift ((LinearMap.lsmul (A) _).comp α)
  let pb : R ⊗[A] R →ₗ[A] R := TensorProduct.lift ((LinearMap.lsmul (A) _).comp β)
  let ι := LinearMap.lTensor (R) m0
  let sg := LinearMap.lTensor (R) m1
  let π := LinearMap.lTensor (R) pa
  let ρ := LinearMap.lTensor (R) pb
  have hι : ∀ f h, ι (f ⊗ₜ h) = f ⊗ₜ (x ⊗ₜ h) := fun _ _ => rfl
  have hsg : ∀ f h, sg (f ⊗ₜ h) = f ⊗ₜ (1 ⊗ₜ h) := fun _ _ => rfl
  have hπ : ∀ f g h, π (f ⊗ₜ (g ⊗ₜ h)) = f ⊗ₜ (α g • h) := fun _ _ _ => rfl
  have hρ : ∀ f g h, ρ (f ⊗ₜ (g ⊗ₜ h)) = f ⊗ₜ (β g • h) := fun _ _ _ => rfl
  have ind : ∀ {Q : R ⊗[A] (R ⊗[A] R) → Prop}, Q 0 → (∀ y w, Q y → Q w → Q (y + w)) → (∀ f g h, Q (f ⊗ₜ (g ⊗ₜ h))) → ∀ z, Q z := by
    intro Q h0 ha ht z
    induction z using TensorProduct.induction_on with
    | zero => exact h0
    | add y w hy hw => exact ha y w hy hw
    | tmul f w =>
      induction w using TensorProduct.induction_on with
      | zero => rw [tmul_zero]; exact h0
      | add y w hy hw => rw [tmul_add]; exact ha _ _ hy hw
      | tmul g h => exact ht f g h
  have ρι : ∀ z, ρ (ι z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y w hy hw => rw [map_add, map_add, hy, hw]
    | tmul f h => rw [hι, hρ, hβX, one_smul]
  have πsg : ∀ z, π (sg z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y w hy hw => rw [map_add, map_add, hy, hw]
    | tmul f h => rw [hsg, hπ, hα1, one_smul]
  have πι : ∀ z, π (ι z) = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y w hy hw => rw [map_add, map_add, hy, hw, add_zero]
    | tmul f h => rw [hι, hπ, hαX, zero_smul, tmul_zero]
  have total : ∀ z, ι (ρ z) + sg (π z) = z := by
    refine ind (by simp) (fun y w hy hw => ?_) (fun f g h => ?_)
    · rw [map_add, map_add, map_add, map_add]
      conv_rhs => rw [← hy, ← hw]
      abel
    · rw [hρ, hπ, hι, hsg, ← tmul_add, ← smul_tmul, ← smul_tmul, ← add_tmul]
      congr 2
      conv_rhs => rw [hαβ g]
      rw [add_comm]
  refine ⟨ι.toAddMonoidHom, π.toAddMonoidHom, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro f h z
    change ι _ = _ * ι z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y w hy hw => rw [mul_add, map_add, map_add, mul_add, hy, hw]
    | tmul f' h' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, hι, hι, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · intro f h
    refine ind (by simp) (fun y w hy hw => by rw [mul_add, map_add, map_add, mul_add, hy, hw]) (fun f' g h' => ?_)
    simp only [LinearMap.toAddMonoidHom_coe]
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hπ, hπ, Algebra.TensorProduct.tmul_mul_tmul,
      mul_smul_comm]
  · intro z
    change ι _ = D₂ (ι z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y w hy hw => rw [map_add, map_add, map_add, map_add, hy, hw]
    | tmul f h =>
      rw [f1, hι, f2, map_sub, map_add, hι, hι, hι, hx, ← pow_two]; abel
  · refine ind (by simp) (fun y w hy hw => by rw [map_add, map_add, map_add, map_add, hy, hw]) (fun f g h => ?_)
    simp only [LinearMap.toAddMonoidHom_coe]
    have hα : α (d g) - α (x * g) = dl (α g) := by
      rw [← map_sub]
      have e : d g - x * g = dl (α g) • (1 : R) + (dl (β g) - α g) • x := by
        conv_lhs => rw [hαβ g]
        rw [map_add, a2, a2, hx, h1, mul_add, sub_smul, mul_smul_comm, mul_smul_comm, mul_one, pow_two, smul_zero]; abel
      rw [e, map_add, map_smul, map_smul, hα1, hαX]
      simp
    rw [f2, map_sub, map_sub, map_add, map_add, hπ, hπ, hπ, hπ, hπ, hπ, f1, a2, tmul_add, ← hα, sub_smul, tmul_sub]
    abel
  · exact Function.LeftInverse.injective ρι
  · exact Function.RightInverse.surjective πsg
  · intro z
    constructor
    · intro hz
      refine ⟨ρ z, ?_⟩
      have := total z
      change π z = 0 at hz
      rw [hz, map_zero, add_zero] at this
      exact this
    · rintro ⟨w, rfl⟩; exact πι w
  · simp only [LinearMap.toAddMonoidHom_coe]
    rw [hπ, hα1, one_smul]

end abs

variable {k : Type} [Field k] {n : ℕ} {i j : Fin n}


lemma mem_Inv (f : (MvPolynomial (Fin n) k)) : f ∈ Inv k i j ↔ rename (Equiv.swap i j) f = f := Iff.rfl

lemma d_X (l : Fin n) : d k n (X l) = X l ^ 2 := by simp [d, mkDerivation_X]

lemma d_swap (σ : Equiv.Perm (Fin n)) (f : (MvPolynomial (Fin n) k)) : d k n (rename σ f) = rename σ (d k n f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [d]
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp => simp only [map_mul, rename_X, Derivation.leibniz, hp, d_X, smul_eq_mul, map_add, map_pow]

lemma d_Inv {f : (MvPolynomial (Fin n) k)} (hf : f ∈ Inv k i j) : d k n f ∈ Inv k i j := by
  rw [mem_Inv] at hf ⊢; rw [← d_swap, hf]

lemma s1 : (X i + X j : (MvPolynomial (Fin n) k)) ∈ Inv k i j := by
  rw [mem_Inv]; simp [add_comm]

lemma s2 : (X i * X j : (MvPolynomial (Fin n) k)) ∈ Inv k i j := by
  rw [mem_Inv]; simp [mul_comm]

lemma decomp (hij : i ≠ j) (g : (MvPolynomial (Fin n) k)) : ∃ a b : Inv k i j, g = (a : (MvPolynomial (Fin n) k)) + (b : (MvPolynomial (Fin n) k)) * X i := by
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨algebraMap k _ c, 0, by rw [ZeroMemClass.coe_zero, zero_mul, add_zero]; rfl⟩
  | add p q hp hq =>
    obtain ⟨a, b, h⟩ := hp
    obtain ⟨a', b', h'⟩ := hq
    exact ⟨a + a', b + b', by rw [h, h']; push_cast; ring⟩
  | mul_X p l hp =>
    obtain ⟨a, b, h⟩ := hp
    by_cases h1 : l = i
    · subst h1
      refine ⟨-b * ⟨_, s2 (k := k) (i := l) (j := j)⟩, a + b * ⟨_, s1 (k := k) (i := l) (j := j)⟩, ?_⟩
      rw [h]; push_cast; ring
    · by_cases h2 : l = j
      · subst h2
        refine ⟨a * ⟨_, s1 (k := k) (i := i) (j := l)⟩ + b * ⟨_, s2 (k := k) (i := i) (j := l)⟩, -a, ?_⟩
        rw [h]; push_cast; ring
      · have hl : (X l : (MvPolynomial (Fin n) k)) ∈ Inv k i j := by rw [mem_Inv]; simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
        refine ⟨a * ⟨_, hl⟩, b * ⟨_, hl⟩, ?_⟩
        rw [h]; push_cast; ring

lemma decomp_uniq (hij : i ≠ j) {a b a' b' : Inv k i j} (h : (a : (MvPolynomial (Fin n) k)) + (b : (MvPolynomial (Fin n) k)) * X i = (a' : (MvPolynomial (Fin n) k)) + (b' : (MvPolynomial (Fin n) k)) * X i) : a = a' ∧ b = b' := by
  have h2 := congrArg (rename (Equiv.swap i j)) h
  simp only [map_add, map_mul, rename_X, Equiv.swap_apply_left, (mem_Inv _).1 a.2, (mem_Inv _).1 b.2,
    (mem_Inv _).1 a'.2, (mem_Inv _).1 b'.2] at h2
  have h3 : ((b : (MvPolynomial (Fin n) k)) - (b' : (MvPolynomial (Fin n) k))) * (X i - X j) = 0 := by linear_combination h - h2
  have h4 : (X i - X j : (MvPolynomial (Fin n) k)) ≠ 0 := by
    rw [sub_ne_zero]; exact fun h => hij (X_injective h)
  have h5 : (b : (MvPolynomial (Fin n) k)) = b' := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h h4
  refine ⟨Subtype.ext ?_, Subtype.ext h5⟩
  rw [h5] at h; exact add_right_cancel h

/-- the differential as an additive map -/
noncomputable def dR (k : Type) [Field k] (n : ℕ) : MvPolynomial (Fin n) k →+ MvPolynomial (Fin n) k := (d k n).toLinearMap.toAddMonoidHom

lemma hd' (f : MvPolynomial (Fin n) k) : dR k n f = d k n f := rfl

lemma nils (i : Fin n) (p : ℕ) (hp : p.Prime) (hchar : CharP k p) :
    (∀ g, (dR k n)^[p] g = 0) ∧ ∀ g, (dt (X i) (dR k n))^[p] g = 0 := by
  have c1 : ∀ z : MvPolynomial (Fin n) k, p • z = 0 := fun z => by
    rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hX : ∀ (l : Fin n) (r : ℕ), (dR k n)^[r] (X l) = (r.factorial : MvPolynomial (Fin n) k) * X l ^ (r + 1) := by
    intro l r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, hd', Derivation.leibniz, Derivation.leibniz_pow, d_X, Nat.factorial_succ]
      have : d k n (r.factorial : MvPolynomial (Fin n) k) = 0 := Derivation.map_natCast _ _
      rw [this]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
  have b1 : ∀ g, (dR k n)^[p] g = 0 := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      rw [Function.iterate_succ_apply]
      have : (dR k n) (C a) = 0 := by rw [hd']; simp [d]
      rw [this]; exact iterate_map_zero (dR k n) q
    | add x y hx hy => rw [iterate_map_add, hx, hy, add_zero]
    | mul_X x l hx =>
      have := frob (AddMonoidHom.mul : MvPolynomial (Fin n) k →+ MvPolynomial (Fin n) k →+ MvPolynomial (Fin n) k) (dR k n) (dR k n) (dR k n) (fun m n' => by
        change d k n _ = _
        simp only [AddMonoidHom.mul_apply, hd', Derivation.leibniz, smul_eq_mul]; ring) hp c1 x (X l)
      simp only [AddMonoidHom.mul_apply] at this
      rw [this, hx, hX, zero_mul, zero_add]
      have h0 : ((p.factorial : ℕ) : MvPolynomial (Fin n) k) = 0 := by
        rw [CharP.cast_eq_zero_iff _ p]; exact Nat.dvd_factorial hp.pos le_rfl
      rw [h0, zero_mul, mul_zero]
  have b2 : ∀ g, (dt (X i) (dR k n))^[p] g = 0 := by
    intro g
    have := frob (AddMonoidHom.mul : MvPolynomial (Fin n) k →+ MvPolynomial (Fin n) k →+ MvPolynomial (Fin n) k) (dR k n) (dt (X i) (dR k n)) (dt (X i) (dR k n)) (fun m n' => by
        simp only [AddMonoidHom.mul_apply, hd', dt_app, Derivation.leibniz, smul_eq_mul]; ring) hp c1 g 1
    simp only [AddMonoidHom.mul_apply, mul_one] at this
    rw [this, b1, zero_add]
    have h2 : dt (X i) (dR k n) (dt (X i) (dR k n) 1) = 0 := by
      have h3 : dR k n 1 = 0 := (d k n).map_one_eq_zero
      have h4 : dR k n (X i) = X i ^ 2 := d_X i
      rw [dt_app, dt_app, h3, mul_one, zero_sub, map_neg, h4]; ring
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp.two_le
    rw [add_comm 2 q, Function.iterate_add_apply]
    change _ * (dt (X i) (dR k n))^[q] (dt (X i) (dR k n) (dt (X i) (dR k n) 1)) = 0
    rw [h2, iterate_map_zero, mul_zero]
  exact ⟨b1, b2⟩

/-- everything in the abstract setting -/
lemma allA {A S : Type} [CommRing A] [CommRing S] [Algebra A S] {x : S} {d : S →+ S} {dl : A → A}
    (a2 : ∀ (a : A) m, d (a • m) = a • d m + dl a • m) (hx : d x = x ^ 2) (h1 : d 1 = 0)
    (hab : ∃ α β : S →ₗ[A] A, (∀ g : S, g = α g • (1 : S) + β g • x) ∧ α 1 = 1 ∧ α x = 0 ∧ β x = 1)
    (hp : ∀ p : ℕ, p.Prime → (∀ z : S, p • z = 0) → (∀ g, d^[p] g = 0) ∧ ∀ g, (dt x d)^[p] g = 0) :
    ∃ (D : B A S →+ B A S) (D₂ : BB A S →+ BB A S), IsDiff x d D ∧ IsDiff₂ x d D₂ ∧
      (∀ p : ℕ, p.Prime → (∀ z : S, p • z = 0) → (∀ g, d^[p] g = 0) ∧ (∀ z, D^[p] z = 0) ∧ ∀ z, D₂^[p] z = 0) ∧
      ∃ (ι : B A S →+ BB A S) (π : BB A S →+ B A S), IsExactSequence x D D₂ ι π := by
  obtain ⟨D, D₂, h3, h4⟩ := ops (x := x) a2
  obtain ⟨α, β, e1, e2, e3, e4⟩ := hab
  have f1 := ff1 h3
  have f2 := ff2 h3 h4
  refine ⟨D, D₂, f1, f2, fun p hpp hz => ?_, filt a2 hx h1 e1 e2 e3 e4 f1 f2⟩
  obtain ⟨b1, b2⟩ := hp p hpp hz
  exact ⟨b1, nilp h3 h4 hpp hz b1 b2⟩

lemma allS {k S : Type} [Field k] [CommRing S] [Algebra k S] (A : Subalgebra k S) {x : S} {d : S →+ S}
    (hd : ∀ f g, d (f * g) = f * d g + g * d f) (hA : ∀ a ∈ A, d a ∈ A) (hx : d x = x ^ 2) (h1 : d 1 = 0)
    (hex : ∀ g : S, ∃ a b : A, g = (a : S) + (b : S) * x)
    (huniq : ∀ a b a' b' : A, (a : S) + (b : S) * x = (a' : S) + (b' : S) * x → a = a' ∧ b = b')
    (hp : ∀ p : ℕ, p.Prime → (∀ z : S, p • z = 0) → (∀ g, d^[p] g = 0) ∧ ∀ g, (dt x d)^[p] g = 0) :
    ∃ (D : B A S →+ B A S) (D₂ : BB A S →+ BB A S), IsDiff x d D ∧ IsDiff₂ x d D₂ ∧
      (∀ p : ℕ, p.Prime → (∀ z : S, p • z = 0) → (∀ g, d^[p] g = 0) ∧ (∀ z, D^[p] z = 0) ∧ ∀ z, D₂^[p] z = 0) ∧
      ∃ (ι : B A S →+ BB A S) (π : BB A S →+ B A S), IsExactSequence x D D₂ ι π := by
  refine allA (dl := fun a : A => ⟨d a, hA a a.2⟩) (fun a m => ?_) hx h1 ?_ hp
  · simp only [Subalgebra.smul_def, smul_eq_mul, hd]; ring
  choose α β h using hex
  have key : ∀ (g : S) (a b : A), g = (a : S) + (b : S) * x → α g = a ∧ β g = b := fun g a b hg =>
    huniq _ _ _ _ ((h g).symm.trans hg)
  have h1 : ∀ y z : S, y + z = ((α y + α z : A) : S) + ((β y + β z : A) : S) * x := by
    intro y z
    conv_lhs => rw [h y, h z]
    push_cast; ring
  have h2 : ∀ (c : A) (y : S), c • y = ((c * α y : A) : S) + ((c * β y : A) : S) * x := by
    intro c y
    conv_lhs => rw [h y]
    rw [Subalgebra.smul_def, smul_eq_mul]; push_cast; ring
  refine ⟨{ toFun := α, map_add' := fun x y => (key _ _ _ (h1 x y)).1, map_smul' := fun c x => (key _ _ _ (h2 c x)).1 },
    { toFun := β, map_add' := fun x y => (key _ _ _ (h1 x y)).2, map_smul' := fun c x => (key _ _ _ (h2 c x)).2 }, fun g => ?_, ?_, ?_, ?_⟩
  · change g = α g • (1 : S) + β g • x
    conv_lhs => rw [h g]
    simp only [Subalgebra.smul_def, smul_eq_mul, mul_one]
  · exact (key 1 1 0 (by simp)).1
  · exact (key x 0 1 (by simp)).1
  · exact (key x 0 1 (by simp)).2

lemma char_of {p : ℕ} (hp : p.Prime) (i : Fin n) (h : ∀ z : (MvPolynomial (Fin n) k), p • z = 0) : CharP k p := by
  have h1 := h 1
  rw [nsmul_eq_mul, mul_one, ← map_natCast (C : k →+* (MvPolynomial (Fin n) k)), ← map_zero (C : k →+* (MvPolynomial (Fin n) k))] at h1
  have h2 : (p : k) = 0 := C_injective _ _ h1
  exact (CharP.charP_iff_prime_eq_zero hp).2 h2

end C2005

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_03128_c2.main := by
  intro k _ n i j hij
  refine (C2005.allS (OMA.S_arxiv_2005_03128_c2.Inv k i j) (x := (MvPolynomial.X i : MvPolynomial (Fin n) k)) (d := C2005.dR k n)
    (fun f g => (OMA.S_arxiv_2005_03128_c2.d k n).leibniz f g) (fun a ha => C2005.d_Inv ha)
    (C2005.d_X i) ((OMA.S_arxiv_2005_03128_c2.d k n).map_one_eq_zero) (fun g => C2005.decomp hij g)
    (fun _ _ _ _ h => C2005.decomp_uniq hij h)
    (fun p hp hz => C2005.nils i p hp (C2005.char_of hp i hz))).imp fun D h => h.imp fun D₂ h => ⟨h.1, h.2.1, fun p hp hc => h.2.2.1 p hp fun z => ?_, h.2.2.2⟩
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

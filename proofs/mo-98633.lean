import OMAStatements.S_mo_98633

namespace OMA.S_mo_98633.Sol1

open IsNilpotent

theorem nil_sum {R : Type*} [Ring R] {n : ℕ} (a b : Fin n → R)
    (ha : ∀ i j, Commute (a i) (a j)) (hb : ∀ i j, Commute (b i) (b j))
    (hab : ∀ i j, Commute (a i) (b j)) (hn : ∀ i, IsNilpotent (a i)) :
    IsNilpotent (∑ i, a i * b i) := by
  apply Commute.isNilpotent_sum
  · intro i _
    exact (hab i i).isNilpotent_mul_right (hn i)
  · intro i j _ _
    exact ((ha i j).mul_right (hab i j)).mul_left (((hab j i).symm).mul_right (hb i j))

theorem comm_sum {R : Type*} [Ring R] {n : ℕ} (a b c : Fin n → R)
    (ha : ∀ i j, Commute (a i) (c j)) (hb : ∀ i j, Commute (b i) (b j))
    (hab : ∀ i j, Commute (a i) (b j)) (hcb : ∀ i j, Commute (c i) (b j)) :
    Commute (∑ i, a i * b i) (∑ i, c i * b i) := by
  apply Commute.sum_left; intro i _; apply Commute.sum_right; intro j _
  exact ((ha i j).mul_right (hab i j)).mul_left (((hcb j i).symm).mul_right (hb i j))

theorem pow_smulmap {B V : Type} [CommRing B] [Algebra ℚ B] [AddCommGroup V] [Module B V] [Module ℚ V]
    [IsScalarTower ℚ B V] (b : B) (k : ℕ) (v : V) :
    ((DistribSMul.toLinearMap ℚ V b) ^ k) v = (b ^ k) • v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [_root_.pow_succ, Module.End.mul_apply, ih, _root_.pow_succ, mul_smul]; rfl

theorem nil_smulmap {B V : Type} [CommRing B] [Algebra ℚ B] [AddCommGroup V] [Module B V] [Module ℚ V]
    [IsScalarTower ℚ B V] (b : B) (hb : IsNilpotent b) :
    IsNilpotent (DistribSMul.toLinearMap ℚ V b) := by
  obtain ⟨k, hk⟩ := hb
  exact ⟨k, by ext v; rw [pow_smulmap, hk, zero_smul]; rfl⟩

theorem field_nil {B V : Type} [CommRing B] [Algebra ℚ B] [AddCommGroup V] [Module B V] [Module ℚ V]
    [IsScalarTower ℚ B V] {n : ℕ} (h : Fin n → B) (N : Fin n → Module.End ℚ V)
    (hN : ∀ i j, Commute (N i) (N j)) (hh : ∀ i, IsNilpotent (h i))
    (hc : ∀ i j v, N i (h j • v) = h j • N i v) : IsNilpotent (field h N) := by
  unfold field
  apply nil_sum
  · intro i j; ext v; simp [smul_smul, mul_comm]
  · exact hN
  · intro i j; ext v; simp [hc]
  · intro i; exact nil_smulmap _ (hh i)


theorem first_order {B V : Type} [CommRing B] [Algebra ℚ B] [AddCommGroup V] [Module B V] [Module ℚ V]
    [IsScalarTower ℚ B V] {n : ℕ} (D : Fin n → Derivation ℚ B B) (N : Fin n → Module.End ℚ V)
    (hL : ∀ i (f : B) (v : V), N i (f • v) = D i f • v + f • N i v)
    (e : B) (i : Fin n) (v : V) (he : e * e = 0) :
    transport (Pi.single i e) N v = v + e • N i v := by
  have hF : ∀ w, field (Pi.single i e) N w = e • N i w := by
    intro w
    simp only [field]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; ext; simp [Pi.single_apply, hj]
    · simp
  have hde : e * D i e = 0 := by
    have h0 : D i (e * e) = 0 := by rw [he]; simp
    rw [Derivation.leibniz] at h0
    have h2 : (2 : B) * (e * D i e) = 0 := by
      linear_combination h0
    have hu : IsUnit (2 : B) := by
      have := (isUnit_of_invertible (2:ℚ)).map (algebraMap ℚ B)
      rwa [map_ofNat] at this
    exact (hu.mul_right_eq_zero).1 h2
  have hsq : field (Pi.single i e) N ^ 2 = 0 := by
    ext w
    rw [sq, Module.End.mul_apply, hF, hF, hL, smul_add, smul_smul, smul_smul, hde, he, zero_smul,
      zero_smul, add_zero]
    rfl
  unfold transport
  rw [exp_eq_sum hsq]
  simp [Finset.sum_range_succ, hF]

end OMA.S_mo_98633.Sol1

open OMA.S_mo_98633 OMA.S_mo_98633.Sol1 IsNilpotent TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_98633.main := by
  intro B V _ _ _ _ _ _ n D N hL hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hN
    have hcN : ∀ h : Fin n → B, Displacement D h → ∀ i j v, N i (h j • v) = h j • N i v := by
      intro h hh i j v; rw [hL, hh.2, zero_smul, zero_add]
    have hFnil : ∀ h : Fin n → B, Displacement D h → IsNilpotent (field h N) :=
      fun h hh => field_nil h N hN hh.1 (hcN h hh)
    refine ⟨?_, ?_, ?_⟩
    · intro h k hh hk
      have hadd : field (h + k) N = field h N + field k N := by
        ext v; simp [field, add_smul, Finset.sum_add_distrib]
      have hc : Commute (field h N) (field k N) := by
        unfold field
        apply comm_sum
        · intro i j; ext v; simp [smul_smul, mul_comm]
        · exact hN
        · intro i j; ext v; simp [hcN h hh]
        · intro i j; ext v; simp [hcN k hk]
      unfold transport
      rw [hadd, exp_add_of_commute hc (hFnil h hh) (hFnil k hk)]
    · have : field (0 : Fin n → B) N = 0 := by ext v; simp [field]
      unfold transport; rw [this, exp_zero]
    · intro h hh f v
      have hPnil : IsNilpotent (pullback D h) := by
        unfold pullback
        apply nil_sum
        · intro i j; ext x; simp [mul_left_comm]
        · exact hD
        · intro i j; ext x; simp [Derivation.leibniz, hh.2]
        · intro i
          obtain ⟨k, hk⟩ := hh.1 i
          exact ⟨k, by rw [LinearMap.pow_mulLeft, hk, LinearMap.mulLeft_zero_eq_zero]⟩
      let g : TensorProduct ℚ B V →ₗ[ℚ] V := TensorProduct.lift (LinearMap.mk₂ ℚ (fun (f : B) (v : V) => f • v)
        (fun _ _ _ => add_smul _ _ _) (fun c m n => smul_assoc c m n) (fun _ _ _ => smul_add _ _ _)
        (fun c m n => smul_comm m c n))
      let FL : Module.End ℚ (TensorProduct ℚ B V) := (field h N).lTensor B
      let PR : Module.End ℚ (TensorProduct ℚ B V) := (pullback D h).rTensor V
      have hcomm : Commute PR FL := by ext; simp [FL, PR]
      have hnilFL : IsNilpotent FL := (hFnil h hh).map (Module.End.lTensorAlgHom ℚ V B)
      have hnilPR : IsNilpotent PR := hPnil.map (Module.End.rTensorAlgHom ℚ B V)
      have key : field h N ∘ₗ g = g ∘ₗ (PR + FL) := by
        apply TensorProduct.ext'
        intro f v
        simp [g, PR, FL, field, pullback, hL, smul_add, Finset.sum_add_distrib, Finset.sum_smul,
          Finset.smul_sum, mul_smul, smul_comm f]
      have := Module.End.commute_exp_left_of_commute (hcomm.isNilpotent_add hnilPR hnilFL) (hFnil h hh) key
      have h2 := LinearMap.congr_fun this (f ⊗ₜ v)
      have h3 : exp PR = (exp (pullback D h)).rTensor V := by
        obtain ⟨k, hk⟩ := hPnil
        have hk' : PR ^ k = 0 := by simp only [PR, LinearMap.rTensor_pow, hk, LinearMap.rTensor_zero]
        rw [exp_eq_sum hk', exp_eq_sum hk]
        change _ = LinearMap.rTensorHom V _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.map_smul_of_tower]
        simp [PR, LinearMap.rTensor_pow]
      have h4 : exp FL = (exp (field h N)).lTensor B := by
        obtain ⟨k, hk⟩ := hFnil h hh
        have hk' : FL ^ k = 0 := by simp only [FL, LinearMap.lTensor_pow, hk, LinearMap.lTensor_zero]
        rw [exp_eq_sum hk', exp_eq_sum hk]
        change _ = LinearMap.lTensorHom B _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.map_smul_of_tower]
        simp [FL, LinearMap.lTensor_pow]
      rw [exp_add_of_commute hcomm hnilPR hnilFL, h3, h4] at h2
      simpa [g, transport] using h2
  · intro e i v he
    exact first_order D N hL e i v he
  · intro e d i j v he hd hDe hDd
    rw [first_order D N hL e i _ he, first_order D N hL d j _ hd, first_order D N hL e i v he,
      first_order D N hL d j _ hd]
    simp only [map_add, hL, hDe, hDd, zero_smul, zero_add, smul_add, smul_sub, smul_smul]
    rw [mul_comm d e]; abel
  · intro M φ hN hM hφ h hh hN1 hM1 hN2 hM2 v
    have h1 := field_nil h N hN hh hN2
    have h2 := field_nil h M hM hh hM2
    have := Module.End.commute_exp_left_of_commute (g := φ.restrictScalars ℚ) h1 h2 (by
      ext w
      simp [OMA.S_mo_98633.field, hφ])
    exact (LinearMap.congr_fun this v).symm

import OMAStatements.S_mo_429742_c2
import Mathlib

namespace W3_429742
open OMA.S_mo_429742_c2

lemma prod_central {X : Type} [Group X] (z : X) (hz : ∀ y, z * y = y * z) :
    ∀ (n : ℕ) (b : Fin n → X),
      (List.ofFn fun i : Fin n => z * b i).prod = z ^ n * (List.ofFn b).prod := by
  intro n
  induction n with
  | zero => intro b; simp
  | succ n ih =>
    intro b
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ih (fun i => b i.succ),
      pow_succ]
    have h1 : b 0 * z ^ n = z ^ n * b 0 := by
      have : Commute z (b 0) := hz (b 0)
      exact ((this.pow_left n).eq).symm
    calc z * b 0 * (z ^ n * (List.ofFn fun i : Fin n => b i.succ).prod)
        = z * (b 0 * z ^ n) * (List.ofFn fun i : Fin n => b i.succ).prod := by group
      _ = z * (z ^ n * b 0) * (List.ofFn fun i : Fin n => b i.succ).prod := by rw [h1]
      _ = z ^ n * z * (b 0 * (List.ofFn fun i : Fin n => b i.succ).prod) := by group

lemma prod_comm {A : Type} [CommGroup A] (y : A) :
    ∀ (n : ℕ) (b : Fin n → A),
      (List.ofFn fun i : Fin n => y * b i).prod = y ^ n * (List.ofFn b).prod :=
  prod_central y (fun w => mul_comm y w)

lemma center_dvd {X : Type} [Group X] (n : ℕ) (h : IsRep (fun _ : X => (1 : X)) n) :
    Monoid.exponent (Subgroup.center X) ∣ n := by
  obtain ⟨a, ha⟩ := h
  have h1 := ha 1
  simp only [one_mul] at h1
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro g
  have hz : ∀ y, (g : X) * y = y * g := fun y => (Subgroup.mem_center_iff.1 g.2 y).symm
  apply Subtype.ext
  have h2 := ha g
  rw [prod_central (g : X) hz n (fun i => a i.succ)] at h2
  have hc : a 0 * (g : X) ^ n = (g : X) ^ n * a 0 := ((Commute.pow_left (hz (a 0)) n).eq).symm
  simp only [Subgroup.coe_pow, OneMemClass.coe_one]
  calc (g : X) ^ n = (g : X) ^ n * (a 0 * (List.ofFn fun i : Fin n => a i.succ).prod) := by
        rw [← h1, mul_one]
    _ = a 0 * (g : X) ^ n * (List.ofFn fun i : Fin n => a i.succ).prod := by rw [hc]; group
    _ = 1 := by rw [mul_assoc]; exact h2.symm

lemma ab_dvd {X : Type} [Group X] (n : ℕ) (h : IsRep (fun _ : X => (1 : X)) n) :
    Monoid.exponent (Abelianization X) ∣ n := by
  obtain ⟨a, ha⟩ := h
  let φ := (Abelianization.of : X →* Abelianization X)
  have key : ∀ x, (1 : Abelianization X) = φ (a 0) * (φ x) ^ n *
      (List.ofFn fun i : Fin n => φ (a i.succ)).prod := by
    intro x
    have := congrArg φ (ha x)
    rw [map_one, map_mul, map_list_prod, List.map_ofFn] at this
    have e : (φ ∘ fun i : Fin n => x * a i.succ) = fun i => φ x * φ (a i.succ) := by
      funext i; simp
    rw [e, prod_comm] at this
    rw [this, mul_assoc]
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro g
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  have k1 := key 1
  have kx := key x
  rw [map_one, one_pow, mul_one] at k1
  have : (QuotientGroup.mk x : Abelianization X) = φ x := rfl
  rw [this]
  calc φ x ^ n = φ x ^ n * (φ (a 0) * (List.ofFn fun i : Fin n => φ (a i.succ)).prod) := by
        rw [← k1, mul_one]
    _ = 1 := by rw [mul_left_comm, ← mul_assoc]; exact kx.symm

lemma rep_exp {X : Type} [Group X] [Finite X] :
    IsRep (fun _ : X => (1 : X)) (Monoid.exponent X) := by
  refine ⟨fun _ => 1, fun x => ?_⟩
  simp only [mul_one, one_mul, List.ofFn_const, List.prod_replicate]
  exact (Monoid.pow_exponent_eq_one x).symm

end W3_429742

open W3_429742 OMA.S_mo_429742_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_429742_c2.main := by
  intro X _ _
  have he : 0 < Monoid.exponent X := Monoid.ExponentExists.of_finite.exponent_pos
  have hmem : Monoid.exponent X ∈ {n | 1 ≤ n ∧ IsRep (fun _ : X => (1 : X)) n} := ⟨he, rep_exp⟩
  have hmin := Nat.sInf_mem (Set.nonempty_of_mem hmem)
  have hle : deg (fun _ : X => (1 : X)) ≤ Monoid.exponent X := Nat.sInf_le hmem
  have hc := center_dvd _ hmin.2
  have ha := ab_dvd _ hmin.2
  refine ⟨fun n h => ⟨center_dvd n h, ab_dvd n h⟩, hmin.1, hle, hc, ha, ?_⟩
  rintro (h | h)
  · rw [h] at hc; exact le_antisymm hle (Nat.le_of_dvd hmin.1 hc)
  · rw [h] at ha; exact le_antisymm hle (Nat.le_of_dvd hmin.1 ha)

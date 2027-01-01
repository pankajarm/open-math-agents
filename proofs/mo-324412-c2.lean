import OMAStatements.S_mo_324412_c2
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots

open OMA.S_mo_324412_c2

theorem OMA.solution : type_of% @OMA.S_mo_324412_c2.main := by
  classical
  intro p _
  let r : PowerSeries ℤ_[p] →+* PowerSeries (ZMod p) := PowerSeries.map PadicInt.toZMod
  have red (f : PowerSeries ℤ_[p]) : ¬ muZero f ↔ r f = 0 := by
    simp only [muZero, not_exists, not_not]
    have ker (a : ℤ_[p]) : (p : ℤ_[p]) ∣ a ↔ PadicInt.toZMod a = 0 := by
      rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton]
    constructor
    · intro h
      ext j
      rw [map_zero]
      exact (ker _).mp (h j)
    · intro h j
      apply (ker _).mpr
      change PowerSeries.coeff j (r f) = 0
      rw [h,map_zero]
  let u : Polynomial (ZMod p) := Polynomial.X + Polynomial.C 1
  have line_eq (m : ℕ) :
      r (line p m) = ((u ^ m : Polynomial (ZMod p)) : PowerSeries (ZMod p)) - 1 := by
    simp [r,line,u]
  have inj : Function.Injective (fun m => r (line p m)) := by
    intro m n h
    change r (line p m) = r (line p n) at h
    rw [line_eq,line_eq,sub_left_inj] at h
    have eq := Polynomial.coe_injective (ZMod p) h
    have d := congrArg Polynomial.natDegree eq
    simpa only [u,Polynomial.natDegree_pow,Polynomial.natDegree_X_add_C,mul_one] using d
  constructor
  · intro F good E bad
    have live : F.map r ≠ 0 := by
      intro h
      apply (red (F.eval 0)).mpr _ good
      rw [← Polynomial.eval_map_apply,h,Polynomial.eval_zero]
    have subset : (E.image (fun m => r (line p m))).val ⊆ (F.map r).roots := by
      intro x hx
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hx
      rw [Polynomial.mem_roots live,Polynomial.IsRoot.def,Polynomial.eval_map_apply]
      exact (red _).mp (bad m hm)
    have count := Polynomial.card_le_degree_of_subset_roots subset
    rw [Finset.card_image_of_injective _ inj] at count
    exact count.trans Polynomial.natDegree_map_le
  · intro k hk
    let c : PowerSeries ℤ_[p] := PowerSeries.C ((p : ℤ_[p]) ^ k)
    let F : Polynomial (PowerSeries ℤ_[p]) := Polynomial.X + Polynomial.C (c - PowerSeries.X)
    have diag : F.eval (line p 1) = c := by simp [F,line,add_comm]
    refine ⟨F,Polynomial.natDegree_X_add_C _,?_,?_⟩
    · by_contra h
      have bad := (red _).mp h
      have hcp : PadicInt.toZMod (p : ℤ_[p]) = 0 := by simp
      have rc : r c = 0 := by
        unfold r c
        rw [PowerSeries.map_C,map_pow,hcp,zero_pow hk.ne',map_zero]
      have rx : r PowerSeries.X = PowerSeries.X := PowerSeries.map_X _
      rw [show F.eval 0 = c - PowerSeries.X by simp [F],map_sub,rc,rx,zero_sub] at bad
      exact PowerSeries.X_ne_zero (neg_eq_zero.mp bad)
    · intro n
      rw [diag]
      have prime : Prime (p : ℤ_[p]) := PadicInt.prime_p
      constructor
      · intro h
        apply (pow_dvd_pow_iff prime.ne_zero prime.not_isUnit).mp
        simpa [c] using h 0
      · intro hn j
        rw [show c = PowerSeries.C ((p : ℤ_[p]) ^ k) from rfl,PowerSeries.coeff_C]
        split
        · exact pow_dvd_pow _ hn
        · exact dvd_zero _

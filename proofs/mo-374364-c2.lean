import OMAStatements.S_mo_374364_c2

open OMA.S_mo_374364_c2

namespace ConicCalculation

variable {n : ℕ} {M E : Type} [AddCommGroup M] [CommRing E]

private theorem eqs {i : Fin n} {p : Point} (c : center i p) :
    p 3 = (i.val : ℂ) * p 0 ∧ p 4 = (i.val : ℂ) * p 1 ∧ p 0 * p 1 = p 2 ^ 2 :=
  ⟨sub_eq_zero.mp (congrFun c.2 0), sub_eq_zero.mp (congrFun c.2 1),
    sub_eq_zero.mp (congrFun c.2 2)⟩

private theorem smooth {i : Fin n} {p : Point} (c : center i p) :
    p 0 ≠ 0 ∨ p 1 ≠ 0 := by
  obtain ⟨h3,h4,h2⟩ := eqs c
  by_cases h : p 0 = 0
  · right
    intro k
    have hz : p 2 = 0 := by
      apply sq_eq_zero_iff.mp
      rw [← h2,h,zero_mul]
    apply c.1
    funext j
    fin_cases j <;> simp [h3,h4,hz,h,k]
  exact Or.inl h

private theorem disjoint {i j : Fin n} {p : Point} (ci : center i p) (cj : center j p) :
    i = j := by
  have val : (i.val : ℂ) = j.val := by
    rcases smooth ci with h | h
    · exact mul_right_cancel₀ h ((eqs ci).1.symm.trans (eqs cj).1)
    · exact mul_right_cancel₀ h ((eqs ci).2.1.symm.trans (eqs cj).2.1)
  exact Fin.ext (Nat.cast_injective val)

private theorem directions (i : Fin n) (p : Point) (hp : p ≠ 0) (d : Direction) :
    incident i p d ↔ d ≠ 0 ∧ (center i p ∨ ∃ c : ℂ, d = c • equations i p) := by
  constructor
  · rintro ⟨hd,h⟩
    refine ⟨hd, ?_⟩
    by_cases h0 : equations i p = 0
    · exact Or.inl ⟨hp,h0⟩
    have hex : ∃ j, equations i p j ≠ 0 := by
      by_contra he
      exact h0 (funext fun j => Classical.byContradiction fun hj => he ⟨j,hj⟩)
    obtain ⟨j,hj⟩ := hex
    right
    refine ⟨d j / equations i p j, ?_⟩
    funext k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
    exact (eq_div_iff hj).mpr (by rw [mul_comm, h, mul_comm])
  · rintro ⟨hd,c | ⟨r,rfl⟩⟩
    · exact ⟨hd, by simp [c.2]⟩
    refine ⟨hd, fun j k => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

private theorem product (D : ConicGysin n M E) (i : Fin n) (x y z w : ℤ) :
    D.cup (D.push i (x - 4*y,-y)) (D.push i (z - 4*w,-w))
      = x*w + y*z := by
  rw [D.projection,D.self]
  have hc : D.h ^ 3 + 8 * D.h ^ 2 * D.t = 0 := by
    calc
      _ = (D.h + 2 * D.t) ^ 2 * (D.h + 4 * D.t) -
          (20 * D.h + 16 * D.t) * D.t ^ 2 := by ring
      _ = 0 := by rw [D.bundle,D.point]; ring
  have h : divisor D.t D.h (x - 4*y,-y) * (-D.h * divisor D.t D.h (z - 4*w,-w))
      = (x*w+y*z) • (D.h ^ 2 * D.t) := by
    simp only [divisor,zsmul_eq_mul]
    push_cast
    calc
      _ = ((x:E)*w+y*z) * (D.h ^ 2 * D.t) - y*w*(D.h ^ 3 + 8 * D.h ^ 2 * D.t) -
          (x - 4*(y:E))*(z - 4*(w:E))*D.h*D.t ^ 2 := by ring
      _ = _ := by rw [hc,D.point]; ring
  rw [h,map_zsmul,D.fibre,Int.zsmul_eq_mul,mul_one]

private theorem pairCycles (D : ConicGysin n M E) (x y z w : Lattice n) :
    D.cup (cycles D x y) (cycles D z w) = ∑ i, (x i * w i + y i * z i) := by
  unfold cycles
  rw [D.symmetric,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.symmetric,map_sum,Finset.sum_eq_single i]
  · exact product D i _ _ _ _
  · intro j _ hji
    rw [D.projection,D.away i j (fun _ hi hj => hji (disjoint hj hi))]
    simp
  · simp

private theorem triangularIdentity (G : Gram n) (hs : ∀ i j, G i j = G j i)
    (he : ∀ i, 2 ∣ G i i) (i j : Fin n) :
    triangular G i j + triangular G j i = G i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [triangular,h,not_lt_of_ge h.le,h.ne.symm]
  · simp only [triangular,lt_self_iff_false,↓reduceIte]
    have := he i
    omega
  · simp [triangular,h,not_lt_of_ge h.le,h.ne.symm,hs i j]

private theorem isometry (D : ConicGysin n M E) (G : Gram n) (hs : ∀ i j, G i j = G j i)
    (he : ∀ i, 2 ∣ G i i) (x y : Lattice n) :
    D.cup (lift D G x) (lift D G y) = form G x y := by
  unfold lift form
  rw [pairCycles,Finset.sum_add_distrib]
  simp only [rows,Finset.mul_sum,Finset.sum_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← triangularIdentity G hs he i j]
  ring

private theorem addLift (D : ConicGysin n M E) (G : Gram n) (x y : Lattice n) :
    lift D G (x+y) = lift D G x + lift D G y := by
  unfold lift cycles
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_add]
  apply congrArg (D.push i)
  ext <;> simp only [rows,Pi.add_apply,Prod.fst_add,Prod.snd_add,mul_add,Finset.sum_add_distrib]
      <;> ring

private def unitVector (i : Fin n) : Lattice n := fun j => if i = j then 1 else 0

private theorem test (G : Gram n) (i : Fin n) (x : Lattice n) :
    form G (unitVector i) x = rows G x i := by
  simp [form,unitVector]

private theorem byCoordinates (D : ConicGysin n M E) (G : Gram n) (x : Lattice n) (a : M) :
    D.cup (lift D G x) a = ∑ i, x i * D.cup (lift D G (unitVector i)) a := by
  let f : Lattice n →+ M := AddMonoidHom.mk' (lift D G) (addLift D G)
  have expand : ∑ i, x i • unitVector i = x := by
    funext j
    simp [unitVector,Finset.sum_apply]
  rw [D.symmetric]
  change D.cup a (f x) = _
  conv_lhs => rw [← expand,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,map_zsmul,Int.zsmul_eq_mul,D.symmetric]
  rfl

private theorem splitting (D : ConicGysin n M E) (G : Gram n)
    (hu : Function.Bijective (rows G))
    (iso : ∀ x y, D.cup (lift D G x) (lift D G y) = form G x y) (a : M) :
    ∃! x, ∀ y, D.cup (lift D G y) (a - lift D G x) = 0 := by
  obtain ⟨x,hx⟩ := hu.2 (fun i => D.cup (lift D G (unitVector i)) a)
  refine ⟨x, fun y => ?_, fun z hz => ?_⟩
  · rw [map_sub,iso,byCoordinates,form,hx,sub_self]
  · apply hu.1
    rw [hx]
    funext i
    have h := hz (unitVector i)
    rw [map_sub,iso,test] at h
    exact (sub_eq_zero.mp h).symm

end ConicCalculation

open ConicCalculation in
theorem OMA.solution : type_of% @OMA.S_mo_374364_c2.main := by
  intro n
  refine ⟨fun i => ⟨?_,fun p c => ⟨smooth c, fun j => disjoint c⟩⟩, directions, ?_⟩
  · refine ⟨![1,0,0,(i.val : ℂ),0], ?_, ?_⟩
    · intro he
      have hh := congrFun he 0
      simp at hh
    · funext j
      fin_cases j <;> simp [equations]
  · intro M E _ _ D
    refine ⟨pairCycles D, ?_⟩
    intro G hs he hu
    have iso := isometry D G hs he
    refine ⟨addLift D G, ?_, iso, splitting D G hu iso⟩
    intro x y h
    apply hu.1
    funext i
    rw [← test,← test,← iso,← iso,h]

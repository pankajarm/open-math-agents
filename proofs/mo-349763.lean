import OMAStatements.S_mo_349763
import Mathlib
-- Credit: @pankajarm

namespace X209w4B

theorem foldl_eq {R : Type} [CommRing R] {ι : Type} (g : ι → R) (l : List ι) (a : R) :
    l.foldl (fun acc j => acc + g j) a = a + (l.map g).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

theorem foldl_sum {R : Type} [CommRing R] (r : Nat) (c f : Fin r → R) :
    (List.finRange r).foldl (fun acc j => acc + c j * f j) 0 = ∑ j, c j * f j := by
  rw [foldl_eq (fun j => c j * f j), zero_add, Fin.sum_univ_def]

theorem part1 (K : Type) [CommRing K] (M r : Nat) (f : Fin r → (Fin (M + 1) → K) → K)
    (hf : ∀ j (u : K) x, f j (fun i => u * x i) = u * f j x) :
      let NonZero : (n : Nat) → (Fin n → K) → Prop := fun _ x => ∃ i, x i ≠ 0
      let ProjEq : (n : Nat) → (Fin n → K) → (Fin n → K) → Prop := fun _ x y =>
        ∃ u : Kˣ, ∀ i, x i = (u : K) * y i
      let ιPlus : (Fin (M + 1) → K) → (Fin (M + 1 + r) → K) := fun x =>
        Fin.addCases x (fun j => f j x)
      let ιMinus : (Fin (M + 1) → K) → (Fin (M + 1 + r) → K) := fun x =>
        Fin.addCases x (fun _ => 0)
      (∀ x, NonZero (M + 1) x → NonZero (M + 1 + r) (ιPlus x) ∧ NonZero (M + 1 + r) (ιMinus x)) ∧
      (∀ x y, ProjEq (M + 1) x y →
        ProjEq (M + 1 + r) (ιPlus x) (ιPlus y) ∧ ProjEq (M + 1 + r) (ιMinus x) (ιMinus y)) ∧
      (∀ x y, ProjEq (M + 1 + r) (ιPlus x) (ιPlus y) → ProjEq (M + 1) x y) ∧
      (∀ x y, ProjEq (M + 1 + r) (ιMinus x) (ιMinus y) → ProjEq (M + 1) x y) ∧
      (∀ x y, ProjEq (M + 1 + r) (ιPlus x) (ιMinus y) ↔
        ProjEq (M + 1) x y ∧ ∀ j, f j x = 0) := by
  intro NonZero ProjEq ιPlus ιMinus
  have hxy : ∀ (x y : Fin (M + 1) → K) (u : K), (∀ i, x i = u * y i) → x = fun i => u * y i :=
    fun x y u h => funext h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨i, hi⟩
    refine ⟨⟨Fin.castAdd r i, ?_⟩, ⟨Fin.castAdd r i, ?_⟩⟩
    · simp only [ιPlus, Fin.addCases_left]; exact hi
    · simp only [ιMinus, Fin.addCases_left]; exact hi
  · rintro x y ⟨u, hu⟩
    refine ⟨⟨u, ?_⟩, ⟨u, ?_⟩⟩
    · intro i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [ιPlus, Fin.addCases_left]; exact hu i
      · simp only [ιPlus, Fin.addCases_right]; rw [hxy x y _ hu, hf]
    · intro i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [ιMinus, Fin.addCases_left]; exact hu i
      · simp only [ιMinus, Fin.addCases_right, mul_zero]
  · rintro x y ⟨u, hu⟩
    refine ⟨u, fun i => ?_⟩
    have := hu (Fin.castAdd r i)
    simp only [ιPlus, Fin.addCases_left] at this
    exact this
  · rintro x y ⟨u, hu⟩
    refine ⟨u, fun i => ?_⟩
    have := hu (Fin.castAdd r i)
    simp only [ιMinus, Fin.addCases_left] at this
    exact this
  · intro x y
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨⟨u, fun i => ?_⟩, fun j => ?_⟩
      · have := hu (Fin.castAdd r i)
        simp only [ιPlus, ιMinus, Fin.addCases_left] at this
        exact this
      · have := hu (Fin.natAdd (M + 1) j)
        simp only [ιPlus, ιMinus, Fin.addCases_right, mul_zero] at this
        exact this
    · rintro ⟨⟨u, hu⟩, hj⟩
      refine ⟨u, fun i => ?_⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [ιPlus, ιMinus, Fin.addCases_left]; exact hu i
      · simp only [ιPlus, ιMinus, Fin.addCases_right, mul_zero]; exact hj j

theorem part3 (PicD : Type) [AddCommGroup PicD] (deg : PicD →+ Int)
      (L₁ L₂ : PicD) (d₁ d₂ : Nat) (h1 : 0 < d₁) (h2 : 0 < d₂)
      (e1 : deg L₁ = Int.ofNat d₁) (e2 : deg L₂ = Int.ofNat d₂) :
      deg (d₂ • L₁ - d₁ • L₂) = 0 ∧
      ((∃ a b : Nat, 0 < a ∧ 0 < b ∧ a • L₁ = b • L₂) ↔
       (∃ m : Nat, 0 < m ∧ m • (d₂ • L₁ - d₁ • L₂) = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_sub, map_nsmul, map_nsmul, e1, e2]
    simp only [Int.ofNat_eq_natCast, nsmul_eq_mul]
    ring
  · rintro ⟨a, b, ha, hb, hab⟩
    have hd := congrArg deg hab
    rw [map_nsmul, map_nsmul, e1, e2] at hd
    simp only [Int.ofNat_eq_natCast, nsmul_eq_mul] at hd
    have hd' : a * d₁ = b * d₂ := by exact_mod_cast hd
    refine ⟨b, hb, ?_⟩
    rw [smul_sub, smul_comm b d₁ L₂, ← hab, smul_smul, smul_smul, Nat.mul_comm d₁ a, hd',
      sub_self]
  · rintro ⟨m, hm, h⟩
    refine ⟨m * d₂, m * d₁, Nat.mul_pos hm h2, Nat.mul_pos hm h1, ?_⟩
    rw [smul_sub, sub_eq_zero] at h
    rw [← smul_smul, ← smul_smul, h]

end X209w4B

namespace X209w4B

theorem part2 (R : Type) [CommRing R] (J : Ideal R) (r : Nat) (f : Fin r → R)
    (hJ : ∀ x : R, x ∈ J ↔ ∃ c : Fin r → R,
        (List.finRange r).foldl (fun acc j => acc + c j * f j) 0 = x) :
      let FiberProd : Subring (R × R) :=
        { carrier := { p : R × R | Ideal.Quotient.mk J p.1 = Ideal.Quotient.mk J p.2 }
          mul_mem' := fun {a b} ha hb => by
            change Ideal.Quotient.mk J (a.1 * b.1) = Ideal.Quotient.mk J (a.2 * b.2)
            rw [map_mul, map_mul, ha, hb]
          one_mem' := rfl
          add_mem' := fun {a b} ha hb => by
            change Ideal.Quotient.mk J (a.1 + b.1) = Ideal.Quotient.mk J (a.2 + b.2)
            rw [map_add, map_add, ha, hb]
          zero_mem' := rfl
          neg_mem' := fun {a} ha => by
            change Ideal.Quotient.mk J (-a.1) = Ideal.Quotient.mk J (-a.2)
            rw [map_neg, map_neg, ha] }
      (FiberProd = Subring.closure
        (Set.range (fun a : R => (a, a)) ∪ Set.range (fun j : Fin r => (f j, (0 : R))))) ∧
      (∀ (T : Type) [CommRing T] (α β : T →+* R),
        (Ideal.Quotient.mk J).comp α = (Ideal.Quotient.mk J).comp β →
        ∃ γ : T →+* FiberProd,
          (∀ t, (γ t).1.1 = α t ∧ (γ t).1.2 = β t) ∧
          (∀ γ' : T →+* FiberProd, (∀ t, (γ' t).1.1 = α t ∧ (γ' t).1.2 = β t) → γ' = γ)) ∧
      (∀ (S : Type) [CommRing S] (I_D : Ideal S) (φ : S →+* R),
        (∀ a : S, a ∈ I_D → φ a ∈ J) →
        ∃ ψ : { p : S × S // Ideal.Quotient.mk I_D p.1 = Ideal.Quotient.mk I_D p.2 } → FiberProd,
          (∀ p, (ψ p).1 = (φ p.1.1, φ p.1.2))) := by
  intro FiberProd
  have memF : ∀ p : R × R, p ∈ FiberProd ↔ p.1 - p.2 ∈ J := by
    intro p
    show Ideal.Quotient.mk J p.1 = Ideal.Quotient.mk J p.2 ↔ _
    exact Ideal.Quotient.eq
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · rintro ⟨a, b⟩ hab
      rw [memF] at hab
      obtain ⟨c, hc⟩ := (hJ _).mp hab
      rw [foldl_sum] at hc
      have e : ((a, b) : R × R) = (b, b) + ∑ j, (c j, c j) * (f j, 0) := by
        rw [Prod.ext_iff]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.fst_mul,
          Prod.snd_mul, mul_zero, Finset.sum_const_zero, add_zero]
        refine ⟨?_, trivial⟩
        rw [hc]; ring
      rw [e]
      apply Subring.add_mem
      · exact Subring.subset_closure (Or.inl ⟨b, rfl⟩)
      · apply Subring.sum_mem
        intro j _
        apply Subring.mul_mem
        · exact Subring.subset_closure (Or.inl ⟨c j, rfl⟩)
        · exact Subring.subset_closure (Or.inr ⟨j, rfl⟩)
    · rw [Subring.closure_le]
      rintro p (⟨a, rfl⟩ | ⟨j, rfl⟩)
      · rw [SetLike.mem_coe, memF, sub_self]; exact J.zero_mem
      · rw [SetLike.mem_coe, memF, sub_zero, hJ]
        refine ⟨Pi.single j 1, ?_⟩
        rw [foldl_sum]
        simp [Pi.single_apply]
  · intro T _ α β hab
    have hm : ∀ t, (α t, β t) ∈ FiberProd := by
      intro t
      show Ideal.Quotient.mk J (α t) = Ideal.Quotient.mk J (β t)
      exact RingHom.congr_fun hab t
    refine ⟨(α.prod β).codRestrict FiberProd hm, fun t => ⟨rfl, rfl⟩, ?_⟩
    intro γ' hγ'
    ext t
    · exact (hγ' t).1
    · exact (hγ' t).2
  · intro S _ I_D φ hφ
    refine ⟨fun p => ⟨(φ p.1.1, φ p.1.2), ?_⟩, fun p => rfl⟩
    rw [memF]
    have := Ideal.Quotient.eq.mp p.2
    show φ p.1.1 - φ p.1.2 ∈ J
    rw [← map_sub]
    exact hφ _ this

end X209w4B

theorem OMA.solution : type_of% @OMA.S_mo_349763.main :=
  ⟨X209w4B.part1, X209w4B.part2, X209w4B.part3⟩

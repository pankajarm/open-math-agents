import OMAStatements.S_mo_381950

namespace OMA.P_mo_381950

open OMA.S_mo_381950

-- ============================================================================
-- Part 1: Golod-Shafarevich + Shafarevich Finiteness Thresholds
-- ============================================================================

private lemma gs_ineq (d r ρ δ : Nat) (hgs : 4 * r > d * d) (hshaf : r ≤ d + ρ + δ) :
    ((d : Int) - 2) * ((d : Int) - 2) < 4 * ((ρ : Int) + (δ : Int) + 1) := by
  have h1 : ((d : Int) - 2) * ((d : Int) - 2) = (d : Int) * (d : Int) - 4 * (d : Int) + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h2 : (d : Int) * (d : Int) < 4 * (r : Int) := by
    have : (d * d : Nat) < 4 * r := hgs
    have hcast : ((d * d : Nat) : Int) < ((4 * r : Nat) : Int) := Int.ofNat_lt.mpr this
    simpa [Int.natCast_mul] using hcast
  omega

private lemma part1 :
    (∀ (d r ρ δ : Nat), 4 * r > d * d → r ≤ d + ρ + δ →
      ((d : Int) - 2) * ((d : Int) - 2) < 4 * ((ρ : Int) + (δ : Int) + 1)) ∧
    (∀ (d r : Nat), 4 * r > d * d → r ≤ d → d ≤ 3) ∧
    (∀ (d r : Nat), 4 * r > d * d → r ≤ d + 1 → d ≤ 4) := by
  refine ⟨gs_ineq, ?_, ?_⟩
  · intro d r hgs hr
    have h := gs_ineq d r 0 0 hgs (by omega)
    by_cases hd : d ≤ 3
    · exact hd
    · exfalso
      have hge : (2 : Int) ≤ (d : Int) - 2 := by omega
      have hsq : 2 * 2 ≤ ((d : Int) - 2) * ((d : Int) - 2) := Int.mul_le_mul hge hge (by omega) (by omega)
      omega
  · intro d r hgs hr
    have h := gs_ineq d r 1 0 hgs (by omega)
    by_cases hd : d ≤ 4
    · exact hd
    · exfalso
      have hge : (3 : Int) ≤ (d : Int) - 2 := by omega
      have hsq : 3 * 3 ≤ ((d : Int) - 2) * ((d : Int) - 2) := Int.mul_le_mul hge hge (by omega) (by omega)
      omega

-- ============================================================================
-- Part 2: Hilbert Class Field Tower & Derived Series
-- ============================================================================

private lemma grp_mul_right_inv (G : Grp) (a : G.carrier) : G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) = G.mul (G.inv (G.inv a)) G.one :=
    congrArg (G.mul (G.inv (G.inv a))) (G.mul_left_inv a)
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h1
  have h2 := G.mul_left_inv (G.inv a)
  rwa [← h1] at h2

private lemma grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  have h := G.mul_left_inv G.one
  rwa [G.mul_one] at h

private lemma commSub_mono (G : Grp) {S T : G.carrier → Prop} (hST : ∀ x, S x → T x)
    {x : G.carrier} (hx : CommSub G S x) : CommSub G T x := by
  induction hx with
  | one => exact CommSub.one
  | gen a b ha hb => exact CommSub.gen a b (hST a ha) (hST b hb)
  | mul _ _ ih1 ih2 => exact CommSub.mul ih1 ih2
  | inv _ ih => exact CommSub.inv ih

private lemma part2 (G : Grp) :
    ((∀ a b : G.carrier, G.mul a b = G.mul b a) ↔
     (∀ x : G.carrier, derivedSeries G 1 x → x = G.one)) ∧
    ((∀ x : G.carrier, derivedSeries G 1 x) → ∀ n x, derivedSeries G n x) := by
  constructor
  · constructor
    · intro hab x hx
      change CommSub G (derivedSeries G 0) x at hx
      induction hx with
      | one => rfl
      | gen a b _ _ =>
        unfold comm
        rw [hab a b, G.mul_assoc b a (G.inv a), grp_mul_right_inv, G.mul_one, grp_mul_right_inv]
      | mul _ _ ih1 ih2 => rw [ih1, ih2, G.one_mul]
      | inv _ ih => rw [ih, grp_inv_one]
    · intro h1 a b
      have hc : comm G a b = G.one := h1 _ (CommSub.gen a b trivial trivial)
      unfold comm at hc
      have h2 := congrArg (fun t => G.mul t b) hc
      rw [G.mul_assoc, G.mul_left_inv, G.mul_one, G.one_mul] at h2
      have h3 := congrArg (fun t => G.mul t a) h2
      rw [G.mul_assoc, G.mul_left_inv, G.mul_one] at h3
      exact h3
  · intro hperf n
    induction n with
    | zero => intro _; trivial
    | succ n ih =>
      intro x
      exact commSub_mono G (fun y _ => ih y) (hperf x)

-- ============================================================================
-- Part 3: Concrete Non-Abelian Finite Groups S₃ and Q₈
-- ============================================================================

private lemma s3_comm_even : ∀ a b : Fin 6, (comm S3Grp a b).val % 2 = 0 := by decide
private lemma s3_mul_even : ∀ a b : Fin 6, a.val % 2 = 0 → b.val % 2 = 0 → (S3Grp.mul a b).val % 2 = 0 := by decide
private lemma s3_inv_even : ∀ a : Fin 6, a.val % 2 = 0 → (S3Grp.inv a).val % 2 = 0 := by decide
private lemma s3_even_comm_one : ∀ a b : Fin 6, a.val % 2 = 0 → b.val % 2 = 0 → comm S3Grp a b = S3Grp.one := by
  dsimp only [comm, S3Grp]; decide

private lemma s3_derived1 (x : S3Grp.carrier) : derivedSeries S3Grp 1 x ↔ x.val % 2 = 0 := by
  constructor
  · intro hx
    change CommSub S3Grp (derivedSeries S3Grp 0) x at hx
    induction hx with
    | one => rfl
    | gen a b _ _ => exact s3_comm_even a b
    | mul _ _ ih1 ih2 => exact s3_mul_even _ _ ih1 ih2
    | inv _ ih => exact s3_inv_even _ ih
  · intro hev
    rcases x with ⟨v, hv⟩
    dsimp only at hev
    have hv' : v = 0 ∨ v = 2 ∨ v = 4 := by omega
    rcases hv' with rfl | rfl | rfl
    · exact CommSub.one
    · have h2 : (⟨2, hv⟩ : Fin 6) = S3Grp.inv (comm S3Grp ⟨2, by decide⟩ ⟨1, by decide⟩) := by
        apply Fin.ext; dsimp only [comm, S3Grp]; decide
      rw [h2]; exact CommSub.inv (CommSub.gen _ _ trivial trivial)
    · have h4 : (⟨4, by omega⟩ : Fin 6) = comm S3Grp ⟨2, by omega⟩ ⟨1, by omega⟩ := rfl
      rw [h4]; exact CommSub.gen _ _ trivial trivial

private lemma s3_derived2 (x : S3Grp.carrier) (hx : derivedSeries S3Grp 2 x) : x = S3Grp.one := by
  change CommSub S3Grp (derivedSeries S3Grp 1) x at hx
  induction hx with
  | one => rfl
  | gen a b ha hb => exact s3_even_comm_one a b ((s3_derived1 a).mp ha) ((s3_derived1 b).mp hb)
  | mul _ _ ih1 ih2 => rw [ih1, ih2]; rfl
  | inv _ ih => rw [ih]; rfl

private lemma q8_comm_lt2 : ∀ a b : Fin 8, (comm Q8Grp a b).val < 2 := by decide
private lemma q8_mul_lt2 : ∀ a b : Fin 8, a.val < 2 → b.val < 2 → (Q8Grp.mul a b).val < 2 := by decide
private lemma q8_inv_lt2 : ∀ a : Fin 8, a.val < 2 → (Q8Grp.inv a).val < 2 := by decide
private lemma q8_lt2_comm_one : ∀ a b : Fin 8, a.val < 2 → b.val < 2 → comm Q8Grp a b = Q8Grp.one := by
  dsimp only [comm, Q8Grp]; decide

private lemma q8_derived1 (x : Q8Grp.carrier) : derivedSeries Q8Grp 1 x ↔ x.val < 2 := by
  constructor
  · intro hx
    change CommSub Q8Grp (derivedSeries Q8Grp 0) x at hx
    induction hx with
    | one => decide
    | gen a b _ _ => exact q8_comm_lt2 a b
    | mul _ _ ih1 ih2 => exact q8_mul_lt2 _ _ ih1 ih2
    | inv _ ih => exact q8_inv_lt2 _ ih
  · intro hlt
    rcases x with ⟨v, hv⟩
    dsimp only at hlt
    have hv' : v = 0 ∨ v = 1 := by omega
    rcases hv' with rfl | rfl
    · exact CommSub.one
    · have h1 : (⟨1, by omega⟩ : Fin 8) = comm Q8Grp ⟨2, by omega⟩ ⟨4, by omega⟩ := rfl
      rw [h1]; exact CommSub.gen _ _ trivial trivial

private lemma q8_derived2 (x : Q8Grp.carrier) (hx : derivedSeries Q8Grp 2 x) : x = Q8Grp.one := by
  change CommSub Q8Grp (derivedSeries Q8Grp 1) x at hx
  induction hx with
  | one => rfl
  | gen a b ha hb => exact q8_lt2_comm_one a b ((q8_derived1 a).mp ha) ((q8_derived1 b).mp hb)
  | mul _ _ ih1 ih2 => rw [ih1, ih2]; rfl
  | inv _ ih => rw [ih]; rfl

private lemma part3 :
    (∃ a b : S3Grp.carrier, S3Grp.mul a b ≠ S3Grp.mul b a) ∧
    (∀ x : S3Grp.carrier, derivedSeries S3Grp 1 x ↔ x.val % 2 = 0) ∧
    (∀ x : S3Grp.carrier, derivedSeries S3Grp 2 x → x = S3Grp.one) ∧
    (∃ a b : Q8Grp.carrier, Q8Grp.mul a b ≠ Q8Grp.mul b a) ∧
    (∀ x : Q8Grp.carrier, derivedSeries Q8Grp 1 x ↔ x.val < 2) ∧
    (∀ x : Q8Grp.carrier, derivedSeries Q8Grp 2 x → x = Q8Grp.one) ∧
    (∀ x : Q8Grp.carrier, Q8Grp.mul (Q8Grp.mul x x) (Q8Grp.mul x x) = Q8Grp.one) := by
  refine ⟨⟨⟨1, by omega⟩, ⟨2, by omega⟩, by dsimp only [S3Grp]; decide⟩,
          s3_derived1, s3_derived2,
          ⟨⟨2, by omega⟩, ⟨4, by omega⟩, by dsimp only [Q8Grp]; decide⟩,
          q8_derived1, q8_derived2,
          by dsimp only [Q8Grp]; decide⟩

-- ============================================================================
-- Part 4: Arbitrary Finite Cyclic Groups C_n
-- ============================================================================

private lemma part4 (n : Nat) (hn : n ≥ 1) :
    (∀ a b : (cyclicGrp n hn).carrier, (cyclicGrp n hn).mul a b = (cyclicGrp n hn).mul b a) ∧
    (∀ x : (cyclicGrp n hn).carrier, derivedSeries (cyclicGrp n hn) 1 x → x = (cyclicGrp n hn).one) := by
  have hab : ∀ a b : (cyclicGrp n hn).carrier, (cyclicGrp n hn).mul a b = (cyclicGrp n hn).mul b a := by
    intro a b
    apply Fin.ext
    dsimp only [cyclicGrp]
    rw [Nat.add_comm]
  exact ⟨hab, (part2 (cyclicGrp n hn)).1.mp hab⟩

end OMA.P_mo_381950

open OMA.P_mo_381950 in
theorem OMA.solution : type_of% @OMA.S_mo_381950.main :=
  ⟨part1, part2, part3, part4⟩

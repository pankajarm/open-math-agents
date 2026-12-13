import OMAStatements.S_mo_198968
import Mathlib.Tactic

open OMA.S_mo_198968

def W30g {R : Type} [CommRing R] (L : LieAlg R) : AddCommGroup L.carrier :=
  letI : Zero L.carrier := ⟨L.zero⟩
  letI : Add L.carrier := ⟨L.add⟩
  letI : Neg L.carrier := ⟨L.neg⟩
  { add_assoc := L.add_assoc
    zero_add := L.zero_add
    add_zero := L.add_zero
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun a => (L.add_comm _ _).trans (L.add_neg_cancel a)
    add_comm := L.add_comm }

def W30mg {R : Type} [CommRing R] {L : LieAlg R} (M : LieMod L) : AddCommGroup M.carrier :=
  letI : Zero M.carrier := ⟨M.zero⟩
  letI : Add M.carrier := ⟨M.add⟩
  letI : Neg M.carrier := ⟨M.neg⟩
  { add_assoc := M.add_assoc
    zero_add := M.zero_add
    add_zero := M.add_zero
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun a => (M.add_comm _ _).trans (M.add_neg_cancel a)
    add_comm := M.add_comm }

theorem W30_p1 {R : Type} [CommRing R] (L1 L2 : LieAlg R) (S : L1.carrier → Prop)
    (hS : LieGen L1 S) (φ ψ : L1.carrier → L2.carrier)
    (hφ : IsLieHom L1 L2 φ) (hψ : IsLieHom L1 L2 ψ) (hag : ∀ s, S s → φ s = ψ s) :
    ∀ x, φ x = ψ x := by
  letI := W30g L1
  letI := W30g L2
  obtain ⟨hφa, hφs, hφb⟩ := hφ
  obtain ⟨hψa, hψs, hψb⟩ := hψ
  let Φ : L1.carrier →+ L2.carrier := AddMonoidHom.mk' φ hφa
  let Ψ : L1.carrier →+ L2.carrier := AddMonoidHom.mk' ψ hψa
  let A : LieSubalg L1 :=
    { mem := fun x => φ x = ψ x
      zero_mem := (map_zero Φ).trans (map_zero Ψ).symm
      add_mem := fun {x y} hx hy => by
        show φ (L1.add x y) = ψ (L1.add x y)
        rw [hφa, hψa, hx, hy]
      neg_mem := fun {x} hx => by
        show Φ (-x) = Ψ (-x)
        rw [map_neg, map_neg]
        exact congrArg Neg.neg hx
      smul_mem := fun r {x} hx => by
        show φ (L1.smul r x) = ψ (L1.smul r x)
        rw [hφs, hψs, hx]
      bracket_mem := fun {x y} hx hy => by
        show φ (L1.bracket x y) = ψ (L1.bracket x y)
        rw [hφb, hψb, hx, hy] }
  exact hS A hag

theorem W30_p2a {R : Type} [CommRing R] (L : LieAlg R) (M : LieMod L) (S : L.carrier → Prop)
    (hS : LieGen L S) (m : M.carrier) (hm : ∀ s, S s → M.act s m = M.zero) : IsCE0 M m := by
  letI := W30g L
  letI := W30mg M
  let Φ : L.carrier →+ M.carrier := AddMonoidHom.mk' (fun x => M.act x m) (fun x y => M.act_add_L x y m)
  have hsz : ∀ r, M.smul r M.zero = M.zero := fun r =>
    map_zero (AddMonoidHom.mk' (M.smul r) (M.smul_add r))
  have haz : ∀ x, M.act x M.zero = M.zero := fun x =>
    map_zero (AddMonoidHom.mk' (M.act x) (M.act_add_R x))
  let A : LieSubalg L :=
    { mem := fun x => M.act x m = M.zero
      zero_mem := map_zero Φ
      add_mem := fun {x y} hx hy => by
        show M.act (L.add x y) m = M.zero
        rw [M.act_add_L, hx, hy, M.zero_add]
      neg_mem := fun {x} hx => by
        show Φ (-x) = 0
        rw [map_neg]
        show -(M.act x m) = 0
        rw [hx]; exact neg_zero
      smul_mem := fun r {x} hx => by
        show M.act (L.smul r x) m = M.zero
        rw [M.act_smul_L, hx, hsz]
      bracket_mem := fun {x y} hx hy => by
        show M.act (L.bracket x y) m = M.zero
        rw [M.act_bracket, hx, hy, haz, haz]
        exact M.add_neg_cancel _ }
  exact hS A hm

theorem W30_p2b {R : Type} [CommRing R] (L : LieAlg R) (M : LieMod L) (S : L.carrier → Prop)
    (hS : LieGen L S) (d1 d2 : L.carrier → M.carrier) (h1 : IsCE1 M d1) (h2 : IsCE1 M d2)
    (hag : ∀ s, S s → d1 s = d2 s) : ∀ x, d1 x = d2 x := by
  letI := W30g L
  letI := W30mg M
  obtain ⟨h1a, h1s, h1b⟩ := h1
  obtain ⟨h2a, h2s, h2b⟩ := h2
  let Φ : L.carrier →+ M.carrier := AddMonoidHom.mk' d1 h1a
  let Ψ : L.carrier →+ M.carrier := AddMonoidHom.mk' d2 h2a
  let A : LieSubalg L :=
    { mem := fun x => d1 x = d2 x
      zero_mem := (map_zero Φ).trans (map_zero Ψ).symm
      add_mem := fun {x y} hx hy => by
        show d1 (L.add x y) = d2 (L.add x y)
        rw [h1a, h2a, hx, hy]
      neg_mem := fun {x} hx => by
        show Φ (-x) = Ψ (-x)
        rw [map_neg, map_neg]
        exact congrArg Neg.neg hx
      smul_mem := fun r {x} hx => by
        show d1 (L.smul r x) = d2 (L.smul r x)
        rw [h1s, h2s, hx]
      bracket_mem := fun {x y} hx hy => by
        show d1 (L.bracket x y) = d2 (L.bracket x y)
        rw [h1b, h2b, hx, hy] }
  exact hS A hag

theorem W30_p3 {R : Type} [CommRing R] (L : LieAlg R) (M : LieMod L) (d : L.carrier → M.carrier)
    (hd : IsCE1Coboundary M d) : IsCE1 M d := by
  obtain ⟨m, hm⟩ := hd
  refine ⟨?_, ?_, ?_⟩
  · intro x y; simp only [hm, M.act_add_L]
  · intro r x; simp only [hm, M.act_smul_L]
  · intro x y; simp only [hm, M.act_bracket]

theorem W30_p5 {R : Type} [CommRing R] (L1 L2 : LieAlg R) (F1 : SeparatedFilt L1)
    (F2 : SeparatedFilt L2) (S : L1.carrier → Prop) (hS : IsDense F1 S)
    (φ ψ : L1.carrier → L2.carrier)
    (hφ : ∀ x y, φ (L1.add x y) = L2.add (φ x) (φ y))
    (hψ : ∀ x y, ψ (L1.add x y) = L2.add (ψ x) (ψ y))
    (hφc : IsCont F1 F2 φ) (hψc : IsCont F1 F2 ψ) (hag : ∀ s, S s → φ s = ψ s) :
    ∀ x, φ x = ψ x := by
  letI := W30g L1
  letI := W30g L2
  let Φ : L1.carrier →+ L2.carrier := AddMonoidHom.mk' φ hφ
  let Ψ : L1.carrier →+ L2.carrier := AddMonoidHom.mk' ψ hψ
  intro x
  have key : ∀ k, F2.inBall k (φ x - ψ x) := by
    intro k
    obtain ⟨m1, h1⟩ := hφc k
    obtain ⟨m2, h2⟩ := hψc k
    obtain ⟨a, ha, hxa⟩ := hS x (max m1 m2)
    have hb1 := h1 _ (F1.mono (le_max_left _ _) hxa)
    have hb2 := h2 _ (F1.mono (le_max_right _ _) hxa)
    have e : φ x - ψ x = L2.add (φ (L1.add x (L1.neg a))) (L2.neg (ψ (L1.add x (L1.neg a)))) := by
      change φ x - ψ x = Φ (x + -a) + -(Ψ (x + -a))
      rw [map_add, map_add, map_neg, map_neg]
      change φ x - ψ x = φ x + -φ a + -(ψ x + -ψ a)
      rw [hag a ha]; abel
    rw [e]
    exact F2.add_inBall k hb1 (F2.neg_inBall k hb2)
  have := F2.separated _ key
  exact sub_eq_zero.1 this

def W30cross (a b : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

def W30so3 : LieAlg ℤ where
  carrier := Fin 3 → ℤ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := fun r v => r • v
  bracket := W30cross
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  smul_add := fun r a b => smul_add r a b
  add_smul := fun r s a => add_smul r s a
  mul_smul := fun r s a => mul_smul r s a
  one_smul := fun a => one_smul ℤ a
  bracket_add_L := by intros; funext i; fin_cases i <;> simp [W30cross] <;> ring
  bracket_add_R := by intros; funext i; fin_cases i <;> simp [W30cross] <;> ring
  bracket_smul_L := by intros; funext i; fin_cases i <;> simp [W30cross] <;> ring
  bracket_smul_R := by intros; funext i; fin_cases i <;> simp [W30cross] <;> ring
  bracket_self := by intros; funext i; fin_cases i <;> simp [W30cross] <;> ring
  jacobi := by intros; funext i; fin_cases i <;> simp [W30cross] <;> ring

def W30ad : LieMod W30so3 where
  carrier := Fin 3 → ℤ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := fun r v => r • v
  act := W30cross
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  smul_add := fun r a b => smul_add r a b
  add_smul := fun r s a => add_smul r s a
  mul_smul := fun r s a => mul_smul r s a
  one_smul := fun a => one_smul ℤ a
  act_add_L := by
    show ∀ (x1 x2 m : Fin 3 → ℤ), W30cross (x1 + x2) m = W30cross x1 m + W30cross x2 m
    intros; funext i; fin_cases i <;> simp [W30cross] <;> ring
  act_add_R := by intros; funext i; fin_cases i <;> simp [W30cross] <;> ring
  act_smul_L := by
    show ∀ (r : ℤ) (x m : Fin 3 → ℤ), W30cross (r • x) m = r • W30cross x m
    intros; funext i; fin_cases i <;> simp [W30cross] <;> ring
  act_smul_R := by intros; funext i; fin_cases i <;> simp [W30cross] <;> ring
  act_bracket := by
    show ∀ (x y m : Fin 3 → ℤ),
      W30cross (W30cross x y) m = W30cross x (W30cross y m) + -(W30cross y (W30cross x m))
    intros; funext i; fin_cases i <;> simp [W30cross] <;> ring

theorem W30_p4 : ∃ (L : LieAlg Int) (M : LieMod L) (e1 e2 e3 : L.carrier)
      (ι : L.carrier → M.carrier) (κ : M.carrier → L.carrier),
      e1 ≠ L.zero ∧
      L.bracket e1 e2 = e3 ∧ L.bracket e2 e3 = e1 ∧ L.bracket e3 e1 = e2 ∧
      (∀ x, κ (ι x) = x) ∧ (∀ m, ι (κ m) = m) ∧
      (∀ x y, ι (L.bracket x y) = M.act x (ι y)) ∧
      (∀ d : L.carrier → M.carrier, IsCE1 M d → IsCE1Coboundary M d) := by
  refine ⟨W30so3, W30ad, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], id, id, ?_, ?_, ?_, ?_,
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  · intro h
    have := congrFun h 0
    simp [W30so3] at this
  · funext i; fin_cases i <;> simp [W30so3, W30cross]
  · funext i; fin_cases i <;> simp [W30so3, W30cross]
  · funext i; fin_cases i <;> simp [W30so3, W30cross]
  · intro d hd
    obtain ⟨hadd, hsmul, hbr⟩ := hd
    let D : (Fin 3 → ℤ) → (Fin 3 → ℤ) := d
    have hDa : ∀ x y : Fin 3 → ℤ, D (x + y) = D x + D y := hadd
    have hDs : ∀ (r : ℤ) (x : Fin 3 → ℤ), D (r • x) = r • D x := hsmul
    have hDb : ∀ x y : Fin 3 → ℤ,
        D (W30cross x y) = W30cross x (D y) + -(W30cross y (D x)) := hbr
    have c12 : W30cross ![1, 0, 0] ![0, 1, 0] = ![0, 0, 1] := by
      funext i; fin_cases i <;> simp [W30cross]
    have c23 : W30cross ![0, 1, 0] ![0, 0, 1] = ![1, 0, 0] := by
      funext i; fin_cases i <;> simp [W30cross]
    have c31 : W30cross ![0, 0, 1] ![1, 0, 0] = ![0, 1, 0] := by
      funext i; fin_cases i <;> simp [W30cross]
    have r12 := hDb ![1, 0, 0] ![0, 1, 0]
    have r23 := hDb ![0, 1, 0] ![0, 0, 1]
    have r31 := hDb ![0, 0, 1] ![1, 0, 0]
    rw [c12] at r12
    rw [c23] at r23
    rw [c31] at r31
    set a := D ![1, 0, 0] with ha
    set b := D ![0, 1, 0] with hb
    set c := D ![0, 0, 1] with hc
    have e120 := congrFun r12 0
    have e121 := congrFun r12 1
    have e122 := congrFun r12 2
    have e230 := congrFun r23 0
    have e231 := congrFun r23 1
    have e232 := congrFun r23 2
    have e310 := congrFun r31 0
    have e311 := congrFun r31 1
    have e312 := congrFun r31 2
    simp [W30cross] at e120 e121 e122 e230 e231 e232 e310 e311 e312
    have h_a0 : a 0 = 0 := by linarith
    have h_b1 : b 1 = 0 := by linarith
    have h_c2 : c 2 = 0 := by linarith
    have h_c0 : c 0 = -a 2 := by linarith
    have h_a1 : a 1 = -b 0 := by linarith
    have h_b2 : b 2 = -c 1 := by linarith
    refine ⟨![c 1, a 2, b 0], fun x => ?_⟩
    have hx : x = x 0 • (![1, 0, 0] : Fin 3 → ℤ) + x 1 • (![0, 1, 0] : Fin 3 → ℤ) +
        x 2 • (![0, 0, 1] : Fin 3 → ℤ) := by
      funext i; fin_cases i <;> simp
    have hDx : D x = x 0 • a + x 1 • b + x 2 • c := by
      conv_lhs => rw [hx]
      rw [hDa, hDa, hDs, hDs, hDs]
    show D x = W30cross x ![c 1, a 2, b 0]
    rw [hDx]
    funext i
    fin_cases i
    · simp [W30cross]; linear_combination x 0 * h_a0 + x 2 * h_c0
    · simp [W30cross]; linear_combination x 0 * h_a1 + x 1 * h_b1
    · simp [W30cross]; linear_combination x 1 * h_b2 + x 2 * h_c2

def W30L1 : LieAlg ℤ where
  carrier := ℕ → ℤ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := fun r v => r • v
  bracket := fun _ _ => 0
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  smul_add := fun r a b => smul_add r a b
  add_smul := fun r s a => add_smul r s a
  mul_smul := fun r s a => mul_smul r s a
  one_smul := fun a => one_smul ℤ a
  bracket_add_L := fun _ _ _ => (add_zero 0).symm
  bracket_add_R := fun _ _ _ => (add_zero 0).symm
  bracket_smul_L := fun r _ _ => (smul_zero r).symm
  bracket_smul_R := fun r _ _ => (smul_zero r).symm
  bracket_self := fun _ => rfl
  jacobi := fun _ _ _ => by simp

def W30L2 : LieAlg ℤ where
  carrier := ℤ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := fun r v => r * v
  bracket := fun _ _ => 0
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_neg_cancel := add_neg_cancel
  smul_add := fun r a b => mul_add r a b
  add_smul := fun r s a => add_mul r s a
  mul_smul := fun r s a => mul_assoc r s a
  one_smul := fun a => one_mul a
  bracket_add_L := fun _ _ _ => (add_zero 0).symm
  bracket_add_R := fun _ _ _ => (add_zero 0).symm
  bracket_smul_L := fun r _ _ => (mul_zero r).symm
  bracket_smul_R := fun r _ _ => (mul_zero r).symm
  bracket_self := fun _ => rfl
  jacobi := fun _ _ _ => by simp

def W30F1 : SeparatedFilt W30L1 where
  inBall k x := ∀ i < k, x i = 0
  zero_inBall := fun _ _ _ => rfl
  neg_inBall := fun _ {x} hx i hi => by
    show -(x i) = 0
    rw [hx i hi]; rfl
  add_inBall := fun _ {x y} hx hy i hi => by
    show x i + y i = 0
    rw [hx i hi, hy i hi]; rfl
  mono := fun {_ _ _} hjk hx i hi => hx i (lt_of_lt_of_le hi hjk)
  separated := fun x hx => funext fun i => hx (i + 1) i (Nat.lt_succ_self i)

def W30F2 : SeparatedFilt W30L2 where
  inBall k y := k = 0 ∨ y = W30L2.zero
  zero_inBall := fun _ => Or.inr rfl
  neg_inBall := fun _ {x} hx => by
    rcases hx with h | h
    · exact Or.inl h
    · right
      rw [h]; rfl
  add_inBall := fun _ {x y} hx hy => by
    rcases hx with h | h
    · exact Or.inl h
    · rcases hy with h' | h'
      · exact Or.inl h'
      · right
        rw [h, h']; rfl
  mono := fun {_ _ _} hjk hx => by
    rcases hx with h | h
    · left; omega
    · right; exact h
  separated := fun x hx => by
    rcases hx 1 with h | h
    · exact absurd h one_ne_zero
    · exact h

def W30A : LieSubalg W30L1 where
  mem x := ∃ N, ∀ i, N ≤ i → x i = 0
  zero_mem := ⟨0, fun _ _ => rfl⟩
  add_mem := fun {x y} hx hy => by
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨max N M, fun i hi => ?_⟩
    show x i + y i = 0
    rw [hN i (le_of_max_le_left hi), hM i (le_of_max_le_right hi)]; rfl
  neg_mem := fun {x} hx => by
    obtain ⟨N, hN⟩ := hx
    refine ⟨N, fun i hi => ?_⟩
    show -(x i) = 0
    rw [hN i hi]; rfl
  smul_mem := fun r {x} hx => by
    obtain ⟨N, hN⟩ := hx
    refine ⟨N, fun i hi => ?_⟩
    show r • x i = 0
    rw [hN i hi]; simp
  bracket_mem := fun _ _ => ⟨0, fun _ _ => rfl⟩

theorem W30_p6 : ∃ (L1 L2 : LieAlg Int) (F1 : SeparatedFilt L1) (F2 : SeparatedFilt L2)
      (A : LieSubalg L1) (e : Nat → L1.carrier) (u : L2.carrier),
      IsDense F1 A.mem ∧ (∃ x, ¬ A.mem x) ∧ u ≠ L2.zero ∧ (∀ n, A.mem (e n)) ∧
      ¬ ∃ ψ : L1.carrier → L2.carrier, IsCont F1 F2 ψ ∧ ∀ n, ψ (e n) = u := by
  let e : ℕ → W30L1.carrier := fun n i => if i = n then 1 else 0
  refine ⟨W30L1, W30L2, W30F1, W30F2, W30A, e, (1 : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · intro x k
    refine ⟨fun i => if i < k then x i else 0, ⟨k, fun i hi => ?_⟩, fun i hi => ?_⟩
    · show (if i < k then x i else 0) = 0
      rw [if_neg (by omega)]
    · show x i + -(if i < k then x i else 0) = 0
      rw [if_pos hi]; ring
  · refine ⟨fun _ => (1 : ℤ), fun h => ?_⟩
    obtain ⟨N, hN⟩ := h
    exact one_ne_zero (hN N le_rfl)
  · show (1 : ℤ) ≠ 0
    exact one_ne_zero
  · intro n
    refine ⟨n + 1, fun i hi => ?_⟩
    show (if i = n then (1 : ℤ) else 0) = 0
    rw [if_neg (by omega)]
  · rintro ⟨ψ, hc, he⟩
    obtain ⟨m, hm⟩ := hc 1
    have := hm (e m) (fun i hi => by
      show (if i = m then (1 : ℤ) else 0) = 0
      rw [if_neg (by omega)])
    rcases this with h | h
    · exact absurd h one_ne_zero
    · rw [he m] at h
      exact (one_ne_zero : (1 : ℤ) ≠ 0) h

theorem OMA.solution : type_of% @OMA.S_mo_198968.main := by
  refine ⟨?_, ?_, ?_, W30_p4, ?_, W30_p6⟩
  · intro R _ L1 L2 S hS φ ψ hφ hψ hag
    exact W30_p1 L1 L2 S hS φ ψ hφ hψ hag
  · intro R _ L M S hS
    exact ⟨fun m hm => W30_p2a L M S hS m hm, fun d1 d2 h1 h2 hag => W30_p2b L M S hS d1 d2 h1 h2 hag⟩
  · intro R _ L M d hd
    exact W30_p3 L M d hd
  · intro R _ L1 L2 F1 F2 S hS φ ψ hφ hψ hφc hψc hag
    exact W30_p5 L1 L2 F1 F2 S hS φ ψ hφ hψ hφc hψc hag

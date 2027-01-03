import OMAStatements.S_oeis_a263626_c2

/-!
# Proof of OEIS A263626 (Luschny's identity, vanishing mod 4, and Hadjicostas's partition formula)

Credit: Sudharsan Rajendiran (@SudharsanAnimations) for the original Lean statement of
`oeis-a263626`; @perturbedmuffin (PR 120604, sole proof on `main`) for the proof of Luschny's
conjecture (`A263626.seidel_main`, `A263626.graph_main`, `A263626.final`, reused verbatim below);
@pankajarm for this extension proving Hadjicostas's vanishing theorem for `n ≡ 3 (mod 4)` and
Hadjicostas's / Sozański's explicit partition cycle-index formula.

Proof outline for the new parts:
Starting from `seidel_main`:
  `n! * a(n) = ∑ σ : Perm (Fin n), ∑ w ∈ Wfix σ, chi (dot w (J n))`.
For each permutation `σ` with cycle-length partition `p = partOfPerm σ : Nat.Partition n`:
1. By Burnside on `⟨σ⟩` acting on `E n`, the number of `σ`-orbits of edges is `I2Part p`.
2. The boundary map `bd : Vfix σ → (vertex-orbits of σ → ZMod 2)` has kernel `Wfix σ` and image
   equal to `{f | ∑_{C odd} f C = 0}`, of cardinality `2 ^ (I1Part p)`, hence
   `I1Part p ≤ I2Part p` and `(Wfix σ).card = 2 ^ (I2Part p - I1Part p)`.
3. The additive character `w ↦ chi (dot w (J n))` is trivial on `Wfix σ` if and only if
   `inM2 p` holds (proved by explicit linear identities for the `⇐` direction and explicit
   3-case witnesses for the `⇒` direction).
4. Grouping `σ` by `partOfPerm σ` via `Equiv.Perm.card_of_cycleType` gives `a(n) =
   ∑ p, if inM2 p then 2^(I2Part p - I1Part p) / fPart p else 0`.
5. When `n % 4 = 3`, `inM2 p` is empty, so `a(n) = 0`.
-/

open Finset

namespace A263626


/-- Edges of the complete graph on `Fin n`. -/
abbrev E (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Edge vectors over GF(2). -/
abbrev V (n : ℕ) := E n → ZMod 2

variable {n : ℕ}

lemma two_add (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

lemma ne0_eq_one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

lemma vtwo (x : V n) : x + x = 0 := funext fun e => two_add (x e)

/-- Permutations act on edges. -/
def permE (σ : Equiv.Perm (Fin n)) : E n ≃ E n where
  toFun e := ⟨e.1.map σ, by rw [Sym2.isDiag_map σ.injective]; exact e.2⟩
  invFun e := ⟨e.1.map σ.symm, by rw [Sym2.isDiag_map σ.symm.injective]; exact e.2⟩
  left_inv e := by
    apply Subtype.ext
    simp [Sym2.map_map]
  right_inv e := by
    apply Subtype.ext
    simp [Sym2.map_map]

lemma permE_apply (σ : Equiv.Perm (Fin n)) (e : E n) : ((permE σ e) : Sym2 (Fin n)) = e.1.map σ := rfl

/-- Permutations act on edge vectors. -/
def act (σ : Equiv.Perm (Fin n)) (x : V n) : V n := fun e => x ((permE σ).symm e)

/-- The standard pairing. -/
def dot (x y : V n) : ZMod 2 := ∑ e, x e * y e

/-- The character of GF(2). -/
def chi (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma dot_add_right (z x y : V n) : dot z (x + y) = dot z x + dot z y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_add_left (z x y : V n) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_comm (x y : V n) : dot x y = dot y x := by
  simp [dot, mul_comm]

lemma dot_single_right (z : V n) (e0 : E n) : dot z (Pi.single e0 1) = z e0 := by
  simp [dot, Pi.single_apply]

lemma dot_single_left (z : V n) (e0 : E n) : dot (Pi.single e0 1) z = z e0 := by
  rw [dot_comm, dot_single_right]

lemma dot_zero_left (z : V n) : dot 0 z = 0 := by simp [dot]

/-- Orthogonality of characters. -/
lemma sum_chi_dot (z : V n) :
    ∑ x : V n, chi (dot z x) = if z = 0 then (Fintype.card (V n) : ℤ) else 0 := by
  split_ifs with hz
  · subst hz
    simp [dot_zero_left, chi, Finset.card_univ]
  · obtain ⟨e0, he0⟩ : ∃ e, z e ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    have h1 : z e0 = 1 := ne0_eq_one _ he0
    have key : ∑ x : V n, chi (dot z x) = ∑ x : V n, chi (dot z (x + Pi.single e0 1)) :=
      (Fintype.sum_equiv (Equiv.addRight (Pi.single e0 1)) _ _ (fun x => rfl)).symm
    have key2 : ∑ x : V n, chi (dot z (x + Pi.single e0 1)) = - ∑ x : V n, chi (dot z x) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [dot_add_right, dot_single_right, h1, chi_add]
      simp [chi]
    linarith

/-- The degree-parity (boundary) map. -/
def bd (x : V n) (v : Fin n) : ZMod 2 := ∑ e : E n, if v ∈ e.1 then x e else 0

lemma bd_add (x y : V n) : bd (x + y) = bd x + bd y := by
  funext v
  simp only [bd, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

lemma bd_zero : bd (0 : V n) = 0 := by
  funext v
  simp [bd]

lemma bd_single (e0 : E n) (v : Fin n) :
    bd (Pi.single e0 (1 : ZMod 2)) v = if v ∈ e0.1 then 1 else 0 := by
  simp only [bd]
  rw [Finset.sum_eq_single e0]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The coboundary (switching) map. -/
def cob (u : Fin n → ZMod 2) : V n :=
  fun e => Sym2.lift ⟨fun i j => u i + u j, fun _ _ => add_comm _ _⟩ e.1

lemma cob_mk (u : Fin n → ZMod 2) (i j : Fin n) (h : ¬ (s(i, j) : Sym2 (Fin n)).IsDiag) :
    cob u ⟨s(i, j), h⟩ = u i + u j := rfl

lemma sum_mem_eq (f : Fin n → ZMod 2) (e : E n) :
    ∑ v, (if v ∈ e.1 then f v else 0) = Sym2.lift ⟨fun i j => f i + f j, fun _ _ => add_comm _ _⟩ e.1 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h i j =>
    have hij : i ≠ j := by simpa using he
    simp only [Sym2.lift_mk, Sym2.mem_iff]
    have : ∀ v, (if v = i ∨ v = j then f v else 0) = (if v = i then f v else 0) + (if v = j then f v else 0) := by
      intro v
      by_cases h1 : v = i
      · subst h1; simp [hij]
      · by_cases h2 : v = j
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Adjointness of the boundary and coboundary maps. -/
lemma dot_cob (x : V n) (u : Fin n → ZMod 2) : dot x (cob u) = ∑ v, u v * bd x v := by
  have h1 : ∀ e : E n, cob u e = ∑ v, (if v ∈ e.1 then u v else 0) := by
    intro e
    rw [sum_mem_eq]
    rfl
  simp only [dot, h1, bd, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

lemma dot_cob_of_bd (x : V n) (hx : bd x = 0) (u : Fin n → ZMod 2) : dot x (cob u) = 0 := by
  rw [dot_cob, hx]
  simp

/-- The edge `ij`. -/
def edge (i j : Fin n) (h : i ≠ j) : E n := ⟨s(i, j), by simpa using h⟩

/-- A triangle. -/
def tri (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : V n :=
  Pi.single (edge a b hab) 1 + Pi.single (edge b c hbc) 1 + Pi.single (edge a c hac) 1

lemma bd_tri (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    bd (tri a b c hab hbc hac) = 0 := by
  funext v
  simp only [tri, bd_add, Pi.add_apply, bd_single, edge, Sym2.mem_iff, Pi.zero_apply]
  by_cases ha : v = a
  · subst ha
    simp [hab, hac]
    rfl
  · by_cases hb : v = b
    · subst hb
      simp [hab.symm, hbc]
      rfl
    · by_cases hc : v = c
      · subst hc
        simp [hbc.symm, hac.symm]
        rfl
      · simp [ha, hb, hc]

lemma dot_tri (y : V n) (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    dot (tri a b c hab hbc hac) y = y (edge a b hab) + y (edge b c hbc) + y (edge a c hac) := by
  simp [tri, dot_add_left, dot_single_left]

lemma zmod2_aux : ∀ a b c : ZMod 2, a + b + c = 0 → a + c = b := by decide

/-- Every vector orthogonal to all even vectors is a cut. -/
lemma perp_cut (y : V n) (hy : ∀ w : V n, bd w = 0 → dot w y = 0) : ∃ u, cob u = y := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨0, ?_⟩
    funext e
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h i j => exact i.elim0
  · refine ⟨fun v => if h : v = ⟨0, hn⟩ then 0 else y (edge ⟨0, hn⟩ v (Ne.symm h)), ?_⟩
    funext e
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h i j =>
      have hij : i ≠ j := by simpa using he
      rw [cob_mk]
      by_cases hi : i = ⟨0, hn⟩
      · subst hi
        have hj : j ≠ ⟨0, hn⟩ := fun h => hij h.symm
        simp only [dif_pos, dif_neg hj, zero_add]
        rfl
      · by_cases hj : j = ⟨0, hn⟩
        · subst hj
          simp only [dif_neg hi, dif_pos, add_zero]
          show y ⟨s(⟨0, hn⟩, i), _⟩ = y ⟨s(i, ⟨0, hn⟩), he⟩
          congr 1
          exact Subtype.ext Sym2.eq_swap
        · simp only [dif_neg hi, dif_neg hj]
          have h3 := hy _ (bd_tri ⟨0, hn⟩ i j (Ne.symm hi) hij (Ne.symm hj))
          rw [dot_tri] at h3
          exact zmod2_aux _ _ _ h3

/-- Even vectors (the cycle space). -/
def Wset (n : ℕ) : Finset (V n) := univ.filter (fun x => bd x = 0)

/-- Cuts (the cut space). -/
def Cset (n : ℕ) : Finset (V n) := univ.image cob

/-- The all-ones vector (the complete graph). -/
def J (n : ℕ) : V n := fun _ => 1

lemma mem_Wset (x : V n) : x ∈ Wset n ↔ bd x = 0 := by simp [Wset]

lemma mem_Cset (y : V n) : y ∈ Cset n ↔ ∃ u, cob u = y := by simp [Cset]

lemma sum_W_chi (y : V n) :
    ∑ w ∈ Wset n, chi (dot w y) = if y ∈ Cset n then ((Wset n).card : ℤ) else 0 := by
  split_ifs with hy
  · obtain ⟨u, rfl⟩ := (mem_Cset y).1 hy
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro w hw
    rw [dot_cob_of_bd w ((mem_Wset w).1 hw)]
    rfl
  · have : ∃ w0, bd w0 = 0 ∧ dot w0 y ≠ 0 := by
      by_contra h
      push Not at h
      exact hy ((mem_Cset y).2 (perp_cut y h))
    obtain ⟨w0, hw0, hd⟩ := this
    have h1 : dot w0 y = 1 := ne0_eq_one _ hd
    have key : ∑ w ∈ Wset n, chi (dot w y) = ∑ w ∈ Wset n, chi (dot (w + w0) y) := by
      refine Finset.sum_nbij' (fun w => w + w0) (fun w => w + w0) ?_ ?_ ?_ ?_ ?_
      · intro w hw
        simp only [mem_Wset] at hw ⊢
        rw [bd_add, hw, hw0, add_zero]
      · intro w hw
        simp only [mem_Wset] at hw ⊢
        rw [bd_add, hw, hw0, add_zero]
      · intro w _
        simp only [add_assoc, vtwo, add_zero]
      · intro w _
        simp only [add_assoc, vtwo, add_zero]
      · intro w _
        simp only [add_assoc, vtwo, add_zero]
    have key2 : ∑ w ∈ Wset n, chi (dot (w + w0) y) = - ∑ w ∈ Wset n, chi (dot w y) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro w _
      rw [dot_add_left, h1, chi_add]
      simp [chi]
    linarith

lemma zero_mem_Wset : (0 : V n) ∈ Wset n := by
  rw [mem_Wset, bd_zero]

lemma card_V_eq : (Fintype.card (V n) : ℤ) = (Wset n).card * (Cset n).card := by
  have h1 : ∑ y : V n, ∑ w ∈ Wset n, chi (dot w y) = ((Wset n).card : ℤ) * (Cset n).card := by
    simp only [sum_W_chi]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm, Finset.filter_univ_mem]
  have h2 : ∑ y : V n, ∑ w ∈ Wset n, chi (dot w y) = (Fintype.card (V n) : ℤ) := by
    rw [Finset.sum_comm]
    simp only [sum_chi_dot]
    rw [Finset.sum_ite_eq' (Wset n) 0]
    simp [zero_mem_Wset]
  rw [← h2, h1]

lemma permE_symm_inv (σ : Equiv.Perm (Fin n)) (e : E n) : (permE σ⁻¹).symm e = permE σ e := by
  apply Subtype.ext
  simp [permE, Equiv.Perm.inv_def]

lemma dot_act (σ : Equiv.Perm (Fin n)) (w x : V n) : dot w (act σ x) = dot (act σ⁻¹ w) x := by
  simp only [dot, act]
  conv_lhs => rw [← Equiv.sum_comp (permE σ)]
  apply Finset.sum_congr rfl
  intro e _
  simp [permE_symm_inv]

lemma act_act_inv (σ : Equiv.Perm (Fin n)) (w : V n) : act σ (act σ⁻¹ w) = w := by
  funext e
  simp only [act, permE_symm_inv, Equiv.apply_symm_apply]

lemma act_inv_act (σ : Equiv.Perm (Fin n)) (w : V n) : act σ⁻¹ (act σ w) = w := by
  have := act_act_inv σ⁻¹ w
  rwa [inv_inv] at this

lemma add_eq_zero_iff' (a b : V n) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + (b + b) := by rw [vtwo, add_zero]
      _ = (a + b) + b := by rw [add_assoc]
      _ = b := by rw [h, zero_add]
  · rintro rfl
    exact vtwo a

lemma fix_iff (σ : Equiv.Perm (Fin n)) (w : V n) : act σ⁻¹ w + w = 0 ↔ act σ w = w := by
  rw [add_eq_zero_iff']
  constructor
  · intro h
    calc act σ w = act σ (act σ⁻¹ w) := by rw [h]
      _ = w := act_act_inv σ w
  · intro h
    calc act σ⁻¹ w = act σ⁻¹ (act σ w) := by rw [h]
      _ = w := act_inv_act σ w

/-- The key identity for a single permutation. -/
lemma core (σ : Equiv.Perm (Fin n)) :
    ((univ.filter (fun x : V n => act σ x + x + J n ∈ Cset n)).card : ℤ) =
      (Cset n).card * ∑ w ∈ (Wset n).filter (fun w => act σ w = w), chi (dot w (J n)) := by
  have hW : (0 : ℤ) < (Wset n).card := by
    exact_mod_cast Finset.card_pos.2 ⟨0, zero_mem_Wset⟩
  have key : ((univ.filter (fun x : V n => act σ x + x + J n ∈ Cset n)).card : ℤ) * (Wset n).card
      = (Fintype.card (V n) : ℤ) *
          ∑ w ∈ (Wset n).filter (fun w => act σ w = w), chi (dot w (J n)) := by
    calc ((univ.filter (fun x : V n => act σ x + x + J n ∈ Cset n)).card : ℤ) * (Wset n).card
        = ∑ x : V n, (if act σ x + x + J n ∈ Cset n then ((Wset n).card : ℤ) else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x : V n, ∑ w ∈ Wset n, chi (dot w (act σ x + x + J n)) := by
          simp only [sum_W_chi]
      _ = ∑ w ∈ Wset n, chi (dot w (J n)) * ∑ x : V n, chi (dot (act σ⁻¹ w + w) x) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro w _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          simp only [dot_add_right, dot_add_left, dot_act, chi_add]
          ring
      _ = ∑ w ∈ Wset n, chi (dot w (J n)) *
            (if act σ⁻¹ w + w = 0 then (Fintype.card (V n) : ℤ) else 0) := by
          simp only [sum_chi_dot]
      _ = (Fintype.card (V n) : ℤ) *
            ∑ w ∈ (Wset n).filter (fun w => act σ w = w), chi (dot w (J n)) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro w _
          by_cases h : act σ w = w
          · rw [if_pos ((fix_iff σ w).2 h), if_pos h]
            ring
          · rw [if_neg (fun h' => h ((fix_iff σ w).1 h')), if_neg h]
            ring
  rw [card_V_eq] at key
  have h2 : ((univ.filter (fun x : V n => act σ x + x + J n ∈ Cset n)).card : ℤ) * (Wset n).card =
      ((Cset n).card * ∑ w ∈ (Wset n).filter (fun w => act σ w = w), chi (dot w (J n))) *
        (Wset n).card := by
    rw [key]
    ring
  exact mul_right_cancel₀ (ne_of_gt hW) h2



section Burnside

variable {G α : Type*} [Group G] [Fintype G] [MulAction G α]

open Classical in
lemma card_stab_eq (x : α) :
    ((univ.filter (fun g : G => g • x = x)).card : ℚ) * (MulAction.orbit G x).ncard =
      Fintype.card G := by
  have h := (MulAction.stabilizer G x).card_mul_index
  rw [MulAction.index_stabilizer, Nat.card_eq_fintype_card (α := G)] at h
  have hs : Nat.card (MulAction.stabilizer G x) = (univ.filter (fun g : G => g • x = x)).card := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight
      (fun g => MulAction.mem_stabilizer_iff (G := G) (a := x) (g := g)))]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hs] at h
  exact_mod_cast h

lemma orbit_ncard_pos (x : α) : 0 < (MulAction.orbit G x).ncard :=
  (Set.ncard_pos (Set.finite_range _)).2 ⟨x, MulAction.mem_orbit_self x⟩

open Classical in
/-- Burnside's lemma, for orbits inside an invariant finite set, counted as sets. -/
lemma burnside_set (P : Finset α) (hP : ∀ g : G, ∀ x ∈ P, g • x ∈ P) :
    (Fintype.card G : ℚ) * ({K : Set α | ∃ x ∈ P, K = MulAction.orbit G x}.ncard : ℚ) =
      ∑ g : G, ((P.filter (fun x => g • x = x)).card : ℚ) := by
  have hset : {K : Set α | ∃ x ∈ P, K = MulAction.orbit G x} =
      ↑(P.image (fun x => MulAction.orbit G x)) := by
    ext K
    simp [eq_comm]
  rw [hset, Set.ncard_coe_finset]
  have hR : ∑ g : G, ((P.filter (fun x => g • x = x)).card : ℚ) =
      ∑ x ∈ P, ((univ.filter (fun g : G => g • x = x)).card : ℚ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  rw [hR]
  have hstab : ∀ x : α, ((univ.filter (fun g : G => g • x = x)).card : ℚ) =
      Fintype.card G * ((MulAction.orbit G x).ncard : ℚ)⁻¹ := by
    intro x
    have h1 := card_stab_eq (G := G) x
    have h2 : ((MulAction.orbit G x).ncard : ℚ) ≠ 0 := by
      exact_mod_cast (orbit_ncard_pos (G := G) x).ne'
    rw [← h1, mul_assoc, mul_inv_cancel₀ h2, mul_one]
  simp only [hstab]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => MulAction.orbit G x)
    (t := P.image (fun x => MulAction.orbit G x)) (fun x hx => Finset.mem_image_of_mem _ hx)]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro K hK
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hK
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (P.filter (fun x => MulAction.orbit G x = MulAction.orbit G x0)).card =
      (MulAction.orbit G x0).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, MulAction.orbit_eq_iff]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨g, rfl⟩ := h
      exact hP g x0 hx0
  rw [hcard]
  have h2 : ((MulAction.orbit G x0).ncard : ℚ) ≠ 0 := by
    exact_mod_cast (orbit_ncard_pos (G := G) x0).ne'
  rw [Nat.cast_one, mul_inv_cancel₀ h2]

open Classical in
lemma card_eq_c (c : α → α) (x : α) :
    (univ.filter (fun g : G => g • x = c x)).card =
      if c x ∈ MulAction.orbit G x then (univ.filter (fun g : G => g • x = x)).card else 0 := by
  split_ifs with h
  · obtain ⟨h0, hh0⟩ := h
    apply Finset.card_nbij' (fun g => h0⁻¹ * g) (fun g => h0 * g)
    · intro g hg
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hg ⊢
      rw [mul_smul, hg, ← hh0, inv_smul_smul]
    · intro g hg
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hg ⊢
      rw [mul_smul, hg]
      exact hh0
    · intro g _
      simp
    · intro g _
      simp
  · rw [Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.2
    intro g _ hg
    exact h ⟨g, hg⟩

open Classical in
/-- Burnside's lemma for the orbits that an equivariant map `c` sends to themselves. -/
lemma burnside_c (P0 : Finset α) (c : α → α) (hc : ∀ (g : G) x, g • c x = c (g • x))
    (hP0 : ∀ g : G, ∀ x ∈ P0, g • x ∈ P0) :
    (Fintype.card G : ℚ) *
      ({K : Set α | ∃ x ∈ P0.filter (fun x => c x ∈ MulAction.orbit G x),
          K = MulAction.orbit G x}.ncard : ℚ) =
      ∑ g : G, ((P0.filter (fun x => g • x = c x)).card : ℚ) := by
  rw [burnside_set]
  · have e1 : ∀ g : G, ((P0.filter (fun x => c x ∈ MulAction.orbit G x)).filter
        (fun x => g • x = x)).card = ∑ x ∈ P0, (if c x ∈ MulAction.orbit G x ∧ g • x = x then 1 else 0) := by
      intro g
      rw [Finset.filter_filter, Finset.card_filter]
    have e2 : ∀ g : G, (P0.filter (fun x => g • x = c x)).card =
        ∑ x ∈ P0, (if g • x = c x then 1 else 0) := fun g => Finset.card_filter _ _
    simp only [e1, e2, Nat.cast_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset G))]
    apply Finset.sum_congr rfl
    intro x _
    have h3 := card_eq_c (G := G) c x
    rw [Finset.card_filter, Finset.card_filter] at h3
    have h4 : ∑ g : G, ((if c x ∈ MulAction.orbit G x ∧ g • x = x then 1 else 0 : ℕ) : ℚ) =
        ((if c x ∈ MulAction.orbit G x then ∑ g : G, (if g • x = x then 1 else 0) else 0 : ℕ) : ℚ) := by
      split_ifs with hx
      · push_cast
        apply Finset.sum_congr rfl
        intro g _
        simp [hx]
      · simp [hx]
    rw [h4, ← h3]
    push_cast
    rfl
  · intro g x hx
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hP0 g x hx.1, ?_⟩
    obtain ⟨h, hh⟩ := hx.2
    refine ⟨g * h * g⁻¹, ?_⟩
    show (g * h * g⁻¹) • g • x = c (g • x)
    rw [← hc, ← hh, mul_smul, inv_smul_smul, mul_smul]

end Burnside


/-! ### The signed permutation group -/

/-- Signed permutations of `Fin n`. -/
structure SP (n : ℕ) where
  eps : Fin n → ℤˣ
  perm : Equiv.Perm (Fin n)

lemma SP.ext' {a b : SP n} (h1 : a.eps = b.eps) (h2 : a.perm = b.perm) : a = b := by
  cases a
  cases b
  simp only at h1 h2
  subst h1
  subst h2
  rfl

instance : Mul (SP n) := ⟨fun a b => ⟨fun i => a.eps i * b.eps (a.perm⁻¹ i), a.perm * b.perm⟩⟩
instance : One (SP n) := ⟨⟨fun _ => 1, 1⟩⟩
instance : Inv (SP n) := ⟨fun a => ⟨fun i => (a.eps (a.perm i))⁻¹, a.perm⁻¹⟩⟩

lemma SP.mul_eps (a b : SP n) (i : Fin n) : (a * b).eps i = a.eps i * b.eps (a.perm⁻¹ i) := rfl
lemma SP.mul_perm (a b : SP n) : (a * b).perm = a.perm * b.perm := rfl
lemma SP.one_eps (i : Fin n) : (1 : SP n).eps i = 1 := rfl
lemma SP.one_perm : (1 : SP n).perm = 1 := rfl
lemma SP.inv_eps (a : SP n) (i : Fin n) : (a⁻¹).eps i = (a.eps (a.perm i))⁻¹ := rfl
lemma SP.inv_perm (a : SP n) : (a⁻¹).perm = a.perm⁻¹ := rfl

instance : Group (SP n) := Group.ofLeftAxioms
  (fun a b c => SP.ext' (funext fun i => by
      simp only [SP.mul_eps, SP.mul_perm, mul_inv_rev, Equiv.Perm.mul_apply, mul_assoc])
    (by simp only [SP.mul_perm, mul_assoc]))
  (fun a => SP.ext' (funext fun i => by simp [SP.mul_eps, SP.one_eps, SP.one_perm])
    (by simp [SP.mul_perm, SP.one_perm]))
  (fun a => SP.ext' (funext fun i => by
      simp [SP.mul_eps, SP.inv_eps, SP.inv_perm, SP.one_eps])
    (by simp [SP.mul_perm, SP.inv_perm, SP.one_perm]))

/-- Signed permutations as pairs. -/
def SP.equivProd : SP n ≃ (Fin n → ℤˣ) × Equiv.Perm (Fin n) where
  toFun a := (a.eps, a.perm)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (SP n) := Fintype.ofEquiv _ SP.equivProd.symm

lemma card_SP : Fintype.card (SP n) = 2 ^ n * n.factorial := by
  rw [Fintype.card_congr SP.equivProd, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm,
    Fintype.card_fin]
  rfl

/-- The action of signed permutations on matrices. -/
def spSmul (a : SP n) (T : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (a.eps i : ℤ) * (a.eps j : ℤ) * T (a.perm⁻¹ i) (a.perm⁻¹ j)

lemma spSmul_one (T : Matrix (Fin n) (Fin n) ℤ) : spSmul 1 T = T := by
  ext i j
  simp [spSmul, SP.one_eps, SP.one_perm]

lemma spSmul_mul (a b : SP n) (T : Matrix (Fin n) (Fin n) ℤ) :
    spSmul (a * b) T = spSmul a (spSmul b T) := by
  ext i j
  simp only [spSmul, Matrix.of_apply, SP.mul_eps, SP.mul_perm, mul_inv_rev, Equiv.Perm.mul_apply,
    Units.val_mul]
  ring

instance : MulAction (SP n) (Matrix (Fin n) (Fin n) ℤ) where
  smul := spSmul
  one_smul := spSmul_one
  mul_smul := spSmul_mul

lemma SP.smul_apply (a : SP n) (T : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (a • T) i j = (a.eps i : ℤ) * (a.eps j : ℤ) * T (a.perm⁻¹ i) (a.perm⁻¹ j) := rfl

lemma SP.smul_neg (a : SP n) (T : Matrix (Fin n) (Fin n) ℤ) : a • (-T) = -(a • T) := by
  ext i j
  simp only [SP.smul_apply, Matrix.neg_apply]
  ring

/-! ### Seidel matrices as edge vectors -/

/-- The Seidel matrix of an edge vector (`-1` on edges, `1` on non-edges). -/
def Phi (x : V n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if h : i = j then 0 else (if x (edge i j h) = 1 then -1 else 1)

lemma edge_swap (i j : Fin n) (h : i ≠ j) : edge j i (Ne.symm h) = edge i j h :=
  Subtype.ext Sym2.eq_swap

lemma Phi_apply_ne (x : V n) (i j : Fin n) (h : i ≠ j) :
    Phi x i j = if x (edge i j h) = 1 then -1 else 1 := by
  simp [Phi, h]

lemma Phi_apply_self (x : V n) (i : Fin n) : Phi x i i = 0 := by
  simp [Phi]

lemma isSeidel_Phi (x : V n) : OMA.S_oeis_a263626_c2.IsSeidel (Phi x) := by
  intro i j
  by_cases h : i = j
  · subst h
    simp [Phi_apply_self]
  · refine ⟨?_, fun h' => absurd h' h, fun _ => ?_⟩
    · rw [Phi_apply_ne x i j h, Phi_apply_ne x j i (Ne.symm h), edge_swap]
    · rw [Phi_apply_ne x i j h]
      split_ifs <;> simp

lemma ite_inj_aux : ∀ a b : ZMod 2,
    ((if a = 1 then (-1 : ℤ) else 1) = (if b = 1 then -1 else 1)) → a = b := by decide

lemma Phi_injective : Function.Injective (Phi (n := n)) := by
  intro x y hxy
  funext e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h i j =>
    have hij : i ≠ j := by simpa using he
    have := congrFun (congrFun hxy i) j
    rw [Phi_apply_ne x i j hij, Phi_apply_ne y i j hij] at this
    exact ite_inj_aux _ _ this

lemma Phi_surj (S : Matrix (Fin n) (Fin n) ℤ) (hS : OMA.S_oeis_a263626_c2.IsSeidel S) :
    ∃ x, Phi x = S := by
  refine ⟨fun e => Sym2.lift ⟨fun i j => if S i j = -1 ∧ S j i = -1 then 1 else 0,
    fun i j => by simp only [and_comm]⟩ e.1, ?_⟩
  ext i j
  by_cases h : i = j
  · subst h
    rw [Phi_apply_self]
    exact ((hS i i).2.1 rfl).symm
  · rw [Phi_apply_ne _ i j h]
    have hsym := (hS i j).1
    rcases (hS i j).2.2 h with h1 | h1
    · have : ¬ (S i j = -1 ∧ S j i = -1) := by rw [h1]; simp
      simp only [edge, Sym2.lift_mk, this, if_false]
      rw [h1]
      decide
    · have : S i j = -1 ∧ S j i = -1 := ⟨h1, by rw [← hsym, h1]⟩
      simp only [edge, Sym2.lift_mk, this, and_self, if_true]

/-- The switching vector of a sign vector. -/
def uOf (ε : Fin n → ℤˣ) : Fin n → ZMod 2 := fun i => if ε i = 1 then 0 else 1

lemma sign_aux (a b : ℤˣ) (t : ZMod 2) :
    (a : ℤ) * (b : ℤ) * (if t = 1 then -1 else 1) =
      if t + ((if a = 1 then 0 else 1 : ZMod 2) + (if b = 1 then 0 else 1)) = 1 then -1 else 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    fin_cases t <;> decide

lemma act_edge (σ : Equiv.Perm (Fin n)) (x : V n) (i j : Fin n) (h : i ≠ j) :
    act σ x (edge i j h) = x (edge (σ⁻¹ i) (σ⁻¹ j) (fun h' => h (σ⁻¹.injective h'))) := rfl

lemma Phi_smul (a : SP n) (x : V n) : a • Phi x = Phi (act a.perm x + cob (uOf a.eps)) := by
  ext i j
  rw [SP.smul_apply]
  by_cases h : i = j
  · subst h
    rw [Phi_apply_self, Phi_apply_self, mul_zero]
  · have h' : a.perm⁻¹ i ≠ a.perm⁻¹ j := fun h' => h (a.perm⁻¹.injective h')
    rw [Phi_apply_ne _ _ _ h', Phi_apply_ne _ _ _ h, Pi.add_apply, act_edge]
    rw [sign_aux]
    rfl

lemma neg_aux : ∀ t : ZMod 2, -(if t = 1 then (-1 : ℤ) else 1) = if t + 1 = 1 then -1 else 1 := by
  decide

lemma neg_Phi (x : V n) : -Phi x = Phi (x + J n) := by
  ext i j
  rw [Matrix.neg_apply]
  by_cases h : i = j
  · subst h
    rw [Phi_apply_self, Phi_apply_self, neg_zero]
  · rw [Phi_apply_ne _ _ _ h, Phi_apply_ne _ _ _ h, Pi.add_apply, neg_aux]
    rfl

open Classical in
/-- Seidel matrices, as a finset. -/
noncomputable def Seid (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℤ) := univ.image Phi

lemma mem_Seid (S : Matrix (Fin n) (Fin n) ℤ) : S ∈ Seid n ↔ OMA.S_oeis_a263626_c2.IsSeidel S := by
  classical
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 h
    exact isSeidel_Phi x
  · intro h
    obtain ⟨x, rfl⟩ := Phi_surj S h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ x)

lemma Seid_inv (a : SP n) (S : Matrix (Fin n) (Fin n) ℤ) (h : S ∈ Seid n) : a • S ∈ Seid n := by
  classical
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 h
  rw [Phi_smul]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma sequiv_iff (S T : Matrix (Fin n) (Fin n) ℤ) :
    OMA.S_oeis_a263626_c2.SEquiv S T ↔ ∃ a : SP n, S = a • T := by
  constructor
  · rintro ⟨σ, ε, hε, h⟩
    refine ⟨⟨fun i => if ε i = 1 then 1 else -1, σ⁻¹⟩, ?_⟩
    ext i j
    rw [SP.smul_apply, h i j, inv_inv]
    have hu : ∀ i, ((if ε i = 1 then 1 else -1 : ℤˣ) : ℤ) = ε i := by
      intro i
      rcases hε i with h1 | h1 <;> simp [h1]
    simp only [hu]
  · rintro ⟨a, rfl⟩
    refine ⟨a.perm⁻¹, fun i => (a.eps i : ℤ), fun i => ?_, fun i j => ?_⟩
    · rcases Int.units_eq_one_or (a.eps i) with h1 | h1 <;> simp [h1]
    · rfl

lemma class_eq (S : Matrix (Fin n) (Fin n) ℤ) (hS : OMA.S_oeis_a263626_c2.IsSeidel S) :
    {T | OMA.S_oeis_a263626_c2.IsSeidel T ∧ OMA.S_oeis_a263626_c2.SEquiv S T} =
      MulAction.orbit (SP n) S := by
  ext T
  simp only [Set.mem_ofPred_eq, sequiv_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨_, a, rfl⟩
    exact ⟨a⁻¹, inv_smul_smul a T⟩
  · rintro ⟨a, rfl⟩
    refine ⟨(mem_Seid _).1 (Seid_inv a S ((mem_Seid S).2 hS)), a⁻¹, (inv_smul_smul a S).symm⟩

lemma sc_iff (S : Matrix (Fin n) (Fin n) ℤ) :
    OMA.S_oeis_a263626_c2.SEquiv S (-S) ↔ -S ∈ MulAction.orbit (SP n) S := by
  rw [sequiv_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, ?_⟩
    rw [SP.smul_neg] at h
    calc a • S = -(-(a • S)) := (neg_neg _).symm
      _ = -S := by rw [← h]
  · rintro ⟨a, h⟩
    refine ⟨a⁻¹, ?_⟩
    rw [← h, inv_smul_smul]

open Classical in
lemma a_eq_ncard (n : ℕ) :
    OMA.S_oeis_a263626_c2.a n = {K : Set (Matrix (Fin n) (Fin n) ℤ) |
      ∃ S ∈ (Seid n).filter (fun S => -S ∈ MulAction.orbit (SP n) S),
        K = MulAction.orbit (SP n) S}.ncard := by
  unfold OMA.S_oeis_a263626_c2.a
  congr 1
  ext K
  simp only [Set.mem_ofPred_eq, Finset.mem_filter, mem_Seid]
  constructor
  · rintro ⟨S, hS, hsc, rfl⟩
    exact ⟨S, ⟨hS, (sc_iff S).1 hsc⟩, class_eq S hS⟩
  · rintro ⟨S, ⟨hS, hsc⟩, rfl⟩
    exact ⟨S, hS, (sc_iff S).2 hsc, (class_eq S hS).symm⟩


/-! ### Counting self-complementary classes -/

open Classical in
lemma seidel_count (n : ℕ) :
    (Fintype.card (SP n) : ℚ) * (OMA.S_oeis_a263626_c2.a n : ℚ) =
      ∑ a : SP n, ((univ.filter
        (fun x : V n => act a.perm x + cob (uOf a.eps) = x + J n)).card : ℚ) := by
  have hb := burnside_c (G := SP n) (Seid n) (fun S => -S) (fun a S => SP.smul_neg a S)
    (fun a S hS => Seid_inv a S hS)
  rw [a_eq_ncard, hb]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have key : ∀ (inst : DecidablePred (fun S : Matrix (Fin n) (Fin n) ℤ => a • S = -S)),
      (@Finset.filter _ (fun S => a • S = -S) inst (Seid n)).card =
        (univ.filter (fun x : V n => act a.perm x + cob (uOf a.eps) = x + J n)).card := by
    intro inst
    rw [← Finset.card_image_of_injective _ Phi_injective]
    congr 1
    ext S
    simp only [Finset.mem_filter, Seid, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, rfl⟩, h⟩
      refine ⟨x, ?_, rfl⟩
      rw [Phi_smul, neg_Phi] at h
      exact Phi_injective h
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, ?_⟩
      rw [Phi_smul, neg_Phi, hx]
  exact key _

lemma cob_add (u v : Fin n → ZMod 2) : cob (u + v) = cob u + cob v := by
  funext e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h i j =>
    simp only [cob, Sym2.lift_mk, Pi.add_apply]
    ring

lemma cob_zero : cob (0 : Fin n → ZMod 2) = 0 := by
  funext e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h i j => simp [cob]

open Classical in
/-- The size of the kernel of the coboundary map. -/
noncomputable def kerCard (n : ℕ) : ℕ := (univ.filter (fun u : Fin n → ZMod 2 => cob u = 0)).card

open Classical in
lemma fiber_card (y : V n) :
    (univ.filter (fun u : Fin n → ZMod 2 => cob u = y)).card =
      if y ∈ Cset n then kerCard n else 0 := by
  unfold kerCard
  split_ifs with hy
  · obtain ⟨u0, rfl⟩ := (mem_Cset y).1 hy
    apply Finset.card_nbij' (fun u => u + u0) (fun u => u + u0)
    · intro u hu
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hu ⊢
      rw [cob_add, hu, vtwo]
    · intro u hu
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hu ⊢
      rw [cob_add, hu, zero_add]
    · intro u _
      simp only
      rw [add_assoc, show u0 + u0 = 0 from funext fun i => two_add (u0 i), add_zero]
    · intro u _
      simp only
      rw [add_assoc, show u0 + u0 = 0 from funext fun i => two_add (u0 i), add_zero]
  · rw [Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.2
    intro u _ hu
    exact hy ((mem_Cset y).2 ⟨u, hu⟩)

open Classical in
lemma kernel_mul_card (n : ℕ) : kerCard n * (Cset n).card = 2 ^ n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := cob) (s := (univ : Finset (Fin n → ZMod 2)))
    (t := Cset n) (fun u _ => Finset.mem_image_of_mem _ (Finset.mem_univ u))
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  rw [h, Finset.sum_congr rfl (fun y hy => by
    rw [fiber_card, if_pos hy])]
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Sign vectors versus switching vectors. -/
lemma uOf_bijective : Function.Bijective (uOf (n := n)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun u i => if u i = 0 then 1 else -1, ?_, ?_⟩
  · intro ε
    funext i
    simp only [uOf]
    rcases Int.units_eq_one_or (ε i) with h | h
    · simp [h]
    · simp [h]
  · intro u
    funext i
    simp only [uOf]
    have : ∀ t : ZMod 2, (if (if t = 0 then (1 : ℤˣ) else -1) = 1 then (0 : ZMod 2) else 1) = t := by
      decide
    exact this (u i)

lemma add_eq_iff_aux (p q r s : V n) : p + q = r + s ↔ q = p + r + s := by
  constructor
  · intro h
    calc q = (p + p) + q := by rw [vtwo, zero_add]
      _ = p + (p + q) := by rw [add_assoc]
      _ = p + (r + s) := by rw [h]
      _ = p + r + s := by rw [add_assoc]
  · intro h
    rw [h]
    calc p + (p + r + s) = (p + p) + r + s := by abel
      _ = r + s := by rw [vtwo, zero_add]

open Classical in
lemma sum_over_signs (σ : Equiv.Perm (Fin n)) :
    ∑ ε : Fin n → ℤˣ, ((univ.filter
        (fun x : V n => act σ x + cob (uOf ε) = x + J n)).card : ℚ) =
      2 ^ n * ∑ w ∈ (Wset n).filter (fun w => act σ w = w), (chi (dot w (J n)) : ℚ) := by
  have h1 : ∀ ε : Fin n → ℤˣ, (univ.filter (fun x : V n => act σ x + cob (uOf ε) = x + J n)).card =
      ∑ x : V n, (if cob (uOf ε) = act σ x + x + J n then 1 else 0) := by
    intro ε
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x _
    simp only [add_eq_iff_aux]
  simp only [h1, Nat.cast_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ x : V n, ∑ ε : Fin n → ℤˣ,
      (((if cob (uOf ε) = act σ x + x + J n then 1 else 0 : ℕ)) : ℚ) =
        ((univ.filter (fun u : Fin n → ZMod 2 => cob u = act σ x + x + J n)).card : ℚ) := by
    intro x
    rw [Finset.card_filter, Nat.cast_sum]
    exact Fintype.sum_bijective uOf uOf_bijective _ _ (fun ε => rfl)
  simp only [h2, fiber_card]
  have h3 : ∑ x : V n, (((if act σ x + x + J n ∈ Cset n then kerCard n else 0 : ℕ)) : ℚ) =
      (kerCard n : ℚ) * ((univ.filter (fun x : V n => act σ x + x + J n ∈ Cset n)).card : ℚ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  rw [h3]
  have hcore := core σ
  have hcore' : ((univ.filter (fun x : V n => act σ x + x + J n ∈ Cset n)).card : ℚ) =
      ((Cset n).card : ℚ) * ∑ w ∈ (Wset n).filter (fun w => act σ w = w), (chi (dot w (J n)) : ℚ) := by
    exact_mod_cast hcore
  rw [hcore', ← mul_assoc]
  congr 1
  exact_mod_cast kernel_mul_card n

open Classical in
lemma seidel_main (n : ℕ) :
    ((n.factorial : ℚ)) * (OMA.S_oeis_a263626_c2.a n : ℚ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ w ∈ (Wset n).filter (fun w => act σ w = w),
        (chi (dot w (J n)) : ℚ) := by
  have h := seidel_count n
  rw [card_SP] at h
  have h2 : ∑ a : SP n, ((univ.filter
        (fun x : V n => act a.perm x + cob (uOf a.eps) = x + J n)).card : ℚ) =
      ∑ p : (Fin n → ℤˣ) × Equiv.Perm (Fin n), ((univ.filter
        (fun x : V n => act p.2 x + cob (uOf p.1) = x + J n)).card : ℚ) :=
    Fintype.sum_equiv SP.equivProd _ _ (fun a => rfl)
  rw [h2, Fintype.sum_prod_type, Finset.sum_comm] at h
  simp only [sum_over_signs] at h
  rw [← Finset.mul_sum] at h
  have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have h3 : ((2 : ℚ) ^ n) * ((n.factorial : ℚ) * (OMA.S_oeis_a263626_c2.a n : ℚ)) =
      (2 : ℚ) ^ n * ∑ σ : Equiv.Perm (Fin n), ∑ w ∈ (Wset n).filter (fun w => act σ w = w),
        (chi (dot w (J n)) : ℚ) := by
    rw [← h]
    push_cast
    ring
  exact mul_left_cancel₀ h2n h3


/-! ### Even graphs -/

lemma ne0_eq_one' : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide

/-- Permutations act on graphs. -/
def gSmul (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  G.comap σ.symm

lemma gSmul_adj (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (gSmul σ G).Adj u v ↔ G.Adj (σ.symm u) (σ.symm v) := Iff.rfl

lemma gSmul_one (G : SimpleGraph (Fin n)) : gSmul 1 G = G := by
  ext u v
  exact Iff.rfl

lemma gSmul_mul (σ τ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    gSmul (σ * τ) G = gSmul σ (gSmul τ G) := by
  ext u v
  simp only [gSmul_adj, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

instance : MulAction (Equiv.Perm (Fin n)) (SimpleGraph (Fin n)) where
  smul := gSmul
  one_smul := gSmul_one
  mul_smul := gSmul_mul

lemma perm_smul_adj (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (σ • G).Adj u v ↔ G.Adj (σ.symm u) (σ.symm v) := Iff.rfl

lemma iso_class_eq (G : SimpleGraph (Fin n)) :
    {H | Nonempty (G ≃g H)} = MulAction.orbit (Equiv.Perm (Fin n)) G := by
  ext H
  simp only [Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toEquiv, ?_⟩
    ext u v
    rw [perm_smul_adj]
    have hf : ∀ a b, H.Adj (f.toEquiv a) (f.toEquiv b) ↔ G.Adj a b := fun a b => f.map_adj_iff
    rw [← hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rintro ⟨σ, rfl⟩
    refine ⟨⟨σ, fun {a b} => ?_⟩⟩
    show G.Adj (σ.symm (σ a)) (σ.symm (σ b)) ↔ G.Adj a b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

open Classical in
/-- The edge vector of a graph. -/
noncomputable def iota (G : SimpleGraph (Fin n)) : V n := fun e => if e.1 ∈ G.edgeSet then 1 else 0

open Classical in
lemma iota_edge (G : SimpleGraph (Fin n)) (i j : Fin n) (h : i ≠ j) :
    iota G (edge i j h) = if G.Adj i j then 1 else 0 := by
  classical
  exact if_congr (SimpleGraph.mem_edgeSet G) rfl rfl

lemma iota_injective : Function.Injective (iota (n := n)) := by
  classical
  intro G H h
  ext u v
  by_cases huv : u = v
  · subst huv
    simp
  · have := congrFun h (edge u v huv)
    rw [iota_edge, iota_edge] at this
    by_cases hG : G.Adj u v <;> by_cases hH : H.Adj u v <;> simp_all

lemma iota_surjective : Function.Surjective (iota (n := n)) := by
  classical
  intro x
  refine ⟨{ Adj := fun u v => ∃ h : u ≠ v, x (edge u v h) = 1,
            symm := ⟨fun u v huv => ⟨Ne.symm huv.1, by rw [edge_swap]; exact huv.2⟩⟩,
            loopless := ⟨fun u huu => huu.1 rfl⟩ }, ?_⟩
  funext e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h i j =>
    have hij : i ≠ j := by simpa using he
    show iota _ (edge i j hij) = x (edge i j hij)
    rw [iota_edge]
    by_cases hx : x (edge i j hij) = 1
    · rw [if_pos ⟨hij, hx⟩, hx]
    · rw [if_neg (fun ⟨h', hx'⟩ => hx hx')]
      exact (ne0_eq_one' _ hx).symm

lemma iota_bijective : Function.Bijective (iota (n := n)) := ⟨iota_injective, iota_surjective⟩

lemma mem_edgeSet_smul (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ (σ • G).edgeSet ↔ e.map σ.symm ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | h i j =>
    rw [SimpleGraph.mem_edgeSet, Sym2.map_mk, SimpleGraph.mem_edgeSet, perm_smul_adj]

lemma iota_act (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    iota (σ • G) = act σ (iota G) := by
  classical
  funext e
  exact if_congr (mem_edgeSet_smul σ G e.1) rfl rfl

open Classical in
lemma card_edges (G : SimpleGraph (Fin n)) :
    (univ.filter (fun e : E n => e.1 ∈ G.edgeSet)).card = G.edgeSet.ncard := by
  classical
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext e
  simp only [Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e', h, rfl⟩
    exact h
  · intro h
    exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet h⟩, h, rfl⟩

open Classical in
lemma card_inc (G : SimpleGraph (Fin n)) (v : Fin n) :
    (univ.filter (fun e : E n => v ∈ e.1 ∧ e.1 ∈ G.edgeSet)).card = (G.neighborSet v).ncard := by
  classical
  rw [← Nat.card_coe_set_eq (G.neighborSet v),
    ← Nat.card_congr (G.incidenceSetEquivNeighborSet v), Nat.card_coe_set_eq]
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext e
  simp only [Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    SimpleGraph.incidenceSet]
  constructor
  · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet h2⟩, ⟨h1, h2⟩, rfl⟩

lemma bd_iota (G : SimpleGraph (Fin n)) (v : Fin n) :
    bd (iota G) v = ((G.neighborSet v).ncard : ZMod 2) := by
  classical
  rw [← card_inc, ← Finset.sum_boole]
  simp only [bd]
  apply Finset.sum_congr rfl
  intro e _
  simp only [iota]
  by_cases h1 : v ∈ e.1 <;> by_cases h2 : e.1 ∈ G.edgeSet <;> simp [h1, h2]

lemma even_iff_bd (G : SimpleGraph (Fin n)) :
    (∀ v, Even (G.neighborSet v).ncard) ↔ bd (iota G) = 0 := by
  rw [funext_iff]
  simp only [bd_iota, Pi.zero_apply, ZMod.natCast_eq_zero_iff_even]

lemma chi_natCast (k : ℕ) : chi (k : ZMod 2) = (-1 : ℤ) ^ k := by
  rcases Nat.even_or_odd k with h | h
  · rw [(ZMod.natCast_eq_zero_iff_even).2 h, h.neg_one_pow]
    rfl
  · have : (k : ZMod 2) ≠ 0 := fun h' =>
      (Nat.not_even_iff_odd.2 h) (ZMod.natCast_eq_zero_iff_even.1 h')
    simp [chi, this, h.neg_one_pow]

lemma dot_iota_J (G : SimpleGraph (Fin n)) :
    dot (iota G) (J n) = ((G.edgeSet.ncard : ℕ) : ZMod 2) := by
  classical
  rw [← card_edges, ← Finset.sum_boole]
  simp only [dot, J, mul_one, iota]

lemma bd_act (σ : Equiv.Perm (Fin n)) (x : V n) (v : Fin n) : bd (act σ x) v = bd x (σ⁻¹ v) := by
  simp only [bd, act]
  rw [← Equiv.sum_comp (permE σ)]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Equiv.symm_apply_apply]
  apply if_congr _ rfl rfl
  rw [permE_apply, Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [Equiv.Perm.inv_def] using ha
  · intro h
    exact ⟨σ⁻¹ v, h, by simp [Equiv.Perm.inv_def]⟩

lemma even_smul_iff (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    (∀ v, Even ((σ • G).neighborSet v).ncard) ↔ (∀ v, Even (G.neighborSet v).ncard) := by
  rw [even_iff_bd, even_iff_bd, iota_act, funext_iff, funext_iff]
  simp only [bd_act, Pi.zero_apply]
  constructor
  · intro h v
    have := h (σ v)
    simpa [Equiv.Perm.inv_def] using this
  · intro h v
    exact h _

lemma edges_smul (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    (σ • G).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  rw [← card_edges, ← card_edges]
  apply Finset.card_nbij' (fun e => (permE σ).symm e) (fun e => permE σ e)
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at he ⊢
    rw [mem_edgeSet_smul] at he
    exact he
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at he ⊢
    rw [mem_edgeSet_smul, permE_apply, Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id]
    exact he
  · intro e _
    simp
  · intro e _
    simp

open Classical in
/-- Even graphs with `k` edges. -/
noncomputable def Pk (n k : ℕ) : Finset (SimpleGraph (Fin n)) :=
  univ.filter (fun G => (∀ v, Even (G.neighborSet v).ncard) ∧ G.edgeSet.ncard = k)

lemma Pk_inv (k : ℕ) (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (h : G ∈ Pk n k) :
    σ • G ∈ Pk n k := by
  classical
  simp only [Pk, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  exact ⟨(even_smul_iff σ G).2 h.1, by rw [edges_smul]; exact h.2⟩

open Classical in
lemma T_eq (n k : ℕ) :
    OMA.S_oeis_a263626_c2.T n k = {K : Set (SimpleGraph (Fin n)) |
      ∃ G ∈ Pk n k, K = MulAction.orbit (Equiv.Perm (Fin n)) G}.ncard := by
  unfold OMA.S_oeis_a263626_c2.T
  congr 1
  ext K
  simp only [Set.mem_ofPred_eq, Pk, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨G, h1, h2, rfl⟩
    exact ⟨G, ⟨h1, h2⟩, iso_class_eq G⟩
  · rintro ⟨G, ⟨h1, h2⟩, rfl⟩
    exact ⟨G, h1, h2, (iso_class_eq G).symm⟩

lemma edges_le (G : SimpleGraph (Fin n)) : G.edgeSet.ncard ≤ n * (n - 1) / 2 := by
  classical
  rw [← card_edges, ← Nat.choose_two_right]
  calc (univ.filter (fun e : E n => e.1 ∈ G.edgeSet)).card ≤ (univ : Finset (E n)).card :=
        Finset.card_filter_le _ _
    _ = n.choose 2 := by
        rw [Finset.card_univ, Sym2.card_subtype_not_diag, Fintype.card_fin]

open Classical in
/-- Even graphs fixed by `σ`. -/
noncomputable def Sfix (σ : Equiv.Perm (Fin n)) : Finset (SimpleGraph (Fin n)) :=
  univ.filter (fun G => (∀ v, Even (G.neighborSet v).ncard) ∧ σ • G = G)

lemma mem_Sfix (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    G ∈ Sfix σ ↔ (∀ v, Even (G.neighborSet v).ncard) ∧ σ • G = G := by
  classical
  unfold Sfix
  rw [Finset.mem_filter]
  simp

lemma mem_Pk (k : ℕ) (G : SimpleGraph (Fin n)) :
    G ∈ Pk n k ↔ (∀ v, Even (G.neighborSet v).ncard) ∧ G.edgeSet.ncard = k := by
  classical
  unfold Pk
  rw [Finset.mem_filter]
  simp

open Classical in
lemma graph_fixed (σ : Equiv.Perm (Fin n)) :
    ∑ k ∈ range (n * (n - 1) / 2 + 1), (-1 : ℚ) ^ k * ((Pk n k).filter (fun G => σ • G = G)).card =
      ∑ w ∈ (Wset n).filter (fun w => act σ w = w), (chi (dot w (J n)) : ℚ) := by
  have h2 : ∑ k ∈ range (n * (n - 1) / 2 + 1),
      (-1 : ℚ) ^ k * ((Pk n k).filter (fun G => σ • G = G)).card =
      ∑ G ∈ Sfix σ, (-1 : ℚ) ^ G.edgeSet.ncard := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Sfix σ) (t := range (n * (n - 1) / 2 + 1))
      (g := fun G : SimpleGraph (Fin n) => G.edgeSet.ncard)
      (fun G _ => Finset.mem_range.2 (Nat.lt_succ_of_le (edges_le G)))
      (fun G => (-1 : ℚ) ^ G.edgeSet.ncard)]
    apply Finset.sum_congr rfl
    intro k _
    have h1 : ((Pk n k).filter (fun G => σ • G = G)) =
        (Sfix σ).filter (fun G => G.edgeSet.ncard = k) := by
      ext G
      simp only [Finset.mem_filter, mem_Pk, mem_Sfix]
      tauto
    rw [h1, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro G hG
    rw [(Finset.mem_filter.1 hG).2]
    simp
  rw [h2]
  have hfix : ∀ G : SimpleGraph (Fin n), σ • G = G ↔ act σ (iota G) = iota G := by
    intro G
    rw [← iota_act]
    exact iota_injective.eq_iff.symm
  apply Finset.sum_nbij' iota (Function.surjInv iota_surjective)
  · intro G hG
    rw [mem_Sfix] at hG
    rw [Finset.mem_filter, mem_Wset]
    exact ⟨(even_iff_bd G).1 hG.1, (hfix G).1 hG.2⟩
  · intro w hw
    rw [Finset.mem_filter, mem_Wset] at hw
    rw [mem_Sfix]
    have hw' := Function.surjInv_eq iota_surjective w
    exact ⟨(even_iff_bd _).2 (by rw [hw']; exact hw.1), (hfix _).2 (by rw [hw']; exact hw.2)⟩
  · intro G _
    exact iota_injective (Function.surjInv_eq iota_surjective (iota G))
  · intro w _
    exact Function.surjInv_eq iota_surjective w
  · intro G _
    rw [dot_iota_J, chi_natCast]
    push_cast
    rfl

open Classical in
lemma graph_main (n : ℕ) :
    (n.factorial : ℚ) * ∑ k ∈ range (n * (n - 1) / 2 + 1),
        (-1 : ℚ) ^ k * (OMA.S_oeis_a263626_c2.T n k : ℚ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ w ∈ (Wset n).filter (fun w => act σ w = w),
        (chi (dot w (J n)) : ℚ) := by
  have hb : ∀ k, (n.factorial : ℚ) * (OMA.S_oeis_a263626_c2.T n k : ℚ) =
      ∑ σ : Equiv.Perm (Fin n), (((Pk n k).filter (fun G => σ • G = G)).card : ℚ) := by
    intro k
    rw [T_eq]
    have := burnside_set (G := Equiv.Perm (Fin n)) (Pk n k) (fun σ G hG => Pk_inv k σ G hG)
    rw [Fintype.card_perm, Fintype.card_fin] at this
    rw [this]
  calc (n.factorial : ℚ) * ∑ k ∈ range (n * (n - 1) / 2 + 1),
        (-1 : ℚ) ^ k * (OMA.S_oeis_a263626_c2.T n k : ℚ)
      = ∑ k ∈ range (n * (n - 1) / 2 + 1),
          (-1 : ℚ) ^ k * ((n.factorial : ℚ) * (OMA.S_oeis_a263626_c2.T n k : ℚ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ = ∑ k ∈ range (n * (n - 1) / 2 + 1), (-1 : ℚ) ^ k *
          ∑ σ : Equiv.Perm (Fin n), (((Pk n k).filter (fun G => σ • G = G)).card : ℚ) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hb k]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ k ∈ range (n * (n - 1) / 2 + 1),
          (-1 : ℚ) ^ k * (((Pk n k).filter (fun G => σ • G = G)).card : ℚ) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = _ := by
        apply Finset.sum_congr rfl
        intro σ _
        exact graph_fixed σ

theorem final (n : ℕ) :
    (OMA.S_oeis_a263626_c2.a n : ℤ) =
      ∑ k ∈ Finset.range (n * (n - 1) / 2 + 1), (-1) ^ k * (OMA.S_oeis_a263626_c2.T n k : ℤ) := by
  have h1 := seidel_main n
  have h2 := graph_main n
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h3 : (OMA.S_oeis_a263626_c2.a n : ℚ) =
      ∑ k ∈ range (n * (n - 1) / 2 + 1), (-1 : ℚ) ^ k * (OMA.S_oeis_a263626_c2.T n k : ℚ) :=
    mul_left_cancel₀ hf (h1.trans h2.symm)
  exact_mod_cast h3




end A263626


/-! ### Hadjicostas's partition cycle-index formula and vanishing theorem for `n ≡ 3 (mod 4)` -/

namespace A263626Hadj

open Finset A263626 OMA.S_oeis_a263626_c2

/-- Cycle-length partition of a permutation `σ : Equiv.Perm (Fin n)`. -/
def partOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Nat.Partition n where
  parts := σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.mp hi with h | h
    · have := Equiv.Perm.two_le_of_mem_cycleType h
      omega
    · have := Multiset.eq_of_mem_replicate h
      omega
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hle : σ.cycleType.sum ≤ n := by
      rw [Equiv.Perm.sum_cycleType]
      exact (Finset.card_le_univ _).trans (by simp)
    omega

lemma count_partOfPerm_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (partOfPerm σ).parts.count 1 = n - σ.cycleType.sum := by
  simp only [partOfPerm, Multiset.count_add, Multiset.count_replicate_self]
  have h0 : σ.cycleType.count 1 = 0 := by
    rw [Multiset.count_eq_zero]
    intro h
    have := Equiv.Perm.two_le_of_mem_cycleType h
    omega
  omega

lemma count_partOfPerm_ge_two {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ} (hi : 2 ≤ i) :
    (partOfPerm σ).parts.count i = σ.cycleType.count i := by
  simp only [partOfPerm, Multiset.count_add]
  have h0 : (Multiset.replicate (n - σ.cycleType.sum) 1).count i = 0 := by
    rw [Multiset.count_eq_zero]
    intro h
    have := Multiset.eq_of_mem_replicate h
    omega
  omega

lemma partOfPerm_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Nat.Partition n) :
    partOfPerm σ = p ↔ σ.cycleType = p.parts.filter (2 ≤ ·) := by
  constructor
  · intro h
    ext i
    by_cases hi : 2 ≤ i
    · rw [Multiset.count_filter_of_pos hi, ← count_partOfPerm_ge_two σ hi, h]
    · rw [Multiset.count_filter_of_neg hi, Multiset.count_eq_zero]
      intro hm
      have := Equiv.Perm.two_le_of_mem_cycleType hm
      omega
  · intro h
    apply Nat.Partition.ext
    ext i
    by_cases hi : 2 ≤ i
    · rw [count_partOfPerm_ge_two σ hi, h, Multiset.count_filter_of_pos hi]
    · by_cases hi1 : i = 1
      · subst hi1
        rw [count_partOfPerm_one]
        have hsplit : p.parts = p.parts.filter (2 ≤ ·) + p.parts.filter (fun a => ¬ 2 ≤ a) :=
          (Multiset.filter_add_not (2 ≤ ·) p.parts).symm
        have hones : p.parts.filter (fun a => ¬ 2 ≤ a) = Multiset.replicate (p.parts.count 1) 1 := by
          ext j
          by_cases hj : j = 1
          · subst hj
            rw [Multiset.count_filter_of_pos (by omega), Multiset.count_replicate_self]
          · rw [Multiset.count_replicate, if_neg (Ne.symm hj)]
            by_cases hj2 : 2 ≤ j
            · rw [Multiset.count_filter_of_neg (by omega)]
            · rw [Multiset.count_filter_of_pos (by omega), Multiset.count_eq_zero]
              intro hm
              have hpos := p.parts_pos hm
              omega
        have hsum : (p.parts.filter (2 ≤ ·)).sum + p.parts.count 1 = n := by
          have := congrArg Multiset.sum hsplit
          rw [p.parts_sum, Multiset.sum_add, hones, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
          omega
        rw [h]
        omega
      · have h0 : i = 0 := by omega
        subst h0
        have h1 : (partOfPerm σ).parts.count 0 = 0 := by
          rw [Multiset.count_eq_zero]
          intro hm
          have := (partOfPerm σ).parts_pos hm
          omega
        have h2 : p.parts.count 0 = 0 := by
          rw [Multiset.count_eq_zero]
          intro hm
          have := p.parts_pos hm
          omega
        rw [h1, h2]

lemma part_le_n {n : ℕ} (p : Nat.Partition n) {i : ℕ} (hi : i ∈ p.parts) : i ≤ n := by
  have := Multiset.le_sum_of_mem hi
  rw [p.parts_sum] at this
  exact this

lemma sum_mul_count_partition {n : ℕ} (p : Nat.Partition n) :
    ∑ i ∈ Icc 1 n, i * p.parts.count i = n := by
  have h1 : p.parts.sum = ∑ i ∈ p.parts.toFinset, p.parts.count i • i :=
    Finset.sum_multiset_count p.parts
  rw [p.parts_sum] at h1
  conv_rhs => rw [h1]
  have hsub : p.parts.toFinset ⊆ Icc 1 n := by
    intro i hi
    rw [Multiset.mem_toFinset] at hi
    exact mem_Icc.mpr ⟨p.parts_pos hi, part_le_n p hi⟩
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_mul, mul_comm]
  · intro i _ hi
    rw [Multiset.mem_toFinset] at hi
    rw [Multiset.count_eq_zero.mpr hi, mul_zero]

lemma factorial_mul_pow_dvd {c k : ℕ} (hk : 1 ≤ k) :
    c.factorial * k ^ c ∣ (c * k).factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 : (c + 1).factorial * k ^ (c + 1) = (c.factorial * k ^ c) * ((c + 1) * k) := by
      rw [Nat.factorial_succ, pow_succ]
      ring
    rw [h1]
    have hpos : 1 ≤ (c + 1) * k := by nlinarith
    have hfac : ((c + 1) * k).factorial = ((c + 1) * k) * ((c + 1) * k - 1).factorial := by
      conv_lhs => rw [show (c + 1) * k = ((c + 1) * k - 1) + 1 by omega]
      rw [Nat.factorial_succ]
      have : ((c + 1) * k - 1) + 1 = (c + 1) * k := by omega
      rw [this]
    rw [hfac, mul_comm ((c + 1) * k)]
    have hdvd : (c * k).factorial ∣ ((c + 1) * k - 1).factorial := by
      apply Nat.factorial_dvd_factorial
      have : (c + 1) * k = c * k + k := by ring
      omega
    exact mul_dvd_mul (ih.trans hdvd) dvd_rfl

lemma fPart_dvd_factorial {n : ℕ} (p : Nat.Partition n) : fPart p ∣ n.factorial := by
  have haux : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) →
      (∏ i ∈ s, (p.parts.count i).factorial * i ^ (p.parts.count i)) ∣
        (∑ i ∈ s, i * p.parts.count i).factorial := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hpos
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have h1 : (p.parts.count a).factorial * a ^ (p.parts.count a) ∣
          (a * p.parts.count a).factorial := by
        rw [mul_comm a]
        exact factorial_mul_pow_dvd (hpos a (mem_insert_self a s))
      have h2 := ih (fun i hi => hpos i (mem_insert_of_mem hi))
      exact (mul_dvd_mul h1 h2).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  have h := haux (Icc 1 n) (fun i hi => (mem_Icc.mp hi).1)
  rwa [sum_mul_count_partition p] at h

lemma fPart_pos {n : ℕ} (p : Nat.Partition n) : 0 < fPart p := by
  unfold fPart
  apply Finset.prod_pos
  intro i hi
  have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
  exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by omega) _)

lemma fPart_eq_cycleType_denom {n : ℕ} (p : Nat.Partition n) :
    let m := p.parts.filter (2 ≤ ·)
    (n - m.sum).factorial * m.prod * ∏ i ∈ m.toFinset, (m.count i).factorial = fPart p := by
  intro m
  have hsub : m.toFinset ⊆ Icc 2 n := by
    intro i hi
    rw [Multiset.mem_toFinset, Multiset.mem_filter] at hi
    exact mem_Icc.mpr ⟨hi.2, part_le_n p hi.1⟩
  have hcount : ∀ i ∈ Icc 2 n, m.count i = p.parts.count i := fun i hi =>
    Multiset.count_filter_of_pos (mem_Icc.mp hi).1
  have hm_prod : m.prod = ∏ i ∈ Icc 2 n, i ^ (p.parts.count i) := by
    rw [Finset.prod_multiset_count m]
    rw [← Finset.prod_subset hsub]
    · apply Finset.prod_congr rfl
      intro i hi
      rw [hcount i (hsub hi)]
    · intro i hi hni
      rw [Multiset.mem_toFinset] at hni
      rw [← hcount i hi, Multiset.count_eq_zero.mpr hni, pow_zero]
  have hm_fac : ∏ i ∈ m.toFinset, (m.count i).factorial =
      ∏ i ∈ Icc 2 n, (p.parts.count i).factorial := by
    rw [← Finset.prod_subset hsub]
    · apply Finset.prod_congr rfl
      intro i hi
      rw [hcount i (hsub hi)]
    · intro i hi hni
      rw [Multiset.mem_toFinset] at hni
      rw [← hcount i hi, Multiset.count_eq_zero.mpr hni, Nat.factorial_zero]
  have hm_sum : n - m.sum = p.parts.count 1 := by
    have hsplit : p.parts = m + p.parts.filter (fun a => ¬ 2 ≤ a) :=
      (Multiset.filter_add_not (2 ≤ ·) p.parts).symm
    have hones : p.parts.filter (fun a => ¬ 2 ≤ a) = Multiset.replicate (p.parts.count 1) 1 := by
      ext j
      by_cases hj : j = 1
      · subst hj
        rw [Multiset.count_filter_of_pos (by omega), Multiset.count_replicate_self]
      · rw [Multiset.count_replicate, if_neg (Ne.symm hj)]
        by_cases hj2 : 2 ≤ j
        · rw [Multiset.count_filter_of_neg (by omega)]
        · rw [Multiset.count_filter_of_pos (by omega), Multiset.count_eq_zero]
          intro hm
          have hpos := p.parts_pos hm
          omega
    have := congrArg Multiset.sum hsplit
    rw [p.parts_sum, Multiset.sum_add, hones, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
    omega
  rw [hm_sum, hm_prod, hm_fac]
  unfold fPart
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · have hIcc : Icc 1 n = insert 1 (Icc 2 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, Finset.prod_insert (by simp), one_pow, mul_one, Finset.prod_mul_distrib]
    ring

lemma card_partOfPerm {n : ℕ} (p : Nat.Partition n) :
    (univ.filter (fun σ : Equiv.Perm (Fin n) => partOfPerm σ = p)).card =
      n.factorial / fPart p := by
  let m := p.parts.filter (2 ≤ ·)
  have hfilt : univ.filter (fun σ : Equiv.Perm (Fin n) => partOfPerm σ = p) =
      univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = m) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact partOfPerm_eq_iff σ p
  rw [hfilt]
  have hcard := Equiv.Perm.card_of_cycleType (Fin n) m
  have hmsum : m.sum ≤ n := by
    have hsplit := congrArg Multiset.sum (Multiset.filter_add_not (2 ≤ ·) p.parts)
    rw [p.parts_sum, Multiset.sum_add] at hsplit
    dsimp only [m]
    omega
  have hm2 : ∀ a ∈ m, 2 ≤ a := fun a ha => (Multiset.mem_filter.mp ha).2
  rw [Fintype.card_fin, if_pos ⟨hmsum, hm2⟩] at hcard
  rw [hcard, fPart_eq_cycleType_denom p]

/-! #### Orbits, minimal periods, and Burnside count `I2Part` -/

lemma pow_apply_eq_iterate {α : Type*} (σ : Equiv.Perm α) (k : ℕ) (x : α) :
    (σ ^ k) x = σ^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

lemma mem_periodicPts_perm {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α) :
    x ∈ Function.periodicPts σ := by
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate, pow_orderOf_eq_one]
  rfl

lemma minimalPeriod_pos_perm {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α) :
    0 < Function.minimalPeriod σ x :=
  Function.minimalPeriod_pos_iff_mem_periodicPts.mpr (mem_periodicPts_perm σ x)

lemma minimalPeriod_dvd_orderOf_perm {α : Type*} [Finite α] (σ : Equiv.Perm α) (x : α) :
    Function.minimalPeriod σ x ∣ orderOf σ := by
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, Function.IsFixedPt,
      ← pow_apply_eq_iterate, pow_orderOf_eq_one]
  rfl

lemma minimalPeriod_sameCycle {α : Type*} [Finite α] (σ : Equiv.Perm α) {x y : α}
    (h : σ.SameCycle x y) : Function.minimalPeriod σ x = Function.minimalPeriod σ y := by
  obtain ⟨k, rfl⟩ := h
  have hper : ∀ (m : ℕ) (z : α), Function.minimalPeriod σ ((σ ^ m) z) = Function.minimalPeriod σ z := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
      intro z
      rw [pow_succ', Equiv.Perm.mul_apply, Function.minimalPeriod_apply (mem_periodicPts_perm σ _), ih]
  have hnat : ∃ m : ℕ, (σ ^ k) x = (σ ^ m) x := by
    have hL := orderOf_pos σ
    refine ⟨(k % (orderOf σ : ℤ)).toNat, ?_⟩
    have hmod : (σ ^ k) = σ ^ (k % (orderOf σ : ℤ)) := by
      have := zpow_mod_orderOf σ k
      exact this.symm
    rw [hmod]
    have hnn : 0 ≤ k % (orderOf σ : ℤ) := Int.emod_nonneg k (by omega)
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  obtain ⟨m, hm⟩ := hnat
  rw [hm, hper m x]

/-- Orbit finset of `x` under a permutation `σ`. -/
noncomputable def pOrb {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α) :
    Finset α :=
  by classical exact univ.filter (fun y => σ.SameCycle x y)

/-- Finset of all orbits of `σ` on `α`. -/
noncomputable def pOrbs {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    Finset (Finset α) :=
  by classical exact univ.image (pOrb σ)

lemma mem_pOrb {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x y : α) :
    y ∈ pOrb σ x ↔ σ.SameCycle x y := by
  classical simp [pOrb]

lemma self_mem_pOrb {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α) :
    x ∈ pOrb σ x :=
  (mem_pOrb σ x x).mpr (Equiv.Perm.SameCycle.refl σ x)

lemma pOrb_eq_of_mem {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) {x y : α}
    (h : y ∈ pOrb σ x) : pOrb σ y = pOrb σ x := by
  have hsc : σ.SameCycle x y := (mem_pOrb σ x y).mp h
  ext z
  simp only [mem_pOrb]
  exact ⟨fun hyz => hsc.trans hyz, fun hxz => hsc.symm.trans hxz⟩

lemma pOrb_eq_range_image {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α) :
    pOrb σ x = (range (Function.minimalPeriod σ x)).image (fun k => (σ ^ k) x) := by
  ext y
  rw [mem_pOrb, mem_image]
  constructor
  · rintro ⟨k, rfl⟩
    have hm : 0 < Function.minimalPeriod σ x := minimalPeriod_pos_perm σ x
    refine ⟨(k % (Function.minimalPeriod σ x : ℤ)).toNat,
      mem_range.mpr (by
        have hlt := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < Function.minimalPeriod σ x)
        have hnn := Int.emod_nonneg k (by omega : (Function.minimalPeriod σ x : ℤ) ≠ 0)
        omega), ?_⟩
    set r := (k % (Function.minimalPeriod σ x : ℤ)).toNat
    have hr_nn : 0 ≤ k % (Function.minimalPeriod σ x : ℤ) :=
      Int.emod_nonneg k (by omega : (Function.minimalPeriod σ x : ℤ) ≠ 0)
    have hdiv : (Function.minimalPeriod σ x : ℤ) ∣ k - (r : ℤ) := by
      rw [Int.toNat_of_nonneg hr_nn]
      exact ⟨k / Function.minimalPeriod σ x, by linarith [Int.mul_ediv_add_emod k (Function.minimalPeriod σ x)]⟩
    obtain ⟨q, hq⟩ := hdiv
    have hkq : k = (r : ℤ) + (Function.minimalPeriod σ x : ℤ) * q := by linarith
    have hfix : (σ ^ (Function.minimalPeriod σ x : ℤ)) x = x := by
      rw [zpow_natCast, pow_apply_eq_iterate]
      exact Function.iterate_minimalPeriod
    have hfixq : ∀ (t : ℤ), (σ ^ ((Function.minimalPeriod σ x : ℤ) * t)) x = x := by
      intro t
      induction t using Int.induction_on with
      | zero => simp
      | succ i ih =>
        rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, hfix, ih]
      | pred i ih =>
        rw [mul_sub, mul_one, zpow_sub, Equiv.Perm.mul_apply]
        have hinv : (σ ^ (Function.minimalPeriod σ x : ℤ))⁻¹ x = x := by
          apply Equiv.Perm.inv_eq_iff_eq.mpr
          exact hfix.symm
        rw [hinv, ih]
    rw [hkq, zpow_add, Equiv.Perm.mul_apply, hfixq q, zpow_natCast]
  · rintro ⟨k, _, rfl⟩
    exact ⟨(k : ℤ), by rw [zpow_natCast]⟩

lemma card_pOrb {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α) :
    (pOrb σ x).card = Function.minimalPeriod σ x := by
  rw [pOrb_eq_range_image]
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range _
  · intro a ha b hb hab
    simp only [mem_coe, mem_range] at ha hb
    have hlin : ∀ u v, u < Function.minimalPeriod σ x → v < Function.minimalPeriod σ x →
        u ≤ v → (σ ^ u) x = (σ ^ v) x → u = v := by
      intro u v hu hv huv heq
      by_contra hne
      have hlt : 0 < v - u := by omega
      have hper : Function.IsPeriodicPt σ (v - u) x := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate]
        have h1 : (σ ^ u) ((σ ^ (v - u)) x) = (σ ^ u) x := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, show u + (v - u) = v by omega, heq]
        exact (σ ^ u).injective h1
      have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
      have hle := Nat.le_of_dvd hlt hdvd
      omega
    rcases le_total a b with h | h
    · exact hlin a b ha hb h hab
    · exact (hlin b a hb ha h hab.symm).symm

lemma card_minimalPeriod_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) (hi : i ∈ Icc 1 n) :
    (univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i)).card =
      i * (partOfPerm σ).parts.count i := by
  by_cases hi1 : i = 1
  · subst hi1
    rw [one_mul, count_partOfPerm_one]
    have hfilt : univ.filter (fun v : Fin n => Function.minimalPeriod σ v = 1) =
        univ.filter (fun v : Fin n => σ v = v) := by
      ext v
      simp only [mem_filter, mem_univ, true_and]
      exact Function.minimalPeriod_eq_one_iff_isFixedPt
    rw [hfilt]
    have hfix := Equiv.Perm.card_fixedPoints σ
    simp only [Fintype.card_fin] at hfix
    have heq : (univ.filter (fun v : Fin n => σ v = v)).card =
        Fintype.card (Function.fixedPoints σ) := by
      rw [Fintype.card_of_subtype (univ.filter (fun v : Fin n => σ v = v))]
      intro v
      simp [Function.mem_fixedPoints, Function.IsFixedPt]
    rw [heq, hfix]
  · have hi2 : 2 ≤ i := by have := (mem_Icc.mp hi).1; omega
    rw [count_partOfPerm_ge_two σ hi2, Equiv.Perm.cycleType_def]
    have hcount_cf : (Multiset.map (Finset.card ∘ Equiv.Perm.support) σ.cycleFactorsFinset.val).count i =
        (σ.cycleFactorsFinset.filter (fun c => c.support.card = i)).card := by
      rw [Multiset.count_map]
      simp only [Function.comp_apply, ← Finset.filter_val]
      congr 1
      ext c
      simp [eq_comm]
    rw [hcount_cf]
    -- Each vertex `v` with `minimalPeriod σ v = i ≥ 2` lies in `c.support` for a unique `c ∈ cycleFactorsFinset` with `c.support.card = i`.
    have hbi : univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i) =
        (σ.cycleFactorsFinset.filter (fun c => c.support.card = i)).biUnion Equiv.Perm.support := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_biUnion]
      constructor
      · intro hmp
        have hv_supp : v ∈ σ.support := by
          rw [Equiv.Perm.mem_support]
          intro hfix
          have : Function.minimalPeriod σ v = 1 :=
            Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
          omega
        refine ⟨σ.cycleOf v, ⟨Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hv_supp, ?_⟩,
          Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl σ v, hv_supp⟩⟩
        have hsupp : (σ.cycleOf v).support = pOrb σ v := by
          ext u
          rw [Equiv.Perm.mem_support_cycleOf_iff, mem_pOrb]
          exact ⟨fun h => h.1, fun h => ⟨h, hv_supp⟩⟩
        rw [hsupp, card_pOrb, hmp]
      · rintro ⟨c, ⟨hc, hcard⟩, hvc⟩
        have hcf := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
        have hsupp : c.support = pOrb σ v := by
          ext u
          rw [mem_pOrb]
          constructor
          · intro huc
            have hsc : c.SameCycle v u :=
              hcf.1.sameCycle (Equiv.Perm.mem_support.mp hvc) (Equiv.Perm.mem_support.mp huc)
            obtain ⟨k, rfl⟩ := hsc
            refine ⟨k, ?_⟩
            have hpow : ∀ (t : ℤ) (w : Fin n), w ∈ c.support → (c ^ t) w = (σ ^ t) w ∧ (c ^ t) w ∈ c.support := by
              intro t
              induction t using Int.induction_on with
              | zero => intro w hw; exact ⟨rfl, hw⟩
              | succ m ih =>
                intro w hw
                have hcw : c w ∈ c.support := by
                  rw [Equiv.Perm.mem_support] at hw ⊢
                  intro h0; exact hw (c.injective (by simp [h0]))
                have heq2 := hcf.2 w hw
                obtain ⟨heq', hmem'⟩ := ih (c w) hcw
                simp only [zpow_add, zpow_one, Equiv.Perm.mul_apply, ← heq2]
                exact ⟨heq', hmem'⟩
              | pred m ih =>
                intro w hw
                have hcw : c⁻¹ w ∈ c.support := by
                  rw [Equiv.Perm.mem_support] at hw ⊢
                  intro h0; exact hw (by simpa using congrArg c h0)
                have hstep : c⁻¹ w = σ⁻¹ w := by
                  apply σ.injective
                  rw [show σ (σ⁻¹ w) = w from σ.apply_symm_apply w, ← hcf.2 (c⁻¹ w) hcw,
                      show c (c⁻¹ w) = w from c.apply_symm_apply w]
                simp only [zpow_sub, zpow_one, Equiv.Perm.mul_apply, ← hstep]
                exact ih (c⁻¹ w) hcw
            exact (hpow k v hvc).1.symm
          · intro hsc
            obtain ⟨k, rfl⟩ := hsc
            have hpow : ∀ (t : ℤ) (w : Fin n), w ∈ c.support → (σ ^ t) w ∈ c.support := by
              intro t
              induction t using Int.induction_on with
              | zero => intro w hw; exact hw
              | succ m ih =>
                intro w hw
                rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
                have hsw : σ w = c w := (hcf.2 w hw).symm
                rw [hsw]
                apply ih
                rw [Equiv.Perm.mem_support] at hw ⊢
                intro h0; exact hw (c.injective (by simp [h0]))
              | pred m ih =>
                intro w hw
                rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
                have hcw : c⁻¹ w ∈ c.support := by
                  rw [Equiv.Perm.mem_support] at hw ⊢
                  intro h0; exact hw (by simpa using congrArg c h0)
                have hstep : σ⁻¹ w = c⁻¹ w := by
                  apply σ.injective
                  rw [show σ (σ⁻¹ w) = w from σ.apply_symm_apply w, ← hcf.2 (c⁻¹ w) hcw,
                      show c (c⁻¹ w) = w from c.apply_symm_apply w]
                rw [hstep]
                exact ih (c⁻¹ w) hcw
            exact hpow k v hvc
        rw [← card_pOrb, ← hsupp, hcard]
    rw [hbi, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun c hc => (mem_filter.mp hc).2), Finset.sum_const, smul_eq_mul, mul_comm]
    · intro c1 hc1 c2 hc2 hne
      have hpw := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
        (mem_filter.mp hc1).1 (mem_filter.mp hc2).1 hne
      exact Equiv.Perm.Disjoint.disjoint_support hpw

lemma burnside_perm_orbs {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (L : ℕ) (_hL : 0 < L) (hpow : σ ^ L = 1) :
    L * (pOrbs σ).card = ∑ k ∈ range L, (univ.filter (fun x : α => (σ ^ k) x = x)).card := by
  classical
  have hdvd : ∀ x : α, Function.minimalPeriod σ x ∣ L := by
    intro x
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, Function.IsFixedPt,
        ← pow_apply_eq_iterate, hpow]
    rfl
  have hcount : ∀ x : α, (range L |>.filter (fun k => (σ ^ k) x = x)).card =
      L / Function.minimalPeriod σ x := by
    intro x
    set m := Function.minimalPeriod σ x
    have hm : 0 < m := minimalPeriod_pos_perm σ x
    have hmd : m ∣ L := hdvd x
    have hfilt : (range L).filter (fun k => (σ ^ k) x = x) =
        (range (L / m)).image (fun q => q * m) := by
      ext k
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · intro ⟨hk, hfix⟩
        have hper : Function.IsPeriodicPt σ k x := by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate]
          exact hfix
        have hkd : m ∣ k := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
        obtain ⟨q, rfl⟩ := hkd
        refine ⟨q, ?_, mul_comm q m⟩
        exact (Nat.lt_div_iff_mul_lt' hmd q).mpr (by linarith)
      · rintro ⟨q, hq, rfl⟩
        refine ⟨?_, ?_⟩
        · have := (Nat.lt_div_iff_mul_lt' hmd q).mp hq
          linarith
        · rw [pow_apply_eq_iterate]
          exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr ⟨q, mul_comm q m⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_right hm hab),
        Finset.card_range]
  -- Double count `(k, x)` with `(σ ^ k) x = x`.
  have hdouble : ∑ k ∈ range L, (univ.filter (fun x : α => (σ ^ k) x = x)).card =
      ∑ x : α, L / Function.minimalPeriod σ x := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.card_filter, hcount x]
  rw [hdouble]
  -- Partition `univ  Finset α` by orbits `C ∈ pOrbs σ`.
  have hpart : ∑ x : α, L / Function.minimalPeriod σ x =
      ∑ C ∈ pOrbs σ, ∑ x ∈ C, L / Function.minimalPeriod σ x := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext x
      simp only [mem_univ, mem_biUnion, true_iff]
      exact ⟨pOrb σ x, mem_image_of_mem _ (mem_univ x), self_mem_pOrb σ x⟩
    · intro C1 hC1 C2 hC2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨a1, _, rfl⟩ := mem_image.mp hC1
      obtain ⟨a2, _, rfl⟩ := mem_image.mp hC2
      have he1 := pOrb_eq_of_mem σ hx1
      have he2 := pOrb_eq_of_mem σ hx2
      exact hne (he1.symm.trans he2)
  rw [hpart]
  have horb_sum : ∀ C ∈ pOrbs σ, ∑ x ∈ C, L / Function.minimalPeriod σ x = L := by
    intro C hC
    obtain ⟨a, _, rfl⟩ := mem_image.mp hC
    have hconst : ∀ x ∈ pOrb σ a, L / Function.minimalPeriod σ x = L / Function.minimalPeriod σ a := by
      intro x hx
      rw [minimalPeriod_sameCycle σ ((mem_pOrb σ a x).mp hx)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_pOrb,
        Nat.mul_div_cancel' (hdvd a)]
  rw [Finset.sum_congr rfl horb_sum, Finset.sum_const, smul_eq_mul, mul_comm]

lemma permE_pow_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (e : E n) :
    ((permE σ ^ k) e : Sym2 (Fin n)) = e.1.map (σ ^ k) := by
  induction k with
  | zero =>
    simp [Sym2.map_id]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, permE_apply, ih, pow_succ', Sym2.map_map]
    rfl

lemma permE_pow_eq_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permE σ ^ orderOf σ = 1 := by
  ext e : 1
  apply Subtype.ext
  rw [permE_pow_apply, pow_orderOf_eq_one]
  simp [Sym2.map_id]

lemma two_mul_card_fixE {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    2 * (univ.filter (fun e : E n => (permE σ ^ k) e = e)).card =
      (univ.filter (fun v : Fin n => (σ ^ k) v = v)).card *
        ((univ.filter (fun v : Fin n => (σ ^ k) v = v)).card - 1) +
      (univ.filter (fun v : Fin n => (σ ^ (2 * k)) v = v ∧ (σ ^ k) v ≠ v)).card := by
  classical
  -- Bijection between `2 * fixE` and ordered pairs `(u, v)` with `u ≠ v` and `{σ^k u, σ^k v} = {u, v}`.
  let S : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 ≠ p.2 ∧
    (((σ ^ k) p.1 = p.1 ∧ (σ ^ k) p.2 = p.2) ∨ ((σ ^ k) p.1 = p.2 ∧ (σ ^ k) p.2 = p.1)))
  have hS1 : S.card = 2 * (univ.filter (fun e : E n => (permE σ ^ k) e = e)).card := by
    have hmap : ∀ p ∈ S, ∃ e ∈ univ.filter (fun e : E n => (permE σ ^ k) e = e),
        e.1 = s(p.1, p.2) := by
      intro p hp
      obtain ⟨hne, hcase⟩ := (mem_filter.mp hp).2
      refine ⟨⟨s(p.1, p.2), by simpa using hne⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      apply Subtype.ext
      rw [permE_pow_apply, Sym2.map_mk]
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Sym2.eq_swap]
    -- Count each fiber of `e ∈ fixE` in `S`, which has 2 elements `(u, v)` and `(v, u)`.
    have hsum : S.card = ∑ e ∈ univ.filter (fun e : E n => (permE σ ^ k) e = e),
        (S.filter (fun p => s(p.1, p.2) = e.1)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [mem_biUnion, mem_filter]
        constructor
        · intro hp
          obtain ⟨e, he, heq⟩ := hmap p hp
          exact ⟨e, ⟨(mem_filter.mp he).1, (mem_filter.mp he).2⟩, hp, heq.symm⟩
        · rintro ⟨_, _, hp, _⟩
          exact hp
      · intro e1 _ e2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (mem_filter.mp hp1).2
        have h2 := (mem_filter.mp hp2).2
        exact hne (Subtype.ext (h1.symm.trans h2))
    rw [hsum]
    have hfib : ∀ e ∈ univ.filter (fun e : E n => (permE σ ^ k) e = e),
        (S.filter (fun p => s(p.1, p.2) = e.1)).card = 2 := by
      intro e he
      have hfix := (mem_filter.mp he).2
      obtain ⟨e1, he1⟩ := e
      induction e1 using Sym2.ind with
      | h u v =>
        have huv : u ≠ v := by simpa using he1
        have hmap_eq : s((σ ^ k) u, (σ ^ k) v) = s(u, v) := by
          have := congrArg Subtype.val hfix
          simpa [permE_pow_apply] using this
        have hcases : ((σ ^ k) u = u ∧ (σ ^ k) v = v) ∨ ((σ ^ k) u = v ∧ (σ ^ k) v = u) :=
          Sym2.eq_iff.mp hmap_eq
        have hpair : S.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq, S, mem_univ, true_and]
          constructor
          · rintro ⟨_, hs⟩
            exact Sym2.eq_iff.mp hs
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨huv, hcases⟩, rfl⟩
            · exact ⟨⟨huv.symm, by rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h2, h1⟩; exact Or.inr ⟨h2, h1⟩⟩, Sym2.eq_swap⟩
        rw [hpair, Finset.card_pair]
        intro heq
        exact huv (congrArg Prod.fst heq)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hS1]
  -- Split `S` into disjoint `S_fix` and `S_swap`.
  let S1 := univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ (σ ^ k) p.1 = p.1 ∧ (σ ^ k) p.2 = p.2)
  let S2 := univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ (σ ^ k) p.1 = p.2 ∧ (σ ^ k) p.2 = p.1)
  have hS_union : S = S1 ∪ S2 := by
    ext p
    simp only [S, S1, S2, mem_union, mem_filter, mem_univ, true_and]
    tauto
  have hS_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_filter.mp hp1).2
    have h2 := (mem_filter.mp hp2).2
    exact h1.1 (h1.2.1.symm.trans h2.2.1)
  rw [hS_union, Finset.card_union_of_disjoint hS_disj]
  congr 1
  · -- `S1.card = fix1 * (fix1 - 1)`
    let F := univ.filter (fun v : Fin n => (σ ^ k) v = v)
    have hS1_eq : S1 = (F ×ˢ F).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨u, v⟩
      simp [S1, F, and_comm]
    rw [hS1_eq]
    have hdiag : (F ×ˢ F).filter (fun p => p.1 = p.2) = F.image (fun v => (v, v)) := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl, rfl⟩
      · rintro ⟨w, hw, rfl, rfl⟩; exact ⟨⟨hw, hw⟩, rfl⟩
    have hsum := Finset.card_filter_add_card_filter_not (s := F ×ˢ F) (p := fun p => p.1 ≠ p.2)
    simp only [not_ne_iff] at hsum
    rw [hdiag, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        Finset.card_product] at hsum
    have : F.card * (F.card - 1) + F.card = F.card * F.card := by
      cases hc : F.card with
      | zero => simp
      | succ m =>
        change (m + 1) * m + (m + 1) = (m + 1) * (m + 1)
        ring
    change ((F ×ˢ F).filter (fun p => p.1 ≠ p.2)).card = F.card * (F.card - 1)
    omega
  · -- `S2.card = fix2`
    let G := univ.filter (fun v : Fin n => (σ ^ (2 * k)) v = v ∧ (σ ^ k) v ≠ v)
    have hS2_eq : S2 = G.image (fun v => (v, (σ ^ k) v)) := by
      ext ⟨u, v⟩
      simp only [S2, G, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hne, h1, h2⟩
        refine ⟨u, ⟨?_, by rw [h1]; exact hne.symm⟩, rfl, h1⟩
        rw [two_mul, pow_add, Equiv.Perm.mul_apply, h1, h2]
      · rintro ⟨w, ⟨h2k, hne⟩, rfl, rfl⟩
        refine ⟨hne.symm, rfl, ?_⟩
        rw [two_mul, pow_add, Equiv.Perm.mul_apply] at h2k
        exact h2k
    rw [hS2_eq, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]

lemma card_eOrbs_eq_I2Part {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (pOrbs (permE σ)).card = I2Part (partOfPerm σ) := by
  classical
  let L := orderOf σ
  have hL : 0 < L := orderOf_pos σ
  have hburn := burnside_perm_orbs (permE σ) L hL (permE_pow_eq_one σ)
  have h2burn : 2 * (L * (pOrbs (permE σ)).card) =
      ∑ k ∈ range L, ((univ.filter (fun v : Fin n => (σ ^ k) v = v)).card *
        ((univ.filter (fun v : Fin n => (σ ^ k) v = v)).card - 1) +
      (univ.filter (fun v : Fin n => (σ ^ (2 * k)) v = v ∧ (σ ^ k) v ≠ v)).card) := by
    rw [hburn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact two_mul_card_fixE σ k
  -- Helper count of `k ∈ range L` divisible by `d` (when `d ∣ L`, `d > 0`).
  have hdvd_count : ∀ d : ℕ, 0 < d → d ∣ L →
      ((range L).filter (fun k => d ∣ k)).card = L / d := by
    intro d hd hdL
    have hfilt : (range L).filter (fun k => d ∣ k) = (range (L / d)).image (fun q => q * d) := by
      ext k
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hk, ⟨q, rfl⟩⟩
        exact ⟨q, (Nat.lt_div_iff_mul_lt' hdL q).mpr (by linarith), mul_comm q d⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨by have := (Nat.lt_div_iff_mul_lt' hdL q).mp hq; linarith, ⟨q, mul_comm q d⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hd h),
        Finset.card_range]
  -- Helper `∑ k ∈ range L, fix1 k ^ 2 = L * ∑ i, ∑ j, p[i] * p[j] * gcd i j`.
  have hsum_sq : ∑ k ∈ range L, (univ.filter (fun v : Fin n => (σ ^ k) v = v)).card ^ 2 =
      L * ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n,
        (partOfPerm σ).parts.count i * (partOfPerm σ).parts.count j * Nat.gcd i j := by
    have h1 : ∀ k ∈ range L, (univ.filter (fun v : Fin n => (σ ^ k) v = v)).card ^ 2 =
        ∑ u : Fin n, ∑ v : Fin n,
          if Function.minimalPeriod σ u ∣ k ∧ Function.minimalPeriod σ v ∣ k then 1 else 0 := by
      intro k _
      rw [sq, Finset.card_filter, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have hu : (σ ^ k) u = u ↔ Function.minimalPeriod σ u ∣ k := by
        rw [pow_apply_eq_iterate]
        exact Function.isPeriodicPt_iff_minimalPeriod_dvd
      have hv : (σ ^ k) v = v ↔ Function.minimalPeriod σ v ∣ k := by
        rw [pow_apply_eq_iterate]
        exact Function.isPeriodicPt_iff_minimalPeriod_dvd
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ u ∈ (univ : Finset (Fin n)), ∑ k ∈ range L, ∑ v : Fin n,
        (if Function.minimalPeriod σ u ∣ k ∧ Function.minimalPeriod σ v ∣ k then 1 else 0) =
        ∑ v : Fin n, L / Nat.lcm (Function.minimalPeriod σ u) (Function.minimalPeriod σ v) := by
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.card_filter]
      have hlcm : ∀ k, (Function.minimalPeriod σ u ∣ k ∧ Function.minimalPeriod σ v ∣ k) ↔
          Nat.lcm (Function.minimalPeriod σ u) (Function.minimalPeriod σ v) ∣ k :=
        fun k => (Nat.lcm_dvd_iff).symm
      simp_rw [hlcm]
      exact hdvd_count _ (Nat.lcm_pos (minimalPeriod_pos_perm σ u) (minimalPeriod_pos_perm σ v))
        (Nat.lcm_dvd (minimalPeriod_dvd_orderOf_perm σ u) (minimalPeriod_dvd_orderOf_perm σ v))
    rw [Finset.sum_congr rfl h2]
    -- Group `u` by `i = minimalPeriod σ u` and `v` by `j = minimalPeriod σ v`.
    have hmem : ∀ u : Fin n, Function.minimalPeriod σ u ∈ Icc 1 n := by
      intro u
      refine mem_Icc.mpr ⟨minimalPeriod_pos_perm σ u, ?_⟩
      rw [← card_pOrb σ u]
      exact (Finset.card_le_univ _).trans (by simp)
    have hgroup : ∑ u : Fin n, ∑ v : Fin n,
          L / Nat.lcm (Function.minimalPeriod σ u) (Function.minimalPeriod σ v) =
        ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n,
          (i * (partOfPerm σ).parts.count i) * (j * (partOfPerm σ).parts.count j) *
            (L / Nat.lcm i j) := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun u _ => hmem u)]
      apply Finset.sum_congr rfl
      intro i hi
      have hinner : ∀ u ∈ univ.filter (fun u : Fin n => Function.minimalPeriod σ u = i),
          ∑ v : Fin n, L / Nat.lcm (Function.minimalPeriod σ u) (Function.minimalPeriod σ v) =
          ∑ j ∈ Icc 1 n, (j * (partOfPerm σ).parts.count j) * (L / Nat.lcm i j) := by
        intro u hu
        have hui := (mem_filter.mp hu).2
        rw [← Finset.sum_fiberwise_of_maps_to (fun v _ => hmem v)]
        apply Finset.sum_congr rfl
        intro j hj
        have hconst : ∀ v ∈ univ.filter (fun v : Fin n => Function.minimalPeriod σ v = j),
            L / Nat.lcm (Function.minimalPeriod σ u) (Function.minimalPeriod σ v) =
            L / Nat.lcm i j := by
          intro v hv
          rw [hui, (mem_filter.mp hv).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_minimalPeriod_eq σ j hj]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, card_minimalPeriod_eq σ i hi,
          Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hgroup, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hci : (partOfPerm σ).parts.count i = 0
    · simp [hci]
    · by_cases hcj : (partOfPerm σ).parts.count j = 0
      · simp [hcj]
      · -- Both `i` and `j` appear as minimal periods, so `lcm i j ∣ L`.
        have hi_pos : 0 < i := (mem_Icc.mp hi).1
        have hj_pos : 0 < j := (mem_Icc.mp hj).1
        have hi_dvd : i ∣ L := by
          have hne : (univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i)).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have := card_minimalPeriod_eq σ i hi
            rw [hemp, Finset.card_empty] at this
            have : 0 < i * (partOfPerm σ).parts.count i := Nat.mul_pos hi_pos (by omega)
            omega
          obtain ⟨u, hu⟩ := hne
          rw [← (mem_filter.mp hu).2]
          exact minimalPeriod_dvd_orderOf_perm σ u
        have hj_dvd : j ∣ L := by
          have hne : (univ.filter (fun v : Fin n => Function.minimalPeriod σ v = j)).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have := card_minimalPeriod_eq σ j hj
            rw [hemp, Finset.card_empty] at this
            have : 0 < j * (partOfPerm σ).parts.count j := Nat.mul_pos hj_pos (by omega)
            omega
          obtain ⟨v, hv⟩ := hne
          rw [← (mem_filter.mp hv).2]
          exact minimalPeriod_dvd_orderOf_perm σ v
        have hlcm_dvd : Nat.lcm i j ∣ L := Nat.lcm_dvd hi_dvd hj_dvd
        have hlcm_pos : 0 < Nat.lcm i j := Nat.lcm_pos hi_pos hj_pos
        have hgl : Nat.gcd i j * Nat.lcm i j = i * j := Nat.gcd_mul_lcm i j
        have hkey : i * j * (L / Nat.lcm i j) = L * Nat.gcd i j := by
          rw [← hgl, mul_assoc, Nat.mul_div_cancel' hlcm_dvd, mul_comm]
        calc (i * (partOfPerm σ).parts.count i) * (j * (partOfPerm σ).parts.count j) * (L / Nat.lcm i j)
            = (partOfPerm σ).parts.count i * (partOfPerm σ).parts.count j * (i * j * (L / Nat.lcm i j)) := by ring
          _ = (partOfPerm σ).parts.count i * (partOfPerm σ).parts.count j * (L * Nat.gcd i j) := by rw [hkey]
          _ = L * ((partOfPerm σ).parts.count i * (partOfPerm σ).parts.count j * Nat.gcd i j) := by ring
  -- Helper `∑ k ∈ range L, fix1 k = L * ∑ i ∈ Icc 1 n, p[i]`.
  have hsum_lin : ∑ k ∈ range L, (univ.filter (fun v : Fin n => (σ ^ k) v = v)).card =
      L * ∑ i ∈ Icc 1 n, (partOfPerm σ).parts.count i := by
    have h1 : ∑ k ∈ range L, (univ.filter (fun v : Fin n => (σ ^ k) v = v)).card =
        ∑ v : Fin n, L / Function.minimalPeriod σ v := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.card_filter]
      have hv : ∀ k, ((σ ^ k) v = v) ↔ Function.minimalPeriod σ v ∣ k := fun k => by
        rw [pow_apply_eq_iterate]; exact Function.isPeriodicPt_iff_minimalPeriod_dvd
      simp_rw [hv]
      exact hdvd_count _ (minimalPeriod_pos_perm σ v) (minimalPeriod_dvd_orderOf_perm σ v)
    rw [h1]
    have hmem : ∀ v : Fin n, Function.minimalPeriod σ v ∈ Icc 1 n := fun v =>
      mem_Icc.mpr ⟨minimalPeriod_pos_perm σ v, by rw [← card_pOrb σ v]; exact (Finset.card_le_univ _).trans (by simp)⟩
    rw [← Finset.sum_fiberwise_of_maps_to (fun v _ => hmem v), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hci : (partOfPerm σ).parts.count i = 0
    · have hemp : univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i) = ∅ := by
        rw [← Finset.card_eq_zero, card_minimalPeriod_eq σ i hi, hci, mul_zero]
      simp [hemp, hci]
    · have hconst : ∀ v ∈ univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i),
          L / Function.minimalPeriod σ v = L / i := fun v hv => by rw [(mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_minimalPeriod_eq σ i hi]
      have hi_dvd : i ∣ L := by
        have hne : (univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have := card_minimalPeriod_eq σ i hi
          rw [hemp, Finset.card_empty] at this
          have hi_pos : 0 < i := (mem_Icc.mp hi).1
          have : 0 < i * (partOfPerm σ).parts.count i := Nat.mul_pos hi_pos (by omega)
          omega
        obtain ⟨u, hu⟩ := hne
        rw [← (mem_filter.mp hu).2]
        exact minimalPeriod_dvd_orderOf_perm σ u
      calc i * (partOfPerm σ).parts.count i * (L / i)
          = (partOfPerm σ).parts.count i * (i * (L / i)) := by ring
        _ = (partOfPerm σ).parts.count i * L := by rw [Nat.mul_div_cancel' hi_dvd]
        _ = L * (partOfPerm σ).parts.count i := mul_comm _ _
  -- Helper `∑ k ∈ range L, fix2 k = L * ∑ i ∈ (Icc 1 n).filter Even, p[i]`.
  have hsum_fix2 : ∑ k ∈ range L,
        (univ.filter (fun v : Fin n => (σ ^ (2 * k)) v = v ∧ (σ ^ k) v ≠ v)).card =
      L * ∑ i ∈ (Icc 1 n).filter (fun i => ¬ Odd i), (partOfPerm σ).parts.count i := by
    have h1 : ∑ k ∈ range L,
          (univ.filter (fun v : Fin n => (σ ^ (2 * k)) v = v ∧ (σ ^ k) v ≠ v)).card =
        ∑ v : Fin n, if Odd (Function.minimalPeriod σ v) then 0 else L / Function.minimalPeriod σ v := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.card_filter]
      set m := Function.minimalPeriod σ v
      have hm : 0 < m := minimalPeriod_pos_perm σ v
      have hmL : m ∣ L := minimalPeriod_dvd_orderOf_perm σ v
      have hcond : ∀ k, ((σ ^ (2 * k)) v = v ∧ (σ ^ k) v ≠ v) ↔ (m ∣ 2 * k ∧ ¬ m ∣ k) := fun k => by
        have h1' : (σ ^ (2 * k)) v = v ↔ m ∣ 2 * k := by
          rw [pow_apply_eq_iterate]; exact Function.isPeriodicPt_iff_minimalPeriod_dvd
        have h2' : (σ ^ k) v = v ↔ m ∣ k := by
          rw [pow_apply_eq_iterate]; exact Function.isPeriodicPt_iff_minimalPeriod_dvd
        tauto
      simp_rw [hcond]
      split_ifs with hodd
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ ⟨hd2, hnd⟩
        have hcop : Nat.Coprime m 2 := by
          obtain ⟨t, ht⟩ := hodd
          rw [Nat.coprime_comm]
          exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        exact hnd (hcop.dvd_of_dvd_mul_left hd2)
      · have heven : 2 ∣ m := by
          rw [Nat.not_odd_iff_even] at hodd
          obtain ⟨t, ht⟩ := hodd
          exact ⟨t, by omega⟩
        obtain ⟨t, ht⟩ := heven
        have ht_pos : 0 < t := by omega
        have htL : t ∣ L := dvd_trans (⟨2, by omega⟩ : t ∣ m) hmL
        have hiff : ∀ k, (m ∣ 2 * k ∧ ¬ m ∣ k) ↔ (t ∣ k ∧ ¬ m ∣ k) := fun k => by
          constructor
          · rintro ⟨⟨q, hq⟩, hnd⟩
            rw [ht] at hq
            exact ⟨⟨q, by linarith⟩, hnd⟩
          · rintro ⟨⟨q, rfl⟩, hnd⟩
            exact ⟨⟨q, by rw [ht]; ring⟩, hnd⟩
        simp_rw [hiff]
        have hsdiff : (range L).filter (fun k => t ∣ k ∧ ¬ m ∣ k) =
            (range L).filter (fun k => t ∣ k) \ (range L).filter (fun k => m ∣ k) := by
          ext k
          simp only [mem_filter, mem_sdiff]
          tauto
        have hsub : (range L).filter (fun k => m ∣ k) ⊆ (range L).filter (fun k => t ∣ k) := by
          intro k hk
          simp only [mem_filter] at hk ⊢
          exact ⟨hk.1, dvd_trans (⟨2, by omega⟩ : t ∣ m) hk.2⟩
        rw [hsdiff, Finset.card_sdiff_of_subset hsub, hdvd_count t ht_pos htL, hdvd_count m hm hmL]
        have h2div : L / t = 2 * (L / m) := by
          obtain ⟨q, hq⟩ := hmL
          have h1 : L / m = q := by rw [hq, Nat.mul_div_cancel_left _ hm]
          have h2 : L / t = 2 * q := by
            rw [hq, ht]
            have : 2 * t * q = t * (2 * q) := by ring
            rw [this, Nat.mul_div_cancel_left _ ht_pos]
          rw [h1, h2]
        rw [h2div]
        omega
    rw [h1]
    have hmem : ∀ v : Fin n, Function.minimalPeriod σ v ∈ Icc 1 n := fun v =>
      mem_Icc.mpr ⟨minimalPeriod_pos_perm σ v, by rw [← card_pOrb σ v]; exact (Finset.card_le_univ _).trans (by simp)⟩
    rw [← Finset.sum_fiberwise_of_maps_to (fun v _ => hmem v), Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hodd_i : Odd i
    · rw [if_neg (not_not.mpr hodd_i), mul_zero]
      apply Finset.sum_eq_zero
      intro v hv
      rw [(mem_filter.mp hv).2, if_pos hodd_i]
    · rw [if_pos hodd_i]
      by_cases hci : (partOfPerm σ).parts.count i = 0
      · have hemp : univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i) = ∅ := by
          rw [← Finset.card_eq_zero, card_minimalPeriod_eq σ i hi, hci, mul_zero]
        simp [hemp, hci]
      · have hconst : ∀ v ∈ univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i),
            (if Odd (Function.minimalPeriod σ v) then 0 else L / Function.minimalPeriod σ v) = L / i := by
          intro v hv
          rw [(mem_filter.mp hv).2, if_neg hodd_i]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_minimalPeriod_eq σ i hi]
        have hi_dvd : i ∣ L := by
          have hne' : (univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i)).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have := card_minimalPeriod_eq σ i hi
            rw [hemp, Finset.card_empty] at this
            have hi_pos : 0 < i := (mem_Icc.mp hi).1
            have : 0 < i * (partOfPerm σ).parts.count i := Nat.mul_pos hi_pos (by omega)
            omega
          obtain ⟨u, hu⟩ := hne'
          rw [← (mem_filter.mp hu).2]
          exact minimalPeriod_dvd_orderOf_perm σ u
        calc i * (partOfPerm σ).parts.count i * (L / i)
            = (partOfPerm σ).parts.count i * (i * (L / i)) := by ring
          _ = (partOfPerm σ).parts.count i * L := by rw [Nat.mul_div_cancel' hi_dvd]
          _ = L * (partOfPerm σ).parts.count i := mul_comm _ _
  -- Combine `h2burn`, `hsum_sq`, `hsum_lin`, `hsum_fix2`.
  have hlin_split : ∑ i ∈ Icc 1 n, (partOfPerm σ).parts.count i =
      JPart (partOfPerm σ) + ∑ i ∈ (Icc 1 n).filter (fun i => ¬ Odd i), (partOfPerm σ).parts.count i := by
    unfold JPart
    exact (Finset.sum_filter_add_sum_filter_not (Icc 1 n) Odd _).symm
  have hstep : 2 * (L * (pOrbs (permE σ)).card) + ∑ k ∈ range L, (univ.filter (fun v : Fin n => (σ ^ k) v = v)).card =
      ∑ k ∈ range L, (univ.filter (fun v : Fin n => (σ ^ k) v = v)).card ^ 2 +
      ∑ k ∈ range L, (univ.filter (fun v : Fin n => (σ ^ (2 * k)) v = v ∧ (σ ^ k) v ≠ v)).card := by
    rw [h2burn, Finset.sum_add_distrib, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    set c := (univ.filter (fun v : Fin n => (σ ^ k) v = v)).card
    cases c with
    | zero => simp
    | succ m =>
      change (m + 1) * m + (m + 1) = (m + 1) ^ 2
      ring
  rw [hsum_sq, hsum_lin, hsum_fix2, hlin_split] at hstep
  have hfinal : L * (2 * (pOrbs (permE σ)).card + JPart (partOfPerm σ)) =
      L * (∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n,
        (partOfPerm σ).parts.count i * (partOfPerm σ).parts.count j * Nat.gcd i j) := by
    linarith
  have hcancel := Nat.eq_of_mul_eq_mul_left hL hfinal
  unfold I2Part
  omega

/-! #### Cycle space `Wfix σ` and its cardinality `2 ^ (I2Part p - I1Part p)` -/

noncomputable def Vfix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (V n) :=
  by classical exact univ.filter (fun x => act σ x = x)

noncomputable def Wfix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (V n) :=
  by classical exact (Wset n).filter (fun w => act σ w = w)

lemma mem_Vfix {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : V n) :
    x ∈ Vfix σ ↔ act σ x = x := by
  classical simp [Vfix]

lemma mem_Wfix {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : V n) :
    w ∈ Wfix σ ↔ bd w = 0 ∧ act σ w = w := by
  classical simp [Wfix, Wset]

lemma zero_mem_Vfix {n : ℕ} (σ : Equiv.Perm (Fin n)) : (0 : V n) ∈ Vfix σ := by
  rw [mem_Vfix]; funext e; rfl

lemma add_mem_Vfix {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y : V n}
    (hx : x ∈ Vfix σ) (hy : y ∈ Vfix σ) : x + y ∈ Vfix σ := by
  rw [mem_Vfix] at hx hy ⊢
  funext e
  have h1 := congrFun hx e
  have h2 := congrFun hy e
  simp only [act, Pi.add_apply] at h1 h2 ⊢
  rw [h1, h2]

lemma zero_mem_Wfix {n : ℕ} (σ : Equiv.Perm (Fin n)) : (0 : V n) ∈ Wfix σ := by
  rw [mem_Wfix]; exact ⟨bd_zero, (mem_Vfix σ 0).mp (zero_mem_Vfix σ)⟩

lemma add_mem_Wfix {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y : V n}
    (hx : x ∈ Wfix σ) (hy : y ∈ Wfix σ) : x + y ∈ Wfix σ := by
  rw [mem_Wfix] at hx hy ⊢
  refine ⟨by rw [bd_add, hx.1, hy.1, add_zero], ?_⟩
  exact (mem_Vfix σ _).mp (add_mem_Vfix σ ((mem_Vfix σ _).mpr hx.2) ((mem_Vfix σ _).mpr hy.2))

/-- Indicator vector of an edge-orbit `O`. -/
noncomputable def indOrb {n : ℕ} (O : Finset (E n)) : V n :=
  by classical exact fun e => if e ∈ O then 1 else 0

lemma indOrb_mem_Vfix {n : ℕ} (σ : Equiv.Perm (Fin n)) {O : Finset (E n)}
    (hO : O ∈ pOrbs (permE σ)) : indOrb O ∈ Vfix σ := by
  classical
  obtain ⟨e0, _, rfl⟩ := mem_image.mp hO
  rw [mem_Vfix]
  funext e
  simp only [act, indOrb, mem_pOrb]
  congr 1
  exact propext ⟨fun h => h.trans ⟨1, by simp⟩,
    fun h => h.trans ⟨-1, by simp⟩⟩

lemma Vfix_eq_const_on_eOrb {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : V n} (hx : x ∈ Vfix σ)
    {e₁ e₂ : E n} (h : Equiv.Perm.SameCycle (permE σ) e₁ e₂) : x e₁ = x e₂ := by
  have hact : ∀ e, x ((permE σ).symm e) = x e := fun e => congrFun ((mem_Vfix σ x).mp hx) e
  have hfwd : ∀ e, x (permE σ e) = x e := fun e => by simpa using (hact (permE σ e)).symm
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfwd, ih]
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        show (permE σ)⁻¹ = (permE σ).symm from rfl, hact]
    exact ih

lemma card_Vfix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Vfix σ).card = 2 ^ I2Part (partOfPerm σ) := by
  classical
  rw [← card_eOrbs_eq_I2Part σ]
  let f : (pOrbs (permE σ) → ZMod 2) → V n := fun g e =>
    g ⟨pOrb (permE σ) e, mem_image_of_mem _ (mem_univ e)⟩
  have hV : Vfix σ = univ.image f := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨fun O => x (Classical.choose (show O.1.Nonempty from by
        obtain ⟨e, _, he⟩ := mem_image.mp O.2; rw [← he]; exact ⟨e, self_mem_pOrb _ e⟩)), ?_⟩
      funext e
      dsimp only [f]
      have hmem := Classical.choose_spec (show (pOrb (permE σ) e).Nonempty from ⟨e, self_mem_pOrb _ e⟩)
      exact Vfix_eq_const_on_eOrb σ hx ((mem_pOrb (permE σ) e _).mp hmem).symm
    · rintro ⟨g, rfl⟩
      rw [mem_Vfix]
      funext e
      dsimp only [act, f]
      congr 1
      apply Subtype.ext
      exact pOrb_eq_of_mem (permE σ) ((mem_pOrb _ _ _).mpr ⟨-1, by simp⟩)
  have hf_inj : Function.Injective f := by
    intro g1 g2 heq
    funext ⟨O, hO⟩
    obtain ⟨e, _, rfl⟩ := mem_image.mp hO
    have := congrFun heq e
    simpa [f] using this
  rw [hV, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, ZMod.card]

lemma Vfix_eq_sum_indOrb {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : V n} (hx : x ∈ Vfix σ) :
    x = ∑ O ∈ (pOrbs (permE σ)).filter (fun O => ∀ e ∈ O, x e = 1), indOrb O := by
  classical
  funext e
  rw [Finset.sum_apply]
  have huniq : ∀ O ∈ pOrbs (permE σ), e ∈ O ↔ O = pOrb (permE σ) e := by
    intro O hO
    obtain ⟨e0, _, rfl⟩ := mem_image.mp hO
    constructor
    · intro he; exact (pOrb_eq_of_mem (permE σ) he).symm
    · intro h; rw [h]; exact self_mem_pOrb _ e
  by_cases hxe : x e = 1
  · have hmem : pOrb (permE σ) e ∈ (pOrbs (permE σ)).filter (fun O => ∀ e' ∈ O, x e' = 1) := by
      rw [mem_filter]
      refine ⟨mem_image_of_mem _ (mem_univ e), fun e' he' => ?_⟩
      rw [← Vfix_eq_const_on_eOrb σ hx ((mem_pOrb _ e e').mp he'), hxe]
    rw [Finset.sum_eq_single (pOrb (permE σ) e)]
    · simp [indOrb, self_mem_pOrb, hxe]
    · intro O hO hne
      simp only [indOrb]
      rw [if_neg]
      intro heO
      exact hne ((huniq O (mem_filter.mp hO).1).mp heO)
    · intro hna; exact (hna hmem).elim
  · have hx0 : x e = 0 := ne0_eq_one' (x e) hxe
    rw [hx0]
    symm
    apply Finset.sum_eq_zero
    intro O hO
    simp only [indOrb]
    rw [if_neg]
    intro heO
    have := (mem_filter.mp hO).2 e heO
    exact hxe this

lemma bd_const_on_vOrb {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : V n} (hx : x ∈ Vfix σ)
    {u v : Fin n} (h : σ.SameCycle u v) : bd x u = bd x v := by
  have hstep : ∀ w, bd x (σ⁻¹ w) = bd x w := by
    intro w
    rw [← bd_act σ x w, (mem_Vfix σ x).mp hx]
  have hfwd : ∀ w, bd x (σ w) = bd x w := fun w => by simpa using (hstep (σ w)).symm
  obtain ⟨k, rfl⟩ := h
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfwd, ih]
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hstep, ih]

lemma sum_bd_eq_zero {n : ℕ} (x : V n) : ∑ v : Fin n, bd x v = 0 := by
  have h := dot_cob x (fun _ => 1)
  have hc : cob (fun _ : Fin n => (1 : ZMod 2)) = 0 := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | h i j =>
      change (1 : ZMod 2) + 1 = 0
      decide
  rw [hc, dot_comm, dot_zero_left] at h
  simpa using h.symm

lemma card_vOrbs_eq_sum_count {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (pOrbs σ).card = ∑ i ∈ Icc 1 n, (partOfPerm σ).parts.count i := by
  classical
  have hmem : ∀ C ∈ pOrbs σ, C.card ∈ Icc 1 n := by
    intro C hC
    obtain ⟨v, _, rfl⟩ := mem_image.mp hC
    rw [card_pOrb]
    exact mem_Icc.mpr ⟨minimalPeriod_pos_perm σ v, by rw [← card_pOrb σ v]; exact (Finset.card_le_univ _).trans (by simp)⟩
  rw [← Finset.filter_true_of_mem (fun C hC => hmem C hC),
      ← Finset.sum_card_fiberwise_eq_card_filter (s := pOrbs σ) (t := Icc 1 n) (g := Finset.card)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi_pos : 0 < i := (mem_Icc.mp hi).1
  have hbi : univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i) =
      ((pOrbs σ).filter (fun C => C.card = i)).biUnion id := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, id_eq]
    constructor
    · intro hv
      exact ⟨pOrb σ v, ⟨mem_image_of_mem _ (mem_univ v), by rw [card_pOrb, hv]⟩, self_mem_pOrb σ v⟩
    · rintro ⟨C, ⟨hC, hcard⟩, hvC⟩
      obtain ⟨a, _, rfl⟩ := mem_image.mp hC
      rw [← card_pOrb σ v, pOrb_eq_of_mem σ hvC, hcard]
  have hcard_eq : (univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i)).card =
      ((pOrbs σ).filter (fun C => C.card = i)).card * i := by
    rw [hbi, Finset.card_biUnion]
    · simp only [id_eq]
      rw [Finset.sum_congr rfl (fun C hC => (mem_filter.mp hC).2), Finset.sum_const, smul_eq_mul]
    · intro C1 hC1 C2 hC2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨a1, _, rfl⟩ := mem_image.mp (mem_filter.mp hC1).1
      obtain ⟨a2, _, rfl⟩ := mem_image.mp (mem_filter.mp hC2).1
      exact hne ((pOrb_eq_of_mem σ hv1).symm.trans (pOrb_eq_of_mem σ hv2))
  rw [card_minimalPeriod_eq σ i hi] at hcard_eq
  exact Nat.eq_of_mul_eq_mul_left hi_pos (by linarith)

lemma card_odd_vOrbs_eq_JPart {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((pOrbs σ).filter (fun C => Odd C.card)).card = JPart (partOfPerm σ) := by
  classical
  unfold JPart
  have hmem : ∀ C ∈ (pOrbs σ).filter (fun C => Odd C.card), C.card ∈ (Icc 1 n).filter Odd := by
    intro C hC
    obtain ⟨hC1, hodd⟩ := mem_filter.mp hC
    obtain ⟨v, _, rfl⟩ := mem_image.mp hC1
    rw [card_pOrb] at hodd ⊢
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨minimalPeriod_pos_perm σ v,
      by rw [← card_pOrb σ v]; exact (Finset.card_le_univ _).trans (by simp)⟩, hodd⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (fun C hC => hmem C hC)]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi_icc, hi_odd⟩ := mem_filter.mp hi
  have hi_pos : 0 < i := (mem_Icc.mp hi_icc).1
  have hfilt : ((pOrbs σ).filter (fun C => Odd C.card)).filter (fun C => C.card = i) =
      (pOrbs σ).filter (fun C => C.card = i) := by
    ext C
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.symm ▸ hi_odd⟩, h2⟩
  rw [hfilt]
  have hbi : univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i) =
      ((pOrbs σ).filter (fun C => C.card = i)).biUnion id := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, id_eq]
    constructor
    · intro hv
      exact ⟨pOrb σ v, ⟨mem_image_of_mem _ (mem_univ v), by rw [card_pOrb, hv]⟩, self_mem_pOrb σ v⟩
    · rintro ⟨C, ⟨hC, hcard⟩, hvC⟩
      obtain ⟨a, _, rfl⟩ := mem_image.mp hC
      rw [← card_pOrb σ v, pOrb_eq_of_mem σ hvC, hcard]
  have hcard_eq : (univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i)).card =
      ((pOrbs σ).filter (fun C => C.card = i)).card * i := by
    rw [hbi, Finset.card_biUnion]
    · simp only [id_eq]
      rw [Finset.sum_congr rfl (fun C hC => (mem_filter.mp hC).2), Finset.sum_const, smul_eq_mul]
    · intro C1 hC1 C2 hC2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨a1, _, rfl⟩ := mem_image.mp (mem_filter.mp hC1).1
      obtain ⟨a2, _, rfl⟩ := mem_image.mp (mem_filter.mp hC2).1
      exact hne ((pOrb_eq_of_mem σ hv1).symm.trans (pOrb_eq_of_mem σ hv2))
  rw [card_minimalPeriod_eq σ i hi_icc] at hcard_eq
  exact Nat.eq_of_mul_eq_mul_left hi_pos (by linarith)

/-- Degree of an edge-orbit indicator `indOrb O` at vertex `v` is the count of edges in `O`
incident to `v`, mod 2. -/
lemma bd_indOrb {n : ℕ} (O : Finset (E n)) (v : Fin n) :
    bd (indOrb O) v = ((O.filter (fun e => v ∈ e.1)).card : ZMod 2) := by
  classical
  unfold bd indOrb
  rw [Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_subset (Finset.subset_univ O)]
  · apply Finset.sum_congr rfl
    intro e he
    simp [he]
  · intro e _ he
    simp [he]

lemma dot_indOrb_J {n : ℕ} (O : Finset (E n)) :
    dot (indOrb O) (J n) = (O.card : ZMod 2) := by
  classical
  unfold dot indOrb J
  rw [← Finset.sum_subset (Finset.subset_univ O)]
  · simp
  · intro e _ he
    simp [he]

/-- Diagonal edge-orbit of an even cycle `C` of length `2 * m` has size `m`, degree `1` on `C`,
and degree `0` outside `C`. -/
lemma diag_orb_props {n : ℕ} (σ : Equiv.Perm (Fin n)) {v : Fin n} {m : ℕ}
    (hm : 0 < m) (hmp : Function.minimalPeriod σ v = 2 * m) :
    let hvne : v ≠ (σ ^ m) v := by
      intro heq
      have hper : Function.IsPeriodicPt σ m v := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate]; exact heq.symm
      have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
      have := Nat.le_of_dvd hm hdvd
      omega
    let e0 : E n := ⟨s(v, (σ ^ m) v), by simpa using hvne⟩
    let O := pOrb (permE σ) e0
    O.card = m ∧
    (∀ u ∈ pOrb σ v, bd (indOrb O) u = 1) ∧
    (∀ u ∉ pOrb σ v, bd (indOrb O) u = 0) := by
  intro hvne e0 O
  have hpow2m : (σ ^ (2 * m)) v = v := by
    rw [pow_apply_eq_iterate, ← hmp]; exact Function.iterate_minimalPeriod
  have hmem_iff : ∀ e : E n, e ∈ O ↔ ∃ k < m, e.1 = s((σ ^ k) v, (σ ^ (k + m)) v) := by
    intro e
    rw [mem_pOrb]
    constructor
    · rintro ⟨t, rfl⟩
      have hmod_t : ∃ r < 2 * m, (σ ^ t) v = (σ ^ r) v ∧ (σ ^ t) ((σ ^ m) v) = (σ ^ (r + m)) v := by
        have hpos2m : (0 : ℤ) < 2 * m := by omega
        set r := (t % (2 * m : ℤ)).toNat
        have hr_nn : 0 ≤ t % (2 * m : ℤ) := Int.emod_nonneg t (by omega)
        have hr_lt : r < 2 * m := by
          have := Int.emod_lt_of_pos t hpos2m; omega
        have hdiv : (2 * m : ℤ) ∣ t - (r : ℤ) := by
          rw [Int.toNat_of_nonneg hr_nn]
          exact ⟨t / (2 * m : ℤ), by linarith [Int.mul_ediv_add_emod t (2 * m : ℤ)]⟩
        obtain ⟨q, hq⟩ := hdiv
        have htq : t = (r : ℤ) + (2 * m : ℤ) * q := by linarith
        have hfix_any : ∀ (w : Fin n), σ.SameCycle v w → (σ ^ (2 * m : ℤ)) w = w := by
          intro w hw
          rw [show (2 * m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
              pow_apply_eq_iterate, ← hmp, minimalPeriod_sameCycle σ hw]
          exact Function.iterate_minimalPeriod
        have hfixq : ∀ (z : ℤ) (w : Fin n), σ.SameCycle v w → (σ ^ ((2 * m : ℤ) * z)) w = w := by
          intro z w hw
          induction z using Int.induction_on with
          | zero => simp
          | succ i ih => rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, hfix_any w hw, ih]
          | pred i ih =>
            rw [mul_sub, mul_one, zpow_sub, Equiv.Perm.mul_apply]
            have hinv : (σ ^ (2 * m : ℤ))⁻¹ w = w :=
              Equiv.Perm.inv_eq_iff_eq.mpr (hfix_any w hw).symm
            rw [hinv, ih]
        refine ⟨r, hr_lt, ?_, ?_⟩
        · rw [htq, zpow_add, Equiv.Perm.mul_apply, hfixq q v (Equiv.Perm.SameCycle.refl σ v), zpow_natCast]
        · rw [htq, zpow_add, Equiv.Perm.mul_apply,
              hfixq q ((σ ^ m) v) ⟨(m : ℤ), by rw [zpow_natCast]⟩, zpow_natCast,
              ← Equiv.Perm.mul_apply, ← pow_add]
      obtain ⟨r, hr_lt, hr1, hr2⟩ := hmod_t
      have hval : ((permE σ ^ t) e0).1 = s((σ ^ r) v, (σ ^ (r + m)) v) := by
        have hpe : ∀ (z : ℤ) (e : E n), ((permE σ ^ z) e).1 = e.1.map (σ ^ z) := by
          intro z
          induction z using Int.induction_on with
          | zero => intro e; simp [Sym2.map_id]
          | succ i ih =>
            intro e
            rw [add_comm (i : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, permE_apply, ih, Sym2.map_map]
            congr 1
            ext x
            rw [zpow_add, zpow_one]
            rfl
          | pred i ih =>
            intro e
            rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
            have hinv : ((permE σ)⁻¹ ((permE σ ^ (-(i : ℤ))) e)).1 =
                ((permE σ ^ (-(i : ℤ))) e).1.map (σ⁻¹ : Equiv.Perm (Fin n)) := rfl
            rw [hinv, ih, Sym2.map_map]
            congr 1
            ext x
            rw [zpow_add, zpow_neg_one]
            rfl
        rw [hpe t e0]
        simp only [e0, Sym2.map_mk, hr1, hr2]
      by_cases hrm : r < m
      · exact ⟨r, hrm, hval⟩
      · refine ⟨r - m, by omega, ?_⟩
        rw [hval, Sym2.eq_swap]
        have h1 : (σ ^ (r - m + m)) v = (σ ^ r) v := by
          rw [show r - m + m = r by omega]
        have h2 : (σ ^ (r + m)) v = (σ ^ (r - m)) v := by
          rw [show r + m = (r - m) + 2 * m by omega, pow_add, Equiv.Perm.mul_apply, hpow2m]
        rw [h1, h2]
    · rintro ⟨k, _, he⟩
      refine ⟨(k : ℤ), ?_⟩
      apply Subtype.ext
      rw [zpow_natCast, permE_pow_apply, he]
      simp only [e0, Sym2.map_mk, ← Equiv.Perm.mul_apply, ← pow_add]
  -- Card of `O` is `m`.
  have hcard : O.card = m := by
    have hO_eq : O = (range m).image (fun k => (permE σ ^ k) e0) := by
      ext e
      rw [hmem_iff, mem_image]
      constructor
      · rintro ⟨k, hkm, he⟩
        refine ⟨k, mem_range.mpr hkm, ?_⟩
        apply Subtype.ext
        rw [permE_pow_apply, he]
        simp [e0, ← Equiv.Perm.mul_apply, ← pow_add]
      · rintro ⟨k, hkm, rfl⟩
        refine ⟨k, mem_range.mp hkm, ?_⟩
        rw [permE_pow_apply]
        simp [e0, ← Equiv.Perm.mul_apply, ← pow_add]
    rw [hO_eq, Finset.card_image_of_injOn]
    · exact Finset.card_range m
    · intro a ha b hb hab
      simp only [mem_coe, mem_range] at ha hb
      have hval := congrArg Subtype.val hab
      rw [permE_pow_apply, permE_pow_apply] at hval
      simp only [e0, Sym2.map_mk, ← Equiv.Perm.mul_apply, ← pow_add] at hval
      have hinj : ∀ x y, x < 2 * m → y < 2 * m → (σ ^ x) v = (σ ^ y) v → x = y := by
        intro x y hx hy heq
        have hlt : ∀ u w, u < 2 * m → w < 2 * m → u ≤ w → (σ ^ u) v = (σ ^ w) v → u = w := by
          intro u w hu hw huw he
          by_contra hne
          have hper : Function.IsPeriodicPt σ (w - u) v := by
            rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate]
            exact (σ ^ u).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add, show u + (w - u) = w by omega, he])
          have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
          rw [hmp] at hdvd
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        rcases le_total x y with h | h
        · exact hlt x y hx hy h heq
        · exact (hlt y x hy hx h heq.symm).symm
      rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hinj a b (by omega) (by omega) h1
      · have := hinj a (b + m) (by omega) (by omega) h1
        omega
  refine ⟨hcard, ?_, ?_⟩
  · intro u hu
    rw [bd_const_on_vOrb σ (indOrb_mem_Vfix σ (mem_image_of_mem _ (mem_univ e0))) ((mem_pOrb σ v u).mp hu).symm]
    rw [bd_indOrb]
    have hfilt : O.filter (fun e => v ∈ e.1) = {e0} := by
      ext e
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨heO, hve⟩
        obtain ⟨k, hkm, heq⟩ := (hmem_iff e).mp heO
        rw [heq, Sym2.mem_iff] at hve
        have hinj : ∀ x, x < 2 * m → (σ ^ x) v = v → x = 0 := by
          intro x hx he
          by_contra hne
          have hper : Function.IsPeriodicPt σ x v := by
            rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate]; exact he
          have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
          rw [hmp] at hdvd
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        rcases hve with h1 | h1
        · have hk0 := hinj k (by omega) h1.symm
          subst hk0
          apply Subtype.ext; simpa [e0] using heq
        · have := hinj (k + m) (by omega) h1.symm
          omega
      · rintro rfl
        exact ⟨self_mem_pOrb _ e0, by simp [e0]⟩
    rw [hfilt, Finset.card_singleton]
    rfl
  · intro u hu
    rw [bd_indOrb]
    have hfilt : O.filter (fun e => u ∈ e.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e heO hue
      obtain ⟨k, _, heq⟩ := (hmem_iff e).mp heO
      rw [heq, Sym2.mem_iff] at hue
      rcases hue with rfl | rfl
      · exact hu ((mem_pOrb σ v _).mpr ⟨(k : ℤ), by rw [zpow_natCast]⟩)
      · exact hu ((mem_pOrb σ v _).mpr ⟨((k + m : ℕ) : ℤ), by rw [zpow_natCast]⟩)
    rw [hfilt, Finset.card_empty]
    rfl

/-- Edge-orbit between two distinct vertex orbits `C₁, C₂` of lengths `l₁, l₂`. -/
lemma cross_orb_props {n : ℕ} (σ : Equiv.Perm (Fin n)) {v₁ v₂ : Fin n}
    (hdisj : ¬ σ.SameCycle v₁ v₂) :
    let hne : v₁ ≠ v₂ := fun h => hdisj (h ▸ Equiv.Perm.SameCycle.refl σ v₁)
    let e0 : E n := ⟨s(v₁, v₂), by simpa using hne⟩
    let O := pOrb (permE σ) e0
    let l₁ := Function.minimalPeriod σ v₁
    let l₂ := Function.minimalPeriod σ v₂
    O.card = Nat.lcm l₁ l₂ ∧
    (∀ u ∈ pOrb σ v₁, bd (indOrb O) u = ((l₂ / Nat.gcd l₁ l₂ : ℕ) : ZMod 2)) ∧
    (∀ u ∈ pOrb σ v₂, bd (indOrb O) u = ((l₁ / Nat.gcd l₁ l₂ : ℕ) : ZMod 2)) ∧
    (∀ u, u ∉ pOrb σ v₁ → u ∉ pOrb σ v₂ → bd (indOrb O) u = 0) := by
  intro hne e0 O l₁ l₂
  have hl1 : 0 < l₁ := minimalPeriod_pos_perm σ v₁
  have hl2 : 0 < l₂ := minimalPeriod_pos_perm σ v₂
  have hmp_e : Function.minimalPeriod (permE σ) e0 = Nat.lcm l₁ l₂ := by
    apply Nat.dvd_antisymm
    · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, Function.IsFixedPt,
          ← pow_apply_eq_iterate]
      apply Subtype.ext
      rw [permE_pow_apply]
      have h1 : (σ ^ Nat.lcm l₁ l₂) v₁ = v₁ := by
        rw [pow_apply_eq_iterate]
        exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (Nat.dvd_lcm_left l₁ l₂)
      have h2 : (σ ^ Nat.lcm l₁ l₂) v₂ = v₂ := by
        rw [pow_apply_eq_iterate]
        exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (Nat.dvd_lcm_right l₁ l₂)
      simp [e0, h1, h2]
    · apply Nat.lcm_dvd
      · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, Function.IsFixedPt,
            ← pow_apply_eq_iterate]
        have hfix : (permE σ ^ Function.minimalPeriod (permE σ) e0) e0 = e0 := by
          rw [pow_apply_eq_iterate]; exact Function.iterate_minimalPeriod
        have hval := congrArg Subtype.val hfix
        rw [permE_pow_apply] at hval
        simp only [e0, Sym2.map_mk] at hval
        rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · exact (hdisj ⟨(Function.minimalPeriod (permE σ) e0 : ℤ), by rw [zpow_natCast]; exact h1⟩).elim
      · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, Function.IsFixedPt,
            ← pow_apply_eq_iterate]
        have hfix : (permE σ ^ Function.minimalPeriod (permE σ) e0) e0 = e0 := by
          rw [pow_apply_eq_iterate]; exact Function.iterate_minimalPeriod
        have hval := congrArg Subtype.val hfix
        rw [permE_pow_apply] at hval
        simp only [e0, Sym2.map_mk] at hval
        rcases Sym2.eq_iff.mp hval with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact (hdisj ⟨(Function.minimalPeriod (permE σ) e0 : ℤ), by rw [zpow_natCast]; exact h1⟩).elim
  have hcard : O.card = Nat.lcm l₁ l₂ := by rw [card_pOrb, hmp_e]
  have hO_eq : O = (range (Nat.lcm l₁ l₂)).image (fun k => (permE σ ^ k) e0) := by
    dsimp only [O]
    rw [pOrb_eq_range_image, hmp_e]
  -- Count edges in `O` incident to `v₁` `(σ^k) v₁ = v₁` iff `l₁ ∣ k`, count is `lcm l₁ l₂ / l₁ = l₂ / gcd l₁ l₂`.
  have hdeg1 : (O.filter (fun e => v₁ ∈ e.1)).card = l₂ / Nat.gcd l₁ l₂ := by
    have hinj : Set.InjOn (fun k => (permE σ ^ k) e0) (range (Nat.lcm l₁ l₂)) := by
      intro a ha b hb hab
      simp only [mem_coe, mem_range] at ha hb
      have hlin : ∀ u w, u < Nat.lcm l₁ l₂ → w < Nat.lcm l₁ l₂ → u ≤ w →
          (permE σ ^ u) e0 = (permE σ ^ w) e0 → u = w := by
        intro u w hu hw huw he
        by_contra hne'
        have hper : Function.IsPeriodicPt (permE σ) (w - u) e0 := by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate]
          exact (permE σ ^ u).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add, show u + (w - u) = w by omega, he])
        have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
        rw [hmp_e] at hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      rcases le_total a b with h | h
      · exact hlin a b ha hb h hab
      · exact (hlin b a hb ha h hab.symm).symm
    have hfilt : O.filter (fun e => v₁ ∈ e.1) =
        ((range (Nat.lcm l₁ l₂)).filter (fun k => l₁ ∣ k)).image (fun k => (permE σ ^ k) e0) := by
      ext e
      simp only [mem_filter, mem_image, hO_eq]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hv1⟩
        refine ⟨k, ⟨hk, ?_⟩, rfl⟩
        rw [permE_pow_apply] at hv1
        simp only [e0, Sym2.map_mk, Sym2.mem_iff] at hv1
        rcases hv1 with h1 | h1
        · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt,
              Function.IsFixedPt, ← pow_apply_eq_iterate]
          exact h1.symm
        · exact (hdisj ⟨-(k : ℤ), by
            have := congrArg (σ ^ (-(k : ℤ))) h1.symm
            simpa [zpow_neg, zpow_natCast] using this.symm⟩).elim
      · rintro ⟨k, ⟨hk, hkd⟩, rfl⟩
        refine ⟨⟨k, hk, rfl⟩, ?_⟩
        rw [permE_pow_apply]
        simp only [e0, Sym2.map_mk, Sym2.mem_iff]
        left
        have hfix : (σ ^ k) v₁ = v₁ := by
          rw [pow_apply_eq_iterate]; exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hkd
        exact hfix.symm
    rw [hfilt, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    have hdiv : ((range (Nat.lcm l₁ l₂)).filter (fun k => l₁ ∣ k)).card = Nat.lcm l₁ l₂ / l₁ := by
      have hsub : (range (Nat.lcm l₁ l₂)).filter (fun k => l₁ ∣ k) =
          (range (Nat.lcm l₁ l₂ / l₁)).image (fun q => q * l₁) := by
        ext k
        simp only [mem_filter, mem_range, mem_image]
        constructor
        · rintro ⟨hk, ⟨q, rfl⟩⟩
          exact ⟨q, (Nat.lt_div_iff_mul_lt' (Nat.dvd_lcm_left l₁ l₂) q).mpr (by linarith), by ring⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨by have := (Nat.lt_div_iff_mul_lt' (Nat.dvd_lcm_left l₁ l₂) q).mp hq; linarith, ⟨q, by ring⟩⟩
      rw [hsub, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hl1 h),
          Finset.card_range]
    rw [hdiv]
    have hg : 0 < Nat.gcd l₁ l₂ := Nat.gcd_pos_of_pos_left l₂ hl1
    have hgl := Nat.gcd_mul_lcm l₁ l₂
    apply Nat.eq_of_mul_eq_mul_left hl1
    rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left l₁ l₂)]
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [hgl]
    have : Nat.gcd l₁ l₂ * (l₁ * (l₂ / Nat.gcd l₁ l₂)) = l₁ * (Nat.gcd l₁ l₂ * (l₂ / Nat.gcd l₁ l₂)) := by ring
    rw [this, Nat.mul_div_cancel' (Nat.gcd_dvd_right l₁ l₂)]
  -- Symmetrically for `v₂`
  have hdeg2 : (O.filter (fun e => v₂ ∈ e.1)).card = l₁ / Nat.gcd l₁ l₂ := by
    have hinj : Set.InjOn (fun k => (permE σ ^ k) e0) (range (Nat.lcm l₁ l₂)) := by
      intro a ha b hb hab
      simp only [mem_coe, mem_range] at ha hb
      have hlin : ∀ u w, u < Nat.lcm l₁ l₂ → w < Nat.lcm l₁ l₂ → u ≤ w →
          (permE σ ^ u) e0 = (permE σ ^ w) e0 → u = w := by
        intro u w hu hw huw he
        by_contra hne'
        have hper : Function.IsPeriodicPt (permE σ) (w - u) e0 := by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate]
          exact (permE σ ^ u).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add, show u + (w - u) = w by omega, he])
        have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
        rw [hmp_e] at hdvd
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      rcases le_total a b with h | h
      · exact hlin a b ha hb h hab
      · exact (hlin b a hb ha h hab.symm).symm
    have hfilt : O.filter (fun e => v₂ ∈ e.1) =
        ((range (Nat.lcm l₁ l₂)).filter (fun k => l₂ ∣ k)).image (fun k => (permE σ ^ k) e0) := by
      ext e
      simp only [mem_filter, mem_image, hO_eq]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hv2⟩
        refine ⟨k, ⟨hk, ?_⟩, rfl⟩
        rw [permE_pow_apply] at hv2
        simp only [e0, Sym2.map_mk, Sym2.mem_iff] at hv2
        rcases hv2 with h1 | h1
        · exact (hdisj ⟨(k : ℤ), by rw [zpow_natCast]; exact h1.symm⟩).elim
        · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt,
              Function.IsFixedPt, ← pow_apply_eq_iterate]
          exact h1.symm
      · rintro ⟨k, ⟨hk, hkd⟩, rfl⟩
        refine ⟨⟨k, hk, rfl⟩, ?_⟩
        rw [permE_pow_apply]
        simp only [e0, Sym2.map_mk, Sym2.mem_iff]
        right
        have hfix : (σ ^ k) v₂ = v₂ := by
          rw [pow_apply_eq_iterate]; exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hkd
        exact hfix.symm
    rw [hfilt, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    have hdiv : ((range (Nat.lcm l₁ l₂)).filter (fun k => l₂ ∣ k)).card = Nat.lcm l₁ l₂ / l₂ := by
      have hsub : (range (Nat.lcm l₁ l₂)).filter (fun k => l₂ ∣ k) =
          (range (Nat.lcm l₁ l₂ / l₂)).image (fun q => q * l₂) := by
        ext k
        simp only [mem_filter, mem_range, mem_image]
        constructor
        · rintro ⟨hk, ⟨q, rfl⟩⟩
          exact ⟨q, (Nat.lt_div_iff_mul_lt' (Nat.dvd_lcm_right l₁ l₂) q).mpr (by linarith), by ring⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨by have := (Nat.lt_div_iff_mul_lt' (Nat.dvd_lcm_right l₁ l₂) q).mp hq; linarith, ⟨q, by ring⟩⟩
      rw [hsub, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hl2 h),
          Finset.card_range]
    rw [hdiv]
    have hg : 0 < Nat.gcd l₁ l₂ := Nat.gcd_pos_of_pos_left l₂ hl1
    have hgl := Nat.gcd_mul_lcm l₁ l₂
    apply Nat.eq_of_mul_eq_mul_left hl2
    rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right l₁ l₂)]
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [hgl]
    have : Nat.gcd l₁ l₂ * (l₂ * (l₁ / Nat.gcd l₁ l₂)) = l₂ * (Nat.gcd l₁ l₂ * (l₁ / Nat.gcd l₁ l₂)) := by ring
    rw [this, Nat.mul_div_cancel' (Nat.gcd_dvd_left l₁ l₂), mul_comm]
  refine ⟨hcard, ?_, ?_, ?_⟩
  · intro u hu
    rw [bd_const_on_vOrb σ (indOrb_mem_Vfix σ (mem_image_of_mem _ (mem_univ e0))) ((mem_pOrb σ v₁ u).mp hu).symm,
        bd_indOrb, hdeg1]
  · intro u hu
    rw [bd_const_on_vOrb σ (indOrb_mem_Vfix σ (mem_image_of_mem _ (mem_univ e0))) ((mem_pOrb σ v₂ u).mp hu).symm,
        bd_indOrb, hdeg2]
  · intro u hu1 hu2
    rw [bd_indOrb]
    have hfilt : O.filter (fun e => u ∈ e.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e heO hue
      rw [hO_eq, mem_image] at heO
      obtain ⟨k, _, rfl⟩ := heO
      rw [permE_pow_apply] at hue
      simp only [e0, Sym2.map_mk, Sym2.mem_iff] at hue
      rcases hue with rfl | rfl
      · exact hu1 ((mem_pOrb σ v₁ _).mpr ⟨(k : ℤ), by rw [zpow_natCast]⟩)
      · exact hu2 ((mem_pOrb σ v₂ _).mpr ⟨(k : ℤ), by rw [zpow_natCast]⟩)
    rw [hfilt, Finset.card_empty]
    rfl

/-- Non-diagonal edge-orbit inside a single cycle `C` of length `l` has size `l`,
degree `0` (mod 2) on `C`, and degree `0` outside `C`. -/
lemma nonDiag_orb_props {n : ℕ} (σ : Equiv.Perm (Fin n)) {v : Fin n} {d : ℕ}
    (hd0 : 0 < d) (hdlt : d < Function.minimalPeriod σ v)
    (hnd : 2 * d ≠ Function.minimalPeriod σ v) :
    let hne : v ≠ (σ ^ d) v := by
      intro heq
      have hper : Function.IsPeriodicPt σ d v := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate]; exact heq.symm
      have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
      have := Nat.le_of_dvd hd0 hdvd
      omega
    let e0 : E n := ⟨s(v, (σ ^ d) v), by simpa using hne⟩
    let O := pOrb (permE σ) e0
    O.card = Function.minimalPeriod σ v ∧ ∀ u : Fin n, bd (indOrb O) u = 0 := by
  intro hne e0 O
  set l := Function.minimalPeriod σ v
  have hl : 0 < l := minimalPeriod_pos_perm σ v
  have hinj : ∀ x y, x < l → y < l → (σ ^ x) v = (σ ^ y) v → x = y := by
    intro x y hx hy heq
    have hlin : ∀ u w, u < l → w < l → u ≤ w → (σ ^ u) v = (σ ^ w) v → u = w := by
      intro u w hu hw huw he
      by_contra hne'
      have hper : Function.IsPeriodicPt σ (w - u) v := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate]
        exact (σ ^ u).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add, show u + (w - u) = w by omega, he])
      have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    rcases le_total x y with h | h
    · exact hlin x y hx hy h heq
    · exact (hlin y x hy hx h heq.symm).symm
  have hmp_e : Function.minimalPeriod (permE σ) e0 = l := by
    apply Nat.dvd_antisymm
    · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, Function.IsFixedPt,
          ← pow_apply_eq_iterate]
      apply Subtype.ext
      rw [permE_pow_apply]
      have hl_fix : (σ ^ l) v = v := by rw [pow_apply_eq_iterate]; exact Function.iterate_minimalPeriod
      have hl_fix2 : (σ ^ l) ((σ ^ d) v) = (σ ^ d) v := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hl_fix]
      simp [e0, hl_fix, hl_fix2]
    · set m := Function.minimalPeriod (permE σ) e0
      have hfix : (permE σ ^ m) e0 = e0 := by
        rw [pow_apply_eq_iterate]; exact Function.iterate_minimalPeriod
      have hval := congrArg Subtype.val hfix
      rw [permE_pow_apply] at hval
      simp only [e0, Sym2.map_mk, ← Equiv.Perm.mul_apply, ← pow_add] at hval
      rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, h2⟩
      · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt,
            Function.IsFixedPt, ← pow_apply_eq_iterate]
        exact h1
      · -- `(σ^m) v = (σ^d) v` and `(σ^(m+d)) v = v`, so `l ∣ 2*d` since `m ≡ d (mod l)` and `m + d ≡ 0 (mod l)`!
        have h1' : (σ ^ (m % l)) v = (σ ^ d) v := by
          have hdiv : m = l * (m / l) + m % l := (Nat.div_add_mod m l).symm
          have hl_fix : ∀ q, (σ ^ (l * q)) v = v := by
            intro q; induction q with
            | zero => simp
            | succ q ih =>
              rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply,
                  show (σ ^ l) v = v from by rw [pow_apply_eq_iterate]; exact Function.iterate_minimalPeriod, ih]
          rw [hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hl_fix] at h1
          exact h1
        have hmd : m % l = d := hinj (m % l) d (Nat.mod_lt m hl) hdlt h1'
        have h2d : (σ ^ (2 * d)) v = v := by
          have hdiv : m = l * (m / l) + d := by rw [← hmd]; exact (Nat.div_add_mod m l).symm
          have hl_fix : ∀ q, (σ ^ (l * q)) v = v := by
            intro q; induction q with
            | zero => simp
            | succ q ih =>
              rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply,
                  show (σ ^ l) v = v from by rw [pow_apply_eq_iterate]; exact Function.iterate_minimalPeriod, ih]
          have : m + d = (2 * d) + l * (m / l) := by omega
          rw [this, pow_add, Equiv.Perm.mul_apply, hl_fix] at h2
          exact h2
        have hdvd2d : l ∣ 2 * d := by
          rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt,
              Function.IsFixedPt, ← pow_apply_eq_iterate]
          exact h2d
        obtain ⟨q, hq⟩ := hdvd2d
        have hlt_l : d < l := hdlt
        have hq1 : q = 1 := by nlinarith
        have h2dl : 2 * d = l := by rw [hq, hq1, mul_one]
        exact (hnd h2dl).elim
  have hcard : O.card = l := by rw [card_pOrb, hmp_e]
  have hO_eq : O = (range l).image (fun k => (permE σ ^ k) e0) := by
    dsimp only [O]
    rw [pOrb_eq_range_image, hmp_e]
  refine ⟨hcard, fun u => ?_⟩
  by_cases hu : u ∈ pOrb σ v
  · rw [bd_const_on_vOrb σ (indOrb_mem_Vfix σ (mem_image_of_mem _ (mem_univ e0))) ((mem_pOrb σ v u).mp hu).symm]
    rw [bd_indOrb]
    -- Exactly 2 edges in `O` contain `v` `k = 0` (`{v, σ^d v}`) and `k = l - d` (`{σ^(l-d) v, v}`).
    have hfilt : O.filter (fun e => v ∈ e.1) = {e0, (permE σ ^ (l - d)) e0} := by
      ext e
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨heO, hve⟩
        rw [hO_eq, mem_image] at heO
        obtain ⟨k, hk, rfl⟩ := heO
        have hkl := mem_range.mp hk
        rw [permE_pow_apply] at hve
        simp only [e0, Sym2.map_mk, ← Equiv.Perm.mul_apply, ← pow_add, Sym2.mem_iff] at hve
        rcases hve with h1 | h1
        · have hk0 : k = 0 := hinj k 0 hkl hl (by simpa using h1.symm)
          subst hk0; left; simp
        · have hkd : (k + d) % l = 0 := by
            have hdiv : k + d = l * ((k + d) / l) + (k + d) % l := (Nat.div_add_mod (k + d) l).symm
            have hl_fix : ∀ q, (σ ^ (l * q)) v = v := by
              intro q; induction q with
              | zero => simp
              | succ q ih =>
                rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply,
                    show (σ ^ l) v = v from by rw [pow_apply_eq_iterate]; exact Function.iterate_minimalPeriod, ih]
            have hmod : (σ ^ ((k + d) % l)) v = v := by
              rw [hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hl_fix] at h1
              exact h1.symm
            exact hinj ((k + d) % l) 0 (Nat.mod_lt _ hl) hl (by simpa using hmod)
          have hkeq : k = l - d := by
            have hlt_l : d < l := hdlt
            have : k + d = l := by
              have hlt2 : k + d < 2 * l := by omega
              have hdvd : l ∣ k + d := Nat.dvd_of_mod_eq_zero hkd
              obtain ⟨q, hq⟩ := hdvd
              have hq1 : q = 1 := by nlinarith
              rw [hq, hq1, mul_one]
            omega
          subst hkeq; right; rfl
      · rintro (rfl | rfl)
        · exact ⟨self_mem_pOrb _ e0, by simp [e0]⟩
        · refine ⟨(mem_pOrb _ _ _).mpr ⟨((l - d : ℕ) : ℤ), by rw [zpow_natCast]⟩, ?_⟩
          rw [permE_pow_apply]
          simp only [e0, Sym2.map_mk, ← Equiv.Perm.mul_apply, ← pow_add, Sym2.mem_iff]
          right
          rw [show l - d + d = l by omega, pow_apply_eq_iterate]
          exact Function.iterate_minimalPeriod.symm
    have hne2 : e0 ≠ (permE σ ^ (l - d)) e0 := by
      intro heq
      have hval := congrArg Subtype.val heq
      rw [permE_pow_apply] at hval
      simp only [e0, Sym2.map_mk, ← Equiv.Perm.mul_apply, ← pow_add] at hval
      rw [show l - d + d = l by omega, show (σ ^ l) v = v from by rw [pow_apply_eq_iterate]; exact Function.iterate_minimalPeriod] at hval
      rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨_, h2⟩
      · have := hinj 0 (l - d) hl (by omega) (by simpa using h1)
        omega
      · have := hinj d (l - d) hdlt (by omega) h2
        omega
    rw [hfilt, Finset.card_pair hne2]
    decide
  · rw [bd_indOrb]
    have hfilt : O.filter (fun e => u ∈ e.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e heO hue
      rw [hO_eq, mem_image] at heO
      obtain ⟨k, _, rfl⟩ := heO
      rw [permE_pow_apply] at hue
      simp only [e0, Sym2.map_mk, ← Equiv.Perm.mul_apply, ← pow_add, Sym2.mem_iff] at hue
      rcases hue with rfl | rfl
      · exact hu ((mem_pOrb σ v _).mpr ⟨(k : ℤ), by rw [zpow_natCast]⟩)
      · exact hu ((mem_pOrb σ v _).mpr ⟨((k + d : ℕ) : ℤ), by rw [zpow_natCast]⟩)
    rw [hfilt, Finset.card_empty]
    rfl

/-- Cardinality of `Wfix σ`: `I1Part p ≤ I2Part p` and `(Wfix σ).card = 2 ^ (I2Part p - I1Part p)`. -/
lemma card_Wfix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    I1Part (partOfPerm σ) ≤ I2Part (partOfPerm σ) ∧
      (Wfix σ).card = 2 ^ (I2Part (partOfPerm σ) - I1Part (partOfPerm σ)) := by
  classical
  -- Representative of each vertex orbit `C ∈ pOrbs σ`.
  have hneC : ∀ C : pOrbs σ, C.1.Nonempty := fun C => by
    obtain ⟨v, _, hv⟩ := mem_image.mp C.2
    rw [← hv]; exact ⟨v, self_mem_pOrb σ v⟩
  let rep : pOrbs σ → Fin n := fun C => Classical.choose (hneC C)
  have hrep_mem : ∀ C : pOrbs σ, rep C ∈ C.1 := fun C => Classical.choose_spec (hneC C)
  -- Orbit boundary map `bdOrb  V n → (pOrbs σ → ZMod 2)`.
  let bdOrb : V n → (pOrbs σ → ZMod 2) := fun x C => bd x (rep C)
  have hbdOrb_add : ∀ x y, bdOrb (x + y) = bdOrb x + bdOrb y := fun x y => by
    funext C; simp [bdOrb, bd_add]
  have hbdOrb_zero : bdOrb 0 = 0 := by funext C; simp [bdOrb, bd_zero]
  -- Target hyperplane `H` of functions `f  pOrbs σ → ZMod 2` with `∑_{C odd} f C = 0`.
  let H : Finset (pOrbs σ → ZMod 2) :=
    univ.filter (fun f => ∑ C : pOrbs σ, (if Odd C.1.card then f C else 0) = 0)
  -- `bdOrb` maps `Vfix σ` onto `H`.
  have him_sub : ∀ x ∈ Vfix σ, bdOrb x ∈ H := by
    intro x hx
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hsum0 := sum_bd_eq_zero x
    have hpart : ∑ v : Fin n, bd x v = ∑ C ∈ pOrbs σ, ∑ v ∈ C, bd x v := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext v; simp only [mem_univ, mem_biUnion, true_iff]
        exact ⟨pOrb σ v, mem_image_of_mem _ (mem_univ v), self_mem_pOrb σ v⟩
      · intro C1 hC1 C2 hC2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨a1, _, rfl⟩ := mem_image.mp hC1
        obtain ⟨a2, _, rfl⟩ := mem_image.mp hC2
        exact hne ((pOrb_eq_of_mem σ hv1).symm.trans (pOrb_eq_of_mem σ hv2))
    rw [hpart, ← Finset.sum_coe_sort (pOrbs σ)] at hsum0
    have hterm : ∀ C : pOrbs σ, ∑ v ∈ C.1, bd x v = if Odd C.1.card then bdOrb x C else 0 := by
      intro C
      have hconst : ∀ v ∈ C.1, bd x v = bdOrb x C := by
        intro v hv
        obtain ⟨a, _, ha⟩ := mem_image.mp C.2
        have hsc : σ.SameCycle v (rep C) := by
          have hv' : v ∈ pOrb σ a := ha ▸ hv
          have hr' : rep C ∈ pOrb σ a := ha ▸ hrep_mem C
          exact ((mem_pOrb σ a v).mp hv').symm.trans ((mem_pOrb σ a (rep C)).mp hr')
        exact bd_const_on_vOrb σ hx hsc
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      split_ifs with hodd
      · obtain ⟨k, hk⟩ := hodd
        rw [hk]; push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2]; ring
      · rw [Nat.not_odd_iff_even] at hodd
        obtain ⟨k, hk⟩ := hodd
        rw [hk]; push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl
        have : (k : ZMod 2) + (k : ZMod 2) = 0 := two_add _
        rw [this, zero_mul]
    simp_rw [hterm] at hsum0
    exact hsum0
  -- Generators of `H` are in `bdOrb '' Vfix σ`.
  have hgen_even : ∀ C : pOrbs σ, ¬ Odd C.1.card →
      ∃ x ∈ Vfix σ, bdOrb x = Pi.single C 1 := by
    intro C hne
    rw [Nat.not_odd_iff_even] at hne
    obtain ⟨m, hm⟩ := hne
    have hm_pos : 0 < m := by
      have : 0 < C.1.card := Finset.Nonempty.card_pos (hneC C)
      omega
    obtain ⟨a, _, ha⟩ := mem_image.mp C.2
    have hCeq : C.1 = pOrb σ (rep C) := by
      have := hrep_mem C; rw [← ha] at this ⊢; exact (pOrb_eq_of_mem σ this).symm
    have hmp : Function.minimalPeriod σ (rep C) = 2 * m := by
      rw [← card_pOrb, ← hCeq]; omega
    have hvne : rep C ≠ (σ ^ m) (rep C) := by
      intro heq
      have hper : Function.IsPeriodicPt σ m (rep C) := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate]; exact heq.symm
      have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
      have := Nat.le_of_dvd hm_pos hdvd
      omega
    let e0 : E n := ⟨s(rep C, (σ ^ m) (rep C)), by simpa using hvne⟩
    let O := pOrb (permE σ) e0
    have hdiag := diag_orb_props σ hm_pos hmp
    refine ⟨indOrb O, indOrb_mem_Vfix σ (mem_image_of_mem _ (mem_univ e0)), ?_⟩
    funext C'
    dsimp only [bdOrb]
    by_cases hCC : C' = C
    · rw [hCC]
      simp only [Pi.single_eq_same]
      exact hdiag.2.1 (rep C) (hCeq ▸ hrep_mem C)
    · simp only [Pi.single_eq_of_ne hCC]
      apply hdiag.2.2 (rep C')
      intro hmem
      rw [← hCeq] at hmem
      obtain ⟨a', _, ha'⟩ := mem_image.mp C'.2
      have h1 : pOrb σ (rep C') = C.1 := by rw [← ha] at hmem ⊢; exact pOrb_eq_of_mem σ hmem
      have h2 : pOrb σ (rep C') = C'.1 := by
        have := hrep_mem C'; rw [← ha'] at this ⊢; exact pOrb_eq_of_mem σ this
      exact hCC (Subtype.ext (h2.symm.trans h1))
  have hgen_odd_pair : ∀ C₁ C₂ : pOrbs σ, Odd C₁.1.card → Odd C₂.1.card → C₁ ≠ C₂ →
      ∃ x ∈ Vfix σ, bdOrb x = Pi.single C₁ 1 + Pi.single C₂ 1 := by
    intro C₁ C₂ hodd1 hodd2 hne
    have hC1 : C₁.1 = pOrb σ (rep C₁) := by
      obtain ⟨a, _, ha⟩ := mem_image.mp C₁.2
      have := hrep_mem C₁; rw [← ha] at this ⊢; exact (pOrb_eq_of_mem σ this).symm
    have hC2 : C₂.1 = pOrb σ (rep C₂) := by
      obtain ⟨a, _, ha⟩ := mem_image.mp C₂.2
      have := hrep_mem C₂; rw [← ha] at this ⊢; exact (pOrb_eq_of_mem σ this).symm
    have hdisj : ¬ σ.SameCycle (rep C₁) (rep C₂) := by
      intro hsc
      have h1 : pOrb σ (rep C₂) = pOrb σ (rep C₁) :=
        pOrb_eq_of_mem σ ((mem_pOrb σ (rep C₁) (rep C₂)).mpr hsc)
      exact hne (Subtype.ext (hC1.trans (h1.symm.trans hC2.symm)))
    have hcross := cross_orb_props σ hdisj
    have hodd_div : ∀ a b : ℕ, Odd a → Odd b → ((a / Nat.gcd a b : ℕ) : ZMod 2) = 1 := by
      intro a b ha _
      have hdvd := Nat.gcd_dvd_left a b
      have hq_odd : Odd (a / Nat.gcd a b) := by
        have hmul := Nat.mul_div_cancel' hdvd
        rw [← hmul] at ha
        exact (Nat.odd_mul.mp ha).2
      obtain ⟨k, hk⟩ := hq_odd
      rw [hk]; push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2]; ring
    have hl1_odd : Odd (Function.minimalPeriod σ (rep C₁)) := by rw [← card_pOrb, ← hC1]; exact hodd1
    have hl2_odd : Odd (Function.minimalPeriod σ (rep C₂)) := by rw [← card_pOrb, ← hC2]; exact hodd2
    have hne12 : rep C₁ ≠ rep C₂ := fun h => hdisj (h ▸ Equiv.Perm.SameCycle.refl σ (rep C₁))
    let e0 : E n := ⟨s(rep C₁, rep C₂), by simpa using hne12⟩
    let O := pOrb (permE σ) e0
    refine ⟨indOrb O, indOrb_mem_Vfix σ (mem_image_of_mem _ (mem_univ e0)), ?_⟩
    funext C'
    dsimp only [bdOrb, Pi.add_apply]
    by_cases h1 : C' = C₁
    · rw [h1]
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
      rw [hcross.2.1 (rep C₁) (self_mem_pOrb σ _)]
      rw [Nat.gcd_comm]
      exact hodd_div _ _ hl2_odd hl1_odd
    · by_cases h2 : C' = C₂
      · rw [h2]
        rw [Pi.single_eq_of_ne hne.symm, Pi.single_eq_same, zero_add]
        rw [hcross.2.2.1 (rep C₂) (self_mem_pOrb σ _)]
        exact hodd_div _ _ hl1_odd hl2_odd
      · rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero]
        apply hcross.2.2.2 (rep C')
        · intro hm
          have hC' : C'.1 = pOrb σ (rep C') := by
            obtain ⟨a, _, ha⟩ := mem_image.mp C'.2
            have := hrep_mem C'; rw [← ha] at this ⊢; exact (pOrb_eq_of_mem σ this).symm
          exact h1 (Subtype.ext (hC'.trans ((pOrb_eq_of_mem σ hm).trans hC1.symm)))
        · intro hm
          have hC' : C'.1 = pOrb σ (rep C') := by
            obtain ⟨a, _, ha⟩ := mem_image.mp C'.2
            have := hrep_mem C'; rw [← ha] at this ⊢; exact (pOrb_eq_of_mem σ this).symm
          exact h2 (Subtype.ext (hC'.trans ((pOrb_eq_of_mem σ hm).trans hC2.symm)))
  -- Surjectivity onto `H`.
  have hsurj : ∀ f ∈ H, ∃ x ∈ Vfix σ, bdOrb x = f := by
    intro f hf
    have hsum_odd : ∑ C : pOrbs σ, (if Odd C.1.card then f C else 0) = 0 := (mem_filter.mp hf).2
    -- Split `f = f_even + f_odd`.
    -- `f_even` is a sum of `Pi.single C 1` for even `C` with `f C = 1`.
    have heven_part : ∃ x ∈ Vfix σ, ∀ C : pOrbs σ,
        bdOrb x C = if ¬ Odd C.1.card then f C else 0 := by
      have haux : ∀ s : Finset (pOrbs σ), (∀ C ∈ s, ¬ Odd C.1.card) →
          ∃ x ∈ Vfix σ, bdOrb x = ∑ C ∈ s, if f C = 1 then Pi.single C 1 else 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; exact ⟨0, zero_mem_Vfix σ, by simp [hbdOrb_zero]⟩
        | insert C s hCs ih =>
          intro hs
          obtain ⟨x1, hx1, hbd1⟩ := ih (fun C' hC' => hs C' (mem_insert_of_mem hC'))
          rw [Finset.sum_insert hCs]
          split_ifs with hfC
          · obtain ⟨x2, hx2, hbd2⟩ := hgen_even C (hs C (mem_insert_self C s))
            exact ⟨x2 + x1, add_mem_Vfix σ hx2 hx1, by rw [hbdOrb_add, hbd2, hbd1]⟩
          · exact ⟨x1, hx1, by rw [zero_add, hbd1]⟩
      obtain ⟨x, hx, hbd⟩ := haux (univ.filter (fun C : pOrbs σ => ¬ Odd C.1.card))
        (fun C hC => (mem_filter.mp hC).2)
      refine ⟨x, hx, fun C => ?_⟩
      rw [hbd, Finset.sum_apply]
      by_cases hodd : Odd C.1.card
      · rw [if_neg (not_not.mpr hodd)]
        apply Finset.sum_eq_zero
        intro C' hC'
        have hne : C ≠ C' := fun h => (mem_filter.mp hC').2 (h ▸ hodd)
        split_ifs <;> simp [hne]
      · rw [if_pos hodd]
        rw [Finset.sum_eq_single C]
        · split_ifs with hfC
          · simp [hfC]
          · simp [ne0_eq_one' (f C) hfC]
        · intro C' _ hne
          split_ifs <;> simp [Ne.symm hne]
        · intro hna; exact (hna (mem_filter.mpr ⟨mem_univ _, hodd⟩)).elim
    have hodd_part : ∃ x ∈ Vfix σ, ∀ C : pOrbs σ,
        bdOrb x C = if Odd C.1.card then f C else 0 := by
      by_cases hnone : ∀ C : pOrbs σ, ¬ Odd C.1.card
      · refine ⟨0, zero_mem_Vfix σ, fun C => ?_⟩
        simp [hbdOrb_zero, hnone C]
      · push Not at hnone
        obtain ⟨C0, hC0⟩ := hnone
        let S := univ.filter (fun C : pOrbs σ => Odd C.1.card ∧ C ≠ C0)
        have haux : ∀ s : Finset (pOrbs σ), (∀ C ∈ s, Odd C.1.card ∧ C ≠ C0) →
            ∃ x ∈ Vfix σ, bdOrb x = ∑ C ∈ s, if f C = 1 then (Pi.single C 1 + Pi.single C0 1) else 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; exact ⟨0, zero_mem_Vfix σ, by simp [hbdOrb_zero]⟩
          | insert C s hCs ih =>
            intro hs
            obtain ⟨x1, hx1, hbd1⟩ := ih (fun C' hC' => hs C' (mem_insert_of_mem hC'))
            rw [Finset.sum_insert hCs]
            split_ifs with hfC
            · obtain ⟨hoddC, hneC⟩ := hs C (mem_insert_self C s)
              obtain ⟨x2, hx2, hbd2⟩ := hgen_odd_pair C C0 hoddC hC0 hneC
              exact ⟨x2 + x1, add_mem_Vfix σ hx2 hx1, by rw [hbdOrb_add, hbd2, hbd1]⟩
            · exact ⟨x1, hx1, by rw [zero_add, hbd1]⟩
        obtain ⟨x, hx, hbd⟩ := haux S (fun C hC => (mem_filter.mp hC).2)
        refine ⟨x, hx, fun C => ?_⟩
        rw [hbd, Finset.sum_apply]
        by_cases hodd : Odd C.1.card
        · rw [if_pos hodd]
          by_cases hCC0 : C = C0
          · rw [hCC0]
            -- At `C0`, the sum equals `∑ C' ∈ S, f C' = f C0` (from `hsum_odd`).
            have h1 : ∑ C' ∈ S, (if f C' = 1 then (Pi.single C' (1 : ZMod 2) + Pi.single C0 (1 : ZMod 2) : pOrbs σ → ZMod 2) else 0) C0 =
                ∑ C' ∈ S, f C' := by
              apply Finset.sum_congr rfl
              intro C' hC'
              have hne := (mem_filter.mp hC').2.2
              split_ifs with hfC'
              · simp [Pi.single_eq_of_ne (Ne.symm hne), hfC']
              · simp [ne0_eq_one' (f C') hfC']
            rw [h1]
            have h2 : ∑ C' : pOrbs σ, (if Odd C'.1.card then f C' else 0) =
                f C0 + ∑ C' ∈ S, f C' := by
              rw [← Finset.sum_filter, show univ.filter (fun C' : pOrbs σ => Odd C'.1.card) = insert C0 S from by
                ext C'; simp only [S, mem_filter, mem_insert, mem_univ, true_and]
                constructor
                · intro h; by_cases hC : C' = C0; exact Or.inl hC; exact Or.inr ⟨h, hC⟩
                · rintro (rfl | ⟨h, _⟩); exact hC0; exact h]
              rw [Finset.sum_insert (by simp [S])]
            rw [h2] at hsum_odd
            have : f C0 + (f C0 + ∑ C' ∈ S, f C') = f C0 + 0 := by rw [hsum_odd]
            rw [← add_assoc, two_add, zero_add, add_zero] at this
            exact this
          · rw [Finset.sum_eq_single C]
            · split_ifs with hfC
              · simp [Pi.single_eq_of_ne hCC0, hfC]
              · simp [ne0_eq_one' (f C) hfC]
            · intro C' _ hne
              split_ifs <;> simp [Ne.symm hne, hCC0]
            · intro hna; exact (hna (mem_filter.mpr ⟨mem_univ _, hodd, hCC0⟩)).elim
        · rw [if_neg hodd]
          apply Finset.sum_eq_zero
          intro C' hC'
          have hne1 : C ≠ C' := fun h => hodd (h ▸ (mem_filter.mp hC').2.1)
          have hne2 : C ≠ C0 := fun h => hodd (h ▸ hC0)
          split_ifs <;> simp [hne1, hne2]
    obtain ⟨xe, hxe, hbde⟩ := heven_part
    obtain ⟨xo, hxo, hbdo⟩ := hodd_part
    refine ⟨xe + xo, add_mem_Vfix σ hxe hxo, ?_⟩
    funext C
    rw [hbdOrb_add, Pi.add_apply, hbde C, hbdo C]
    split_ifs <;> simp
  -- Every fiber of `bdOrb` over `H` has cardinality `(Wfix σ).card`.
  have hfib : ∀ f ∈ H, ((Vfix σ).filter (fun x => bdOrb x = f)).card = (Wfix σ).card := by
    intro f hf
    obtain ⟨x0, hx0, hbd0⟩ := hsurj f hf
    have heq : (Vfix σ).filter (fun x => bdOrb x = f) = (Wfix σ).image (fun w => w + x0) := by
      ext x
      simp only [mem_filter, mem_image, mem_Wfix]
      constructor
      · rintro ⟨hx, hbdx⟩
        refine ⟨x + x0, ⟨?_, (mem_Vfix σ _).mp (add_mem_Vfix σ hx hx0)⟩, by rw [add_assoc, vtwo, add_zero]⟩
        funext v
        have hC : pOrb σ v ∈ pOrbs σ := mem_image_of_mem _ (mem_univ v)
        have hsc : σ.SameCycle v (rep ⟨pOrb σ v, hC⟩) :=
          (mem_pOrb σ v _).mp (hrep_mem ⟨pOrb σ v, hC⟩)
        rw [bd_const_on_vOrb σ (add_mem_Vfix σ hx hx0) hsc]
        change bdOrb (x + x0) ⟨pOrb σ v, hC⟩ = 0
        rw [hbdOrb_add, Pi.add_apply, hbdx, hbd0, two_add]
      · rintro ⟨w, ⟨hbdw, hactw⟩, rfl⟩
        refine ⟨add_mem_Vfix σ ((mem_Vfix σ _).mpr hactw) hx0, ?_⟩
        rw [hbdOrb_add, hbd0]
        funext C
        simp [bdOrb, hbdw]
    rw [heq, Finset.card_image_of_injective _ (fun a b hab => by
      have := congrArg (· + x0) hab
      simpa [add_assoc, vtwo] using this)]
  have hmul : (Vfix σ).card = H.card * (Wfix σ).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := bdOrb) him_sub]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  -- Cardinality of `H` is `2 ^ I1Part (partOfPerm σ)`.
  have hHcard : H.card = 2 ^ I1Part (partOfPerm σ) := by
    unfold I1Part
    rw [← card_vOrbs_eq_sum_count σ, ← card_odd_vOrbs_eq_JPart σ]
    by_cases hJ : ((pOrbs σ).filter (fun C => Odd C.card)).card = 0
    · rw [if_pos hJ, Nat.sub_zero]
      have hHuniv : H = univ := by
        ext f
        simp only [H, mem_filter, mem_univ, true_and, iff_true]
        apply Finset.sum_eq_zero
        intro C _
        rw [if_neg]
        intro hodd
        have : C.1 ∈ (pOrbs σ).filter (fun C => Odd C.card) := mem_filter.mpr ⟨C.2, hodd⟩
        have hpos := Finset.card_pos.mpr ⟨C.1, this⟩
        omega
      rw [hHuniv, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, ZMod.card]
    · rw [if_neg hJ]
      have hne : ((pOrbs σ).filter (fun C => Odd C.card)).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hJ)
      obtain ⟨C0_val, hC0_mem⟩ := hne
      let C0 : pOrbs σ := ⟨C0_val, (mem_filter.mp hC0_mem).1⟩
      have hC0_odd : Odd C0.1.card := (mem_filter.mp hC0_mem).2
      -- Bijection between `({C  pOrbs σ // C ≠ C0} → ZMod 2)` and `H`.
      let extF : ({C : pOrbs σ // C ≠ C0} → ZMod 2) → (pOrbs σ → ZMod 2) := fun g C =>
        if h : C = C0 then
          ∑ C' : {C' : pOrbs σ // C' ≠ C0}, if Odd C'.1.1.card then g C' else 0
        else g ⟨C, h⟩
      have hH_eq : H = univ.image extF := by
        ext f
        simp only [mem_image, mem_univ, true_and, H, mem_filter]
        constructor
        · intro hf
          refine ⟨fun C => f C.1, ?_⟩
          funext C
          dsimp only [extF]
          split_ifs with hCC0
          · subst hCC0
            have hsplit : ∑ C' : pOrbs σ, (if Odd C'.1.card then f C' else 0) =
                f C0 + ∑ C' : {C' : pOrbs σ // C' ≠ C0}, if Odd C'.1.1.card then f C'.1 else 0 := by
              rw [← Finset.add_sum_erase _ _ (mem_univ C0), if_pos hC0_odd]
              congr 1
              exact Finset.sum_subtype (univ.erase C0) (p := fun x => x ≠ C0) (fun x => by simp)
                (fun C' => if Odd C'.1.card then f C' else 0)
            rw [hsplit] at hf
            have := congrArg (f C0 + ·) hf
            rw [← add_assoc, two_add, zero_add, add_zero] at this
            exact this
          · rfl
        · rintro ⟨g, rfl⟩
          rw [← Finset.add_sum_erase _ _ (mem_univ C0), if_pos hC0_odd]
          have h1 : extF g C0 = ∑ C' : {C' : pOrbs σ // C' ≠ C0}, if Odd C'.1.1.card then g C' else 0 := by
            simp [extF]
          have h2 : ∑ C' ∈ univ.erase C0, (if Odd C'.1.card then extF g C' else 0) =
              ∑ C' : {C' : pOrbs σ // C' ≠ C0}, if Odd C'.1.1.card then g C' else 0 := by
            rw [Finset.sum_subtype (univ.erase C0) (p := fun x => x ≠ C0) (fun x => by simp)
              (fun C' => if Odd C'.1.card then extF g C' else 0)]
            apply Finset.sum_congr rfl
            intro C' _
            have hne' : C'.1 ≠ C0 := C'.2
            simp [extF, hne']
          rw [h1, h2, two_add]
      have hinj : Function.Injective extF := by
        intro g1 g2 heq
        funext C
        have := congrFun heq C.1
        simpa [extF, C.2] using this
      rw [hH_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, ZMod.card]
      congr 1
      have hsub_card : Fintype.card {C : pOrbs σ // C ≠ C0} = (pOrbs σ).card - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
      exact hsub_card
  rw [card_Vfix, hHcard] at hmul
  have hle : I1Part (partOfPerm σ) ≤ I2Part (partOfPerm σ) := by
    by_contra! hgt
    have hpow : 2 ^ I2Part (partOfPerm σ) < 2 ^ I1Part (partOfPerm σ) :=
      Nat.pow_lt_pow_right (by omega) hgt
    have hWpos : 0 < (Wfix σ).card := Finset.card_pos.mpr ⟨0, zero_mem_Wfix σ⟩
    nlinarith
  refine ⟨hle, ?_⟩
  have h2pos : 0 < 2 ^ I1Part (partOfPerm σ) := pow_pos (by omega) _
  apply Nat.eq_of_mul_eq_mul_left h2pos
  rw [← hmul, ← pow_add, Nat.add_sub_cancel' hle]

end A263626Hadj


namespace A263626Hadj

open Finset A263626 OMA.S_oeis_a263626_c2

/-! #### Character sum on `Wfix σ` and `inM2` characterization -/

noncomputable def orbRep {n : ℕ} (σ : Equiv.Perm (Fin n)) (C : pOrbs σ) : Fin n :=
  Classical.choose (show C.1.Nonempty from by
    obtain ⟨v, _, hv⟩ := mem_image.mp C.2
    rw [← hv]; exact ⟨v, self_mem_pOrb σ v⟩)

lemma orbRep_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (C : pOrbs σ) : orbRep σ C ∈ C.1 :=
  Classical.choose_spec (show C.1.Nonempty from by
    obtain ⟨v, _, hv⟩ := mem_image.mp C.2
    rw [← hv]; exact ⟨v, self_mem_pOrb σ v⟩)

lemma orb_eq_pOrb_rep {n : ℕ} (σ : Equiv.Perm (Fin n)) (C : pOrbs σ) :
    C.1 = pOrb σ (orbRep σ C) := by
  obtain ⟨v, _, hv⟩ := mem_image.mp C.2
  have hm := orbRep_mem σ C
  rw [← hv] at hm ⊢
  exact (pOrb_eq_of_mem σ hm).symm

lemma two_div_gcd_parity {a b : ℕ} (ha : Even a) (hb : Even b) :
    (a % 4 = 2 → b % 4 = 0 → ((b / Nat.gcd a b : ℕ) : ZMod 2) = 0) ∧
    (a % 4 = 2 → b % 4 = 2 → ((b / Nat.gcd a b : ℕ) : ZMod 2) = 1) := by
  constructor
  · intro ha2 hb0
    have ha_ne4 : ¬ 4 ∣ a := by omega
    have hg_ne4 : ¬ 4 ∣ Nat.gcd a b := fun h => ha_ne4 (h.trans (Nat.gcd_dvd_left a b))
    have hg2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (even_iff_two_dvd.mp ha) (even_iff_two_dvd.mp hb)
    have hb4 : 4 ∣ b := Nat.dvd_of_mod_eq_zero hb0
    have hq_even : 2 ∣ b / Nat.gcd a b := by
      obtain ⟨g, hg⟩ := hg2
      have hg_odd : Odd g := by
        rw [Nat.odd_iff]
        by_contra h0
        have : 2 ∣ g := by omega
        obtain ⟨t, rfl⟩ := this
        exact hg_ne4 ⟨t, by omega⟩
      have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
      rw [hg] at hmul
      obtain ⟨k, hk⟩ := hb4
      have h2 : g * (b / Nat.gcd a b) = 2 * k := by rw [hg]; linarith
      have hcop : Nat.Coprime g 2 := by
        rw [Nat.coprime_comm]
        obtain ⟨t, ht⟩ := hg_odd
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      exact hcop.symm.dvd_of_dvd_mul_left ⟨k, h2⟩
    obtain ⟨t, ht⟩ := hq_even
    rw [ht]; push_cast
    have : (2 : ZMod 2) = 0 := rfl
    rw [this, zero_mul]
  · intro ha2 hb2
    have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (even_iff_two_dvd.mp ha) (even_iff_two_dvd.mp hb)
    have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    obtain ⟨g, hg⟩ := h2g
    have hb_eq : 2 * (g * (b / Nat.gcd a b)) = b := by rw [← mul_assoc, ← hg]; exact hmul
    have hodd : Odd (g * (b / Nat.gcd a b)) := by rw [Nat.odd_iff]; omega
    have hq_odd : Odd (b / Nat.gcd a b) := (Nat.odd_mul.mp hodd).2
    obtain ⟨t, ht⟩ := hq_odd
    rw [ht]; push_cast
    have : (2 : ZMod 2) = 0 := rfl
    rw [this]; ring

lemma dot_indOrb_all_even {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hall_even : ∀ v : Fin n, Even (Function.minimalPeriod σ v))
    (O : Finset (E n)) (hO : O ∈ pOrbs (permE σ)) :
    dot (indOrb O) (J n) =
      ∑ C : pOrbs σ, if C.1.card % 4 = 2 then bd (indOrb O) (orbRep σ C) else 0 := by
  classical
  obtain ⟨e0, _, rfl⟩ := mem_image.mp hO
  obtain ⟨e0_val, he0_nd⟩ := e0
  induction e0_val using Sym2.ind with
  | h v₁ v₂ =>
    have hvne : v₁ ≠ v₂ := by simpa using he0_nd
    by_cases hsc : σ.SameCycle v₁ v₂
    · -- Intra-cycle orbit: `v₂ = (σ ^ d) v₁` for some `0 < d < l`.
      set l := Function.minimalPeriod σ v₁
      have hl_even : Even l := hall_even v₁
      have hl_pos : 0 < l := minimalPeriod_pos_perm σ v₁
      have hv2_mem : v₂ ∈ (range l).image (fun k => (σ ^ k) v₁) := by
        rw [← pOrb_eq_range_image, mem_pOrb]; exact hsc
      obtain ⟨d, hd_mem, hd_eq⟩ := mem_image.mp hv2_mem
      have hd_lt : d < l := mem_range.mp hd_mem
      have hd_pos : 0 < d := by
        by_contra! h0
        have : d = 0 := by omega
        subst this
        exact hvne (by simpa using hd_eq)
      by_cases hdiag : 2 * d = l
      · -- Diagonal orbit!
        have hdiag_p := diag_orb_props σ hd_pos hdiag.symm
        have he0_eq : (⟨s(v₁, v₂), he0_nd⟩ : E n) = ⟨s(v₁, (σ ^ d) v₁), by simpa [hd_eq] using he0_nd⟩ := by
          apply Subtype.ext; simp [hd_eq]
        rw [he0_eq]
        rw [dot_indOrb_J, hdiag_p.1]
        let C1 : pOrbs σ := ⟨pOrb σ v₁, mem_image_of_mem _ (mem_univ v₁)⟩
        rw [Finset.sum_eq_single C1]
        · have hC1_card : C1.1.card = 2 * d := by dsimp [C1]; rw [card_pOrb]; omega
          have hbd1 : bd (indOrb (pOrb (permE σ) ⟨s(v₁, (σ ^ d) v₁), _⟩)) (orbRep σ C1) = 1 :=
            hdiag_p.2.1 (orbRep σ C1) (orbRep_mem σ C1)
          rw [hC1_card, hbd1]
          by_cases hd_odd : d % 2 = 1
          · rw [if_pos (by omega)]
            have : Odd d := Nat.odd_iff.mpr hd_odd
            obtain ⟨t, ht⟩ := this
            rw [ht]; push_cast
            have : (2 : ZMod 2) = 0 := rfl
            rw [this]; ring
          · rw [if_neg (by omega)]
            have : 2 ∣ d := by omega
            obtain ⟨t, ht⟩ := this
            rw [ht]; push_cast
            have : (2 : ZMod 2) = 0 := rfl
            rw [this, zero_mul]
        · intro C _ hneC
          split_ifs
          · apply hdiag_p.2.2 (orbRep σ C)
            intro hmem
            have h1 : pOrb σ (orbRep σ C) = pOrb σ v₁ := pOrb_eq_of_mem σ hmem
            exact hneC (Subtype.ext ((orb_eq_pOrb_rep σ C).trans h1))
          · rfl
        · intro hna; exact (hna (mem_univ C1)).elim
      · -- Non-diagonal intra-cycle orbit!
        have hnd_p := nonDiag_orb_props σ hd_pos hd_lt hdiag
        have he0_eq : (⟨s(v₁, v₂), he0_nd⟩ : E n) = ⟨s(v₁, (σ ^ d) v₁), by simpa [hd_eq] using he0_nd⟩ := by
          apply Subtype.ext; simp [hd_eq]
        rw [he0_eq, dot_indOrb_J, hnd_p.1]
        have hl0 : (l : ZMod 2) = 0 := by
          obtain ⟨t, ht⟩ := hl_even
          rw [ht]; push_cast; exact two_add _
        rw [hl0]
        symm
        apply Finset.sum_eq_zero
        intro C _
        split_ifs
        · exact hnd_p.2 (orbRep σ C)
        · rfl
    · -- Cross-orbit between two distinct even cycles!
      have hcr := cross_orb_props σ hsc
      rw [dot_indOrb_J, hcr.1]
      set l₁ := Function.minimalPeriod σ v₁
      set l₂ := Function.minimalPeriod σ v₂
      have hl1_even : Even l₁ := hall_even v₁
      have hl2_even : Even l₂ := hall_even v₂
      have hlcm0 : (Nat.lcm l₁ l₂ : ZMod 2) = 0 := by
        have h2 : 2 ∣ Nat.lcm l₁ l₂ := (even_iff_two_dvd.mp hl1_even).trans (Nat.dvd_lcm_left l₁ l₂)
        obtain ⟨t, ht⟩ := h2
        rw [ht]; push_cast
        have : (2 : ZMod 2) = 0 := rfl
        rw [this, zero_mul]
      rw [hlcm0]
      let C1 : pOrbs σ := ⟨pOrb σ v₁, mem_image_of_mem _ (mem_univ v₁)⟩
      let C2 : pOrbs σ := ⟨pOrb σ v₂, mem_image_of_mem _ (mem_univ v₂)⟩
      have hC12 : C1 ≠ C2 := by
        intro heq
        have : v₂ ∈ pOrb σ v₁ := by
          have := self_mem_pOrb σ v₂
          change v₂ ∈ C2.1 at this
          rw [← heq] at this
          exact this
        exact hsc ((mem_pOrb σ v₁ v₂).mp this)
      have hsum_pair : ∑ C : pOrbs σ, (if C.1.card % 4 = 2 then bd (indOrb (pOrb (permE σ) ⟨s(v₁, v₂), he0_nd⟩)) (orbRep σ C) else 0) =
          (if C1.1.card % 4 = 2 then bd (indOrb (pOrb (permE σ) ⟨s(v₁, v₂), he0_nd⟩)) (orbRep σ C1) else 0) +
          (if C2.1.card % 4 = 2 then bd (indOrb (pOrb (permE σ) ⟨s(v₁, v₂), he0_nd⟩)) (orbRep σ C2) else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({C1, C2} : Finset (pOrbs σ)))]
        · rw [Finset.sum_pair hC12]
        · intro C _ hni
          simp only [mem_insert, mem_singleton, not_or] at hni
          split_ifs
          · apply hcr.2.2.2 (orbRep σ C)
            · intro hm; exact hni.1 (Subtype.ext ((orb_eq_pOrb_rep σ C).trans (pOrb_eq_of_mem σ hm)))
            · intro hm; exact hni.2 (Subtype.ext ((orb_eq_pOrb_rep σ C).trans (pOrb_eq_of_mem σ hm)))
          · rfl
      rw [hsum_pair]
      have hC1c : C1.1.card = l₁ := card_pOrb σ v₁
      have hC2c : C2.1.card = l₂ := card_pOrb σ v₂
      rw [hC1c, hC2c, hcr.2.1 (orbRep σ C1) (orbRep_mem σ C1),
          hcr.2.2.1 (orbRep σ C2) (orbRep_mem σ C2)]
      have hl1_mod : l₁ % 4 = 0 ∨ l₁ % 4 = 2 := by obtain ⟨t, ht⟩ := hl1_even; omega
      have hl2_mod : l₂ % 4 = 0 ∨ l₂ % 4 = 2 := by obtain ⟨t, ht⟩ := hl2_even; omega
      rcases hl1_mod with h1 | h1 <;> rcases hl2_mod with h2 | h2
      · simp [h1, h2]
      · simp only [h1, h2, reduceCtorEq, ↓reduceIte, zero_add]
        rw [Nat.gcd_comm]
        exact ((two_div_gcd_parity hl2_even hl1_even).1 h2 h1).symm
      · simp only [h1, h2, reduceCtorEq, ↓reduceIte, add_zero]
        exact ((two_div_gcd_parity hl1_even hl2_even).1 h1 h2).symm
      · simp only [h1, h2, ↓reduceIte]
        rw [(two_div_gcd_parity hl1_even hl2_even).2 h1 h2,
            Nat.gcd_comm, (two_div_gcd_parity hl2_even hl1_even).2 h2 h1]
        decide

lemma dot_indOrb_fixed_and_mod4 {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hmod4 : ∀ v : Fin n, Function.minimalPeriod σ v = 1 ∨ Function.minimalPeriod σ v % 4 = 0)
    (O : Finset (E n)) (hO : O ∈ pOrbs (permE σ)) :
    (∀ v₁ v₂ : Fin n, σ v₁ = v₁ → σ v₂ = v₂ → v₁ = v₂) → dot (indOrb O) (J n) = 0 := by
  classical
  intro huniq
  obtain ⟨e0, _, rfl⟩ := mem_image.mp hO
  obtain ⟨e0_val, he0_nd⟩ := e0
  induction e0_val using Sym2.ind with
  | h v₁ v₂ =>
    have hvne : v₁ ≠ v₂ := by simpa using he0_nd
    by_cases hsc : σ.SameCycle v₁ v₂
    · set l := Function.minimalPeriod σ v₁
      have hl4 : l % 4 = 0 := by
        rcases hmod4 v₁ with h1 | h4
        · have hfix : σ v₁ = v₁ := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
          have hfix2 : σ v₂ = v₂ := by
            have := minimalPeriod_sameCycle σ hsc
            exact Function.minimalPeriod_eq_one_iff_isFixedPt.mp (this.symm.trans h1)
          exact (hvne (huniq v₁ v₂ hfix hfix2)).elim
        · exact h4
      have hl_pos : 0 < l := minimalPeriod_pos_perm σ v₁
      have hv2_mem : v₂ ∈ (range l).image (fun k => (σ ^ k) v₁) := by
        rw [← pOrb_eq_range_image, mem_pOrb]; exact hsc
      obtain ⟨d, hd_mem, hd_eq⟩ := mem_image.mp hv2_mem
      have hd_lt : d < l := mem_range.mp hd_mem
      have hd_pos : 0 < d := by
        by_contra! h0
        have : d = 0 := by omega
        subst this
        exact hvne (by simpa using hd_eq)
      have he0_eq : (⟨s(v₁, v₂), he0_nd⟩ : E n) = ⟨s(v₁, (σ ^ d) v₁), by simpa [hd_eq] using he0_nd⟩ := by
        apply Subtype.ext; simp [hd_eq]
      rw [he0_eq, dot_indOrb_J]
      by_cases hdiag : 2 * d = l
      · rw [(diag_orb_props σ hd_pos hdiag.symm).1]
        have hd_even : 2 ∣ d := by omega
        obtain ⟨t, ht⟩ := hd_even
        rw [ht]; push_cast; have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_mul]
      · rw [(nonDiag_orb_props σ hd_pos hd_lt hdiag).1]
        change (l : ZMod 2) = 0
        have hl_even : 2 ∣ l := by omega
        obtain ⟨t, ht⟩ := hl_even
        rw [ht]; push_cast; have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_mul]
    · have hcr := cross_orb_props σ hsc
      rw [dot_indOrb_J, hcr.1]
      have h2 : 2 ∣ Nat.lcm (Function.minimalPeriod σ v₁) (Function.minimalPeriod σ v₂) := by
        rcases hmod4 v₁ with h1 | h4
        · rcases hmod4 v₂ with h2' | h4'
          · exact (hvne (huniq v₁ v₂ (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
              (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h2'))).elim
          · exact dvd_trans (⟨Function.minimalPeriod σ v₂ / 2, by omega⟩ : 2 ∣ _) (Nat.dvd_lcm_right _ _)
        · exact dvd_trans (⟨Function.minimalPeriod σ v₁ / 2, by omega⟩ : 2 ∣ _) (Nat.dvd_lcm_left _ _)
      obtain ⟨t, ht⟩ := h2
      rw [ht]; push_cast; have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_mul]

lemma dot_indOrb_two_fixed_and_mod4 {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hmod4 : ∀ v : Fin n, Function.minimalPeriod σ v = 1 ∨ Function.minimalPeriod σ v % 4 = 0)
    {u₁ u₂ : Fin n} (hu1 : σ u₁ = u₁) (_hu2 : σ u₂ = u₂) (_hune : u₁ ≠ u₂)
    (honly : ∀ v : Fin n, σ v = v → v = u₁ ∨ v = u₂)
    (O : Finset (E n)) (hO : O ∈ pOrbs (permE σ)) :
    dot (indOrb O) (J n) = bd (indOrb O) u₁ := by
  classical
  obtain ⟨e0, _, rfl⟩ := mem_image.mp hO
  obtain ⟨e0_val, he0_nd⟩ := e0
  induction e0_val using Sym2.ind with
  | h v₁ v₂ =>
    have hvne : v₁ ≠ v₂ := by simpa using he0_nd
    by_cases hsc : σ.SameCycle v₁ v₂
    · set l := Function.minimalPeriod σ v₁
      have hl4 : l % 4 = 0 := by
        rcases hmod4 v₁ with h1 | h4
        · have hfix : σ v₁ = v₁ := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
          have h1' : pOrb σ v₁ = {v₁} := by
            rw [pOrb_eq_range_image, h1]; simp
          have hv2 : v₂ ∈ pOrb σ v₁ := (mem_pOrb σ v₁ v₂).mpr hsc
          rw [h1', mem_singleton] at hv2
          exact (hvne hv2.symm).elim
        · exact h4
      have hl_pos : 0 < l := minimalPeriod_pos_perm σ v₁
      have hu1_not : u₁ ∉ pOrb σ v₁ := by
        intro hm
        have hmp1 := minimalPeriod_sameCycle σ ((mem_pOrb σ v₁ u₁).mp hm)
        have h1 : Function.minimalPeriod σ u₁ = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hu1
        omega
      have hv2_mem : v₂ ∈ (range l).image (fun k => (σ ^ k) v₁) := by
        rw [← pOrb_eq_range_image, mem_pOrb]; exact hsc
      obtain ⟨d, hd_mem, hd_eq⟩ := mem_image.mp hv2_mem
      have hd_lt : d < l := mem_range.mp hd_mem
      have hd_pos : 0 < d := by
        by_contra! h0
        have : d = 0 := by omega
        subst this
        exact hvne (by simpa using hd_eq)
      have he0_eq : (⟨s(v₁, v₂), he0_nd⟩ : E n) = ⟨s(v₁, (σ ^ d) v₁), by simpa [hd_eq] using he0_nd⟩ := by
        apply Subtype.ext; simp [hd_eq]
      rw [he0_eq, dot_indOrb_J]
      by_cases hdiag : 2 * d = l
      · have hp := diag_orb_props σ hd_pos hdiag.symm
        rw [hp.1, hp.2.2 u₁ hu1_not]
        have hd_even : 2 ∣ d := by omega
        obtain ⟨t, ht⟩ := hd_even
        rw [ht]; push_cast; have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_mul]
      · have hp := nonDiag_orb_props σ hd_pos hd_lt hdiag
        rw [hp.1, hp.2 u₁]
        change (l : ZMod 2) = 0
        have hl_even : 2 ∣ l := by omega
        obtain ⟨t, ht⟩ := hl_even
        rw [ht]; push_cast; have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_mul]
    · have hcr := cross_orb_props σ hsc
      rw [dot_indOrb_J, hcr.1]
      set l₁ := Function.minimalPeriod σ v₁
      set l₂ := Function.minimalPeriod σ v₂
      rcases hmod4 v₁ with h1 | h4 <;> rcases hmod4 v₂ with h2 | h4'
      · -- Both `v₁` and `v₂` are fixed points, so `{v₁, v₂} = {u₁, u₂}`!
        have hfix1 : σ v₁ = v₁ := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
        have hfix2 : σ v₂ = v₂ := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h2
        have h1_eq : l₁ = 1 := h1
        have h2_eq : l₂ = 1 := h2
        rw [h1_eq, h2_eq]
        rcases honly v₁ hfix1 with h1' | h1' <;> rcases honly v₂ hfix2 with h2' | h2'
        · exact (hvne (h1'.trans h2'.symm)).elim
        · rw [hcr.2.1 u₁ (h1' ▸ self_mem_pOrb σ v₁), h1_eq, h2_eq]; decide
        · rw [hcr.2.2.1 u₁ (h2' ▸ self_mem_pOrb σ v₂), h1_eq, h2_eq]; decide
        · exact (hvne (h1'.trans h2'.symm)).elim
      · -- `v₁` fixed, `l₂ % 4 = 0`.
        have hlcm0 : (Nat.lcm l₁ l₂ : ZMod 2) = 0 := by
          have : 2 ∣ Nat.lcm l₁ l₂ := dvd_trans (⟨l₂ / 2, by omega⟩ : 2 ∣ l₂) (Nat.dvd_lcm_right l₁ l₂)
          obtain ⟨t, ht⟩ := this
          rw [ht]; push_cast; have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_mul]
        rw [hlcm0]
        by_cases hu1v1 : u₁ ∈ pOrb σ v₁
        · have h1_eq : l₁ = 1 := h1
          rw [hcr.2.1 u₁ hu1v1, h1_eq, Nat.gcd_one_left, Nat.div_one]
          have : 2 ∣ l₂ := by omega
          obtain ⟨t, ht⟩ := this
          rw [ht]; push_cast; have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_mul]
        · have hu1v2 : u₁ ∉ pOrb σ v₂ := by
            intro hm
            have := minimalPeriod_sameCycle σ ((mem_pOrb σ v₂ u₁).mp hm)
            have : Function.minimalPeriod σ u₁ = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hu1
            omega
          rw [hcr.2.2.2 u₁ hu1v1 hu1v2]
      · -- `l₁ % 4 = 0`, `v₂` fixed.
        have hlcm0 : (Nat.lcm l₁ l₂ : ZMod 2) = 0 := by
          have : 2 ∣ Nat.lcm l₁ l₂ := dvd_trans (⟨l₁ / 2, by omega⟩ : 2 ∣ l₁) (Nat.dvd_lcm_left l₁ l₂)
          obtain ⟨t, ht⟩ := this
          rw [ht]; push_cast; have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_mul]
        rw [hlcm0]
        by_cases hu1v2 : u₁ ∈ pOrb σ v₂
        · have h2_eq : l₂ = 1 := h2
          rw [hcr.2.2.1 u₁ hu1v2, h2_eq, Nat.gcd_one_right, Nat.div_one]
          have : 2 ∣ l₁ := by omega
          obtain ⟨t, ht⟩ := this
          rw [ht]; push_cast; have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_mul]
        · have hu1v1 : u₁ ∉ pOrb σ v₁ := by
            intro hm
            have := minimalPeriod_sameCycle σ ((mem_pOrb σ v₁ u₁).mp hm)
            have : Function.minimalPeriod σ u₁ = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hu1
            omega
          rw [hcr.2.2.2 u₁ hu1v1 hu1v2]
      · -- Both `l₁ % 4 = 0` and `l₂ % 4 = 0`.
        have hlcm0 : (Nat.lcm l₁ l₂ : ZMod 2) = 0 := by
          have : 2 ∣ Nat.lcm l₁ l₂ := dvd_trans (⟨l₁ / 2, by omega⟩ : 2 ∣ l₁) (Nat.dvd_lcm_left l₁ l₂)
          obtain ⟨t, ht⟩ := this
          rw [ht]; push_cast; have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_mul]
        rw [hlcm0]
        have hu1v1 : u₁ ∉ pOrb σ v₁ := by
          intro hm
          have := minimalPeriod_sameCycle σ ((mem_pOrb σ v₁ u₁).mp hm)
          have : Function.minimalPeriod σ u₁ = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hu1
          omega
        have hu1v2 : u₁ ∉ pOrb σ v₂ := by
          intro hm
          have := minimalPeriod_sameCycle σ ((mem_pOrb σ v₂ u₁).mp hm)
          have : Function.minimalPeriod σ u₁ = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hu1
          omega
        rw [hcr.2.2.2 u₁ hu1v1 hu1v2]

lemma dot_Wfix_zero_iff_inM2 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∀ w ∈ Wfix σ, dot w (J n) = 0) ↔ inM2 (partOfPerm σ) := by
  classical
  have hmem_mp : ∀ v : Fin n, Function.minimalPeriod σ v ∈ Icc 1 n := fun v =>
    mem_Icc.mpr ⟨minimalPeriod_pos_perm σ v, by rw [← card_pOrb σ v]; exact (Finset.card_le_univ _).trans (by simp)⟩
  have hcount_pos : ∀ i ∈ Icc 1 n, (partOfPerm σ).parts.count i ≠ 0 ↔
      ∃ v : Fin n, Function.minimalPeriod σ v = i := by
    intro i hi
    have hi_pos : 0 < i := (mem_Icc.mp hi).1
    have hc := card_minimalPeriod_eq σ i hi
    constructor
    · intro hne
      have hpos : 0 < (univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i)).card := by
        rw [hc]; exact Nat.mul_pos hi_pos (by omega)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact ⟨v, (mem_filter.mp hv).2⟩
    · rintro ⟨v, hv⟩
      have hpos : 0 < (univ.filter (fun v : Fin n => Function.minimalPeriod σ v = i)).card :=
        Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩⟩
      rw [hc] at hpos
      intro h0; rw [h0, mul_zero] at hpos; omega
  constructor
  · -- Contrapositive: `¬ inM2 (partOfPerm σ) → ∃ w ∈ Wfix σ, dot w (J n) = 1`.
    intro hall
    by_contra hnot
    unfold inM2 at hnot
    push Not at hnot
    obtain ⟨⟨i_odd, hi_odd_icc, hi_odd, hi_odd_pos⟩, hnot_b⟩ := hnot
    -- Case 1 there is an odd cycle of length `i ≥ 3`.
    by_cases hodd3 : ∃ i ∈ Icc 1 n, Odd i ∧ 3 ≤ i ∧ (partOfPerm σ).parts.count i ≠ 0
    · obtain ⟨i, hi_icc, hi_odd', hi3, hi_pos⟩ := hodd3
      obtain ⟨v, hv⟩ := (hcount_pos i hi_icc).mp hi_pos
      have hnd := nonDiag_orb_props σ (v := v) (d := 1) (by omega) (by omega) (by omega)
      let e0 : E n := ⟨s(v, (σ ^ 1) v), by
        intro heq; have h1 : v = σ v := by simpa using heq
        have : Function.minimalPeriod σ v = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h1.symm
        omega⟩
      let O := pOrb (permE σ) e0
      have hw : indOrb O ∈ Wfix σ := by
        rw [mem_Wfix]
        exact ⟨funext hnd.2, (mem_Vfix σ _).mp (indOrb_mem_Vfix σ (mem_image_of_mem _ (mem_univ e0)))⟩
      have hdot : dot (indOrb O) (J n) = 1 := by
        rw [dot_indOrb_J, hnd.1, hv]
        obtain ⟨t, ht⟩ := hi_odd'
        rw [ht]; push_cast; have : (2 : ZMod 2) = 0 := rfl; rw [this]; ring
      have h0 := hall (indOrb O) hw
      rw [hdot] at h0
      exact one_ne_zero h0
    · -- No odd cycle of length `≥ 3`, so `i_odd = 1` and `p[1] ≥ 1`.
      push Not at hodd3
      have hi1 : i_odd = 1 := by
        have h1 : 1 ≤ i_odd := (mem_Icc.mp hi_odd_icc).1
        by_contra hne
        have h3 : 3 ≤ i_odd := by obtain ⟨t, ht⟩ := hi_odd; omega
        exact hi_odd_pos (hodd3 i_odd hi_odd_icc hi_odd h3)
      subst hi1
      -- Case 2 `p[1] ≥ 3` (at least 3 fixed points → triangle!).
      by_cases hp1_3 : 3 ≤ (partOfPerm σ).parts.count 1
      · have hcard1 : 3 ≤ (univ.filter (fun v : Fin n => Function.minimalPeriod σ v = 1)).card := by
          rw [card_minimalPeriod_eq σ 1 hi_odd_icc, one_mul]; exact hp1_3
        obtain ⟨s3, hs3_sub, hs3_card⟩ := Finset.exists_subset_card_eq hcard1
        obtain ⟨u₁, u₂, u₃, h12, h13, h23, hs3_eq⟩ := Finset.card_eq_three.mp hs3_card
        have hfix : ∀ u ∈ s3, σ u = u := fun u hu =>
          Function.minimalPeriod_eq_one_iff_isFixedPt.mp (mem_filter.mp (hs3_sub hu)).2
        have hu1 : σ u₁ = u₁ := hfix u₁ (by rw [hs3_eq]; simp)
        have hu2 : σ u₂ = u₂ := hfix u₂ (by rw [hs3_eq]; simp)
        have hu3 : σ u₃ = u₃ := hfix u₃ (by rw [hs3_eq]; simp)
        let e12 : E n := ⟨s(u₁, u₂), by simpa using h12⟩
        let e23 : E n := ⟨s(u₂, u₃), by simpa using h23⟩
        let e31 : E n := ⟨s(u₃, u₁), by simpa using h13.symm⟩
        let w : V n := indOrb {e12, e23, e31}
        have he12_23 : e12 ≠ e23 := by intro h; rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
        have he12_31 : e12 ≠ e31 := by intro h; rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
        have he23_31 : e23 ≠ e31 := by intro h; rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto
        have hw_fix : act σ w = w := by
          funext e
          have hpe : permE σ e12 = e12 ∧ permE σ e23 = e23 ∧ permE σ e31 = e31 := by
            refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
              simp [permE_apply, e12, e23, e31, hu1, hu2, hu3]
          simp only [act, w, indOrb, mem_insert, mem_singleton]
          congr 1
          exact propext ⟨by
            rintro (h | h | h)
            · left; exact (permE σ).symm.injective (by rw [h]; exact ((Equiv.symm_apply_eq _).mpr hpe.1.symm).symm)
            · right; left; exact (permE σ).symm.injective (by rw [h]; exact ((Equiv.symm_apply_eq _).mpr hpe.2.1.symm).symm)
            · right; right; exact (permE σ).symm.injective (by rw [h]; exact ((Equiv.symm_apply_eq _).mpr hpe.2.2.symm).symm), by
            rintro (rfl | rfl | rfl)
            · left; exact (Equiv.symm_apply_eq _).mpr hpe.1.symm
            · right; left; exact (Equiv.symm_apply_eq _).mpr hpe.2.1.symm
            · right; right; exact (Equiv.symm_apply_eq _).mpr hpe.2.2.symm⟩
        have hw_bd : bd w = 0 := by
          funext v
          rw [bd_indOrb]
          by_cases hv1 : v = u₁
          · rw [hv1]
            have : ({e12, e23, e31} : Finset (E n)).filter (fun e => u₁ ∈ e.1) = {e12, e31} := by
              ext e; simp only [mem_filter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hm⟩
                · left; rfl
                · exfalso; simp [e23, h12, h13] at hm
                · right; rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, by simp [e12]⟩
                · exact ⟨Or.inr (Or.inr rfl), by simp [e31]⟩
            rw [this, Finset.card_pair he12_31]; change (2 : ZMod 2) = 0; decide
          · by_cases hv2 : v = u₂
            · rw [hv2]
              have : ({e12, e23, e31} : Finset (E n)).filter (fun e => u₂ ∈ e.1) = {e12, e23} := by
                ext e; simp only [mem_filter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl, hm⟩
                  · left; rfl
                  · right; rfl
                  · exfalso; simp [e31, h12.symm, h23] at hm
                · rintro (rfl | rfl)
                  · exact ⟨Or.inl rfl, by simp [e12]⟩
                  · exact ⟨Or.inr (Or.inl rfl), by simp [e23]⟩
              rw [this, Finset.card_pair he12_23]; change (2 : ZMod 2) = 0; decide
            · by_cases hv3 : v = u₃
              · rw [hv3]
                have : ({e12, e23, e31} : Finset (E n)).filter (fun e => u₃ ∈ e.1) = {e23, e31} := by
                  ext e; simp only [mem_filter, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl, hm⟩
                    · exfalso; simp [e12, h13.symm, h23.symm] at hm
                    · left; rfl
                    · right; rfl
                  · rintro (rfl | rfl)
                    · exact ⟨Or.inr (Or.inl rfl), by simp [e23]⟩
                    · exact ⟨Or.inr (Or.inr rfl), by simp [e31]⟩
                rw [this, Finset.card_pair he23_31]; change (2 : ZMod 2) = 0; decide
              · have : ({e12, e23, e31} : Finset (E n)).filter (fun e => v ∈ e.1) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro e he hm
                  simp only [mem_insert, mem_singleton] at he
                  rcases he with rfl | rfl | rfl <;> simp [e12, e23, e31, hv1, hv2, hv3] at hm
                rw [this, Finset.card_empty]; rfl
        have hdot : dot w (J n) = 1 := by
          rw [dot_indOrb_J, Finset.card_insert_of_notMem (by simp [he12_23, he12_31]),
              Finset.card_pair he23_31]
          decide
        have h0 := hall w ((mem_Wfix σ w).mpr ⟨hw_bd, hw_fix⟩)
        rw [hdot] at h0
        exact one_ne_zero h0
      · -- `p[1] ∈ {1, 2}`, so by `hnot_b` there is some `i ∈ Icc 2 n` with `i % 4 ≠ 0` and `p[i] ≠ 0`.
        -- Since no odd `i ≥ 3` appears, `i % 4 = 2`, i.e., `i = 2 * m` with `m` odd!
        have hp1_12 : (partOfPerm σ).parts.count 1 = 1 ∨ (partOfPerm σ).parts.count 1 = 2 := by omega
        obtain ⟨i, hi_icc, hi_mod4, hi_pos⟩ := hnot_b hp1_12
        have hi_even : ¬ Odd i := by
          intro hodd
          have hi3 : 3 ≤ i := by have := (mem_Icc.mp hi_icc).1; obtain ⟨t, ht⟩ := hodd; omega
          exact hi_pos (hodd3 i (mem_Icc.mpr ⟨by omega, (mem_Icc.mp hi_icc).2⟩) hodd hi3)
        have hi_mod2 : i % 4 = 2 := by
          rw [Nat.not_odd_iff_even] at hi_even; obtain ⟨t, ht⟩ := hi_even; omega
        set m := i / 2
        have hm_pos : 0 < m := by omega
        have hi_eq : i = 2 * m := by omega
        have hm_odd : Odd m := by rw [Nat.odd_iff]; omega
        obtain ⟨v0, hv0⟩ := (hcount_pos 1 hi_odd_icc).mp hi_odd_pos
        obtain ⟨u, hu⟩ := (hcount_pos i (mem_Icc.mpr ⟨by omega, (mem_Icc.mp hi_icc).2⟩)).mp hi_pos
        have hdisj : ¬ σ.SameCycle v0 u := by
          intro hsc
          have := minimalPeriod_sameCycle σ hsc
          omega
        have hcr := cross_orb_props σ hdisj
        have hdg := diag_orb_props σ (v := u) hm_pos (by omega)
        let e1 : E n := ⟨s(v0, u), by simp only [Sym2.mk_isDiag_iff]; intro h; exact hdisj (h ▸ Equiv.Perm.SameCycle.refl σ v0)⟩
        let e2 : E n := ⟨s(u, (σ ^ m) u), by
          intro heq
          have hper : Function.IsPeriodicPt σ m u := by
            rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate]; exact (by simpa using heq : u = (σ ^ m) u).symm
          have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
          have := Nat.le_of_dvd hm_pos hdvd
          omega⟩
        let O1 := pOrb (permE σ) e1
        let O2 := pOrb (permE σ) e2
        let w : V n := indOrb O1 + indOrb O2
        have hw_fix : w ∈ Vfix σ :=
          add_mem_Vfix σ (indOrb_mem_Vfix σ (mem_image_of_mem _ (mem_univ e1)))
                         (indOrb_mem_Vfix σ (mem_image_of_mem _ (mem_univ e2)))
        have hw_bd : bd w = 0 := by
          funext x
          dsimp only [w, O1, O2]
          rw [bd_add, Pi.add_apply]
          by_cases hx1 : x ∈ pOrb σ v0
          · have hx2 : x ∉ pOrb σ u := fun hm => hdisj (((mem_pOrb σ v0 x).mp hx1).trans ((mem_pOrb σ u x).mp hm).symm)
            rw [hcr.2.1 x hx1, hdg.2.2 x hx2, add_zero, hv0, hu, Nat.gcd_one_left, Nat.div_one, hi_eq]
            push_cast; have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_mul]
            rfl
          · by_cases hx2 : x ∈ pOrb σ u
            · rw [hcr.2.2.1 x hx2, hdg.2.1 x hx2, hv0, hu, Nat.gcd_one_left, Nat.div_one]
              change (1 : ZMod 2) + 1 = 0
              decide
            · rw [hcr.2.2.2 x hx1 hx2, hdg.2.2 x hx2, add_zero]
              rfl
        have hdot : dot w (J n) = 1 := by
          rw [dot_add_left, dot_indOrb_J, dot_indOrb_J, hcr.1, hdg.1, hv0, hu, Nat.lcm_one_left, hi_eq]
          obtain ⟨t, ht⟩ := hm_odd
          rw [ht]; push_cast; have : (2 : ZMod 2) = 0 := rfl; rw [this]; ring
        have h0 := hall w ((mem_Wfix σ w).mpr ⟨hw_bd, (mem_Vfix σ w).mp hw_fix⟩)
        rw [hdot] at h0
        exact one_ne_zero h0
  · -- Direction `(⇐)`: `inM2 (partOfPerm σ) → ∀ w ∈ Wfix σ, dot w (J n) = 0`.
    intro hm2 w hw
    have hwV : w ∈ Vfix σ := (mem_Vfix σ w).mpr ((mem_Wfix σ w).mp hw).2
    have hwbd : bd w = 0 := ((mem_Wfix σ w).mp hw).1
    rcases hm2 with ha | ⟨hb1, hb2⟩
    · -- Case (a): all cycles have even length.
      have hall_even : ∀ v : Fin n, Even (Function.minimalPeriod σ v) := by
        intro v
        rw [← Nat.not_odd_iff_even]
        intro hodd
        have hpos := (hcount_pos (Function.minimalPeriod σ v) (hmem_mp v)).mpr ⟨v, rfl⟩
        exact hpos (ha _ (hmem_mp v) hodd)
      -- By linearity from `Vfix_eq_sum_indOrb`
      have hlin : ∀ x ∈ Vfix σ, dot x (J n) =
          ∑ C : pOrbs σ, if C.1.card % 4 = 2 then bd x (orbRep σ C) else 0 := by
        intro x hx
        rw [Vfix_eq_sum_indOrb σ hx]
        have hdot_sum : ∀ s : Finset (Finset (E n)),
            dot (∑ O ∈ s, indOrb O) (J n) = ∑ O ∈ s, dot (indOrb O) (J n) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [dot_zero_left]
          | insert O s hOs ih => rw [Finset.sum_insert hOs, dot_add_left, ih, Finset.sum_insert hOs]
        have hbd_sum : ∀ (s : Finset (Finset (E n))) (v : Fin n),
            bd (∑ O ∈ s, indOrb O) v = ∑ O ∈ s, bd (indOrb O) v := by
          intro s v; induction s using Finset.induction_on with
          | empty => simp [bd_zero]
          | insert O s hOs ih => rw [Finset.sum_insert hOs, bd_add, Pi.add_apply, ih, Finset.sum_insert hOs]
        rw [hdot_sum]
        have hcongr : ∀ O ∈ (pOrbs (permE σ)).filter (fun O => ∀ e ∈ O, x e = 1),
            dot (indOrb O) (J n) =
              ∑ C : pOrbs σ, if C.1.card % 4 = 2 then bd (indOrb O) (orbRep σ C) else 0 :=
          fun O hO => dot_indOrb_all_even σ hall_even O (mem_filter.mp hO).1
        rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro C _
        split_ifs
        · rw [hbd_sum]
        · simp
      rw [hlin w hwV]
      apply Finset.sum_eq_zero
      intro C _
      simp [hwbd]
    · -- Case (b): `p[1] ∈ {1, 2}` and all parts `i ≥ 2` are divisible by 4.
      have hmod4 : ∀ v : Fin n, Function.minimalPeriod σ v = 1 ∨ Function.minimalPeriod σ v % 4 = 0 := by
        intro v
        by_cases h1 : Function.minimalPeriod σ v = 1
        · exact Or.inl h1
        · right
          by_contra hne4
          have h2 : 2 ≤ Function.minimalPeriod σ v := by have := minimalPeriod_pos_perm σ v; omega
          have hpos := (hcount_pos (Function.minimalPeriod σ v) (hmem_mp v)).mpr ⟨v, rfl⟩
          exact hpos (hb2 _ (mem_Icc.mpr ⟨h2, (mem_Icc.mp (hmem_mp v)).2⟩) hne4)
      have hn_pos : 1 ≤ n := by
        by_contra! h0
        have hn0 : n = 0 := by omega
        subst hn0
        have h0' : (partOfPerm σ).parts.count 1 = 0 := by
          rw [Multiset.count_eq_zero]; intro hm; have := part_le_n (partOfPerm σ) hm; omega
        omega
      rcases hb1 with hp1_1 | hp1_2
      · -- `p[1] = 1`: unique fixed point, every edge-orbit has even size!
        have huniq : ∀ v₁ v₂ : Fin n, σ v₁ = v₁ → σ v₂ = v₂ → v₁ = v₂ := by
          have hcard1 : (univ.filter (fun v : Fin n => Function.minimalPeriod σ v = 1)).card = 1 := by
            rw [card_minimalPeriod_eq σ 1 (mem_Icc.mpr ⟨le_rfl, hn_pos⟩), one_mul, hp1_1]
          intro v₁ v₂ h1 h2
          have hm1 : v₁ ∈ univ.filter (fun v : Fin n => Function.minimalPeriod σ v = 1) :=
            mem_filter.mpr ⟨mem_univ _, Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h1⟩
          have hm2 : v₂ ∈ univ.filter (fun v : Fin n => Function.minimalPeriod σ v = 1) :=
            mem_filter.mpr ⟨mem_univ _, Function.minimalPeriod_eq_one_iff_isFixedPt.mpr h2⟩
          exact Finset.card_le_one.mp (le_of_eq hcard1) v₁ hm1 v₂ hm2
        rw [Vfix_eq_sum_indOrb σ hwV]
        have hdot_sum : ∀ s : Finset (Finset (E n)),
            dot (∑ O ∈ s, indOrb O) (J n) = ∑ O ∈ s, dot (indOrb O) (J n) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [dot_zero_left]
          | insert O s hOs ih => rw [Finset.sum_insert hOs, dot_add_left, ih, Finset.sum_insert hOs]
        rw [hdot_sum]
        apply Finset.sum_eq_zero
        intro O hO
        exact dot_indOrb_fixed_and_mod4 σ hmod4 O (mem_filter.mp hO).1 huniq
      · -- `p[1] = 2`: exactly two fixed points `u₁ ≠ u₂`, and `dot w (J n) = bd w u₁ = 0`!
        have hcard2 : (univ.filter (fun v : Fin n => Function.minimalPeriod σ v = 1)).card = 2 := by
          rw [card_minimalPeriod_eq σ 1 (mem_Icc.mpr ⟨le_rfl, hn_pos⟩), one_mul, hp1_2]
        obtain ⟨u₁, u₂, hune, hpair⟩ := Finset.card_eq_two.mp hcard2
        have hu1 : σ u₁ = u₁ := by
          have : u₁ ∈ univ.filter (fun v : Fin n => Function.minimalPeriod σ v = 1) := by rw [hpair]; simp
          exact Function.minimalPeriod_eq_one_iff_isFixedPt.mp (mem_filter.mp this).2
        have hu2 : σ u₂ = u₂ := by
          have : u₂ ∈ univ.filter (fun v : Fin n => Function.minimalPeriod σ v = 1) := by rw [hpair]; simp
          exact Function.minimalPeriod_eq_one_iff_isFixedPt.mp (mem_filter.mp this).2
        have honly : ∀ v : Fin n, σ v = v → v = u₁ ∨ v = u₂ := by
          intro v hv
          have : v ∈ univ.filter (fun v : Fin n => Function.minimalPeriod σ v = 1) :=
            mem_filter.mpr ⟨mem_univ _, Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hv⟩
          rw [hpair, mem_insert, mem_singleton] at this
          exact this
        have hlin : dot w (J n) = bd w u₁ := by
          rw [Vfix_eq_sum_indOrb σ hwV]
          have hdot_sum : ∀ s : Finset (Finset (E n)),
              dot (∑ O ∈ s, indOrb O) (J n) = ∑ O ∈ s, dot (indOrb O) (J n) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp [dot_zero_left]
            | insert O s hOs ih => rw [Finset.sum_insert hOs, dot_add_left, ih, Finset.sum_insert hOs]
          have hbd_sum : ∀ (s : Finset (Finset (E n))) (v : Fin n),
              bd (∑ O ∈ s, indOrb O) v = ∑ O ∈ s, bd (indOrb O) v := by
            intro s v; induction s using Finset.induction_on with
            | empty => simp [bd_zero]
            | insert O s hOs ih => rw [Finset.sum_insert hOs, bd_add, Pi.add_apply, ih, Finset.sum_insert hOs]
          rw [hdot_sum, hbd_sum]
          apply Finset.sum_congr rfl
          intro O hO
          exact dot_indOrb_two_fixed_and_mod4 σ hmod4 hu1 hu2 hune honly O (mem_filter.mp hO).1
        rw [hlin, hwbd]; rfl

open Classical in
lemma sum_chi_Wfix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ w ∈ Wfix σ, (chi (dot w (J n)) : ℚ) =
      if inM2 (partOfPerm σ) then (2 : ℚ) ^ (I2Part (partOfPerm σ) - I1Part (partOfPerm σ)) else 0 := by
  classical
  split_ifs with hm2
  · have hall := (dot_Wfix_zero_iff_inM2 σ).mpr hm2
    have h1 : ∀ w ∈ Wfix σ, (chi (dot w (J n)) : ℚ) = 1 := fun w hw => by
      rw [hall w hw]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, (card_Wfix σ).2]
    push_cast
    rfl
  · have hex : ∃ w0 ∈ Wfix σ, dot w0 (J n) = 1 := by
      have hnot := (dot_Wfix_zero_iff_inM2 σ).not.mpr hm2
      push Not at hnot
      obtain ⟨w0, hw0, hne⟩ := hnot
      exact ⟨w0, hw0, ne0_eq_one _ hne⟩
    obtain ⟨w0, hw0, hdot0⟩ := hex
    have hbij : ∑ w ∈ Wfix σ, (chi (dot w (J n)) : ℚ) =
        ∑ w ∈ Wfix σ, (chi (dot (w + w0) (J n)) : ℚ) := by
      symm
      apply Finset.sum_bij (fun w _ => w + w0)
      · intro w hw; exact add_mem_Wfix σ hw hw0
      · intro w1 _ w2 _ heq
        have := congrArg (· + w0) heq
        simpa [add_assoc, vtwo] using this
      · intro w hw
        exact ⟨w + w0, add_mem_Wfix σ hw hw0, by rw [add_assoc, vtwo, add_zero]⟩
      · intro _ _; rfl
    have hneg : ∑ w ∈ Wfix σ, (chi (dot (w + w0) (J n)) : ℚ) =
        - ∑ w ∈ Wfix σ, (chi (dot w (J n)) : ℚ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro w _
      rw [dot_add_left, hdot0, chi_add]
      have hchi1 : chi 1 = -1 := rfl
      rw [hchi1]
      push_cast
      ring
    linarith

/-! #### Hadjicostas's partition cycle-index formula and vanishing theorem for `n ≡ 3 (mod 4)` -/

open Classical in
theorem hadjicostas_formula (n : ℕ) :
    (a n : ℚ) = ∑ p : Nat.Partition n,
      if inM2 p then (2 : ℚ) ^ (I2Part p - I1Part p) / (fPart p : ℚ) else 0 := by
  classical
  have hseid := seidel_main n
  have hsum_eq : ∑ σ : Equiv.Perm (Fin n), ∑ w ∈ (Wset n).filter (fun w => act σ w = w),
        (chi (dot w (J n)) : ℚ) =
      ∑ p : Nat.Partition n,
        ((n.factorial / fPart p : ℕ) : ℚ) *
          (if inM2 p then (2 : ℚ) ^ (I2Part p - I1Part p) else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := partOfPerm) (fun σ _ => mem_univ (partOfPerm σ))]
    apply Finset.sum_congr rfl
    intro p _
    have hconst : ∀ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => partOfPerm σ = p),
        ∑ w ∈ (Wset n).filter (fun w => act σ w = w), (chi (dot w (J n)) : ℚ) =
        if inM2 p then (2 : ℚ) ^ (I2Part p - I1Part p) else 0 := by
      intro σ hσ
      have hp : partOfPerm σ = p := (mem_filter.mp hσ).2
      change ∑ w ∈ Wfix σ, (chi (dot w (J n)) : ℚ) = _
      rw [sum_chi_Wfix σ, hp]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_partOfPerm p]
  rw [hsum_eq] at hseid
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply mul_left_cancel₀ hfac_ne
  rw [hseid, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hfp_ne : (fPart p : ℚ) ≠ 0 := by exact_mod_cast (fPart_pos p).ne'
  have hdvd : ((n.factorial / fPart p : ℕ) : ℚ) = (n.factorial : ℚ) / (fPart p : ℚ) := by
    have h := Nat.mul_div_cancel' (fPart_dvd_factorial p)
    have hq : (fPart p : ℚ) * ((n.factorial / fPart p : ℕ) : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast h
    exact (eq_div_iff hfp_ne).mpr (by linarith)
  rw [hdvd]
  split_ifs <;> ring

theorem not_inM2_of_mod_four_eq_three {n : ℕ} (hn : n % 4 = 3) (p : Nat.Partition n) :
    ¬ inM2 p := by
  intro hm2
  have hsum := sum_mul_count_partition p
  rcases hm2 with ha | ⟨hb1, hb2⟩
  · -- All parts even → sum is even, contradicting `n % 4 = 3`.
    have heven : 2 ∣ n := by
      rw [← hsum]
      apply Finset.dvd_sum
      intro i hi
      by_cases hodd : Odd i
      · rw [ha i hi hodd, mul_zero]; exact dvd_zero 2
      · rw [Nat.not_odd_iff_even] at hodd
        exact (even_iff_two_dvd.mp hodd).mul_right _
    obtain ⟨t, ht⟩ := heven
    omega
  · -- `p[1] ∈ {1, 2}` and all parts `i ≥ 2` are divisible by 4 → `n % 4 ∈ {1, 2}`.
    have hIcc : Icc 1 n = insert 1 (Icc 2 n) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), one_mul] at hsum
    have h4 : 4 ∣ ∑ i ∈ Icc 2 n, i * p.parts.count i := by
      apply Finset.dvd_sum
      intro i hi
      by_cases h4i : i % 4 = 0
      · exact (Nat.dvd_of_mod_eq_zero h4i).mul_right _
      · rw [hb2 i hi h4i, mul_zero]; exact dvd_zero 4
    obtain ⟨t, ht⟩ := h4
    omega

theorem vanishing_mod_four (n : ℕ) (hn : n % 4 = 3) : a n = 0 := by
  have h := hadjicostas_formula n
  have h0 : (a n : ℚ) = 0 := by
    rw [h]
    apply Finset.sum_eq_zero
    intro p _
    rw [if_neg (not_inM2_of_mod_four_eq_three hn p)]
  exact_mod_cast h0

end A263626Hadj

theorem OMA.solution : type_of% @OMA.S_oeis_a263626_c2.main := by
  refine ⟨fun n _ => A263626.final n, A263626Hadj.vanishing_mod_four,
    fun n _ => A263626Hadj.hadjicostas_formula n⟩


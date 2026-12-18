import OMAStatements.S_mo_242795

namespace OMA.P_mo_242795

open OMA.S_mo_242795

-- ============================================================================
-- Helper Lemmas for Moore Complex & Normal Closure
-- ============================================================================

private lemma mem_mooreSub_succ {G : SimpGroup} {n : Nat} {x : G.obj (n + 1)} :
    x ∈ mooreSub G (n + 1) ↔ ∀ i : Fin (n + 1), G.face n i.succ x = 1 := by
  unfold mooreSub
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker]

private lemma mem_mooreCycles_succ {G : SimpGroup} {n : Nat} {x : G.obj (n + 1)} :
    x ∈ mooreCycles G (n + 1) ↔ x ∈ mooreSub G (n + 1) ∧ G.face n 0 x = 1 := by
  unfold mooreCycles
  simp only [Subgroup.mem_inf, MonoidHom.mem_ker]

private lemma normalClosureSub_normal {A : Type} [Group A] (S : Subgroup A) :
    (normalClosureSub S).Normal := by
  unfold normalClosureSub
  constructor
  intro n hn g
  rw [Subgroup.mem_sInf] at hn ⊢
  intro N hN
  exact hN.1.conj_mem n (hn N hN) g

private lemma le_normalClosureSub {A : Type} [Group A] (S : Subgroup A) :
    S ≤ normalClosureSub S := by
  unfold normalClosureSub
  intro x hx
  rw [Subgroup.mem_sInf]
  intro N hN
  exact hN.2 hx

private lemma normalClosureSub_eq_self {A : Type} [Group A] {S : Subgroup A} (hS : S.Normal) :
    normalClosureSub S = S := by
  apply le_antisymm
  · intro x hx
    unfold normalClosureSub at hx
    rw [Subgroup.mem_sInf] at hx
    exact hx S ⟨hS, le_rfl⟩
  · exact le_normalClosureSub S

private lemma normalClosureSub_le {A : Type} [Group A] {S N : Subgroup A}
    (hN : N.Normal) (hle : S ≤ N) : normalClosureSub S ≤ N := by
  intro x hx
  unfold normalClosureSub at hx
  rw [Subgroup.mem_sInf] at hx
  exact hx N ⟨hN, hle⟩

-- ============================================================================
-- Part 1: Non-Abelian Moore Complex Fundamentals
-- ============================================================================

private lemma mooreBoundaries_le_mooreSub (G : SimpGroup) (n : Nat) :
    mooreBoundaries G n ≤ mooreSub G n := by
  cases n with
  | zero => intro _ _; trivial
  | succ m =>
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_mooreSub_succ] at hy
    rw [mem_mooreSub_succ]
    intro i
    have hff0 := G.face_face m 0 i.succ.succ (by simp) y
    have h0' : (⟨(0 : Fin (m + 3)).val, by simp⟩ : Fin (m + 2)) = 0 := Fin.ext rfl
    have hi' : (⟨i.succ.succ.val - 1, by omega⟩ : Fin (m + 2)) = i.succ := Fin.ext (by simp)
    rw [h0', hi'] at hff0
    rw [← hff0, hy i.succ, map_one]

private lemma mooreBoundaries_le_mooreCycles (G : SimpGroup) (n : Nat) :
    mooreBoundaries G n ≤ mooreCycles G n := by
  cases n with
  | zero => intro _ _; trivial
  | succ m =>
    rintro x hx
    rw [mem_mooreCycles_succ]
    refine ⟨mooreBoundaries_le_mooreSub G (m + 1) hx, ?_⟩
    rcases hx with ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_mooreSub_succ] at hy
    have hff := G.face_face m 0 ⟨1, by omega⟩ (by simp) y
    have h0' : (⟨(0 : Fin (m + 3)).val, by simp⟩ : Fin (m + 2)) = 0 := Fin.ext rfl
    have h1' : (⟨(⟨1, by omega⟩ : Fin (m + 3)).val - 1, by omega⟩ : Fin (m + 2)) = 0 := Fin.ext rfl
    rw [h0', h1'] at hff
    have h1eq : (⟨1, by omega⟩ : Fin (m + 3)) = (0 : Fin (m + 2)).succ := Fin.ext rfl
    rw [← hff, h1eq, hy 0, map_one]

private lemma mooreBoundaries_normal_in_mooreSub (G : SimpGroup) (n : Nat) :
    ((mooreBoundaries G n).subgroupOf (mooreSub G n)).Normal := by
  constructor
  rintro ⟨b, hb⟩ hbB ⟨x, hx⟩
  rw [Subgroup.mem_subgroupOf] at hbB ⊢
  rcases hbB with ⟨y, hy, rfl⟩
  refine ⟨G.degen n 0 x * y * (G.degen n 0 x)⁻¹, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_mooreSub_succ] at hy ⊢
    intro i
    simp only [map_mul, map_inv]
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      have hds := G.face_degen_succ n 0 x
      have h1 : (0 : Fin (n + 1)).succ = (0 : Fin (n + 1)).succ := rfl
      rw [hds, hy 0, mul_one, mul_inv_cancel]
    · cases n with
      | zero => omega
      | succ m =>
        rw [mem_mooreSub_succ] at hx
        have hgt := G.face_degen_gt m i.succ 0 (by simp; omega) x
        have hi' : (⟨i.succ.val - 1, by omega⟩ : Fin (m + 2)) = (⟨i.val - 1, by omega⟩ : Fin (m + 1)).succ :=
          Fin.ext (by simp; omega)
        rw [hi', hx ⟨i.val - 1, by omega⟩, map_one] at hgt
        rw [hgt, hy i, one_mul, inv_one, mul_one]
  · simp only [map_mul, map_inv]
    have hde := G.face_degen_eq n 0 x
    have h0 : (0 : Fin (n + 1)).castSucc = 0 := Fin.ext rfl
    rw [h0] at hde
    rw [hde]
    rfl

-- ============================================================================
-- Part 2: Combinatorial Relative Homotopy Groups & Long Exact Sequence
-- ============================================================================

private lemma mem_relMooreBoundaries_iff (G : SimpGroup) (H : SimpSubgroup G) (k : Nat)
    {x : G.obj (k + 1)} :
    x ∈ relMooreBoundaries G H k ↔
      ∃ b ∈ mooreBoundaries G (k + 1), ∃ h ∈ subMooreSub G H (k + 1), x = b * h := by
  constructor
  · intro hx
    -- Show {x | ∃ b ∈ B, ∃ h ∈ NH, x = b * h} is a subgroup containing B and NH
    have hmul_comm_set : ∀ (h : G.obj (k + 1)) (b : G.obj (k + 1)),
        h ∈ subMooreSub G H (k + 1) → b ∈ mooreBoundaries G (k + 1) →
        ∃ b' ∈ mooreBoundaries G (k + 1), h * b = b' * h := by
      intro h b hh hb
      have hN := mooreBoundaries_normal_in_mooreSub G (k + 1)
      have hconj := hN.conj_mem ⟨b, mooreBoundaries_le_mooreSub G (k + 1) hb⟩ hb ⟨h, hh.2⟩
      rw [Subgroup.mem_subgroupOf] at hconj
      exact ⟨h * b * h⁻¹, hconj, by rw [inv_mul_cancel_right]⟩
    let S : Subgroup (G.obj (k + 1)) := {
      carrier := { z | ∃ b ∈ mooreBoundaries G (k + 1), ∃ h ∈ subMooreSub G H (k + 1), z = b * h }
      one_mem' := ⟨1, one_mem _, 1, one_mem _, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨b1, hb1, h1, hh1, rfl⟩ ⟨b2, hb2, h2, hh2, rfl⟩
        rcases hmul_comm_set h1 b2 hh1 hb2 with ⟨b2', hb2', heq⟩
        refine ⟨b1 * b2', mul_mem hb1 hb2', h1 * h2, mul_mem hh1 hh2, ?_⟩
        calc b1 * h1 * (b2 * h2) = b1 * (h1 * b2) * h2 := by simp only [mul_assoc]
          _ = b1 * (b2' * h1) * h2 := by rw [heq]
          _ = b1 * b2' * (h1 * h2) := by simp only [mul_assoc]
      inv_mem' := by
        rintro _ ⟨b, hb, h, hh, rfl⟩
        rcases hmul_comm_set h⁻¹ b⁻¹ (inv_mem hh) (inv_mem hb) with ⟨b', hb', heq⟩
        refine ⟨b', hb', h⁻¹, inv_mem hh, ?_⟩
        rw [mul_inv_rev, heq]
    }
    have hle : relMooreBoundaries G H k ≤ S := sup_le
      (fun b hb => ⟨b, hb, 1, one_mem _, (mul_one b).symm⟩)
      (fun h hh => ⟨1, one_mem _, h, hh, (one_mul h).symm⟩)
    exact hle hx
  · rintro ⟨b, hb, h, hh, rfl⟩
    exact mul_mem (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right hh)

private lemma part2 (G : SimpGroup) (H : SimpSubgroup G) (k : Nat) :
    relMooreBoundaries G H k ≤ relMooreCycles G H k ∧
    ((relMooreBoundaries G H k).subgroupOf (relMooreCycles G H k)).Normal ∧
    (∀ x ∈ mooreCycles G (k + 1),
      x ∈ relMooreBoundaries G H k ↔
        ∃ b ∈ mooreBoundaries G (k + 1), ∃ h ∈ subMooreCycles G H (k + 1), x = b * h) ∧
    (∀ x ∈ relMooreCycles G H k,
      G.face k 0 x ∈ subMooreBoundaries G H k ↔
        ∃ y ∈ mooreCycles G (k + 1), ∃ r ∈ relMooreBoundaries G H k, x = y * r) ∧
    (∀ y ∈ subMooreCycles G H k,
      y ∈ mooreBoundaries G k ↔
        ∃ x ∈ relMooreCycles G H k, G.face k 0 x = y) := by
  have hle : relMooreBoundaries G H k ≤ relMooreCycles G H k := by
    apply sup_le
    · intro b hb
      refine ⟨mooreBoundaries_le_mooreSub G (k + 1) hb, ?_⟩
      have hcyc := mooreBoundaries_le_mooreCycles G (k + 1) hb
      rw [mem_mooreCycles_succ] at hcyc
      change G.face k 0 b ∈ subMooreSub G H k
      rw [hcyc.2]
      exact one_mem _
    · intro h hh
      refine ⟨hh.2, ?_⟩
      change G.face k 0 h ∈ subMooreSub G H k
      exact ⟨H.face_mem k 0 hh.1, mooreBoundaries_le_mooreSub G k ⟨h, hh.2, rfl⟩⟩
  refine ⟨hle, ?_, ?_, ?_, ?_⟩
  · -- Normality of B_{k+1}(G, H) in Z_{k+1}(G, H)
    constructor
    rintro ⟨r, hr⟩ hrB ⟨x, hx⟩
    rw [Subgroup.mem_subgroupOf] at hrB ⊢
    rcases (mem_relMooreBoundaries_iff G H k).mp hrB with ⟨b, hb, h, hh, rfl⟩
    have hxb : x * b * x⁻¹ ∈ mooreBoundaries G (k + 1) := by
      have hN := mooreBoundaries_normal_in_mooreSub G (k + 1)
      exact hN.conj_mem ⟨b, mooreBoundaries_le_mooreSub G (k + 1) hb⟩ hb ⟨x, hx.1⟩
    -- Show x * h * x⁻¹ ∈ relMooreBoundaries G H k using w = s_1(x) * s_0(h) * s_1(x)⁻¹ * s_0(h)⁻¹
    have hxh : x * h * x⁻¹ ∈ relMooreBoundaries G H k := by
      let w : G.obj (k + 2) :=
        G.degen (k + 1) ⟨1, by omega⟩ x * G.degen (k + 1) 0 h *
          (G.degen (k + 1) ⟨1, by omega⟩ x)⁻¹ * (G.degen (k + 1) 0 h)⁻¹
      have hd1w : G.face (k + 1) ⟨1, by omega⟩ w = x * h * x⁻¹ * h⁻¹ := by
        dsimp only [w]
        simp only [map_mul, map_inv]
        have h1 : G.face (k + 1) ⟨1, by omega⟩ (G.degen (k + 1) ⟨1, by omega⟩ x) = x :=
          G.face_degen_eq (k + 1) ⟨1, by omega⟩ x
        have h2 : G.face (k + 1) ⟨1, by omega⟩ (G.degen (k + 1) 0 h) = h :=
          G.face_degen_succ (k + 1) 0 h
        rw [h1, h2]
      have hd2w : G.face (k + 1) ⟨2, by omega⟩ w = 1 := by
        dsimp only [w]
        simp only [map_mul, map_inv]
        have h1 : G.face (k + 1) ⟨2, by omega⟩ (G.degen (k + 1) ⟨1, by omega⟩ x) = x :=
          G.face_degen_succ (k + 1) ⟨1, by omega⟩ x
        have h2 : G.face (k + 1) ⟨2, by omega⟩ (G.degen (k + 1) 0 h) = 1 := by
          have hgt := G.face_degen_gt k ⟨2, by omega⟩ 0 (by simp) h
          have h1' : (⟨2 - 1, by omega⟩ : Fin (k + 2)) = (0 : Fin (k + 1)).succ := Fin.ext rfl
          rw [h1', (mem_mooreSub_succ.mp hh.2) 0, map_one] at hgt
          exact hgt
        rw [h1, h2, mul_one, mul_inv_cancel, inv_one, mul_one]
      have hdgtw : ∀ (i : Fin (k + 2)), 2 ≤ i.val → G.face (k + 1) i.succ w = 1 := by
        intro i hi
        dsimp only [w]
        simp only [map_mul, map_inv]
        have h1 : G.face (k + 1) i.succ (G.degen (k + 1) ⟨1, by omega⟩ x) = 1 := by
          have hgt := G.face_degen_gt k i.succ ⟨1, by omega⟩ (by simp; omega) x
          have hi' : (⟨i.succ.val - 1, by omega⟩ : Fin (k + 2)) = (⟨i.val - 1, by omega⟩ : Fin (k + 1)).succ :=
            Fin.ext (by simp; omega)
          rw [hi', (mem_mooreSub_succ.mp hx.1) ⟨i.val - 1, by omega⟩, map_one] at hgt
          exact hgt
        have h2 : G.face (k + 1) i.succ (G.degen (k + 1) 0 h) = 1 := by
          have hgt := G.face_degen_gt k i.succ 0 (by simp; omega) h
          have hi' : (⟨i.succ.val - 1, by omega⟩ : Fin (k + 2)) = (⟨i.val - 1, by omega⟩ : Fin (k + 1)).succ :=
            Fin.ext (by simp; omega)
          rw [hi', (mem_mooreSub_succ.mp hh.2) ⟨i.val - 1, by omega⟩, map_one] at hgt
          exact hgt
        rw [h1, h2, mul_one, mul_inv_cancel, inv_one, mul_one]
      let v : G.obj (k + 2) := G.degen (k + 1) 0 (x * h * x⁻¹ * h⁻¹) * w⁻¹
      have hv_moore : v ∈ mooreSub G (k + 2) := by
        rw [mem_mooreSub_succ]
        intro i
        dsimp only [v]
        rw [map_mul, map_inv]
        by_cases hi0 : i.val = 0
        · have hi' : i.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hi0])
          rw [hi', hd1w]
          have hds := G.face_degen_succ (k + 1) 0 (x * h * x⁻¹ * h⁻¹)
          have h0s : (0 : Fin (k + 2)).succ = ⟨1, by omega⟩ := Fin.ext rfl
          rw [h0s] at hds
          rw [hds, mul_inv_cancel]
        · have hgt1 : G.face (k + 1) i.succ (G.degen (k + 1) 0 (x * h * x⁻¹ * h⁻¹)) = 1 := by
            have hgt := G.face_degen_gt k i.succ 0 (by simp; omega) (x * h * x⁻¹ * h⁻¹)
            have hi' : (⟨i.succ.val - 1, by omega⟩ : Fin (k + 2)) = (⟨i.val - 1, by omega⟩ : Fin (k + 1)).succ :=
              Fin.ext (by simp; omega)
            have hmem : x * h * x⁻¹ * h⁻¹ ∈ mooreSub G (k + 1) :=
              mul_mem (mul_mem (mul_mem hx.1 hh.2) (inv_mem hx.1)) (inv_mem hh.2)
            rw [hi', (mem_mooreSub_succ.mp hmem) ⟨i.val - 1, by omega⟩, map_one] at hgt
            exact hgt
          by_cases hi1 : i.val = 1
          · have hi' : i.succ = ⟨2, by omega⟩ := Fin.ext (by simp [hi1])
            rw [hgt1, hi', hd2w, inv_one, mul_one]
          · rw [hgt1, hdgtw i (by omega), inv_one, mul_one]
      have hd0v_B : G.face (k + 1) 0 v ∈ mooreBoundaries G (k + 1) := ⟨v, hv_moore, rfl⟩
      have hd0v_eq : G.face (k + 1) 0 v = (x * h * x⁻¹ * h⁻¹) * (G.face (k + 1) 0 w)⁻¹ := by
        dsimp only [v]
        rw [map_mul, map_inv]
        have hde := G.face_degen_eq (k + 1) 0 (x * h * x⁻¹ * h⁻¹)
        have h0c : (0 : Fin (k + 2)).castSucc = 0 := Fin.ext rfl
        rw [h0c] at hde
        rw [hde]
      have hd0w_H : G.face (k + 1) 0 w ∈ H.sub (k + 1) := by
        dsimp only [w]
        simp only [map_mul, map_inv]
        have h1 : G.face (k + 1) 0 (G.degen (k + 1) ⟨1, by omega⟩ x) = G.degen k 0 (G.face k 0 x) := by
          have hlt := G.face_degen_lt k 0 ⟨1, by omega⟩ (by simp) x
          exact hlt
        have h2 : G.face (k + 1) 0 (G.degen (k + 1) 0 h) = h := by
          have hde := G.face_degen_eq (k + 1) 0 h
          have h0c : (0 : Fin (k + 2)).castSucc = 0 := Fin.ext rfl
          rw [h0c] at hde
          exact hde
        rw [h1, h2]
        have hx0 : G.degen k 0 (G.face k 0 x) ∈ H.sub (k + 1) := H.degen_mem k 0 hx.2.1
        exact mul_mem (mul_mem (mul_mem hx0 hh.1) (inv_mem hx0)) (inv_mem hh.1)
      have hd0w_moore : G.face (k + 1) 0 w ∈ mooreSub G (k + 1) := by
        have h1 : G.face (k + 1) 0 w = (G.face (k + 1) 0 v)⁻¹ * (x * h * x⁻¹ * h⁻¹) := by
          rw [hd0v_eq, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
        rw [h1]
        exact mul_mem (inv_mem (mooreBoundaries_le_mooreSub G (k + 1) hd0v_B))
          (mul_mem (mul_mem (mul_mem hx.1 hh.2) (inv_mem hx.1)) (inv_mem hh.2))
      have heq : x * h * x⁻¹ = G.face (k + 1) 0 v * (G.face (k + 1) 0 w * h) := by
        rw [hd0v_eq]; simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      rw [heq]
      exact mul_mem (Subgroup.mem_sup_left hd0v_B)
        (Subgroup.mem_sup_right (mul_mem ⟨hd0w_H, hd0w_moore⟩ hh))
    have hsplit : x * (b * h) * x⁻¹ = (x * b * x⁻¹) * (x * h * x⁻¹) := by
      simp only [mul_assoc, inv_mul_cancel_left]
    change x * (b * h) * x⁻¹ ∈ relMooreBoundaries G H k
    rw [hsplit]
    exact mul_mem (Subgroup.mem_sup_left hxb) hxh
  · -- Exactness at H_{k+1}(NG)
    intro x hx
    rw [mem_relMooreBoundaries_iff]
    constructor
    · rintro ⟨b, hb, h, hh, rfl⟩
      refine ⟨b, hb, h, ⟨hh.1, ?_⟩, rfl⟩
      rw [mem_mooreCycles_succ] at hx
      exact mem_mooreCycles_succ.mpr ⟨hh.2, by
        have hbcyc := (mem_mooreCycles_succ.mp (mooreBoundaries_le_mooreCycles G (k + 1) hb)).2
        have hmul := hx.2
        rw [map_mul, hbcyc, one_mul] at hmul
        exact hmul⟩
    · rintro ⟨b, hb, h, hh, rfl⟩
      exact ⟨b, hb, h, ⟨hh.1, (mem_mooreCycles_succ.mp hh.2).1⟩, rfl⟩
  · -- Exactness at π_{k+1}^{rel}(G, H)
    intro x hx
    constructor
    · rintro ⟨h, hh, hdh⟩
      refine ⟨x * h⁻¹, ?_, h, Subgroup.mem_sup_right hh, by rw [inv_mul_cancel_right]⟩
      rw [mem_mooreCycles_succ]
      refine ⟨mul_mem hx.1 (inv_mem hh.2), ?_⟩
      rw [map_mul, map_inv, hdh, mul_inv_cancel]
    · rintro ⟨y, hy, r, hr, rfl⟩
      rcases (mem_relMooreBoundaries_iff G H k).mp hr with ⟨b, hb, h, hh, rfl⟩
      refine ⟨h, hh, ?_⟩
      have hy0 := (mem_mooreCycles_succ.mp hy).2
      have hb0 := (mem_mooreCycles_succ.mp (mooreBoundaries_le_mooreCycles G (k + 1) hb)).2
      simp only [map_mul, hy0, hb0, one_mul]
  · -- Exactness at H_k(NH)
    intro y hy
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      change G.face k 0 x ∈ subMooreSub G H k
      cases k with
      | zero => exact ⟨hy.1, trivial⟩
      | succ m => exact ⟨hy.1, (mem_mooreCycles_succ.mp hy.2).1⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx.1, rfl⟩

-- ============================================================================
-- Part 3: Positive Case when H ⊴ G is a Normal Simplicial Subgroup
-- ============================================================================

private lemma simpNormClos_eq_sub {G : SimpGroup} {H : SimpSubgroup G}
    (hN : ∀ n, (H.sub n).Normal) (n : Nat) :
    simpNormClos G H n = H.sub n :=
  normalClosureSub_eq_self (hN n)

private lemma moore_exact_normal {G : SimpGroup} {H : SimpSubgroup G}
    (hN : ∀ n, (H.sub n).Normal) (n : Nat) (g : G.obj n)
    (hg : g ∈ simpNormClosMoore G H n) :
    ∃ g' ∈ mooreSub G n, g⁻¹ * g' ∈ H.sub n := by
  cases n with
  | zero => exact ⟨g, trivial, by rw [inv_mul_cancel]; exact one_mem _⟩
  | succ m =>
    -- Kill faces d_{m+1}, d_m, ..., d_1 from the top down by induction on j
    have hkill : ∀ j : Nat, j ≤ m + 1 →
        ∃ g' : G.obj (m + 1), g⁻¹ * g' ∈ H.sub (m + 1) ∧
          (∀ i : Fin (m + 1), m + 1 - j ≤ i.val → G.face m i.succ g' = 1) := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨g, by rw [inv_mul_cancel]; exact one_mem _, fun i hi => by omega⟩
      | succ j ih =>
        intro hj
        rcases ih (by omega) with ⟨g1, hg1H, hg1faces⟩
        let r : Fin (m + 1) := ⟨m - j, by omega⟩
        have hdrH : G.face m r.succ g1 ∈ H.sub m := by
          have hg_r : G.face m r.succ g ∈ H.sub m := by
            unfold simpNormClosMoore at hg
            rw [Subgroup.mem_iInf] at hg
            have h := hg r
            rw [Subgroup.mem_comap, simpNormClos_eq_sub hN] at h
            exact h
          have hdiff : G.face m r.succ (g⁻¹ * g1) ∈ H.sub m := H.face_mem m r.succ hg1H
          have heq : G.face m r.succ g1 = G.face m r.succ g * G.face m r.succ (g⁻¹ * g1) := by
            rw [← map_mul, mul_inv_cancel_left]
          rw [heq]
          exact mul_mem hg_r hdiff
        let g2 : G.obj (m + 1) := g1 * (G.degen m r (G.face m r.succ g1))⁻¹
        refine ⟨g2, ?_, ?_⟩
        · have heq : g⁻¹ * g2 = (g⁻¹ * g1) * (G.degen m r (G.face m r.succ g1))⁻¹ := by
            dsimp only [g2]; rw [mul_assoc]
          rw [heq]
          exact mul_mem hg1H (inv_mem (H.degen_mem m r hdrH))
        · intro i hi
          dsimp only [g2]
          simp only [map_mul, map_inv]
          by_cases hir : i.val = m - j
          · have hieq : i = r := Fin.ext hir
            subst hieq
            rw [G.face_degen_succ m r (G.face m r.succ g1), mul_inv_cancel]
          · have higt : m + 1 - j ≤ i.val := by omega
            have h1 : G.face m i.succ g1 = 1 := hg1faces i higt
            cases m with
            | zero => omega
            | succ m' =>
              have hgt := G.face_degen_gt m' i.succ r (by dsimp only [r]; simp; omega) (G.face (m' + 1) r.succ g1)
              have hff := G.face_face m' r.succ i.succ (by dsimp only [r]; simp; omega) g1
              have hff2 : (⟨i.succ.val - 1, by omega⟩ : Fin (m' + 2)) = ⟨i.val, by omega⟩ := Fin.ext (by simp)
              rw [hff2] at hff
              have hgt' : G.face (m' + 1) i.succ (G.degen (m' + 1) r (G.face (m' + 1) r.succ g1)) = 1 := by
                rw [hgt]
                have hi'' : (⟨i.succ.val - 1, by omega⟩ : Fin (m' + 2)) = ⟨i.val, by omega⟩ := Fin.ext (by simp)
                rw [hi'', ← hff, h1, map_one, map_one]
              rw [h1, hgt', inv_one, mul_one]
    rcases hkill (m + 1) (Nat.le_refl _) with ⟨g', hg'H, hg'faces⟩
    refine ⟨g', mem_mooreSub_succ.mpr (fun i => hg'faces i (by omega)), hg'H⟩

private lemma part3 (G : SimpGroup) (H : SimpSubgroup G) (hN : ∀ n, (H.sub n).Normal) :
    (∀ n (g : G.obj n),
      g ∈ simpNormClosMoore G H n →
        ∃ g' ∈ mooreSub G n, g⁻¹ * g' ∈ H.sub n) ∧
    (∀ k,
      normClosQuotCycles G H k = relMooreCycles G H k ∧
      normClosQuotBoundaries G H k = relMooreBoundaries G H k ∧
      (∃ (hN1 : ((relMooreBoundaries G H k).subgroupOf (relMooreCycles G H k)).Normal)
         (hN2 : ((simpNormClosBoundaries G H k).subgroupOf (simpNormClosCycles G H k)).Normal),
        letI := hN1
        letI := hN2
        Nonempty
          ((relMooreCycles G H k ⧸
              (relMooreBoundaries G H k).subgroupOf (relMooreCycles G H k)) ≃*
           (simpNormClosCycles G H k ⧸
              (simpNormClosBoundaries G H k).subgroupOf (simpNormClosCycles G H k))))) := by
  refine ⟨moore_exact_normal hN, fun k => ?_⟩
  have hnorm_amb : ∀ n, mooreNormClosAmb G H n = subMooreSub G H n := by
    intro n
    unfold mooreNormClosAmb subMooreSub
    have hsub_norm : ((H.sub n).subgroupOf (mooreSub G n)).Normal := by
      constructor
      rintro ⟨a, ha⟩ haH ⟨b, hb⟩
      exact (hN n).conj_mem a haH b
    rw [normalClosureSub_eq_self hsub_norm]
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype, Subgroup.mem_inf]
    constructor
    · rintro ⟨⟨y, hyM⟩, hyH, rfl⟩; exact ⟨hyH, hyM⟩
    · rintro ⟨hxH, hxM⟩; exact ⟨⟨x, hxM⟩, hxH, rfl⟩
  have hcyc_eq : normClosQuotCycles G H k = relMooreCycles G H k := by
    unfold normClosQuotCycles relMooreCycles; rw [hnorm_amb k]
  have hbd_eq : normClosQuotBoundaries G H k = relMooreBoundaries G H k := by
    unfold normClosQuotBoundaries relMooreBoundaries; rw [hnorm_amb (k + 1)]
  refine ⟨hcyc_eq, hbd_eq, ?_⟩
  have hN1 : ((relMooreBoundaries G H k).subgroupOf (relMooreCycles G H k)).Normal := (part2 G H k).2.1
  -- Show simpNormClosBoundaries G H k = relMooreBoundaries G H k ⊔ H.sub (k + 1)
  have hbd_simp_eq : simpNormClosBoundaries G H k = mooreBoundaries G (k + 1) ⊔ H.sub (k + 1) := by
    unfold simpNormClosBoundaries
    rw [simpNormClos_eq_sub hN (k + 1)]
    apply le_antisymm
    · apply sup_le
      · rintro _ ⟨y, hy, rfl⟩
        rcases moore_exact_normal hN (k + 2) y hy with ⟨y', hy'M, hdiff⟩
        have heq : G.face (k + 1) 0 y = G.face (k + 1) 0 y' * (G.face (k + 1) 0 (y⁻¹ * y'))⁻¹ := by
          rw [← map_inv, ← map_mul]; congr 1
          rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
        rw [heq]
        exact mul_mem (Subgroup.mem_sup_left ⟨y', hy'M, rfl⟩)
          (Subgroup.mem_sup_right (inv_mem (H.face_mem (k + 1) 0 hdiff)))
      · exact le_sup_right
    · apply sup_le
      · rintro _ ⟨y, hy, rfl⟩
        apply Subgroup.mem_sup_left
        refine ⟨y, ?_, rfl⟩
        change y ∈ ⨅ i : Fin (k + 2), Subgroup.comap (G.face (k + 1) i.succ) (simpNormClos G H (k + 1))
        rw [Subgroup.mem_iInf]
        intro i
        rw [Subgroup.mem_comap, mem_mooreSub_succ.mp (SetLike.mem_coe.mp hy) i]
        exact one_mem _
      · exact le_sup_right
  have hN2 : ((simpNormClosBoundaries G H k).subgroupOf (simpNormClosCycles G H k)).Normal := by
    constructor
    rintro ⟨b, hb⟩ hbB ⟨x, hx⟩
    rw [Subgroup.mem_subgroupOf] at hbB ⊢
    rcases moore_exact_normal hN (k + 1) x hx.1 with ⟨x', hx'M, hx'H⟩
    have hx'_cyc : x' ∈ relMooreCycles G H k := by
      refine ⟨hx'M, ?_⟩
      change G.face k 0 x' ∈ subMooreSub G H k
      have hx0 : G.face k 0 x ∈ H.sub k := by
        have h : G.face k 0 x ∈ simpNormClos G H k := hx.2
        rwa [simpNormClos_eq_sub hN] at h
      have hdiff0 : G.face k 0 (x⁻¹ * x') ∈ H.sub k := H.face_mem k 0 hx'H
      have heq0 : G.face k 0 x' = G.face k 0 x * G.face k 0 (x⁻¹ * x') := by
        rw [← map_mul, mul_inv_cancel_left]
      exact ⟨by rw [heq0]; exact mul_mem hx0 hdiff0, mooreBoundaries_le_mooreSub G k ⟨x', hx'M, rfl⟩⟩
    rw [hbd_simp_eq] at hbB ⊢
    -- Since H.sub (k+1) is normal in G.obj (k+1), b = b0 * h0 with b0 ∈ B_{k+1}(G), h0 ∈ H_{k+1}
    -- And x = x' * h1⁻¹ with x' ∈ Z_{k+1}(G, H), h1 ∈ H_{k+1}
    have hmem_sup : ∀ z, z ∈ mooreBoundaries G (k + 1) ⊔ H.sub (k + 1) ↔
        ∃ b0 ∈ mooreBoundaries G (k + 1), ∃ h0 ∈ H.sub (k + 1), z = b0 * h0 := by
      intro z
      constructor
      · intro hz
        let S : Subgroup (G.obj (k + 1)) := {
          carrier := { w | ∃ b0 ∈ mooreBoundaries G (k + 1), ∃ h0 ∈ H.sub (k + 1), w = b0 * h0 }
          one_mem' := ⟨1, one_mem _, 1, one_mem _, (mul_one 1).symm⟩
          mul_mem' := by
            rintro _ _ ⟨b1, hb1, h1, hh1, rfl⟩ ⟨b2, hb2, h2, hh2, rfl⟩
            refine ⟨b1 * b2, mul_mem hb1 hb2, b2⁻¹ * h1 * b2 * h2,
              mul_mem ((hN (k + 1)).conj_mem' h1 hh1 b2) hh2, ?_⟩
            simp only [mul_assoc, mul_inv_cancel_left]
          inv_mem' := by
            rintro _ ⟨b0, hb0, h0, hh0, rfl⟩
            refine ⟨b0⁻¹, inv_mem hb0, b0 * h0⁻¹ * b0⁻¹, (hN (k + 1)).conj_mem h0⁻¹ (inv_mem hh0) b0, ?_⟩
            simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        }
        exact (sup_le (fun u hu => ⟨u, hu, 1, one_mem _, (mul_one u).symm⟩)
          (fun v hv => ⟨1, one_mem _, v, hv, (one_mul v).symm⟩) : _ ≤ S) hz
      · rintro ⟨b0, hb0, h0, hh0, rfl⟩
        exact mul_mem (Subgroup.mem_sup_left hb0) (Subgroup.mem_sup_right hh0)
    rcases (hmem_sup b).mp hbB with ⟨b0, hb0, h0, hh0, rfl⟩
    have hx'b0 : x' * b0 * x'⁻¹ ∈ mooreBoundaries G (k + 1) :=
      (mooreBoundaries_normal_in_mooreSub G (k + 1)).conj_mem
        ⟨b0, mooreBoundaries_le_mooreSub G (k + 1) hb0⟩ hb0 ⟨x', hx'M⟩
    have hrem : (x' * b0 * x'⁻¹)⁻¹ * (x * (b0 * h0) * x⁻¹) ∈ H.sub (k + 1) := by
      let h1 := x⁻¹ * x'
      have hx_eq : x = x' * h1⁻¹ := by
        dsimp only [h1]; rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hx_eq]
      have h1_mem : h1 ∈ H.sub (k + 1) := hx'H
      have hA : x' * (b0⁻¹ * h1⁻¹ * b0) * x'⁻¹ ∈ H.sub (k + 1) :=
        (hN (k + 1)).conj_mem _ ((hN (k + 1)).conj_mem' _ (inv_mem h1_mem) b0) x'
      have hB : x' * (h0 * h1) * x'⁻¹ ∈ H.sub (k + 1) :=
        (hN (k + 1)).conj_mem _ (mul_mem hh0 h1_mem) x'
      have heq : (x' * b0 * x'⁻¹)⁻¹ * (x' * h1⁻¹ * (b0 * h0) * (x' * h1⁻¹)⁻¹) =
          (x' * (b0⁻¹ * h1⁻¹ * b0) * x'⁻¹) * (x' * (h0 * h1) * x'⁻¹) := by
        simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
      rw [heq]
      exact mul_mem hA hB
    rw [hmem_sup]
    exact ⟨x' * b0 * x'⁻¹, hx'b0, _, hrem, by change x * (b0 * h0) * x⁻¹ = _; simp only [mul_inv_cancel_left]⟩
  refine ⟨hN1, hN2, ?_⟩
  let := hN1
  let := hN2
  -- Inclusion relMooreCycles G H k → simpNormClosCycles G H k
  have hcyc_le : relMooreCycles G H k ≤ simpNormClosCycles G H k := by
    intro x hx
    refine ⟨?_, ?_⟩
    · change x ∈ ⨅ i : Fin (k + 1), Subgroup.comap (G.face k i.succ) (simpNormClos G H k)
      rw [Subgroup.mem_iInf]
      intro i
      rw [Subgroup.mem_comap, mem_mooreSub_succ.mp hx.1 i]
      exact one_mem _
    · change G.face k 0 x ∈ simpNormClos G H k
      rw [simpNormClos_eq_sub hN]
      exact hx.2.1
  let incl : relMooreCycles G H k →* simpNormClosCycles G H k := Subgroup.inclusion hcyc_le
  let f : (relMooreCycles G H k ⧸ (relMooreBoundaries G H k).subgroupOf (relMooreCycles G H k)) →*
      (simpNormClosCycles G H k ⧸ (simpNormClosBoundaries G H k).subgroupOf (simpNormClosCycles G H k)) :=
    QuotientGroup.map _ _ incl (by
      rintro ⟨x, hx⟩ hxB
      rw [Subgroup.mem_comap]
      rw [Subgroup.mem_subgroupOf] at hxB ⊢
      rw [hbd_simp_eq]
      rcases (mem_relMooreBoundaries_iff G H k).mp hxB with ⟨b, hb, h, hh, rfl⟩
      exact mul_mem (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right hh.1))
  have hbij : Function.Bijective f := by
    constructor
    · -- Injective
      intro q1 q2 hq
      refine Quotient.inductionOn₂' q1 q2 (fun a b hab => ?_) hq
      change QuotientGroup.mk (incl a) = QuotientGroup.mk (incl b) at hab
      rw [QuotientGroup.eq] at hab ⊢
      rw [Subgroup.mem_subgroupOf] at hab ⊢
      change a.1⁻¹ * b.1 ∈ simpNormClosBoundaries G H k at hab
      rw [hbd_simp_eq] at hab
      -- Write a.1⁻¹ * b.1 = b0 * h0 with b0 ∈ B_{k+1}(G) and h0 ∈ H_{k+1}
      have hmem_sup : ∀ z, z ∈ mooreBoundaries G (k + 1) ⊔ H.sub (k + 1) →
          ∃ b0 ∈ mooreBoundaries G (k + 1), ∃ h0 ∈ H.sub (k + 1), z = b0 * h0 := by
        intro z hz
        let S : Subgroup (G.obj (k + 1)) := {
          carrier := { w | ∃ b0 ∈ mooreBoundaries G (k + 1), ∃ h0 ∈ H.sub (k + 1), w = b0 * h0 }
          one_mem' := ⟨1, one_mem _, 1, one_mem _, (mul_one 1).symm⟩
          mul_mem' := by
            rintro _ _ ⟨b1, hb1, h1, hh1, rfl⟩ ⟨b2, hb2, h2, hh2, rfl⟩
            refine ⟨b1 * b2, mul_mem hb1 hb2, b2⁻¹ * h1 * b2 * h2,
              mul_mem ((hN (k + 1)).conj_mem' h1 hh1 b2) hh2, ?_⟩
            simp only [mul_assoc, mul_inv_cancel_left]
          inv_mem' := by
            rintro _ ⟨b0, hb0, h0, hh0, rfl⟩
            refine ⟨b0⁻¹, inv_mem hb0, b0 * h0⁻¹ * b0⁻¹, (hN (k + 1)).conj_mem h0⁻¹ (inv_mem hh0) b0, ?_⟩
            simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        }
        exact (sup_le (fun u hu => ⟨u, hu, 1, one_mem _, (mul_one u).symm⟩)
          (fun v hv => ⟨1, one_mem _, v, hv, (one_mul v).symm⟩) : _ ≤ S) hz
      rcases hmem_sup _ hab with ⟨b0, hb0, h0, hh0, heq⟩
      have hh0_moore : h0 ∈ mooreSub G (k + 1) := by
        have h1 : h0 = b0⁻¹ * (a.1⁻¹ * b.1) := by rw [heq, inv_mul_cancel_left]
        rw [h1]
        exact mul_mem (inv_mem (mooreBoundaries_le_mooreSub G (k + 1) hb0))
          (mul_mem (inv_mem a.2.1) b.2.1)
      change a.1⁻¹ * b.1 ∈ relMooreBoundaries G H k
      rw [heq]
      exact mul_mem (Subgroup.mem_sup_left hb0) (Subgroup.mem_sup_right ⟨hh0, hh0_moore⟩)
    · -- Surjective
      intro q
      refine Quotient.inductionOn' q (fun ⟨x, hx⟩ => ?_)
      rcases moore_exact_normal hN (k + 1) x hx.1 with ⟨x', hx'M, hx'H⟩
      have hx'_cyc : x' ∈ relMooreCycles G H k := by
        refine ⟨hx'M, ?_⟩
        change G.face k 0 x' ∈ subMooreSub G H k
        have hx0 : G.face k 0 x ∈ H.sub k := by
          have h : G.face k 0 x ∈ simpNormClos G H k := hx.2
          rwa [simpNormClos_eq_sub hN] at h
        have hdiff0 : G.face k 0 (x⁻¹ * x') ∈ H.sub k := H.face_mem k 0 hx'H
        have heq0 : G.face k 0 x' = G.face k 0 x * G.face k 0 (x⁻¹ * x') := by
          rw [← map_mul, mul_inv_cancel_left]
        exact ⟨by rw [heq0]; exact mul_mem hx0 hdiff0, mooreBoundaries_le_mooreSub G k ⟨x', hx'M, rfl⟩⟩
      refine ⟨QuotientGroup.mk ⟨x', hx'_cyc⟩, ?_⟩
      change QuotientGroup.mk (incl ⟨x', hx'_cyc⟩) = QuotientGroup.mk ⟨x, hx⟩
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      change x'⁻¹ * x ∈ simpNormClosBoundaries G H k
      rw [hbd_simp_eq]
      exact Subgroup.mem_sup_right (by simpa using inv_mem hx'H)
  exact ⟨MulEquiv.ofBijective f hbij⟩

-- ============================================================================
-- Part 4: Counterexample via E(A₄) and constant subgroup L = {1, (12)(34)}
-- ============================================================================

-- A₄ = (Bool × Bool) ⋊ Fin 3 with C₃-action φ(a, b) = (b, xor a b)
private def a4Act : Fin 3 → Bool × Bool → Bool × Bool
  | ⟨0, _⟩, p => p
  | ⟨1, _⟩, (a, b) => (b, xor a b)
  | ⟨2, _⟩, (a, b) => (xor a b, a)

private def v4Add (p q : Bool × Bool) : Bool × Bool := (xor p.1 q.1, xor p.2 q.2)

private abbrev A4 := (Bool × Bool) × Fin 3

private def a4Mul (x y : A4) : A4 :=
  (v4Add x.1 (a4Act x.2 y.1), ⟨(x.2.val + y.2.val) % 3, Nat.mod_lt _ (by omega)⟩)

private def a4One : A4 := ((false, false), ⟨0, by omega⟩)

private def a4Inv (x : A4) : A4 :=
  let cInv : Fin 3 := ⟨(3 - x.2.val) % 3, Nat.mod_lt _ (by omega)⟩
  (a4Act cInv x.1, cInv)

private instance : Group A4 where
  mul := a4Mul
  one := a4One
  inv := a4Inv
  mul_assoc := by
    rintro ⟨⟨a1, b1⟩, c1⟩ ⟨⟨a2, b2⟩, c2⟩ ⟨⟨a3, b3⟩, c3⟩
    revert a1 b1 c1 a2 b2 c2 a3 b3 c3; decide
  one_mul := by
    rintro ⟨⟨a, b⟩, c⟩; revert a b c; decide
  mul_one := by
    rintro ⟨⟨a, b⟩, c⟩; revert a b c; decide
  inv_mul_cancel := by
    rintro ⟨⟨a, b⟩, c⟩; revert a b c; decide

-- Contractible simplicial group E(A₄) with obj n = Fin (n + 1) → A4
private def simFace {n : Nat} (i : Fin (n + 2)) (k : Fin (n + 1)) : Fin (n + 2) :=
  if k.val < i.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

private def simDegen {n : Nat} (i : Fin (n + 1)) (k : Fin (n + 2)) : Fin (n + 1) :=
  if h : k.val ≤ i.val then ⟨k.val, Nat.lt_of_le_of_lt h i.isLt⟩ else ⟨k.val - 1, by omega⟩

private lemma simFace_val {n : Nat} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (simFace i k).val = if k.val < i.val then k.val else k.val + 1 := by
  unfold simFace; split <;> rfl

private lemma simDegen_val {n : Nat} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    (simDegen i k).val = if k.val ≤ i.val then k.val else k.val - 1 := by
  unfold simDegen; split <;> rfl

private abbrev eA4 : SimpGroup where
  obj n := Fin (n + 1) → A4
  grp _ := inferInstance
  face n i := {
    toFun := fun f k => f (simFace i k)
    map_one' := rfl
    map_mul' := fun _ _ => rfl
  }
  degen n i := {
    toFun := fun f k => f (simDegen i k)
    map_one' := rfl
    map_mul' := fun _ _ => rfl
  }
  face_face n i j hij x := by
    funext k
    change x (simFace j (simFace ⟨i.val, by omega⟩ k)) = x (simFace i (simFace ⟨j.val - 1, by omega⟩ k))
    congr 1; apply Fin.ext
    simp only [simFace_val]; split_ifs <;> omega
  face_degen_lt n i j hij x := by
    funext k
    change x (simDegen j (simFace i k)) = x (simFace ⟨i.val, by omega⟩ (simDegen ⟨j.val - 1, by omega⟩ k))
    congr 1; apply Fin.ext
    simp only [simFace_val, simDegen_val]; split_ifs <;> omega
  face_degen_eq n j x := by
    funext k
    change x (simDegen j (simFace j.castSucc k)) = x k
    congr 1; apply Fin.ext
    simp only [simFace_val, simDegen_val, Fin.val_castSucc]; split_ifs <;> omega
  face_degen_succ n j x := by
    funext k
    change x (simDegen j (simFace j.succ k)) = x k
    congr 1; apply Fin.ext
    simp only [simFace_val, simDegen_val, Fin.val_succ]; split_ifs <;> omega
  face_degen_gt n i j hij x := by
    funext k
    change x (simDegen j (simFace i k)) = x (simFace ⟨i.val - 1, by omega⟩ (simDegen ⟨j.val, by omega⟩ k))
    congr 1; apply Fin.ext
    simp only [simFace_val, simDegen_val]; split_ifs <;> omega
  degen_degen n i j hij x := by
    funext k
    change x (simDegen j (simDegen i.castSucc k)) = x (simDegen i (simDegen j.succ k))
    congr 1; apply Fin.ext
    simp only [simDegen_val, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega

-- Constant simplicial subgroup H = const(L) where L = {((false, false), 0), ((true, false), 0)}
private def inL (x : A4) : Prop := x.1.2 = false ∧ x.2.val = 0

private def hSub (n : Nat) : Subgroup (eA4.obj n) where
  carrier := { f | (∀ k : Fin (n + 1), f k = f 0) ∧ inL (f 0) }
  one_mem' := ⟨fun _ => rfl, rfl, rfl⟩
  mul_mem' := by
    rintro f g ⟨hf, hfL⟩ ⟨hg, hgL⟩
    refine ⟨fun k => by change f k * g k = f 0 * g 0; rw [hf k, hg k], ?_⟩
    change inL (a4Mul (f 0) (g 0))
    rcases hf0 : f 0 with ⟨⟨a1, b1⟩, ⟨c1, hc1⟩⟩
    rcases hg0 : g 0 with ⟨⟨a2, b2⟩, ⟨c2, hc2⟩⟩
    rw [hf0] at hfL; rw [hg0] at hgL
    dsimp only [inL] at hfL hgL
    rcases hfL with ⟨rfl, rfl⟩; rcases hgL with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  inv_mem' := by
    rintro f ⟨hf, hfL⟩
    refine ⟨fun k => by change (f k)⁻¹ = (f 0)⁻¹; rw [hf k], ?_⟩
    change inL (a4Inv (f 0))
    rcases hf0 : f 0 with ⟨⟨a1, b1⟩, ⟨c1, hc1⟩⟩
    rw [hf0] at hfL
    dsimp only [inL] at hfL
    rcases hfL with ⟨rfl, rfl⟩
    cases a1 <;> simp [inL, a4Inv, a4Act]

private def hSimp : SimpSubgroup eA4 where
  sub := hSub
  face_mem n i f hf := ⟨fun k => by
    change f (simFace i k) = f (simFace i 0)
    rw [hf.1 (simFace i k), hf.1 (simFace i 0)],
    by change inL (f (simFace i 0)); rw [hf.1 (simFace i 0)]; exact hf.2⟩
  degen_mem n i f hf := ⟨fun k => by
    change f (simDegen i k) = f (simDegen i 0)
    rw [hf.1 (simDegen i k), hf.1 (simDegen i 0)],
    by change inL (f (simDegen i 0)); rw [hf.1 (simDegen i 0)]; exact hf.2⟩

private lemma part4 :
    ∃ (G : SimpGroup) (H : SimpSubgroup G),
      (∃ (hN : ((relMooreBoundaries G H 0).subgroupOf (relMooreCycles G H 0)).Normal),
        letI := hN
        Nonempty
          ((relMooreCycles G H 0 ⧸
              (relMooreBoundaries G H 0).subgroupOf (relMooreCycles G H 0)) ≃ Fin 2)) ∧
      (∃ (hN : ((normClosQuotBoundaries G H 0).subgroupOf (normClosQuotCycles G H 0)).Normal),
        letI := hN
        Nonempty
          ((normClosQuotCycles G H 0 ⧸
              (normClosQuotBoundaries G H 0).subgroupOf (normClosQuotCycles G H 0)) ≃ Fin 4)) ∧
      (simpNormClosCycles G H 0 ≤ simpNormClosBoundaries G H 0) := by
  refine ⟨eA4, hSimp, ?_, ?_, ?_⟩
  · -- |π_1^{rel}(eA4, hSimp)| = 2
    have hN := (part2 eA4 hSimp 0).2.1
    refine ⟨hN, ?_⟩
    let := hN
    -- B_1(eA4) = ⊥ and N_1(hSimp) = ⊥, so relMooreBoundaries eA4 hSimp 0 = ⊥
    have hB0 : relMooreBoundaries eA4 hSimp 0 = ⊥ := by
      rw [eq_bot_iff]
      apply sup_le
      · rintro _ ⟨y, hy, rfl⟩
        rw [Subgroup.mem_bot]
        rw [SetLike.mem_coe, mem_mooreSub_succ] at hy
        have h1 := hy 0
        have h2 := hy 1
        funext k
        rcases k with ⟨v, hv⟩
        have hv2 : v = 0 ∨ v = 1 := by omega
        rcases hv2 with rfl | rfl
        · exact congrFun h2 ⟨1, by omega⟩
        · exact congrFun h1 ⟨1, by omega⟩
      · rintro f ⟨hfH, hfM⟩
        rw [Subgroup.mem_bot]
        have h1 := (mem_mooreSub_succ.mp hfM) 0
        have hf0 : f 0 = 1 := congrFun h1 0
        funext k
        rw [hfH.1 k, hf0]
        rfl
    -- Z_1(eA4, hSimp) = { f : Fin 2 → A4 | f 0 = 1 ∧ inL (f 1) } ≃ Fin 2
    let toFin2 : relMooreCycles eA4 hSimp 0 → Fin 2 :=
      fun x => if (x.1 ⟨1, by omega⟩).1.1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let fromFin2 : Fin 2 → relMooreCycles eA4 hSimp 0 :=
      fun i => ⟨fun k => if k.val = 0 then 1 else ((i.val == 1, false), ⟨0, by omega⟩), by
        refine ⟨mem_mooreSub_succ.mpr (fun j => by
          have hj : j = 0 := Fin.ext (by omega)
          subst hj; funext x
          rcases x with ⟨v, hv⟩
          have hv0 : v = 0 := by omega
          subst hv0; rfl), ?_⟩
        refine ⟨⟨fun _ => rfl, ?_⟩, trivial⟩
        exact ⟨rfl, rfl⟩⟩
    have hbij : Function.Bijective (fun q : relMooreCycles eA4 hSimp 0 ⧸
        (relMooreBoundaries eA4 hSimp 0).subgroupOf (relMooreCycles eA4 hSimp 0) =>
        Quotient.lift toFin2 (fun a b hab => by
          have hmem : a⁻¹ * b ∈ (relMooreBoundaries eA4 hSimp 0).subgroupOf (relMooreCycles eA4 hSimp 0) :=
            QuotientGroup.leftRel_apply.mp hab
          rw [Subgroup.mem_subgroupOf, hB0, Subgroup.mem_bot] at hmem
          have heq : a = b := by
            apply Subtype.ext
            have : a.1⁻¹ * b.1 = 1 := hmem
            calc a.1 = a.1 * (a.1⁻¹ * b.1) := by rw [this, mul_one]
              _ = b.1 := by rw [← mul_assoc, mul_inv_cancel, one_mul]
          rw [heq]) q) := by
      constructor
      · intro q1 q2 hq
        refine Quotient.inductionOn₂' q1 q2 (fun a b hab => ?_) hq
        change toFin2 a = toFin2 b at hab
        have hfeq : a = b := by
          apply Subtype.ext
          funext k
          rcases k with ⟨v, hv⟩
          have hv2 : v = 0 ∨ v = 1 := by omega
          rcases hv2 with rfl | rfl
          · have ha0 : a.1 0 = 1 := congrFun (mem_mooreSub_succ.mp a.2.1 0) 0
            have hb0 : b.1 0 = 1 := congrFun (mem_mooreSub_succ.mp b.2.1 0) 0
            exact ha0.trans hb0.symm
          · have haL : inL (a.1 ⟨1, by omega⟩) := a.2.2.1.2
            have hbL : inL (b.1 ⟨1, by omega⟩) := b.2.2.1.2
            dsimp only [toFin2] at hab
            rcases ha1 : a.1 ⟨1, by omega⟩ with ⟨⟨aa, ab⟩, ⟨ac, hac⟩⟩
            rcases hb1 : b.1 ⟨1, by omega⟩ with ⟨⟨ba, bb⟩, ⟨bc, hbc⟩⟩
            rw [ha1] at haL hab; rw [hb1] at hbL hab
            dsimp only [inL] at haL hbL
            rcases haL with ⟨rfl, rfl⟩; rcases hbL with ⟨rfl, rfl⟩
            cases aa <;> cases ba <;> simp at hab ⊢
        rw [hfeq]
      · intro i
        refine ⟨QuotientGroup.mk (fromFin2 i), ?_⟩
        rcases i with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl <;> rfl
    exact ⟨Equiv.ofBijective _ hbij⟩
  · -- |H_1(N(eA4)/N)| = 4
    -- First show mooreNormClosAmb eA4 hSimp 0 = { f : Fin 1 → A4 | (f 0).2.val = 0 } (V₄)
    have hN0_eq : ∀ f : eA4.obj 0, f ∈ mooreNormClosAmb eA4 hSimp 0 ↔ (f 0).2.val = 0 := by
      intro f
      let V4 : Subgroup (eA4.obj 0) := {
        carrier := { g | (g 0).2.val = 0 }
        one_mem' := rfl
        mul_mem' := by
          intro g1 g2 h1 h2
          change ((g1 0).2.val + (g2 0).2.val) % 3 = 0
          rw [h1, h2]
        inv_mem' := by
          intro g h
          change (3 - (g 0).2.val) % 3 = 0
          rw [h]
      }
      have hV4_norm : V4.Normal := by
        constructor
        intro g hg h
        change (((h 0).2.val + (g 0).2.val) % 3 + (3 - (h 0).2.val) % 3) % 3 = 0
        have hc : (h 0).2.val < 3 := (h 0).2.isLt
        have : (g 0).2.val = 0 := hg
        rw [this]; omega
      constructor
      · intro hf
        unfold mooreNormClosAmb at hf
        rcases hf with ⟨⟨g, _⟩, hg, rfl⟩
        have hle : normalClosureSub ((hSimp.sub 0).subgroupOf (mooreSub eA4 0)) ≤
            V4.subgroupOf (mooreSub eA4 0) := by
          apply normalClosureSub_le
          · constructor; rintro ⟨a, _⟩ ha ⟨b, _⟩; exact hV4_norm.conj_mem a ha b
          · rintro ⟨a, _⟩ ha; exact ha.2.2
        exact hle hg
      · intro hf
        unfold mooreNormClosAmb
        refine ⟨⟨f, trivial⟩, ?_, rfl⟩
        -- Every element of V4 is in normalClosureSub (hSimp.sub 0)
        have hN := normalClosureSub_normal ((hSimp.sub 0).subgroupOf (mooreSub eA4 0))
        have hgen1 : (⟨fun _ => ((true, false), ⟨0, by omega⟩), trivial⟩ : mooreSub eA4 0) ∈
            normalClosureSub ((hSimp.sub 0).subgroupOf (mooreSub eA4 0)) :=
          le_normalClosureSub _ ⟨fun _ => rfl, rfl, rfl⟩
        have hgen2 : (⟨fun _ => ((false, true), ⟨0, by omega⟩), trivial⟩ : mooreSub eA4 0) ∈
            normalClosureSub ((hSimp.sub 0).subgroupOf (mooreSub eA4 0)) := by
          have hc := hN.conj_mem _ hgen1 ⟨fun _ => ((false, false), ⟨1, by omega⟩), trivial⟩
          have heq : (⟨fun _ => ((false, false), ⟨1, by omega⟩), trivial⟩ : mooreSub eA4 0) *
              ⟨fun _ => ((true, false), ⟨0, by omega⟩), trivial⟩ *
              (⟨fun _ => ((false, false), ⟨1, by omega⟩), trivial⟩ : mooreSub eA4 0)⁻¹ =
              ⟨fun _ => ((false, true), ⟨0, by omega⟩), trivial⟩ := by
            apply Subtype.ext; funext _
            change a4Mul (a4Mul ((false, false), ⟨1, by omega⟩) ((true, false), ⟨0, by omega⟩))
              (a4Inv ((false, false), ⟨1, by omega⟩)) = ((false, true), ⟨0, by omega⟩)
            simp [a4Mul, a4Inv, a4Act, v4Add]
          rwa [heq] at hc
        have hgen3 : (⟨fun _ => ((true, true), ⟨0, by omega⟩), trivial⟩ : mooreSub eA4 0) ∈
            normalClosureSub ((hSimp.sub 0).subgroupOf (mooreSub eA4 0)) := by
          have hm := mul_mem hgen1 hgen2
          have heq : (⟨fun _ => ((true, false), ⟨0, by omega⟩), trivial⟩ : mooreSub eA4 0) *
              ⟨fun _ => ((false, true), ⟨0, by omega⟩), trivial⟩ =
              ⟨fun _ => ((true, true), ⟨0, by omega⟩), trivial⟩ := by
            apply Subtype.ext; funext _
            change a4Mul ((true, false), ⟨0, by omega⟩) ((false, true), ⟨0, by omega⟩) =
              ((true, true), ⟨0, by omega⟩)
            rfl
          rwa [heq] at hm
        have hf_eq : (⟨f, trivial⟩ : mooreSub eA4 0) = ⟨fun _ => f 0, trivial⟩ := by
          apply Subtype.ext; funext k; have : k = 0 := Fin.ext (by omega); subst this; rfl
        rw [hf_eq]
        rcases hf0 : f 0 with ⟨⟨a, b⟩, ⟨c, hc⟩⟩
        rw [hf0] at hf
        dsimp only at hf
        subst hf
        cases a <;> cases b
        · exact one_mem _
        · exact hgen2
        · exact hgen1
        · exact hgen3
    have hB0 : normClosQuotBoundaries eA4 hSimp 0 = ⊥ := by
      rw [eq_bot_iff]
      apply sup_le
      · rintro _ ⟨y, hy, rfl⟩
        rw [Subgroup.mem_bot]
        rw [SetLike.mem_coe, mem_mooreSub_succ] at hy
        funext k; rcases k with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · exact congrFun (hy 1) ⟨1, by omega⟩
        · exact congrFun (hy 0) ⟨1, by omega⟩
      · rintro _ ⟨⟨y, hyM⟩, hyN, rfl⟩
        rw [Subgroup.mem_bot]
        have hle : normalClosureSub ((hSimp.sub 1).subgroupOf (mooreSub eA4 1)) ≤ ⊥ := by
          apply normalClosureSub_le ⟨fun a ha g => by
            rw [Subgroup.mem_bot] at ha ⊢; rw [ha, mul_one, mul_inv_cancel]⟩
          rintro ⟨z, hzM⟩ hzH
          rw [Subgroup.mem_subgroupOf] at hzH
          rw [Subgroup.mem_bot]
          apply Subtype.ext
          have h0 : z 0 = 1 := congrFun (mem_mooreSub_succ.mp hzM 0) 0
          funext k; exact (hzH.1 k).trans h0
        exact congrArg Subtype.val (hle hyN)
    have hN : ((normClosQuotBoundaries eA4 hSimp 0).subgroupOf (normClosQuotCycles eA4 hSimp 0)).Normal := by
      rw [hB0]; constructor; rintro ⟨a, _⟩ ha ⟨b, _⟩
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_bot] at ha ⊢
      change a = 1 at ha; change b * a * b⁻¹ = 1; rw [ha, mul_one, mul_inv_cancel]
    refine ⟨hN, ?_⟩
    let := hN
    let toFin4 : normClosQuotCycles eA4 hSimp 0 → Fin 4 := fun x =>
      let p := (x.1 ⟨1, by omega⟩).1
      ⟨(if p.1 then 2 else 0) + (if p.2 then 1 else 0), by split <;> split <;> omega⟩
    let fromFin4 : Fin 4 → normClosQuotCycles eA4 hSimp 0 := fun i =>
      ⟨fun k => if k.val = 0 then 1 else ((i.val / 2 == 1, i.val % 2 == 1), ⟨0, by omega⟩), by
        refine ⟨mem_mooreSub_succ.mpr (fun j => by
          have hj : j = 0 := Fin.ext (by omega); subst hj; funext x
          rcases x with ⟨v, hv⟩; have hv0 : v = 0 := (by omega); subst hv0; rfl), ?_⟩
        exact (hN0_eq _).mpr rfl⟩
    have hbij : Function.Bijective (fun q : normClosQuotCycles eA4 hSimp 0 ⧸
        (normClosQuotBoundaries eA4 hSimp 0).subgroupOf (normClosQuotCycles eA4 hSimp 0) =>
        Quotient.lift toFin4 (fun a b hab => by
          have hmem : a⁻¹ * b ∈ (normClosQuotBoundaries eA4 hSimp 0).subgroupOf (normClosQuotCycles eA4 hSimp 0) :=
            QuotientGroup.leftRel_apply.mp hab
          rw [Subgroup.mem_subgroupOf, hB0, Subgroup.mem_bot] at hmem
          have heq : a = b := by
            apply Subtype.ext
            have : a.1⁻¹ * b.1 = 1 := hmem
            calc a.1 = a.1 * (a.1⁻¹ * b.1) := by rw [this, mul_one]
              _ = b.1 := by rw [← mul_assoc, mul_inv_cancel, one_mul]
          rw [heq]) q) := by
      constructor
      · intro q1 q2 hq
        refine Quotient.inductionOn₂' q1 q2 (fun a b hab => ?_) hq
        change toFin4 a = toFin4 b at hab
        have hfeq : a = b := by
          apply Subtype.ext; funext k
          rcases k with ⟨v, hv⟩
          have : v = 0 ∨ v = 1 := by omega
          rcases this with rfl | rfl
          · exact (congrFun (mem_mooreSub_succ.mp a.2.1 0) 0).trans
              (congrFun (mem_mooreSub_succ.mp b.2.1 0) 0).symm
          · have ha0 : (a.1 ⟨1, by omega⟩).2.val = 0 := (hN0_eq _).mp a.2.2
            have hb0 : (b.1 ⟨1, by omega⟩).2.val = 0 := (hN0_eq _).mp b.2.2
            dsimp only [toFin4] at hab
            rcases ha1 : a.1 ⟨1, by omega⟩ with ⟨⟨aa, ab⟩, ⟨ac, hac⟩⟩
            rcases hb1 : b.1 ⟨1, by omega⟩ with ⟨⟨ba, bb⟩, ⟨bc, hbc⟩⟩
            rw [ha1] at ha0 hab; rw [hb1] at hb0 hab
            dsimp only at ha0 hb0
            subst ha0; subst hb0
            cases aa <;> cases ab <;> cases ba <;> cases bb <;> simp at hab ⊢
        rw [hfeq]
      · intro i
        refine ⟨QuotientGroup.mk (fromFin4 i), ?_⟩
        rcases i with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;>
          (change toFin4 (fromFin4 _) = _; dsimp only [toFin4, fromFin4]; simp)
    exact ⟨Equiv.ofBijective _ hbij⟩
  · -- simpNormClosCycles eA4 hSimp 0 ≤ simpNormClosBoundaries eA4 hSimp 0
    -- Show simpNormClos eA4 hSimp 1 contains every (x, y) with x.2 = 0 and y.2 = 0
    intro f hf
    apply Subgroup.mem_sup_right
    have hV4_0 : ∀ g : eA4.obj 0, g ∈ simpNormClos eA4 hSimp 0 → (g 0).2.val = 0 := by
      intro g hg
      let V4 : Subgroup (eA4.obj 0) := {
        carrier := { z | (z 0).2.val = 0 }
        one_mem' := rfl
        mul_mem' := fun {g1 g2} h1 h2 => by change ((g1 0).2.val + (g2 0).2.val) % 3 = 0; rw [h1, h2]
        inv_mem' := fun {z} h => by change (3 - (z 0).2.val) % 3 = 0; rw [h]
      }
      have hV4_norm : V4.Normal := by
        constructor; intro z hz h
        change (((h 0).2.val + (z 0).2.val) % 3 + (3 - (h 0).2.val) % 3) % 3 = 0
        have : (h 0).2.val < 3 := (h 0).2.isLt; have : (z 0).2.val = 0 := hz; rw [this]; omega
      exact normalClosureSub_le hV4_norm (fun z (hz : z ∈ hSub 0) => hz.2.2) hg
    have hf0 : (f 0).2.val = 0 := by
      have h : f ∈ ⨅ i : Fin 1, Subgroup.comap (eA4.face 0 i.succ) (simpNormClos eA4 hSimp 0) := hf.1
      rw [Subgroup.mem_iInf] at h
      exact hV4_0 _ (h 0)
    have hf1 : (f ⟨1, by omega⟩).2.val = 0 := hV4_0 _ hf.2
    -- Generate all of V₄ × V₄ inside simpNormClos eA4 hSimp 1
    have hN1 := normalClosureSub_normal (hSimp.sub 1)
    let genDiag : eA4.obj 1 := fun _ => ((true, false), ⟨0, by omega⟩)
    have hdiag : genDiag ∈ simpNormClos eA4 hSimp 1 :=
      le_normalClosureSub _ ⟨fun _ => rfl, rfl, rfl⟩
    let rot1 : eA4.obj 1 := fun k => if k.val = 0 then 1 else ((false, false), ⟨1, by omega⟩)
    let rot0 : eA4.obj 1 := fun k => if k.val = 0 then ((false, false), ⟨1, by omega⟩) else 1
    let v0_11 : eA4.obj 1 := fun k => if k.val = 0 then 1 else ((true, true), ⟨0, by omega⟩)
    let v0_10 : eA4.obj 1 := fun k => if k.val = 0 then 1 else ((true, false), ⟨0, by omega⟩)
    let v0_01 : eA4.obj 1 := fun k => if k.val = 0 then 1 else ((false, true), ⟨0, by omega⟩)
    let v10_0 : eA4.obj 1 := fun k => if k.val = 0 then ((true, false), ⟨0, by omega⟩) else 1
    let v01_0 : eA4.obj 1 := fun k => if k.val = 0 then ((false, true), ⟨0, by omega⟩) else 1
    let v11_0 : eA4.obj 1 := fun k => if k.val = 0 then ((true, true), ⟨0, by omega⟩) else 1
    have h_0_11 : v0_11 ∈ simpNormClos eA4 hSimp 1 := by
      have h1 := mul_mem hdiag (hN1.conj_mem genDiag hdiag rot1)
      have heq : genDiag * (rot1 * genDiag * rot1⁻¹) = v0_11 := by
        funext k; rcases k with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · change a4Mul (genDiag 0) (a4Mul (a4Mul (rot1 0) (genDiag 0)) (a4Inv (rot1 0))) = v0_11 0
          dsimp only [genDiag, rot1, v0_11]; simp; rfl
        · change a4Mul (genDiag ⟨1, hv⟩) (a4Mul (a4Mul (rot1 ⟨1, hv⟩) (genDiag ⟨1, hv⟩)) (a4Inv (rot1 ⟨1, hv⟩))) = v0_11 ⟨1, hv⟩
          dsimp only [genDiag, rot1, v0_11]; simp; rfl
      rwa [heq] at h1
    have h_0_10 : v0_10 ∈ simpNormClos eA4 hSimp 1 := by
      have h1 := hN1.conj_mem _ h_0_11 rot1
      have heq : rot1 * v0_11 * rot1⁻¹ = v0_10 := by
        funext k; rcases k with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · change a4Mul (a4Mul (rot1 0) (v0_11 0)) (a4Inv (rot1 0)) = v0_10 0
          dsimp only [rot1, v0_11, v0_10]; simp; rfl
        · change a4Mul (a4Mul (rot1 ⟨1, hv⟩) (v0_11 ⟨1, hv⟩)) (a4Inv (rot1 ⟨1, hv⟩)) = v0_10 ⟨1, hv⟩
          dsimp only [rot1, v0_11, v0_10]; simp; rfl
      rwa [heq] at h1
    have h_0_01 : v0_01 ∈ simpNormClos eA4 hSimp 1 := by
      have h1 := hN1.conj_mem _ h_0_10 rot1
      have heq : rot1 * v0_10 * rot1⁻¹ = v0_01 := by
        funext k; rcases k with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · change a4Mul (a4Mul (rot1 0) (v0_10 0)) (a4Inv (rot1 0)) = v0_01 0
          dsimp only [rot1, v0_10, v0_01]; simp; rfl
        · change a4Mul (a4Mul (rot1 ⟨1, hv⟩) (v0_10 ⟨1, hv⟩)) (a4Inv (rot1 ⟨1, hv⟩)) = v0_01 ⟨1, hv⟩
          dsimp only [rot1, v0_10, v0_01]; simp; rfl
      rwa [heq] at h1
    have h_10_0 : v10_0 ∈ simpNormClos eA4 hSimp 1 := by
      have h1 := mul_mem hdiag h_0_10
      have heq : genDiag * v0_10 = v10_0 := by
        funext k; rcases k with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · change a4Mul (genDiag 0) (v0_10 0) = v10_0 0
          dsimp only [genDiag, v0_10, v10_0]; simp; rfl
        · change a4Mul (genDiag ⟨1, hv⟩) (v0_10 ⟨1, hv⟩) = v10_0 ⟨1, hv⟩
          dsimp only [genDiag, v0_10, v10_0]; simp; rfl
      rwa [heq] at h1
    have h_01_0 : v01_0 ∈ simpNormClos eA4 hSimp 1 := by
      have h1 := hN1.conj_mem _ h_10_0 rot0
      have heq : rot0 * v10_0 * rot0⁻¹ = v01_0 := by
        funext k; rcases k with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · change a4Mul (a4Mul (rot0 0) (v10_0 0)) (a4Inv (rot0 0)) = v01_0 0
          dsimp only [rot0, v10_0, v01_0]; simp; rfl
        · change a4Mul (a4Mul (rot0 ⟨1, hv⟩) (v10_0 ⟨1, hv⟩)) (a4Inv (rot0 ⟨1, hv⟩)) = v01_0 ⟨1, hv⟩
          dsimp only [rot0, v10_0, v01_0]; simp; rfl
      rwa [heq] at h1
    have h_11_0 : v11_0 ∈ simpNormClos eA4 hSimp 1 := by
      have h1 := mul_mem h_10_0 h_01_0
      have heq : v10_0 * v01_0 = v11_0 := by
        funext k; rcases k with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · change a4Mul (v10_0 0) (v01_0 0) = v11_0 0
          dsimp only [v10_0, v01_0, v11_0]; simp; rfl
        · change a4Mul (v10_0 ⟨1, hv⟩) (v01_0 ⟨1, hv⟩) = v11_0 ⟨1, hv⟩
          dsimp only [v10_0, v01_0, v11_0]; simp; rfl
      rwa [heq] at h1
    -- Split f = f_left * f_right
    let fL : eA4.obj 1 := fun k => if k.val = 0 then f 0 else 1
    let fR : eA4.obj 1 := fun k => if k.val = 0 then 1 else f ⟨1, by omega⟩
    have hf_split : f = fL * fR := by
      funext k; rcases k with ⟨v, hv⟩; have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · change f 0 = f 0 * 1; rw [mul_one]
      · change f ⟨1, by omega⟩ = 1 * f ⟨1, by omega⟩; rw [one_mul]
    rw [hf_split]
    have hfL_mem : fL ∈ simpNormClos eA4 hSimp 1 := by
      rcases h0 : f 0 with ⟨⟨a, b⟩, ⟨c, hc⟩⟩
      rw [h0] at hf0; dsimp only at hf0; subst hf0
      have heq : fL = (fun k : Fin 2 => if k.val = 0 then ((a, b), ⟨0, by omega⟩) else 1) := by
        funext k; dsimp only [fL]; split
        · exact h0
        · rfl
      rw [heq]
      cases a <;> cases b
      · have h1 : (fun k : Fin 2 => if k.val = 0 then ((false, false), ⟨0, by omega⟩) else (1 : A4)) = (1 : eA4.obj 1) := by
          funext k; split <;> rfl
        rw [h1]; exact one_mem _
      · exact h_01_0
      · exact h_10_0
      · exact h_11_0
    have hfR_mem : fR ∈ simpNormClos eA4 hSimp 1 := by
      rcases h1 : f ⟨1, by omega⟩ with ⟨⟨a, b⟩, ⟨c, hc⟩⟩
      rw [h1] at hf1; dsimp only at hf1; subst hf1
      have heq : fR = (fun k : Fin 2 => if k.val = 0 then 1 else ((a, b), ⟨0, by omega⟩)) := by
        funext k; dsimp only [fR]; split
        · rfl
        · exact h1
      rw [heq]
      cases a <;> cases b
      · have h1' : (fun k : Fin 2 => if k.val = 0 then (1 : A4) else ((false, false), ⟨0, by omega⟩)) = (1 : eA4.obj 1) := by
          funext k; split <;> rfl
        rw [h1']; exact one_mem _
      · exact h_0_01
      · exact h_0_10
      · exact h_0_11
    exact mul_mem hfL_mem hfR_mem

end OMA.P_mo_242795

open OMA.P_mo_242795 in
theorem OMA.solution : type_of% @OMA.S_mo_242795.main :=
  ⟨fun G n => ⟨mooreBoundaries_le_mooreSub G n, mooreBoundaries_le_mooreCycles G n,
               mooreBoundaries_normal_in_mooreSub G n⟩,
   part2,
   part3,
   part4⟩

import OMAStatements.S_mo_402224
import Mathlib

namespace OMA.W292

abbrev V := Fin 2 → ℚ

def B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => 2 * x 0 * y 0 - x 0 * y 1 - x 1 * y 0 + 2 * x 1 * y 1)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring)

theorem B_apply (x y : V) :
    B x y = 2 * x 0 * y 0 - x 0 * y 1 - x 1 * y 0 + 2 * x 1 * y 1 := rfl

theorem B_inj : Function.Injective B := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 := LinearMap.congr_fun hx (Pi.single 0 1)
  have h1 := LinearMap.congr_fun hx (Pi.single 1 1)
  simp [B_apply] at h0 h1
  ext k; fin_cases k <;> simp <;> linarith

theorem B_flip_inj : Function.Injective B.flip := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 := LinearMap.congr_fun hx (Pi.single 0 1)
  have h1 := LinearMap.congr_fun hx (Pi.single 1 1)
  simp [B_apply] at h0 h1
  ext k; fin_cases k <;> simp <;> linarith

instance : B.IsPerfPair := LinearMap.IsPerfPair.of_injective B_inj B_flip_inj

def rt : Fin 6 → V := ![![1, 0], ![0, 1], ![1, 1], ![-1, 0], ![0, -1], ![-1, -1]]

theorem rt_inj : Function.Injective rt := by
  intro i j h
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  fin_cases i <;> fin_cases j <;> simp [rt] at h0 h1 ⊢
  all_goals (revert h0 h1; norm_num)

def rtE : Fin 6 ↪ V := ⟨rt, rt_inj⟩

def pf (i : Fin 6) : Fin 6 → Fin 6 :=
  ![![3, 2, 1, 0, 5, 4], ![2, 4, 0, 5, 1, 3], ![4, 3, 5, 1, 0, 2],
    ![3, 2, 1, 0, 5, 4], ![2, 4, 0, 5, 1, 3], ![4, 3, 5, 1, 0, 2]] i

theorem pf_inv : ∀ i, Function.Involutive (pf i) := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

def rp (i : Fin 6) : Equiv.Perm (Fin 6) := (pf_inv i).toPerm _

theorem refl_root : ∀ i j, rt j - B (rt j) (rt i) • rt i = rt (pf i j) := by
  intro i j
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [rt, pf, B_apply] <;> norm_num

theorem refl_coroot : ∀ i j, rt j - B (rt i) (rt j) • rt i = rt (pf i j) := by
  intro i j
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [rt, pf, B_apply] <;> norm_num

def P : RootPairing (Fin 6) ℚ V V where
  toLinearMap := B
  root := rtE
  coroot := rtE
  root_coroot_two := by intro i; fin_cases i <;> simp [rtE, rt, B_apply] <;> norm_num
  reflectionPerm := rp
  reflectionPerm_root := fun i j => refl_root i j
  reflectionPerm_coroot := fun i j => refl_coroot i j

theorem P_root (i : Fin 6) : P.root i = rt i := rfl
theorem P_coroot (i : Fin 6) : P.coroot i = rt i := rfl
theorem P_pairing (i j : Fin 6) : P.pairing i j = B (rt i) (rt j) := rfl

theorem span_rt : Submodule.span ℚ (Set.range rt) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = x 0 • rt 0 + x 1 • rt 1 := by
    ext k; fin_cases k <;> simp [rt]
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

instance : P.IsRootSystem where
  span_root_eq_top := span_rt
  span_coroot_eq_top := span_rt

instance : P.IsReduced := by
  constructor
  intro i j h
  rw [LinearIndependent.pair_iff] at h
  push Not at h
  obtain ⟨s, t, hst, hne⟩ := h
  have h0 := congr_fun hst 0
  have h1 := congr_fun hst 1
  rw [P_root, P_root] at hst ⊢
  rw [P_root, P_root] at h0 h1
  fin_cases i <;> fin_cases j <;> simp [rt] at h0 h1 ⊢
  all_goals exact absurd (show t = 0 by linarith) (hne (show s = 0 by linarith))

instance : P.IsCrystallographic := by
  constructor
  intro i j
  rw [P_pairing]
  fin_cases i <;> fin_cases j <;> simp [rt, B_apply]
  all_goals first
    | (refine ⟨0, ?_⟩; norm_num; done) | (refine ⟨1, ?_⟩; norm_num; done)
    | (refine ⟨-1, ?_⟩; norm_num; done)
    | (refine ⟨2, ?_⟩; norm_num; done) | (refine ⟨-2, ?_⟩; norm_num; done)

theorem linInd : LinearIndepOn ℚ rt ((({0, 1} : Finset (Fin 6))) : Set (Fin 6)) := by
  rw [Finset.coe_pair, LinearIndepOn.pair_iff _ (by decide)]
  intro c d h
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  simp [rt] at h0 h1
  exact ⟨h0, h1⟩

theorem mem_or (i : Fin 6) :
    rt i ∈ AddSubmonoid.closure (rt '' ((({0, 1} : Finset (Fin 6))) : Set (Fin 6))) ∨
    -rt i ∈ AddSubmonoid.closure (rt '' ((({0, 1} : Finset (Fin 6))) : Set (Fin 6))) := by
  have h0 : rt 0 ∈ AddSubmonoid.closure (rt '' ((({0, 1} : Finset (Fin 6))) : Set (Fin 6))) :=
    AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩
  have h1 : rt 1 ∈ AddSubmonoid.closure (rt '' ((({0, 1} : Finset (Fin 6))) : Set (Fin 6))) :=
    AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩
  have h2 := add_mem h0 h1
  have e2 : rt 0 + rt 1 = rt 2 := by ext k; fin_cases k <;> simp [rt]
  have e3 : -rt 3 = rt 0 := by ext k; fin_cases k <;> simp [rt]
  have e4 : -rt 4 = rt 1 := by ext k; fin_cases k <;> simp [rt]
  have e5 : -rt 5 = rt 2 := by ext k; fin_cases k <;> simp [rt]
  rw [e2] at h2
  fin_cases i
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inl h2
  · right; simp only [Fin.reduceFinMk, Fin.isValue]; rw [e3]; exact h0
  · right; simp only [Fin.reduceFinMk, Fin.isValue]; rw [e4]; exact h1
  · right; simp only [Fin.reduceFinMk, Fin.isValue]; rw [e5]; exact h2

def b : P.Base where
  support := {0, 1}
  linearIndepOn_root := linInd
  linearIndepOn_coroot := linInd
  root_mem_or_neg_mem := mem_or
  coroot_mem_or_neg_mem := mem_or

def negp : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]

theorem negp_inv : Function.Involutive negp := by
  intro j; fin_cases j <;> rfl

def negE : Equiv.Perm (Fin 6) := negp_inv.toPerm _

theorem rt_neg (i : Fin 6) : -rt i = rt (negp i) := by
  ext k; fin_cases i <;> fin_cases k <;> simp [rt, negp]

def tau : P.Aut where
  weightMap := -LinearMap.id
  coweightMap := -LinearMap.id
  indexEquiv := negE
  weight_coweight_transpose := by ext f x; simp
  root_weightMap := by
    funext i
    simp [P_root, negE, rt_neg]
  coroot_coweightMap := by
    funext i
    simp [P_coroot, negE, rt_neg]
  bijective_weightMap := by
    show Function.Bijective (fun x : V => -x)
    exact neg_involutive.bijective
  bijective_coweightMap := by
    show Function.Bijective (fun x : V => -x)
    exact neg_involutive.bijective

theorem tau_sq : tau ^ 2 = 1 := by
  rw [sq]
  ext x <;> simp [tau, negE]
  rw [negp_inv x]

end OMA.W292

theorem OMA.W292.sig (j : Fin 6) :
    ((RootPairing.weylGroup.ofIdx OMA.W292.P 2).val * OMA.W292.tau).indexEquiv j =
      OMA.W292.pf 2 (OMA.W292.negp j) := rfl

theorem OMA.W292.b_support : OMA.W292.b.support = {0, 1} := rfl

theorem OMA.W292.mem (i : Fin 6) :
    OMA.W292.P.reflectionPerm i ∈ OMA.S_mo_402224.fixedWeylGroup OMA.W292.P OMA.W292.tau := by
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [RootPairing.range_weylGroupToPerm]
    exact Subgroup.subset_closure ⟨i, rfl⟩
  · rw [Subgroup.mem_centralizer_singleton_iff]
    ext j
    fin_cases i <;> fin_cases j <;> rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402224.main) := by
  intro h
  have hw : OMA.W292.b.support.map
      (((RootPairing.weylGroup.ofIdx OMA.W292.P 2).val * OMA.W292.tau).indexEquiv.toEmbedding)
        = OMA.W292.b.support := by
    rw [OMA.W292.b_support, Finset.map_insert, Finset.map_singleton]
    simp only [Equiv.toEmbedding_apply, OMA.W292.sig]
    decide
  obtain ⟨e⟩ := h (Fin 6) OMA.W292.V OMA.W292.V OMA.W292.P OMA.W292.b OMA.W292.tau
    OMA.W292.tau_sq (RootPairing.weylGroup.ofIdx OMA.W292.P 2) hw
  set M := OMA.S_mo_402224.foldedMatrix OMA.W292.P OMA.W292.b
    ((RootPairing.weylGroup.ofIdx OMA.W292.P 2).val * OMA.W292.tau).indexEquiv with hM
  have hval : ∀ o : OMA.S_mo_402224.Orbit OMA.W292.P OMA.W292.b
      ((RootPairing.weylGroup.ofIdx OMA.W292.P 2).val * OMA.W292.tau).indexEquiv,
      o.val = {0, 1} := by
    rintro ⟨x, ⟨⟨i, hi⟩, rfl⟩⟩
    simp only [OMA.W292.sig]
    rw [OMA.W292.b_support, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  have hsub : ∀ o o' : OMA.S_mo_402224.Orbit OMA.W292.P OMA.W292.b
      ((RootPairing.weylGroup.ofIdx OMA.W292.P 2).val * OMA.W292.tau).indexEquiv, o = o' :=
    fun o o' => Subtype.ext ((hval o).trans (hval o').symm)
  let o0 : OMA.S_mo_402224.Orbit OMA.W292.P OMA.W292.b
      ((RootPairing.weylGroup.ofIdx OMA.W292.P 2).val * OMA.W292.tau).indexEquiv :=
    ⟨{0, 1}, ⟨⟨0, by rw [OMA.W292.b_support]; exact Finset.mem_insert_self _ _⟩,
      by beta_reduce; rw [OMA.W292.sig]; decide⟩⟩
  let cs := M.toCoxeterSystem
  have key : ∀ g : M.Group, g = 1 ∨ g = cs.simple o0 := by
    intro g
    refine cs.simple_induction (p := fun g => g = 1 ∨ g = cs.simple o0) g (fun i => Or.inr (congrArg cs.simple (hsub i o0))) (Or.inl rfl) ?_
    rintro a a' (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (cs.simple_mul_simple_self o0)
  let x0 : OMA.S_mo_402224.fixedWeylGroup OMA.W292.P OMA.W292.tau :=
    ⟨OMA.W292.P.reflectionPerm 0, OMA.W292.mem 0⟩
  let x1 : OMA.S_mo_402224.fixedWeylGroup OMA.W292.P OMA.W292.tau :=
    ⟨OMA.W292.P.reflectionPerm 1, OMA.W292.mem 1⟩
  have h0 : x0 ≠ 1 := by
    intro hx
    have := congr_arg
      (fun g : OMA.S_mo_402224.fixedWeylGroup OMA.W292.P OMA.W292.tau => (g : Equiv.Perm (Fin 6)) 0) hx
    revert this
    decide
  have h1 : x1 ≠ 1 := by
    intro hx
    have := congr_arg
      (fun g : OMA.S_mo_402224.fixedWeylGroup OMA.W292.P OMA.W292.tau => (g : Equiv.Perm (Fin 6)) 0) hx
    revert this
    decide
  have h01 : x0 ≠ x1 := by
    intro hx
    have := congr_arg
      (fun g : OMA.S_mo_402224.fixedWeylGroup OMA.W292.P OMA.W292.tau => (g : Equiv.Perm (Fin 6)) 0) hx
    revert this
    decide
  have e0 : e x0 = cs.simple o0 := by
    rcases key (e x0) with hh | hh
    · exact absurd (e.injective (hh.trans (map_one e).symm)) h0
    · exact hh
  have e1 : e x1 = cs.simple o0 := by
    rcases key (e x1) with hh | hh
    · exact absurd (e.injective (hh.trans (map_one e).symm)) h1
    · exact hh
  exact h01 (e.injective (e0.trans e1.symm))

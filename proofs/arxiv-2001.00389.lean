import OMAStatements.S_arxiv_2001_00389
import Mathlib

namespace OMA.W235
open OMA.S_arxiv_2001_00389

def nets : Fin 7 → Fin 5 → Fin 3 → Fin 3 := ![![![0, 0, 0], ![0, 0, 1], ![0, 0, 2], ![0, 2, 0], ![1, 0, 0]],
  ![![0, 0, 0], ![0, 0, 1], ![0, 0, 2], ![1, 2, 0], ![2, 2, 0]],
  ![![0, 0, 0], ![0, 0, 1], ![0, 2, 0], ![1, 0, 0], ![2, 0, 2]],
  ![![0, 0, 0], ![0, 0, 1], ![0, 2, 0], ![1, 0, 2], ![2, 0, 2]],
  ![![0, 0, 0], ![0, 0, 1], ![0, 2, 2], ![1, 0, 0], ![2, 0, 2]],
  ![![0, 0, 0], ![0, 0, 1], ![0, 2, 2], ![1, 0, 2], ![2, 0, 2]],
  ![![0, 0, 0], ![0, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 2, 2]]]
def cs : Fin 7 → Fin 3 → Fin 3 → ℤ := ![![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]],
  ![![0, -1, -1], ![0, 0, 1], ![0, 0, 0]],
  ![![0, 0, 1], ![-1, 0, -1], ![1, 1, 0]],
  ![![0, 1, 1], ![-1, 0, -1], ![1, 1, 0]],
  ![![0, 0, 1], ![-1, 0, 0], ![1, 1, 0]],
  ![![0, 1, 1], ![-1, 0, 0], ![1, 1, 0]],
  ![![0, 1, 2], ![-1, 0, -2], ![1, 1, 0]]]
def Bs : Fin 7 → Fin 5 → Fin 3 → Fin 3 → ℤ := ![![![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, 0], ![1, 0, 1], ![-1, -1, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]], ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]]],
  ![![![0, 0, 0], ![0, 0, -1], ![1, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, 0], ![1, 0, 1], ![-1, -1, 0]], ![![0, 0, -1], ![0, 0, 1], ![0, 0, 0]], ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]],
  ![![![0, -1, 0], ![0, 0, -1], ![1, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]], ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![1, 0, 1], ![-1, -1, 0]]],
  ![![![0, 0, 0], ![0, 0, -1], ![1, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]], ![![0, 0, -1], ![1, 0, 1], ![-1, -1, 0]], ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]],
  ![![![0, -1, 0], ![0, 0, 0], ![1, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]], ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![1, 0, 0], ![-1, -1, 0]]],
  ![![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]], ![![0, 0, -1], ![1, 0, 0], ![-1, -1, 0]], ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]],
  ![![![0, 0, 1], ![0, 0, -1], ![1, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, -1], ![1, 0, 1], ![-1, -1, 0]], ![![0, 0, -1], ![0, 0, 1], ![0, 0, 0]], ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]]]

def reps1 : Fin 6 → Fin 3 → Fin 3 := ![![1,1,2], ![1,0,2], ![2,2,2], ![1,2,2], ![1,2,0], ![1,0,0]]

def cnt (c : Fin 3 → Fin 3 → ℤ) : ℕ :=
  (Finset.univ.filter (fun x : Edge 3 → Bool =>
    ∑ e : Edge 3, c e.1.1 e.1.2 * (if x e then 1 else 0) = 0)).card

theorem dec_cnt : ∀ i j : Fin 7, cnt (cs i) = cnt (cs j) → i = j := by decide +kernel

theorem dec_B : ∀ i : Fin 7, ∀ j j' : Fin 5, ∑ e : Edge 3, Bs i j e.1.1 e.1.2 *
    (if nets i j' e.1.1 = e.1.2 then 1 else 0) = if j = j' then 1 else 0 := by decide +kernel

theorem dec_c : ∀ i : Fin 7, ∀ j : Fin 5, ∑ e : Edge 3, cs i e.1.1 e.1.2 *
    (if nets i j e.1.1 = e.1.2 then 1 else 0) = 0 := by decide +kernel

theorem dec_r1 : ∀ g : Fin 3 → Fin 3, (∃ e : Edge 3, g e.1.1 = e.1.2) →
    ∃ i : Fin 6, ∃ σ : Equiv.Perm (Fin 3), ∀ e : Edge 3,
      (g (σ e.1.1) = σ e.1.2 ↔ reps1 i e.1.1 = e.1.2) := by decide +kernel

theorem dec_r1' : ∀ i : Fin 6, ∃ e : Edge 3, reps1 i e.1.1 = e.1.2 := by decide +kernel


def rl {R : Type} (σ : Equiv.Perm (Fin 3)) (v : Edge 3 → R) : Edge 3 → R :=
  fun e => v (edgeMap σ e)

theorem rl_left {R : Type} (σ : Equiv.Perm (Fin 3)) (v : Edge 3 → R) :
    rl σ.symm (rl σ v) = v := by
  funext e
  change v (edgeMap σ (edgeMap σ.symm e)) = v e
  congr 1
  apply Subtype.ext
  exact Prod.ext (σ.apply_symm_apply _) (σ.apply_symm_apply _)

theorem rl_right {R : Type} (σ : Equiv.Perm (Fin 3)) (v : Edge 3 → R) :
    rl σ (rl σ.symm v) = v := by
  funext e
  change v (edgeMap σ.symm (edgeMap σ e)) = v e
  congr 1
  apply Subtype.ext
  exact Prod.ext (σ.symm_apply_apply _) (σ.symm_apply_apply _)

noncomputable def phi (c : Fin 3 → Fin 3 → ℤ) : (Edge 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ e : Edge 3, (c e.1.1 e.1.2 : ℝ) * x e
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem phi_iv (c : Fin 3 → Fin 3 → ℤ) (g : Fin 3 → Fin 3) :
    phi c (inputVector g) = ((∑ e : Edge 3, c e.1.1 e.1.2 *
      (if g e.1.1 = e.1.2 then 1 else 0) : ℤ) : ℝ) := by
  simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, inputVector]
  push_cast
  rfl

theorem linind (v : Fin 5 → Fin 3 → Fin 3) (B : Fin 5 → Fin 3 → Fin 3 → ℤ)
    (hB : ∀ j j' : Fin 5, ∑ e : Edge 3, B j e.1.1 e.1.2 *
      (if v j' e.1.1 = e.1.2 then 1 else 0) = if j = j' then 1 else 0) :
    LinearIndependent ℝ (fun j => (inputVector (v j) : Edge 3 → ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h1 := congrArg (phi (B j)) hg
  rw [map_sum, map_zero] at h1
  simp only [map_smul, smul_eq_mul, phi_iv, hB] at h1
  simpa using h1

theorem span_eq (f : MinimalNetwork 3 5) (c : Fin 3 → Fin 3 → ℤ) (e0 : Edge 3)
    (hc : c e0.1.1 e0.1.2 ≠ 0) (hv : ∀ j, phi c (inputVector (f.1 j)) = 0) :
    networkSpan f = LinearMap.ker (phi c) := by
  have hle : networkSpan f ≤ LinearMap.ker (phi c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hv j
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h1 : Module.finrank ℝ (networkSpan f) = 5 := by
    unfold networkSpan
    rw [finrank_span_eq_card f.2]
    simp
  have hsurj : LinearMap.range (phi c) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨Pi.single e0 (y / c e0.1.1 e0.1.2), ?_⟩
    simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    rw [Finset.sum_eq_single e0]
    · simp only [if_true]
      field_simp
    · intro b _ hb
      simp [hb]
    · simp
  have h2 := LinearMap.finrank_range_add_finrank_ker (phi c)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h2
  have h3 : Fintype.card (Edge 3) = 6 := by decide
  rw [h1]
  omega

noncomputable def ind (x : Edge 3 → Bool) : Edge 3 → ℝ := fun e => if x e then 1 else 0

noncomputable def inv (f : MinimalNetwork 3 5) : ℕ :=
  Nat.card {x : Edge 3 → Bool // ind x ∈ networkSpan f}

theorem inv_eq (f g : MinimalNetwork 3 5)
    (h : ∃ σ : Equiv.Perm (Fin 3), ∀ v, v ∈ networkSpan f ↔ rl σ v ∈ networkSpan g) :
    inv f = inv g := by
  obtain ⟨σ, hσ⟩ := h
  unfold inv
  apply Nat.card_congr
  refine Equiv.subtypeEquiv ⟨rl σ, rl σ.symm, fun v => rl_left σ v,
    fun v => rl_right σ v⟩ ?_
  intro x
  exact hσ (ind x)

noncomputable def net5 (i : Fin 7) : MinimalNetwork 3 5 := ⟨nets i, linind (nets i) (Bs i) (dec_B i)⟩

theorem dec_nz : ∀ i : Fin 7, ∃ e : Edge 3, cs i e.1.1 e.1.2 ≠ 0 := by decide +kernel

theorem inv_net (i : Fin 7) : inv (net5 i) = cnt (cs i) := by
  classical
  obtain ⟨e0, he0⟩ := dec_nz i
  have hs := span_eq (net5 i) (cs i) e0 he0 (fun j => by
    rw [phi_iv]; exact_mod_cast dec_c i j)
  unfold inv cnt
  rw [hs, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker]
  simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, ind]
  constructor
  · intro h
    exact_mod_cast (show ((∑ e : Edge 3, cs i e.1.1 e.1.2 * (if x e then 1 else 0) : ℤ) : ℝ) = 0 by
      push_cast; simpa using h)
  · intro h
    have h' : ((∑ e : Edge 3, cs i e.1.1 e.1.2 * (if x e then 1 else 0) : ℤ) : ℝ) = 0 := by
      exact_mod_cast h
    push_cast at h'
    simpa using h'

instance finMN (n k : ℕ) : Finite (MinimalNetwork n k) := by
  unfold MinimalNetwork; infer_instance

instance finQ (n k : ℕ) : Finite (ODEClass n k) := Quotient.finite _

theorem card5 : 7 ≤ Nat.card (ODEClass 3 5) := by
  have hinj : Function.Injective (fun i : Fin 7 => (Quotient.mk (odeSetoid 3 5) (net5 i))) := by
    intro i j hij
    have := Quotient.exact hij
    have h2 := inv_eq _ _ this
    rw [inv_net, inv_net] at h2
    exact dec_cnt i j h2
  have := Nat.card_le_card_of_injective _ hinj
  simpa using this


theorem span1 (f : MinimalNetwork 3 1) :
    networkSpan f = Submodule.span ℝ {(inputVector (f.1 0) : Edge 3 → ℝ)} := by
  unfold networkSpan
  rw [Set.range_unique]
  rfl

theorem mem_rel (τ : Equiv.Perm (Fin 3)) (u v : Edge 3 → ℝ) :
    v ∈ Submodule.span ℝ {u} ↔ rl τ v ∈ Submodule.span ℝ {rl τ u} := by
  simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have := congrArg (rl τ.symm) ha
    rw [rl_left] at this
    rw [← this]
    change a • u = a • rl τ.symm (rl τ u)
    rw [rl_left]

noncomputable def net1 (i : Fin 6) : MinimalNetwork 3 1 :=
  ⟨fun _ => reps1 i, by
    rw [linearIndependent_unique_iff]
    obtain ⟨e, he⟩ := dec_r1' i
    intro h
    have := congrFun h e
    simp [inputVector, he] at this⟩

theorem card1 : Nat.card (ODEClass 3 1) ≤ 6 := by
  have hsurj : Function.Surjective (fun i : Fin 6 => (Quotient.mk (odeSetoid 3 1) (net1 i))) := by
    intro q
    induction q using Quotient.inductionOn with
    | h f =>
    have hne : (inputVector (f.1 0) : Edge 3 → ℝ) ≠ 0 := f.2.ne_zero 0
    have hex : ∃ e : Edge 3, f.1 0 e.1.1 = e.1.2 := by
      by_contra h
      simp only [not_exists] at h
      apply hne
      funext e
      simp [inputVector, h e]
    obtain ⟨i, σ, hσ⟩ := dec_r1 (f.1 0) hex
    refine ⟨i, Quotient.sound ⟨σ.symm, fun v => ?_⟩⟩
    have hu : (inputVector (f.1 0) : Edge 3 → ℝ) = rl σ.symm (inputVector (reps1 i)) := by
      have h0 : rl σ (inputVector (f.1 0) : Edge 3 → ℝ) = inputVector (reps1 i) := by
        funext e
        change (if f.1 0 (σ e.1.1) = σ e.1.2 then (1:ℝ) else 0) =
          if reps1 i e.1.1 = e.1.2 then 1 else 0
        rw [if_congr (hσ e) rfl rfl]
      rw [← h0, rl_left]
    rw [span1, span1, hu]
    exact mem_rel σ.symm _ v
  have := Nat.card_le_card_of_surjective _ hsurj
  simpa using this

end OMA.W235

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2001_00389.main) := by
  intro h
  have h1 := (h 3 1 (by norm_num) (by norm_num)).2
  have h2 := OMA.W235.card1
  have h3 := OMA.W235.card5
  have h4 : 3 * (3 - 1) - 1 = 5 := by norm_num
  rw [h4] at h1
  omega

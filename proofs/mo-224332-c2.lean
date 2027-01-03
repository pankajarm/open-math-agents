import OMAStatements.S_mo_224332_c2
import Mathlib

/-
Corrected edition of mo-224332 (https://mathoverflow.net/questions/224332),
proving both the eigenvalue inequality and the equality characterization
(equality holds iff G is strongly regular).

Credit: @pankajarm; extending @marcusbuffett (parent statement PR 58290 and first
proof PR 58302) and @scsa007316 (current shortest proof on main, whose spectral
helper lemmas are adapted below).
-/

namespace OMA.Aux_mo_224332_c2

open Polynomial Matrix

private lemma herm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, G.adj_comm]

private lemma sum_transfer {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lam : Fin n → ℝ)
    (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map lam Finset.univ.val) (f : ℝ → ℝ) :
    ∑ i, f (lam i) = ∑ i, f ((herm G).eigenvalues i) := by
  have h := (herm G).roots_charpoly_eq_eigenvalues
  rw [hroots, RCLike.ofReal_real_eq_id, Function.id_comp] at h
  have := congrArg (fun s => (s.map f).sum) h
  simpa [Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_def] using this

private lemma sum_eig {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ i, (herm G).eigenvalues i = 0 := by
  have h := (herm G).trace_eq_sum_eigenvalues
  rw [SimpleGraph.trace_adjMatrix] at h
  simpa using h.symm

private lemma sum_eig_sq {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) :
    ∑ i, (herm G).eigenvalues i ^ 2 = n * k := by
  have hl : (G.adjMatrix ℝ * G.adjMatrix ℝ).trace = n * k := by
    unfold Matrix.trace
    simp only [Matrix.diag, SimpleGraph.adjMatrix_mul_self_apply_self, hreg.degree_eq]
    simp
  rw [(herm G).spectral_theorem, ← map_mul, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal] at hl
  simpa [sq] using hl

private lemma root_le {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) (t : ℝ) (ht : (G.adjMatrix ℝ).charpoly.IsRoot t) :
    t ≤ k := by
  rw [IsRoot, Matrix.eval_charpoly] at ht
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hv0
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|)
    ⟨l, Finset.mem_univ _⟩
  have hvj : 0 < |v j| := (abs_pos.mpr hl).trans_le (hj l (Finset.mem_univ l))
  have heq : t * v j = (G.adjMatrix ℝ *ᵥ v) j := by
    have := congrFun hv j
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply] at this
    rw [Matrix.mulVec_diagonal] at this
    linarith
  have hbound : |(G.adjMatrix ℝ *ᵥ v) j| ≤ k * |v j| := by
    rw [← SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) hreg (a := |v j|)]
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    have h0 : 0 ≤ G.adjMatrix ℝ j l := by
      rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
    rw [abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hj l (Finset.mem_univ l)) h0
  rw [← heq, abs_mul] at hbound
  have : |t| ≤ k := le_of_mul_le_mul_right hbound hvj
  exact (le_abs_self t).trans this

private lemma k_root {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) (hn : 0 < n) :
    (G.adjMatrix ℝ).charpoly.IsRoot (k : ℝ) := by
  rw [IsRoot, Matrix.eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨Function.const _ 1, ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  · ext i
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply,
      Matrix.mulVec_diagonal, SimpleGraph.adjMatrix_mulVec_const_apply_of_regular hreg,
      Function.const_apply]
    ring

private lemma top_of_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree (n - 1)) : G = ⊤ := by
  ext v w
  simp only [SimpleGraph.top_adj]
  constructor
  · exact fun h => h.ne
  · intro hvw
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      exact Finset.mem_erase.mpr ⟨hx.ne.symm, Finset.mem_univ x⟩
    have hcard : (Finset.univ.erase v).card ≤ (G.neighborFinset v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
        SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq]
    have := Finset.eq_of_subset_of_card_le hsub hcard
    have hw : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨Ne.symm hvw, Finset.mem_univ w⟩
    rw [← this, SimpleGraph.mem_neighborFinset] at hw
    exact hw

private lemma k_pos_of_connected {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) (hconn : G.Connected) (h1 : 1 < n) : 0 < k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  have hreach := hconn ⟨0, by omega⟩ ⟨1, h1⟩
  obtain ⟨w⟩ := hreach
  cases w with
  | @cons _ v _ hadj _ =>
    have hmem : v ∈ G.neighborFinset ⟨0, by omega⟩ :=
      (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
    have hcard : 0 < (G.neighborFinset ⟨0, by omega⟩).card := Finset.card_pos.mpr ⟨v, hmem⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq, hk0] at hcard
    omega

private lemma adjMatrix_mulVec_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n → ℝ) (i : Fin n) :
    (G.adjMatrix ℝ *ᵥ v) i = ∑ j ∈ G.neighborFinset i, v j := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp [SimpleGraph.mem_neighborFinset]

private lemma const_of_eigenvector_k {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) (hconn : G.Connected) (h1 : 1 < n)
    (v : Fin n → ℝ) (hv : G.adjMatrix ℝ *ᵥ v = (k : ℝ) • v) :
    ∃ c : ℝ, ∀ u, v u = c := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ v hne
  have hstep : ∀ u w, v u = v j → G.Adj u w → v w = v j := by
    intro u w hu hadj
    have hsum : ∑ x ∈ G.neighborFinset u, (v j - v x) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
        hreg.degree_eq, nsmul_eq_mul, ← adjMatrix_mulVec_apply, hv, Pi.smul_apply, smul_eq_mul,
        hu, sub_self]
    have hnonneg : ∀ x ∈ G.neighborFinset u, 0 ≤ v j - v x :=
      fun x _ => sub_nonneg.mpr (hj x (Finset.mem_univ x))
    have hw_mem : w ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G _ _).mpr hadj
    have hw0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum w hw_mem
    linarith
  refine ⟨v j, fun u => ?_⟩
  obtain ⟨p⟩ := hconn j u
  have hwalk : ∀ {a b : Fin n} (p : G.Walk a b), v a = v j → v b = v j := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hstep _ _ ha hadj)
  exact hwalk p rfl

private lemma sum_eq_zero_of_eigenvector_ne_k {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree k)
    (μ : ℝ) (hμ : μ ≠ k) (v : Fin n → ℝ) (hv : G.adjMatrix ℝ *ᵥ v = μ • v) :
    ∑ i, v i = 0 := by
  have h1 : ∑ i, (G.adjMatrix ℝ *ᵥ v) i = μ * ∑ i, v i := by
    rw [hv, Finset.mul_sum]
    simp [Pi.smul_apply]
  have h2 : ∑ i, (G.adjMatrix ℝ *ᵥ v) i = (k : ℝ) * ∑ i, v i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hsym : ∀ i, G.adjMatrix ℝ i j = G.adjMatrix ℝ j i := fun i => by
      simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
    simp_rw [hsym]
    have hdeg := SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) hreg (a := 1) (v := j)
    simpa [Matrix.mulVec, dotProduct] using hdeg
  have hdiff : (μ - k) * ∑ i, v i = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hμ)

private lemma adjMatrix_sq_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) u v = (Fintype.card ↑(G.commonNeighbors u v) : ℝ) := by
  rw [Matrix.mul_apply]
  have h1 : ∑ w : Fin n, G.adjMatrix ℝ u w * G.adjMatrix ℝ w v =
      ∑ w ∈ Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w), (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [SimpleGraph.adjMatrix_apply]
    by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w
    · have h2' : G.Adj w v := (G.adj_comm _ _).mp h2
      simp [h1, h2, h2']
    · have h2' : ¬G.Adj w v := fun h => h2 ((G.adj_comm _ _).mp h)
      simp [h1, h2, h2']
    · simp [h1]
    · simp [h1]
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [Fintype.card_subtype]
  congr 1

private lemma setup_eigenvalues {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) (hconn : G.Connected) (hne : G ≠ ⊤)
    (lam : Fin n → ℝ) (hanti : Antitone lam)
    (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map lam Finset.univ.val)
    (h1 : 1 < n) :
    let m := n - 1
    let θ := lam ⟨1, h1⟩
    let τ := lam ⟨n - 1, by omega⟩
    lam ⟨0, by omega⟩ = k ∧
    0 < τ - n * τ - k ∧
    τ < θ ∧
    (∑ i : Fin m, (lam ⟨i.1 + 1, by omega⟩ - θ) * (lam ⟨i.1 + 1, by omega⟩ - τ)) =
      (k : ℝ) * (n + τ - k) - θ * (τ - n * τ - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsum := sum_transfer G lam hroots id
  have hsq := sum_transfer G lam hroots (fun x => x ^ 2)
  simp only [id] at hsum hsq
  rw [sum_eig] at hsum
  rw [sum_eig_sq G hreg] at hsq
  have hmem : ∀ i, (G.adjMatrix ℝ).charpoly.IsRoot (lam i) := by
    intro i
    have : lam i ∈ (G.adjMatrix ℝ).charpoly.roots := by
      rw [hroots]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp this
  have hle : ∀ i, lam i ≤ k := fun i => root_le G hreg _ (hmem i)
  have hk0 : lam 0 = k := by
    apply le_antisymm (hle 0)
    have hk := k_root G hreg (Nat.succ_pos m)
    have : (k : ℝ) ∈ (G.adjMatrix ℝ).charpoly.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hk
    rw [hroots] at this
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp this
    rw [← hi]
    exact hanti (Fin.zero_le i)
  rw [Fin.sum_univ_succ] at hsum hsq
  rw [hk0] at hsum hsq
  set θ := lam ⟨1, h1⟩
  set τ := lam ⟨m + 1 - 1, by omega⟩
  have hs1 : ∑ i : Fin m, lam i.succ = -k := by linarith
  have hs2 : ∑ i : Fin m, lam i.succ ^ 2 = (m + 1) * k - k ^ 2 := by push_cast at hsq; linarith
  have hτlow : ∀ i : Fin m, τ ≤ lam i.succ := fun i => hanti (by simp [Fin.le_def])
  have hsumτ : (m : ℝ) * τ ≤ -k := by
    rw [← hs1]
    have : (m : ℝ) * τ = ∑ _i : Fin m, τ := by simp
    rw [this]
    exact Finset.sum_le_sum fun i _ => hτlow i
  have hkpos : 0 < k := k_pos_of_connected G hreg hconn h1
  have hkm_ne : k ≠ m := by
    intro hkm
    apply hne
    apply top_of_deg
    simpa [hkm] using hreg
  have hsumτ_lt : (m : ℝ) * τ < -k := by
    rcases lt_or_eq_of_le hsumτ with hlt | heq
    · exact hlt
    · exfalso
      have hall : ∀ i : Fin m, lam i.succ = τ := by
        intro i
        by_contra hne'
        have hlt' : τ < lam i.succ := lt_of_le_of_ne (hτlow i) (Ne.symm hne')
        have : (m : ℝ) * τ < ∑ j : Fin m, lam j.succ := by
          have : (m : ℝ) * τ = ∑ _j : Fin m, τ := by simp
          rw [this]
          exact Finset.sum_lt_sum (fun j _ => hτlow j) ⟨i, Finset.mem_univ i, hlt'⟩
        linarith
      have hs2' : ∑ i : Fin m, lam i.succ ^ 2 = m * τ ^ 2 := by simp [hall]
      rw [hs2'] at hs2
      have hkey : (k : ℝ) * (k - m) * (m + 1) = 0 := by
        have : (m : ℝ) * (m * τ ^ 2) = (m * τ) ^ 2 := by ring
        rw [hs2, heq] at this
        nlinarith
      rcases mul_eq_zero.mp hkey with h | h
      · rcases mul_eq_zero.mp h with h0 | hkm
        · have : k = 0 := by exact_mod_cast h0
          omega
        · have : k = m := by exact_mod_cast (sub_eq_zero.mp hkm)
          exact hkm_ne this
      · have : (0 : ℝ) < m + 1 := by positivity
        linarith
  have hτ_lt_θ : τ < θ := by
    have hle' : τ ≤ θ := hanti (by simp [Fin.le_def]; omega)
    rcases lt_or_eq_of_le hle' with hlt | heq
    · exact hlt
    · exfalso
      have hall : ∀ i : Fin m, lam i.succ = τ := fun i =>
        le_antisymm (heq ▸ hanti (by simp [Fin.le_def])) (hτlow i)
      have : ∑ i : Fin m, lam i.succ = (m : ℝ) * τ := by simp [hall]
      linarith
  have hexp : ∑ i : Fin m, (lam ⟨i.1 + 1, by omega⟩ - θ) * (lam ⟨i.1 + 1, by omega⟩ - τ) =
      (k : ℝ) * (((m + 1 : ℕ) : ℝ) + τ - k) - θ * (τ - ((m + 1 : ℕ) : ℝ) * τ - k) := by
    have h1' : ∑ i : Fin m, (lam ⟨i.1 + 1, by omega⟩ - θ) * (lam ⟨i.1 + 1, by omega⟩ - τ) =
        ∑ i : Fin m, lam i.succ ^ 2 - (θ + τ) * ∑ i : Fin m, lam i.succ + m * (θ * τ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have : (m : ℝ) * (θ * τ) = ∑ _i : Fin m, θ * τ := by simp
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (lam i.succ - θ) * (lam i.succ - τ) = lam i.succ ^ 2 - (θ + τ) * lam i.succ + θ * τ
      ring
    rw [h1', hs1, hs2]
    push_cast
    ring
  refine ⟨hk0, ?_, hτ_lt_θ, hexp⟩
  push_cast
  linarith

private lemma unique_k_eigenvector {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) (hconn : G.Connected) (h1 : 1 < n) :
    ∃! i₀ : Fin n, (herm G).eigenvalues i₀ = k := by
  have hA := herm G
  have hk_root := k_root G hreg (by omega)
  have hk_mem : (k : ℝ) ∈ (G.adjMatrix ℝ).charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hk_root
  rw [hA.roots_charpoly_eq_eigenvalues] at hk_mem
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and] at hk_mem
  obtain ⟨i₀, hi₀⟩ := hk_mem
  refine ⟨i₀, hi₀, fun j hj => ?_⟩
  by_contra hne
  have hBi : G.adjMatrix ℝ *ᵥ (hA.eigenvectorBasis i₀).ofLp = (k : ℝ) • (hA.eigenvectorBasis i₀).ofLp := by
    simpa [hi₀] using hA.mulVec_eigenvectorBasis i₀
  have hBj : G.adjMatrix ℝ *ᵥ (hA.eigenvectorBasis j).ofLp = (k : ℝ) • (hA.eigenvectorBasis j).ofLp := by
    simpa [hj] using hA.mulVec_eigenvectorBasis j
  obtain ⟨ci, hci⟩ := const_of_eigenvector_k G hreg hconn h1 _ hBi
  obtain ⟨cj, hcj⟩ := const_of_eigenvector_k G hreg hconn h1 _ hBj
  have horth : @inner ℝ _ _ (hA.eigenvectorBasis i₀) (hA.eigenvectorBasis j) = 0 :=
    hA.eigenvectorBasis.orthonormal.2 (Ne.symm hne)
  have hnormi : @inner ℝ _ _ (hA.eigenvectorBasis i₀) (hA.eigenvectorBasis i₀) = 1 := by
    rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i₀, one_pow]
  have hnormj : @inner ℝ _ _ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j) = 1 := by
    rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 j, one_pow]
  have hci0 : ci ≠ 0 := by
    intro hc0
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hnormi
    simp [dotProduct, hci, hc0] at hnormi
  have hcj0 : cj ≠ 0 := by
    intro hc0
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hnormj
    simp [dotProduct, hcj, hc0] at hnormj
  rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
  have hcalc : (n : ℝ) * (cj * ci) = 0 := by
    simpa [dotProduct, hci, hcj, Finset.sum_const, nsmul_eq_mul] using horth
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rcases mul_eq_zero.mp hcalc with h | h
  · exact hn0 h
  · rcases mul_eq_zero.mp h with h | h
    · exact hcj0 h
    · exact hci0 h

private lemma eq_iff_srg {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree k) (hconn : G.Connected) (hne : G ≠ ⊤)
    (lam : Fin n → ℝ) (hanti : Antitone lam)
    (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map lam Finset.univ.val)
    (h1 : 1 < n) :
    (k : ℝ) * (n + lam ⟨n - 1, by omega⟩ - k) /
        (lam ⟨n - 1, by omega⟩ - n * lam ⟨n - 1, by omega⟩ - k) = lam ⟨1, h1⟩ ↔
      ∃ ℓ μ : ℕ, G.IsSRGWith n k ℓ μ := by
  have hsetup := setup_eigenvalues G hreg hconn hne lam hanti hroots h1
  set θ := lam ⟨1, h1⟩
  set τ := lam ⟨n - 1, by omega⟩
  obtain ⟨hk0, hden, hτ_lt_θ, hexp⟩ := hsetup
  have hA := herm G
  obtain ⟨i₀, hi₀, hi₀_uniq⟩ := unique_k_eigenvector G hreg hconn h1
  -- Multiset of non-k eigenvalues of hA equals multiset of lam 1 .. lam (n-1).
  have hms_all : Multiset.map lam Finset.univ.val = Multiset.map hA.eigenvalues Finset.univ.val := by
    have h := hA.roots_charpoly_eq_eigenvalues
    rw [hroots, RCLike.ofReal_real_eq_id, Function.id_comp] at h
    exact h
  have hms_erase : Multiset.map lam (Finset.univ.erase ⟨0, by omega⟩).val =
      Multiset.map hA.eigenvalues (Finset.univ.erase i₀).val := by
    have hL : Multiset.map lam Finset.univ.val =
        (k : ℝ) ::ₘ Multiset.map lam (Finset.univ.erase ⟨0, by omega⟩).val := by
      have h1' : (Finset.univ : Finset (Fin n)).val =
          ⟨0, by omega⟩ ::ₘ (Finset.univ.erase ⟨0, by omega⟩).val := by
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
        exact Finset.insert_val_of_notMem (Finset.notMem_erase _ _)
      rw [h1', Multiset.map_cons, hk0]
    have hR : Multiset.map hA.eigenvalues Finset.univ.val =
        (k : ℝ) ::ₘ Multiset.map hA.eigenvalues (Finset.univ.erase i₀).val := by
      have h1' : (Finset.univ : Finset (Fin n)).val =
          i₀ ::ₘ (Finset.univ.erase i₀).val := by
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i₀)]
        exact Finset.insert_val_of_notMem (Finset.notMem_erase _ _)
      rw [h1', Multiset.map_cons, hi₀]
    rw [hL, hR] at hms_all
    exact (Multiset.cons_inj_right _).mp hms_all
  have hbox_sum : ∑ i : Fin (n - 1),
      (lam ⟨i.1 + 1, by omega⟩ - θ) * (lam ⟨i.1 + 1, by omega⟩ - τ) =
      ∑ i ∈ Finset.univ.erase i₀, (hA.eigenvalues i - θ) * (hA.eigenvalues i - τ) := by
    have hL : ∑ i : Fin (n - 1),
        (lam ⟨i.1 + 1, by omega⟩ - θ) * (lam ⟨i.1 + 1, by omega⟩ - τ) =
        ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (lam i - θ) * (lam i - τ) := by
      refine Finset.sum_bij (fun (i : Fin (n - 1)) _ => (⟨i.1 + 1, by omega⟩ : Fin n))
        (fun i _ => Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩)
        (fun i _ j _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j hj => ?_) (fun _ _ => rfl)
      have hj0 : j.1 ≠ 0 := by
        intro h0
        exact (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    rw [hL]
    have hmap := congrArg (fun s => (s.map fun x => (x - θ) * (x - τ)).sum) hms_erase
    simpa [Multiset.map_map, Finset.sum_eq_multiset_sum, Function.comp_def] using hmap
  have heig_nonpos : ∀ i ∈ Finset.univ.erase i₀,
      (hA.eigenvalues i - θ) * (hA.eigenvalues i - τ) ≤ 0 := by
    intro i hi
    have hmem : hA.eigenvalues i ∈ Multiset.map hA.eigenvalues (Finset.univ.erase i₀).val :=
      Multiset.mem_map_of_mem _ (Finset.mem_val.mpr hi)
    rw [← hms_erase] at hmem
    obtain ⟨j, hj, hjeq⟩ := Multiset.mem_map.mp hmem
    rw [← hjeq]
    have hj0 : j.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp (Finset.mem_val.mp hj)).1 (Fin.ext h0)
    have a1 : lam j ≤ θ := hanti (by show 1 ≤ j.1; omega)
    have a2 : τ ≤ lam j := hanti (by show j.1 ≤ n - 1; omega)
    nlinarith
  have heq_iff_two :
      (k : ℝ) * (n + τ - k) / (τ - n * τ - k) = θ ↔
        ∀ i ∈ Finset.univ.erase i₀, (hA.eigenvalues i - θ) * (hA.eigenvalues i - τ) = 0 := by
    rw [div_eq_iff (ne_of_gt hden)]
    have hsub_iff : (k : ℝ) * (n + τ - k) = θ * (τ - n * τ - k) ↔
        (k : ℝ) * (n + τ - k) - θ * (τ - n * τ - k) = 0 := sub_eq_zero.symm
    rw [hsub_iff, ← hexp, hbox_sum]
    have hneg_iff : (∑ i ∈ Finset.univ.erase i₀, (hA.eigenvalues i - θ) * (hA.eigenvalues i - τ) = 0) ↔
        (∑ i ∈ Finset.univ.erase i₀, -((hA.eigenvalues i - θ) * (hA.eigenvalues i - τ)) = 0) := by
      rw [Finset.sum_neg_distrib, neg_eq_zero]
    rw [hneg_iff, Finset.sum_eq_zero_iff_of_nonneg (fun i hi => neg_nonneg.mpr (heig_nonpos i hi))]
    simp only [neg_eq_zero]
  rw [heq_iff_two]
  set A := G.adjMatrix ℝ
  set J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1
  have hJ_mulVec : ∀ (v : Fin n → ℝ) (u : Fin n), (J *ᵥ v) u = ∑ w, v w := fun v u => by
    simp [J, Matrix.mulVec, dotProduct]
  have hA_const : ∀ c : ℝ, A *ᵥ Function.const (Fin n) c = Function.const (Fin n) ((k : ℝ) * c) := by
    intro c
    ext u
    simpa [A, Function.const_apply] using
      SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) hreg (a := c) (v := u)
  constructor
  · intro htwo
    -- Show P = (A - θ•1)*(A - τ•1) - c•J vanishes on every eigenvector, hence P = 0.
    set c : ℝ := ((k : ℝ) - θ) * ((k : ℝ) - τ) / (n : ℝ)
    set P : Matrix (Fin n) (Fin n) ℝ :=
      (A - θ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (A - τ • (1 : Matrix (Fin n) (Fin n) ℝ)) - c • J
    have hP_eig : ∀ i : Fin n, P *ᵥ (hA.eigenvectorBasis i).ofLp = 0 := by
      intro i
      have hBi := hA.mulVec_eigenvectorBasis i
      rcases eq_or_ne i i₀ with rfl | hi
      · have hBi_k : A *ᵥ (hA.eigenvectorBasis i).ofLp =
            (k : ℝ) • (hA.eigenvectorBasis i).ofLp := by simpa [hi₀] using hBi
        obtain ⟨α, hα⟩ := const_of_eigenvector_k G hreg hconn h1 _ hBi_k
        have hv_eq : (hA.eigenvectorBasis i).ofLp = Function.const _ α := funext hα
        ext u
        simp only [P, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        rw [hBi_k, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hBi_k, hJ_mulVec,
          hv_eq]
        simp only [Function.const_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        field_simp [hn0]
        ring
      · have hne_k : hA.eigenvalues i ≠ k := fun h => hi (hi₀_uniq i h)
        have hsum0 : ∑ w, (hA.eigenvectorBasis i).ofLp w = 0 :=
          sum_eq_zero_of_eigenvector_ne_k G hreg _ hne_k _ hBi
        have hq0 : (hA.eigenvalues i - θ) * (hA.eigenvalues i - τ) = 0 :=
          htwo i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
        ext u
        simp only [P, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        rw [hBi, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hBi, hJ_mulVec, hsum0]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_zero, sub_zero]
        linear_combination (hA.eigenvectorBasis i).ofLp u * hq0
    have hP0 : P = 0 := by
      have hP_all : ∀ v : EuclideanSpace ℝ (Fin n), P *ᵥ v.ofLp = 0 := by
        intro v
        have hrepr := hA.eigenvectorBasis.sum_repr v
        rw [← hrepr]
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
          hP_eig, smul_zero, Finset.sum_const_zero]
      ext u w
      have h := congrFun (hP_all (WithLp.toLp 2 (Pi.single w (1 : ℝ)))) u
      simpa [Matrix.mulVec_single] using h
    have hA2_entry : ∀ u w : Fin n,
        (Fintype.card ↑(G.commonNeighbors u w) : ℝ) =
          (θ + τ) * A u w - θ * τ * (if u = w then 1 else 0) + c := by
      intro u w
      have h0 : P u w = 0 := by rw [hP0]; rfl
      have hsq_u : (A * A) u w = (Fintype.card ↑(G.commonNeighbors u w) : ℝ) :=
        adjMatrix_sq_apply G u w
      have hP_expand : P u w = (A * A) u w - (θ + τ) * A u w +
          θ * τ * (if u = w then 1 else 0) - c := by
        have hP' : P = A * A - (θ + τ) • A + (θ * τ) • (1 : Matrix (Fin n) (Fin n) ℝ) - c • J := by
          dsimp only [P]
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, add_smul]
          ext x y
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hP']
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          J, Matrix.of_apply, smul_eq_mul, mul_one]
      rw [hP_expand, hsq_u] at h0
      linarith
    -- Pick an adjacent pair and a non-adjacent distinct pair to fix ℓ and μ.
    have hex_adj : ∃ u₁ v₁ : Fin n, G.Adj u₁ v₁ := by
      have hkpos := k_pos_of_connected G hreg hconn h1
      have hne_nb : (G.neighborFinset ⟨0, by omega⟩).Nonempty := by
        rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq]
        exact hkpos
      obtain ⟨v₁, hv₁⟩ := hne_nb
      exact ⟨⟨0, by omega⟩, v₁, (SimpleGraph.mem_neighborFinset G _ _).mp hv₁⟩
    have hex_nadj : ∃ u₂ v₂ : Fin n, u₂ ≠ v₂ ∧ ¬G.Adj u₂ v₂ := by
      by_contra h
      push Not at h
      apply hne
      ext u v
      simp only [SimpleGraph.top_adj]
      exact ⟨fun hadj => hadj.ne, h u v⟩
    obtain ⟨u₁, v₁, hadj₁⟩ := hex_adj
    obtain ⟨u₂, v₂, hne₂, hnadj₂⟩ := hex_nadj
    refine ⟨Fintype.card ↑(G.commonNeighbors u₁ v₁), Fintype.card ↑(G.commonNeighbors u₂ v₂),
      Fintype.card_fin n, hreg, ?_, ?_⟩
    · intro u v hadj
      have h1' := hA2_entry u v
      have h2' := hA2_entry u₁ v₁
      simp only [A, SimpleGraph.adjMatrix_apply, hadj, hadj₁, hadj.ne, hadj₁.ne,
        ↓reduceIte, mul_one, mul_zero, sub_zero] at h1' h2'
      exact Nat.cast_injective (R := ℝ) (h1'.trans h2'.symm)
    · intro u v hne_uv hnadj
      have h1' := hA2_entry u v
      have h2' := hA2_entry u₂ v₂
      simp only [A, SimpleGraph.adjMatrix_apply, hnadj, hnadj₂, hne_uv, hne₂,
        ↓reduceIte, mul_zero, sub_zero, zero_add] at h1' h2'
      exact Nat.cast_injective (R := ℝ) (h1'.trans h2'.symm)
  · rintro ⟨ℓ, μ, hSRG⟩
    -- From IsSRGWith, A^2 = (ℓ - μ) A + (k - μ) I + μ J.
    have hA2 : A * A = ((ℓ : ℝ) - μ) • A + ((k : ℝ) - μ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (μ : ℝ) • J := by
      ext u w
      rw [adjMatrix_sq_apply G u w]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, J, Matrix.of_apply,
        smul_eq_mul, mul_one]
      by_cases huw : u = w
      · subst huw
        have hcn : Fintype.card ↑(G.commonNeighbors u u) = k := by
          exact Nat.cast_injective (R := ℝ) (by
            rw [← adjMatrix_sq_apply, SimpleGraph.adjMatrix_mul_self_apply_self, hreg.degree_eq])
        rw [hcn]
        simp [A, SimpleGraph.adjMatrix_apply]
      · by_cases hadj : G.Adj u w
        · rw [hSRG.of_adj u w hadj]
          simp [A, SimpleGraph.adjMatrix_apply, hadj, huw]
        · rw [hSRG.of_not_adj huw hadj]
          simp [A, SimpleGraph.adjMatrix_apply, hadj, huw]
    -- Every eigenvalue on (i ≠ i₀) satisfies the quadratic x^2 - (ℓ - μ) x - (k - μ) = 0.
    have hquad : ∀ i ∈ Finset.univ.erase i₀,
        hA.eigenvalues i ^ 2 - ((ℓ : ℝ) - μ) * hA.eigenvalues i - ((k : ℝ) - μ) = 0 := by
      intro i hi
      have hne_i : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hne_k : hA.eigenvalues i ≠ k := fun h => hne_i (hi₀_uniq i h)
      have hBi := hA.mulVec_eigenvectorBasis i
      have hsum0 : ∑ w, (hA.eigenvectorBasis i).ofLp w = 0 :=
        sum_eq_zero_of_eigenvector_ne_k G hreg _ hne_k _ hBi
      have hnonzero : (hA.eigenvectorBasis i).ofLp ≠ 0 := by
        intro h0
        have h1' : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
        have : hA.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
        rw [this, norm_zero] at h1'
        norm_num at h1'
      obtain ⟨u, hu⟩ := Function.ne_iff.mp hnonzero
      have hmul := congrFun (congrArg (fun M => M *ᵥ (hA.eigenvectorBasis i).ofLp) hA2) u
      rw [← Matrix.mulVec_mulVec, hBi, Matrix.mulVec_smul, hBi] at hmul
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hmul
      rw [hBi, hJ_mulVec, hsum0] at hmul
      simp only [Pi.smul_apply, smul_eq_mul, mul_zero, add_zero] at hmul
      have hfac : (hA.eigenvalues i ^ 2 - ((ℓ : ℝ) - μ) * hA.eigenvalues i - ((k : ℝ) - μ)) *
          (hA.eigenvectorBasis i).ofLp u = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_right hu
    -- Both θ and τ are in {hA.eigenvalues i | i ≠ i₀}, so both satisfy the quadratic.
    have hθ_mem : θ ∈ Multiset.map hA.eigenvalues (Finset.univ.erase i₀).val := by
      rw [← hms_erase]
      exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr
        (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩))
    have hτ_mem : τ ∈ Multiset.map hA.eigenvalues (Finset.univ.erase i₀).val := by
      rw [← hms_erase]
      exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr
        (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩))
    obtain ⟨iθ, hiθ, hθ_eq⟩ := Multiset.mem_map.mp hθ_mem
    obtain ⟨iτ, hiτ, hτ_eq⟩ := Multiset.mem_map.mp hτ_mem
    have hqθ := hquad iθ (Finset.mem_val.mp hiθ)
    have hqτ := hquad iτ (Finset.mem_val.mp hiτ)
    rw [hθ_eq] at hqθ
    rw [hτ_eq] at hqτ
    intro i hi
    have hqi := hquad i hi
    have hprod : (θ - τ) * ((hA.eigenvalues i - θ) * (hA.eigenvalues i - τ)) = 0 := by
      linear_combination (θ - τ) * hqi - (hA.eigenvalues i - τ) * hqθ +
        (hA.eigenvalues i - θ) * hqτ
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (ne_of_gt hτ_lt_θ))

end OMA.Aux_mo_224332_c2

theorem OMA.solution : type_of% @OMA.S_mo_224332_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n k G _ hreg hconn hne lam hanti hroots h1
    have hsetup := OMA.Aux_mo_224332_c2.setup_eigenvalues G hreg hconn hne lam hanti hroots h1
    obtain ⟨_, hden, _, hexp⟩ := hsetup
    set θ := lam ⟨1, h1⟩
    set τ := lam ⟨n - 1, by omega⟩
    have hbox : ∀ i : Fin (n - 1),
        (lam ⟨i.1 + 1, by omega⟩ - θ) * (lam ⟨i.1 + 1, by omega⟩ - τ) ≤ 0 := by
      intro i
      have a1 : lam ⟨i.1 + 1, by omega⟩ ≤ θ := hanti (by show 1 ≤ i.1 + 1; omega)
      have a2 : τ ≤ lam ⟨i.1 + 1, by omega⟩ := hanti (by show i.1 + 1 ≤ n - 1; omega)
      nlinarith
    have hS := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hbox i
    rw [hexp] at hS
    rw [div_le_iff₀ hden]
    linarith
  · intro n k G _ hreg hconn hne lam hanti hroots h1
    exact OMA.Aux_mo_224332_c2.eq_iff_srg G hreg hconn hne lam hanti hroots h1

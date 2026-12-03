import OMAStatements.S_mo_107354
import Mathlib

namespace OMA.W259B

lemma stage (U : Set (ℕ → Bool)) (hUo : IsOpen U) (hUd : Dense U) (N : ℕ) :
    ∃ M, N < M ∧ ∀ s : ℕ → Bool, ∃ g : ℕ → Bool, (∀ i < N, g i = s i) ∧
      ∀ h : ℕ → Bool, (∀ i < M, h i = g i) → h ∈ U := by
  classical
  let e : (Fin N → Bool) → ℕ → Bool := fun σ i => if h : i < N then σ ⟨i, h⟩ else false
  have hz : ∀ σ : Fin N → Bool, ∃ z : ℕ → Bool, ∃ m : ℕ, (∀ i < N, z i = e σ i) ∧
      ∀ h : ℕ → Bool, (∀ i < m, h i = z i) → h ∈ U := by
    intro σ
    obtain ⟨z, hz1, hz2⟩ := hUd.inter_open_nonempty (PiNat.cylinder (e σ) N)
      (PiNat.isOpen_cylinder _ _ _) ⟨e σ, PiNat.self_mem_cylinder _ _⟩
    obtain ⟨t, ⟨x, m, rfl⟩, hzt, htU⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hz2 hUo
    refine ⟨z, m, fun i hi => (PiNat.mem_cylinder_iff.1 hz1) i hi, ?_⟩
    intro h hh
    apply htU
    rw [← PiNat.mem_cylinder_iff_eq.1 hzt]
    exact PiNat.mem_cylinder_iff.2 hh
  choose z m hz1 hz2 using hz
  refine ⟨N + 1 + ∑ σ, m σ, by omega, ?_⟩
  intro s
  let σ : Fin N → Bool := fun i => s i.1
  refine ⟨z σ, ?_, ?_⟩
  · intro i hi
    rw [hz1 σ i hi]
    simp [e, σ, hi]
  · intro h hh
    apply hz2 σ h
    intro i hi
    apply hh
    have : m σ ≤ ∑ τ, m τ :=
      Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ σ)
    omega

lemma partition (S : Set (ℕ → Bool)) (hS : IsMeagre S) :
    ∃ p : ℕ → ℕ, p 0 = 0 ∧ StrictMono p ∧ ∀ X : Set ℕ,
      (∀ M : ℕ, ∃ m ≥ M, OMA.S_mo_107354.block p m ⊆ X) →
      ∃ y : ℕ → Bool, {n | y n = true} ⊆ X ∧ y ∉ S := by
  classical
  obtain ⟨t, htS, htG, htD⟩ := mem_residual.1 hS
  obtain ⟨f, hfo, rfl⟩ := htG.eq_iInter_nat
  have hfd : ∀ n, Dense (f n) := fun n => htD.mono (Set.iInter_subset _ n)
  let V : ℕ → Set (ℕ → Bool) := fun k => ⋂ i : Fin (k + 1), f i
  have hVo : ∀ k, IsOpen (V k) := fun k => isOpen_iInter_of_finite (fun i => hfo i)
  have hVd : ∀ k, Dense (V k) := fun k => dense_iInter_of_isOpen (fun i => hfo i) (fun i => hfd i)
  have hVf : ∀ k j, j ≤ k → V k ⊆ f j := fun k j hj =>
    Set.iInter_subset (fun i : Fin (k + 1) => f i) ⟨j, by omega⟩
  have L := fun k N => stage (V k) (hVo k) (hVd k) N
  choose Mf hMlt hMg using L
  choose G hG1 hG2 using hMg
  let p : ℕ → ℕ := fun n => Nat.rec (motive := fun _ => ℕ) 0 (fun k pk => Mf k pk) n
  have hp0 : p 0 = 0 := rfl
  have hpS : ∀ k, p (k + 1) = Mf k (p k) := fun k => rfl
  have hpm : StrictMono p := strictMono_nat_of_lt_succ (fun k => by rw [hpS]; exact hMlt k (p k))
  refine ⟨p, hp0, hpm, ?_⟩
  intro X hX
  let step : ℕ → (ℕ → Bool) → (ℕ → Bool) := fun (k : ℕ) (yk : ℕ → Bool) (i : ℕ) =>
    @ite _ (i < p k) (Classical.propDecidable _) (yk i)
      (@ite _ (i < p (k + 1) ∧ OMA.S_mo_107354.block p k ⊆ X) (Classical.propDecidable _)
        (G k (p k) yk i) false)
  let Y : ℕ → ℕ → Bool := fun n => Nat.rec (fun _ => false) (fun k yk => step k yk) n
  have hYS : ∀ k, Y (k + 1) = step k (Y k) := fun k => rfl
  have ha : ∀ k i, Y k i = true → i ∈ X := by
    intro k
    induction k with
    | zero => intro i h; exact absurd h (by simp [Y])
    | succ k ih =>
      intro i h
      rw [hYS] at h
      simp only [step] at h
      by_cases h1 : i < p k
      · rw [if_pos h1] at h
        exact ih i h
      · rw [if_neg h1] at h
        by_cases h2 : i < p (k + 1) ∧ OMA.S_mo_107354.block p k ⊆ X
        · exact h2.2 ⟨not_lt.1 h1, h2.1⟩
        · rw [if_neg h2] at h
          exact absurd h (by simp)
  have hb : ∀ k j, ∀ i < p k, Y (k + j) i = Y k i := by
    intro k j
    induction j with
    | zero => intro i _; rfl
    | succ j ih =>
      intro i hi
      have hle : p k ≤ p (k + j) := hpm.monotone (by omega)
      rw [← Nat.add_assoc, hYS]
      simp only [step]
      rw [if_pos (by omega)]
      exact ih i hi
  let y : ℕ → Bool := fun i => Y (i + 1) i
  have hc : ∀ k i, i < p k → y i = Y k i := by
    intro k i hi
    rcases le_total k (i + 1) with h | h
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
      show Y (i + 1) i = Y k i
      rw [hj]
      exact hb k j i hi
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
      have : i + 1 ≤ p (i + 1) := hpm.id_le _
      show Y (i + 1) i = Y k i
      rw [hj]
      exact (hb (i + 1) j i (by omega)).symm
  have hd : ∀ k, OMA.S_mo_107354.block p k ⊆ X → y ∈ V k := by
    intro k hk
    apply hG2 k (p k) (Y k) y
    intro i hi
    rw [hc (k + 1) i hi, hYS]
    simp only [step]
    by_cases h1 : i < p k
    · rw [if_pos h1]
      exact (hG1 k (p k) (Y k) i h1).symm
    · rw [if_neg h1, if_pos ⟨by rw [hpS]; exact hi, hk⟩]
  refine ⟨y, fun n hn => ha (n + 1) n hn, ?_⟩
  intro hyS
  apply htS _ hyS
  rw [Set.mem_iInter]
  intro j
  obtain ⟨k, hk, hkX⟩ := hX j
  exact hVf k j hk (hd k hkX)

end OMA.W259B

theorem OMA.solution : type_of% @OMA.S_mo_107354.main := by
  intro I J hI hJ
  have hJ' : IsMeagre (⋃ x, {f : ℕ → Bool | {n | f n = true} ∈ J x}) :=
    isMeagre_iUnion (fun x => hJ x)
  obtain ⟨p, hp0, hpm, hp⟩ := OMA.W259B.partition _ hI
  obtain ⟨q, hq0, hqm, hq⟩ := OMA.W259B.partition _ hJ'
  refine ⟨p, q, hp0, hq0, hpm, hqm, ?_⟩
  intro A hA hmem
  have hX : ∀ M : ℕ, ∃ m ≥ M, OMA.S_mo_107354.block p m ⊆ OMA.S_mo_107354.largeRows J A := by
    intro M
    obtain ⟨m, hm, hmA⟩ := hA M
    refine ⟨m, hm, ?_⟩
    intro x hx hxJ
    have hF : ∀ N : ℕ, ∃ n ≥ N, OMA.S_mo_107354.block q n ⊆ {y | (x, y) ∈ A} := by
      intro N
      obtain ⟨n, hn, hnA⟩ := hmA N
      exact ⟨n, hn, fun y hy => hnA (Set.mk_mem_prod hx hy)⟩
    obtain ⟨g, hgsub, hgS⟩ := hq _ hF
    apply hgS
    exact Set.mem_iUnion.2 ⟨x, (J x).lower hgsub hxJ⟩
  obtain ⟨g, hgsub, hgS⟩ := hp _ hX
  exact hgS (I.lower hgsub hmem)

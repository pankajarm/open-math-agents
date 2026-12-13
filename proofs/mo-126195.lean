import OMAStatements.S_mo_126195
import Mathlib
-- Credit: @pankajarm

namespace OMA.X214w4D

open OMA.S_mo_126195

lemma le_of_imp {G : Type} [Group G] (g g' : G) (hg : ∃ k, IsProdComm k g)
    (himp : ∀ k, IsProdComm k g → IsProdComm k g') : commLen g' ≤ commLen g :=
  Nat.sInf_le (himp _ (Nat.sInf_mem hg))

lemma pc_mul {G : Type} [Group G] (g h : G) (a b : ℕ) (hg : IsProdComm a g)
    (hh : IsProdComm b h) : IsProdComm (a + b) (g * h) := by
  obtain ⟨l1, h1, e1⟩ := hg
  obtain ⟨l2, h2, e2⟩ := hh
  exact ⟨l1 ++ l2, by simp [h1, h2], by simp [List.map_append, List.prod_append, e1, e2]⟩

lemma pc_inv {G : Type} [Group G] (g : G) (a : ℕ) (hg : IsProdComm a g) :
    IsProdComm a g⁻¹ := by
  obtain ⟨l, hl, e⟩ := hg
  refine ⟨(l.map Prod.swap).reverse, by simp [hl], ?_⟩
  rw [← e, List.prod_inv_reverse, List.map_reverse, List.map_map]
  congr 1
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [mul_assoc]

lemma pc_conj {G : Type} [Group G] (g x : G) (a : ℕ) (hg : IsProdComm a g) :
    IsProdComm a (x * g * x⁻¹) := by
  obtain ⟨l, hl, e⟩ := hg
  refine ⟨l.map (fun p => (MulAut.conj x p.1, MulAut.conj x p.2)), by simp [hl], ?_⟩
  have : x * g * x⁻¹ = MulAut.conj x g := by simp
  rw [this, ← e, map_list_prod, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp, map_mul, map_inv]

lemma pc_one {G : Type} [Group G] : IsProdComm 0 (1 : G) := ⟨[], rfl, rfl⟩

lemma pc_pow {G : Type} [Group G] (g : G) (hg : ∃ k, IsProdComm k g) (n : ℕ) :
    ∃ k, IsProdComm k (g ^ n) := by
  induction n with
  | zero => exact ⟨0, by simpa using pc_one⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := hg
    exact ⟨a + b, by rw [pow_succ]; exact pc_mul _ _ _ _ ha hb⟩

lemma cl_mul {G : Type} [Group G] (g h : G) (hg : ∃ k, IsProdComm k g)
    (hh : ∃ k, IsProdComm k h) : commLen (g * h) ≤ commLen g + commLen h :=
  Nat.sInf_le (pc_mul _ _ _ _ (Nat.sInf_mem hg) (Nat.sInf_mem hh))

end OMA.X214w4D

open OMA.X214w4D OMA.S_mo_126195 in
theorem OMA.solution : type_of% @OMA.S_mo_126195.main := by
  intro G _ g h hg hh
  refine ⟨cl_mul g h hg hh, ?_, ?_, ?_⟩
  · apply le_antisymm
    · exact le_of_imp g g⁻¹ hg (fun k hk => pc_inv g k hk)
    · have hg' : ∃ k, IsProdComm k g⁻¹ := by
        obtain ⟨k, hk⟩ := hg; exact ⟨k, pc_inv g k hk⟩
      have := le_of_imp g⁻¹ g⁻¹⁻¹ hg' (fun k hk => pc_inv g⁻¹ k hk)
      simpa using this
  · intro x
    apply le_antisymm
    · exact le_of_imp g _ hg (fun k hk => pc_conj g x k hk)
    · have hg' : ∃ k, IsProdComm k (x * g * x⁻¹) := by
        obtain ⟨k, hk⟩ := hg; exact ⟨k, pc_conj g x k hk⟩
      have := le_of_imp _ _ hg' (fun k hk => pc_conj (x * g * x⁻¹) x⁻¹ k hk)
      simpa [mul_assoc] using this
  · have hsub : Subadditive (fun n : ℕ => (commLen (g ^ n) : ℝ)) := by
      intro m n
      simp only
      rw [pow_add]
      exact_mod_cast cl_mul _ _ (pc_pow g hg m) (pc_pow g hg n)
    have hbdd : BddBelow (Set.range fun n : ℕ => (commLen (g ^ n) : ℝ) / n) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      positivity
    have := hsub.tendsto_lim hbdd
    unfold Subadditive.lim at this
    exact this

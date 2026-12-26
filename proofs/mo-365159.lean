import OMAStatements.S_mo_365159
import Mathlib

open Set Filter Topology OMA.S_mo_365159 in
theorem OMA.solution : type_of% @OMA.S_mo_365159.main := by
  constructor
  · intro A _ L I D prim it n h
    constructor
    · intro hI
      constructor
      · intro k
        choose B hB using hI
        refine ⟨∑ i ∈ Finset.range (k+n+1), (|B i| + 1), fun a _ hD => ?_⟩
        have hIa : I a ∈ Finset.range (k+n+1) := by
          have := h.upper a
          rw [Finset.mem_range]; omega
        have h1 : |B (I a)| + 1 ≤ ∑ i ∈ Finset.range (k+n+1), (|B i| + 1) :=
          Finset.single_le_sum (f := fun i => |B i| + 1) (fun i _ => by positivity) hIa
        have h2 := hB (I a) a rfl
        have h3 := le_abs_self (B (I a))
        nlinarith [h.pos a, sq_nonneg (L a - 1)]
      · intro a
        by_contra hc
        push Not at hc
        choose B hB using hI
        set S := ∑ i ∈ Finset.range (n+1), |B i| with hS
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
        have key : ∀ m : ℕ, (((m+1 : ℕ) : ℝ) * L a)^2 ≤ S := by
          intro m
          have hIa : I (it a (m+1)) ∈ Finset.range (n+1) := by
            have := h.upper (it a (m+1))
            have := hc m
            rw [Finset.mem_range]; omega
          have h1 : |B (I (it a (m+1)))| ≤ S :=
            Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) hIa
          have h2 := hB _ (it a (m+1)) rfl
          rw [h.scale a (m+1) (by omega)] at h2
          exact h2.trans ((le_abs_self _).trans h1)
        obtain ⟨m, hm⟩ := exists_nat_gt ((S+1) / L a)
        have hL := h.pos a
        rw [div_lt_iff₀ hL] at hm
        have h4 := key m
        have h5 : S + 1 < ((m+1 : ℕ) : ℝ) * L a := by push_cast; nlinarith
        nlinarith
    · rintro ⟨hb, hu⟩ k
      obtain ⟨B, hB⟩ := hb k
      have hK := h.compact B
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun m => {a | 0 < D (it a (m+1))})
        (fun m => h.unstable m) (fun a _ => mem_iUnion.mpr (hu a))
      set M := t.sup id + 1 with hM
      refine ⟨((((k+1)*M : ℕ) : ℝ) * |B|)^2, fun a ha => ?_⟩
      obtain ⟨b, hbp, mu, hmu, rfl⟩ := h.generate a
      have hDa : D (it b mu) ≤ k := ha ▸ h.lower _
      have hDb : D b ≤ k := by
        have := h.blocks b 1 1 mu one_pos one_pos (by omega)
        rw [h.first, one_mul] at this
        omega
      have hLb : L b ≤ B := hB b hbp hDb
      have := ht (show b ∈ {a | L a ≤ B} from hLb)
      simp only [mem_iUnion, mem_setOf_eq, exists_prop] at this
      obtain ⟨m, hmt, hm⟩ := this
      have hmM : m + 1 ≤ M := by
        have : id m ≤ t.sup id := Finset.le_sup hmt
        simp only [id] at this
        omega
      have hmul : mu ≤ (k+1)*M := by
        have hq : mu / (m+1) ≤ k := by
          rcases Nat.eq_zero_or_pos (mu / (m+1)) with h0 | h0
          · omega
          · have h1 := h.blocks b (m+1) (mu/(m+1)) mu (by omega) h0 (Nat.div_mul_le_self _ _)
            have h2 : mu/(m+1) ≤ mu/(m+1) * D (it b (m+1)) := Nat.le_mul_of_pos_right _ hm
            omega
        have h3 : mu < (mu/(m+1) + 1) * (m+1) := by
          have := Nat.lt_div_mul_add (a := mu) (b := m+1) (by omega)
          rw [add_mul, one_mul]; exact this
        have h4 : (mu/(m+1) + 1) * (m+1) ≤ (k+1)*M := Nat.mul_le_mul (by omega) hmM
        omega
      have hL : L (it b mu) ≤ (((k+1)*M : ℕ) : ℝ) * |B| := by
        rw [h.scale b mu hmu]
        exact mul_le_mul (by exact_mod_cast hmul) (hLb.trans (le_abs_self _)) (h.pos b).le
          (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (h.pos _).le hL 2
  · intro P V _ _ _ A L I U g₀ hU hmono hcov hblock
    have step : ∃ j : ℕ, ∀ᶠ g in 𝓝 g₀, ∀ x : V, (g,x) ∈ U j := by
      have hc : IsCompact (({g₀} : Set P) ×ˢ (univ : Set V)) := isCompact_singleton.prod isCompact_univ
      obtain ⟨t, ht⟩ := hc.elim_finite_subcover U hU (by
        rintro ⟨g, x⟩ ⟨hg, -⟩
        rw [mem_singleton_iff] at hg
        subst hg
        exact mem_iUnion.mpr (hcov x))
      refine ⟨t.sup id, ?_⟩
      have hsub : ({g₀} : Set P) ×ˢ (univ : Set V) ⊆ U (t.sup id) := by
        intro y hy
        have := ht hy
        simp only [mem_iUnion, exists_prop] at this
        obtain ⟨i, hi, h⟩ := this
        exact hmono (Finset.le_sup (f := id) hi) h
      obtain ⟨u, v, hu, -, hgu, hv, huv⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_univ (hU _) hsub
      filter_upwards [hu.mem_nhds (hgu rfl)] with g hg x
      exact huv ⟨hg, hv (mem_univ x)⟩
    obtain ⟨j, hj⟩ := step
    refine ⟨j, ?_⟩
    filter_upwards [hj] with g hg a
    by_contra hc
    push Not at hc
    have := hblock g j hg a (I g a + 1) (by push_cast; exact hc)
    omega

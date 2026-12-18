import OMAStatements.S_mo_206075
import Mathlib.Tactic

open Submodule in
theorem W40_step {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (K P Q : Submodule k V) (hPQ : P ≤ Q) (B T : Set V)
    (hBT : B ⊆ T) (hT : LinearIndepOn k id T) (hTP : T ⊆ P) (hBK : B ⊆ K)
    (hPT : (P : Set V) ⊆ span k T) (hKB : ((K ⊓ P : Submodule k V) : Set V) ⊆ span k B) :
    ∃ B' T' : Set V, B ⊆ B' ∧ T ⊆ T' ∧ B' ⊆ T' ∧ LinearIndepOn k id T' ∧ T' ⊆ Q ∧ B' ⊆ K ∧
      (Q : Set V) ⊆ span k T' ∧ ((K ⊓ Q : Submodule k V) : Set V) ⊆ span k B' := by
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ := exists_linearIndepOn_id_extension hT
    (Set.subset_union_left : T ⊆ T ∪ ((K ⊓ Q : Submodule k V) : Set V))
  obtain ⟨T', hT1, hT2, hT3, hT4⟩ := exists_linearIndepOn_id_extension hb4
    (Set.subset_union_left : b ⊆ b ∪ (Q : Set V))
  have hbQ : b ⊆ Q := by
    intro x hx
    rcases (Set.mem_union _ _ _).mp (hb1 hx) with h | h
    · exact hPQ (hTP h)
    · exact (Submodule.mem_inf.mp h).2
  have hbdiff : b \ T ⊆ ((K ⊓ Q : Submodule k V) : Set V) := by
    intro x hx
    rcases (Set.mem_union _ _ _).mp (hb1 hx.1) with h | h
    · exact absurd h hx.2
    · exact h
  refine ⟨B ∪ (b \ T), T', Set.subset_union_left, hb2.trans hT2, ?_, hT4, ?_, ?_, ?_, ?_⟩
  · exact Set.union_subset (hBT.trans (hb2.trans hT2)) (Set.sdiff_subset.trans hT2)
  · intro x hx
    rcases (Set.mem_union _ _ _).mp (hT1 hx) with h | h
    · exact hbQ h
    · exact h
  · exact Set.union_subset hBK (fun x hx => (Submodule.mem_inf.mp (hbdiff hx)).1)
  · exact Set.subset_union_right.trans hT3
  · intro x hx
    have hxb : x ∈ span k b := hb3 (Set.mem_union_right _ hx)
    have hsplit : span k b ≤ span k T ⊔ span k (b \ T) := by
      rw [← Submodule.span_union]
      apply Submodule.span_mono
      intro y hy
      by_cases hyT : y ∈ T
      · exact Or.inl hyT
      · exact Or.inr ⟨hy, hyT⟩
    obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.mp (hsplit hxb)
    have hwKQ : w ∈ K ⊓ Q := (Submodule.span_le.mpr hbdiff) hw
    have hyP : y ∈ P := (Submodule.span_le.mpr hTP) hy
    have hxK : x ∈ K := (Submodule.mem_inf.mp hx).1
    have hyK : y ∈ K := by
      have : y = x - w := by rw [← hyw]; abel
      rw [this]
      exact K.sub_mem hxK (Submodule.mem_inf.mp hwKQ).1
    have hyB : y ∈ span k B := hKB (Submodule.mem_inf.mpr ⟨hyK, hyP⟩)
    have hle : span k B ⊔ span k (b \ T) ≤ span k (B ∪ (b \ T)) := by rw [Submodule.span_union]
    rw [← hyw]
    exact hle (Submodule.add_mem_sup hyB hw)

open Submodule in
theorem OMA.solution : type_of% @OMA.S_mo_206075.main := by
  intro k V W _ _ _ _ _ f F n hF hFn
  have key : ∀ m, ∃ B T : Set V, B ⊆ T ∧ LinearIndepOn k id T ∧ T ⊆ F m ∧
      B ⊆ LinearMap.ker f ∧
      ∀ i ≤ m, (F i : Set V) ⊆ span k (T ∩ F i) ∧
        ((LinearMap.ker f ⊓ F i : Submodule k V) : Set V) ⊆ span k (B ∩ F i) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨B', T', -, -, h1, h2, h3, h4, h5, h6⟩ := W40_step (LinearMap.ker f) ⊥ (F 0)
        bot_le ∅ ∅ subset_rfl (linearIndepOn_empty k id) (Set.empty_subset _)
        (Set.empty_subset _)
        (fun x hx => by
          rw [SetLike.mem_coe, Submodule.mem_bot] at hx
          rw [hx]; exact Submodule.zero_mem _)
        (fun x hx => by
          rw [SetLike.mem_coe, Submodule.mem_inf, Submodule.mem_bot] at hx
          rw [hx.2]; exact Submodule.zero_mem _)
      refine ⟨B', T', h1, h2, h3, h4, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      constructor
      · rw [Set.inter_eq_left.mpr h3]; exact h5
      · rw [Set.inter_eq_left.mpr (h1.trans h3)]; exact h6
    | succ m ih =>
      obtain ⟨B, T, hBT, hT, hTF, hBK, hinv⟩ := ih
      obtain ⟨B', T', hBB, hTT, h1, h2, h3, h4, h5, h6⟩ := W40_step (LinearMap.ker f) (F m)
        (F (m+1)) (hF (Nat.le_succ m)) B T hBT hT hTF hBK
        ((hinv m le_rfl).1.trans (SetLike.coe_subset_coe.mpr (span_mono Set.inter_subset_left)))
        ((hinv m le_rfl).2.trans (SetLike.coe_subset_coe.mpr (span_mono Set.inter_subset_left)))
      refine ⟨B', T', h1, h2, h3, h4, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le hi with hi | hi
      · have := hinv i (by omega)
        exact ⟨this.1.trans (SetLike.coe_subset_coe.mpr
            (span_mono (Set.inter_subset_inter_left _ hTT))),
          this.2.trans (SetLike.coe_subset_coe.mpr
            (span_mono (Set.inter_subset_inter_left _ hBB)))⟩
      · subst hi
        constructor
        · rw [Set.inter_eq_left.mpr h3]; exact h5
        · rw [Set.inter_eq_left.mpr (h1.trans h3)]; exact h6
  obtain ⟨B, T, hBT, hT, -, hBK, hinv⟩ := key n
  refine ⟨B, T, hBT, hT, ?_, ?_, fun i hi => ⟨?_, ?_⟩⟩
  · apply le_antisymm (span_le.mpr hBK)
    intro x hx
    have hx' : x ∈ ((LinearMap.ker f ⊓ F n : Submodule k V) : Set V) := by
      rw [hFn]; simpa using hx
    exact span_mono Set.inter_subset_left ((hinv n le_rfl).2 hx')
  · rw [eq_top_iff]
    intro x _
    have hx' : x ∈ (F n : Set V) := by rw [hFn]; trivial
    exact span_mono Set.inter_subset_left ((hinv n le_rfl).1 hx')
  · apply le_antisymm
    · rw [span_le]
      intro x hx
      exact Submodule.mem_inf.mpr ⟨hBK hx.1, hx.2⟩
    · exact SetLike.coe_subset_coe.mp (hinv i hi).2
  · apply le_antisymm
    · rw [span_le]; exact Set.inter_subset_right
    · exact SetLike.coe_subset_coe.mp (hinv i hi).1

import OMAStatements.S_opg_the_bermond_thomassen_conjecture_c2
import Mathlib

namespace BTPf
open OMA.S_opg_the_bermond_thomassen_conjecture_c2

theorem finRotate_val (p : ℕ) (t : Fin p) : ((finRotate p t : Fin p) : ℕ) = (t.val + 1) % p := by
  rcases p with _ | n
  · exact t.elim0
  · rw [finRotate_apply, Fin.val_add]
    simp [Nat.add_mod]

theorem part1 (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (hl : ∀ v, ¬ G.Adj v v)
    (hd : ∀ v, 1 ≤ {w | G.Adj v w}.ncard) : HasDisjointCycles G 1 := by
  have hsucc : ∀ v, ∃ w, G.Adj v w := by
    intro v
    have h0 : {w | G.Adj v w}.ncard ≠ 0 := by have := hd v; omega
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero h0
    exact ⟨w, hw⟩
  choose f hf using hsucc
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨i0, j0, hij, heq0⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  have key : ∃ i j : ℕ, i < j ∧ f^[i] x = f^[j] x := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i0, j0, h, heq0⟩
    · exact ⟨j0, i0, h, heq0.symm⟩
  obtain ⟨i, j, hlt, heq⟩ := key
  obtain ⟨y, hy⟩ : ∃ y, y = f^[i] x := ⟨_, rfl⟩
  have hper : Function.IsPeriodicPt f (j - i) y := by
    show f^[j - i] y = y
    rw [hy, ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact heq.symm
  have hmem : y ∈ Function.periodicPts f := Function.mk_mem_periodicPts (by omega) hper
  obtain ⟨p, hp⟩ : ∃ p, p = Function.minimalPeriod f y := ⟨_, rfl⟩
  have hppos : 0 < p := hp ▸ Function.minimalPeriod_pos_of_mem_periodicPts hmem
  have hp1 : p ≠ 1 := by
    intro h
    have hfix : Function.IsFixedPt f y := Function.minimalPeriod_eq_one_iff_isFixedPt.1 (hp ▸ h)
    have hadj := hf y
    rw [hfix.eq] at hadj
    exact hl y hadj
  refine ⟨fun _ => p, fun _ t => f^[t.val] y, fun _ => ⟨show 2 ≤ p by omega, ?_, ?_⟩, ?_⟩
  · intro a b hab
    have ha : (a : ℕ) < Function.minimalPeriod f y := hp ▸ a.isLt
    have hb : (b : ℕ) < Function.minimalPeriod f y := hp ▸ b.isLt
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod ha hb hab)
  · intro t
    have hnext : f^[((finRotate p t : Fin p) : ℕ)] y = f^[t.val + 1] y := by
      rw [finRotate_val]
      have hmod := Function.iterate_mod_minimalPeriod_eq (f := f) (x := y) (n := t.val + 1)
      rw [← hp] at hmod
      exact hmod
    show G.Adj (f^[t.val] y) (f^[((finRotate p t : Fin p) : ℕ)] y)
    rw [hnext, Function.iterate_succ_apply']
    exact hf _
  · intro a b hab
    exact absurd (Subsingleton.elim a b) hab

theorem pairs {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (hl : ∀ v, ¬ G.Adj v v)
    (k : ℕ) (x0 : V) (hN : ∀ v, 2 * k - 1 ≤ (Finset.univ.filter (fun w => G.Adj v w)).card) :
    ∀ t ≤ k, ∃ φ : Fin t × Bool → V, Function.Injective φ ∧
      ∀ i, G.Adj (φ (i, false)) (φ (i, true)) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨fun q => q.1.elim0, fun a => a.1.elim0, fun i => i.elim0⟩
  | succ t ih =>
    intro ht
    obtain ⟨φ, hinj, hadj⟩ := ih (by omega)
    let S : Finset V := Finset.univ.image φ
    have hS : S.card = 2 * t := by
      rw [Finset.card_image_of_injective _ hinj]
      simp [Fintype.card_prod]
      ring
    have hcardV : 2 * k ≤ Fintype.card V := by
      have h1 := hN x0
      have h2 : (Finset.univ.filter (fun w => G.Adj x0 w)) ⊆ Finset.univ.erase x0 := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        exact hl _ hw.2
      have h3 := Finset.card_le_card h2
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h3
      omega
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := Finset.univ)
      (by rw [hS, Finset.card_univ]; omega)
    obtain ⟨w, hw, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S)
      (t := Finset.univ.filter (fun w => G.Adj u w)) (by have := hN u; omega)
    have huw : G.Adj u w := (Finset.mem_filter.1 hw).2
    have hne : u ≠ w := by
      rintro rfl
      exact hl u huw
    have hinS : ∀ q, φ q ∈ S := fun q => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hnotS : ∀ b : Bool, (if b then w else u) ∉ S := by
      intro b
      cases b
      · exact hu
      · exact hwS
    refine ⟨fun q => if h : (q.1 : ℕ) < t then φ (⟨q.1, h⟩, q.2) else (if q.2 then w else u), ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only at h
      by_cases ha : (a : ℕ) < t <;> by_cases ha' : (a' : ℕ) < t
      · rw [dif_pos ha, dif_pos ha'] at h
        have h4 := hinj h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h4
        exact Prod.ext (Fin.ext h4.1) h4.2
      · rw [dif_pos ha, dif_neg ha'] at h
        exact absurd (h ▸ hinS _) (hnotS b')
      · rw [dif_neg ha, dif_pos ha'] at h
        exact absurd (h.symm ▸ hinS _) (hnotS b)
      · rw [dif_neg ha, dif_neg ha'] at h
        have haa : a = a' := by
          apply Fin.ext
          have := a.isLt
          have := a'.isLt
          omega
        subst haa
        cases b <;> cases b' <;> simp_all
    · intro i
      by_cases hi : (i : ℕ) < t
      · simp only [dif_pos hi]
        exact hadj _
      · simp only [dif_neg hi]
        simpa using huw

theorem part2 (k : ℕ) (V : Type) [Fintype V] [Nonempty V] (G : Digraph V)
    (hl : ∀ v, ¬ G.Adj v v) (hs : ∀ v w, G.Adj v w → G.Adj w v)
    (hd : ∀ v, 2 * k - 1 ≤ {w | G.Adj v w}.ncard) : HasDisjointCycles G k := by
  classical
  have hN : ∀ v, 2 * k - 1 ≤ (Finset.univ.filter (fun w => G.Adj v w)).card := by
    intro v
    have := hd v
    rwa [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
  obtain ⟨x0⟩ := (inferInstance : Nonempty V)
  obtain ⟨φ, hinj, hadj⟩ := pairs G hl k x0 hN k le_rfl
  refine ⟨fun _ => 2, fun i => ![φ (i, false), φ (i, true)], fun i => ⟨le_rfl, ?_, ?_⟩, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · have := hinj hab
      simp at this
    · have := hinj hab
      simp at this
    · rfl
  · intro j
    fin_cases j
    · simpa [finRotate_apply] using hadj i
    · simpa [finRotate_apply] using hs _ _ (hadj i)
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    fin_cases a <;> fin_cases b <;>
      · have := hinj hb
        simp only [Prod.mk.injEq] at this
        exact hij this.1.symm

theorem part3a (k : ℕ) (v : Fin (2 * k - 1)) :
    2 * k - 2 ≤ {w | (completeSym (2 * k - 1)).Adj v w}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have h : (Finset.univ.filter (fun w => (completeSym (2 * k - 1)).Adj v w)) = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h hw => h hw.symm, fun h hw => h hw.symm⟩
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

theorem part3b (k : ℕ) (hk : 0 < k) : ¬ HasDisjointCycles (completeSym (2 * k - 1)) k := by
  rintro ⟨m, c, hc, hdisj⟩
  classical
  let U : Finset (Fin (2 * k - 1)) := Finset.univ.biUnion (fun i => Finset.univ.image (c i))
  have hU : U.card = ∑ i, m i := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.card_image_of_injective _ (hc i).2.1]
      simp
    · intro i _ j _ hij
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hx'
      exact Set.disjoint_left.1 (hdisj i j hij) ⟨a, ha⟩ ⟨b, hb⟩
  have hsum : 2 * k ≤ ∑ i, m i := by
    calc 2 * k = ∑ _i : Fin k, 2 := by simp [mul_comm]
      _ ≤ ∑ i, m i := Finset.sum_le_sum (fun i _ => (hc i).1)
  have hle : U.card ≤ 2 * k - 1 := by
    have h5 := Finset.card_le_univ U
    rwa [Fintype.card_fin] at h5
  omega

end BTPf

theorem OMA.solution : type_of% @OMA.S_opg_the_bermond_thomassen_conjecture_c2.main :=
  ⟨fun V _ _ G hl hd => BTPf.part1 V G hl hd,
    fun k _ V _ _ G hl hs hd => BTPf.part2 k V G hl hs hd,
    fun k hk => ⟨BTPf.part3a k, BTPf.part3b k hk⟩⟩

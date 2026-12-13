import OMAStatements.S_mo_384331
import Mathlib.Tactic

theorem W7_384331_inter {n : ℕ} (S : Finset (Fin n)) (x y : Fin n) (hx : x ∈ S) (hy : y ∉ S) :
    (S ∩ {x, y}).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext z
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, rfl | rfl⟩
    · rfl
    · exact absurd hz hy
  · rintro rfl; exact ⟨hx, Or.inl rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_384331.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · simp [Fintype.card_finset_len]
  · intro S
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hSc : (S.1 ×ˢ S.1ᶜ).card = 2 * (n - 2) := by
      rw [Finset.card_product, Finset.card_compl, Fintype.card_fin, S.2]
    rw [← hSc]
    symm
    have hne : ∀ p ∈ S.1 ×ˢ S.1ᶜ, p.1 ≠ p.2 := by
      intro p hp h
      rw [Finset.mem_product, Finset.mem_compl] at hp
      exact hp.2 (h ▸ hp.1)
    apply Finset.card_bij (fun (p : Fin n × Fin n) hp =>
      (⟨{p.1, p.2}, Finset.card_pair (hne p hp)⟩ : OMA.S_mo_384331.Vertex n))
    · intro p hp
      rw [SimpleGraph.mem_neighborFinset]
      rw [Finset.mem_product, Finset.mem_compl] at hp
      exact W7_384331_inter S.1 p.1 p.2 hp.1 hp.2
    · intro p hp q hq hpq
      rw [Finset.mem_product, Finset.mem_compl] at hp hq
      have h := congrArg Subtype.val hpq
      simp only at h
      have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := h ▸ (by simp)
      have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := h ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact absurd (h2 ▸ hq.1) hp.2
        · exact Prod.ext h1 h2
      · exact absurd (h1 ▸ hp.1) hq.2
    · intro T hT
      rw [SimpleGraph.mem_neighborFinset] at hT
      have hT' : (S.1 ∩ T.1).card = 1 := hT
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hT'
      have hxST : x ∈ S.1 ∩ T.1 := by rw [hx]; simp
      rw [Finset.mem_inter] at hxST
      obtain ⟨y, hyT, hyx⟩ := Finset.exists_mem_ne (by rw [T.2]; norm_num) x
      have hyS : y ∉ S.1 := by
        intro hyS
        have : y ∈ S.1 ∩ T.1 := Finset.mem_inter.mpr ⟨hyS, hyT⟩
        rw [hx, Finset.mem_singleton] at this
        exact hyx this
      refine ⟨(x, y), Finset.mem_product.mpr ⟨hxST.1, Finset.mem_compl.mpr hyS⟩, ?_⟩
      apply Subtype.ext
      show ({x, y} : Finset (Fin n)) = T.1
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hxST.2
        · exact hyT
      · rw [T.2, Finset.card_pair (Ne.symm hyx)]
  · intro hn S T hST
    by_cases hadj : (OMA.S_mo_384331.johnsonGraph n).Adj S T
    · exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp⟩
    · have h2 : (S.1 ∩ T.1).card ≠ 2 := by
        intro h
        apply hST
        have h1 : S.1 ∩ T.1 = S.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h, S.2])
        have h1' : S.1 ∩ T.1 = T.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h, T.2])
        exact Subtype.ext (h1.symm.trans h1')
      have hle : (S.1 ∩ T.1).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_left).trans S.2.le
      have h1 : (S.1 ∩ T.1).card ≠ 1 := hadj
      have h0 : (S.1 ∩ T.1).card = 0 := by omega
      rw [Finset.card_eq_zero] at h0
      obtain ⟨a, haS⟩ : ∃ a, a ∈ S.1 := Finset.card_pos.mp (by rw [S.2]; norm_num)
      obtain ⟨c, hcT⟩ : ∃ c, c ∈ T.1 := Finset.card_pos.mp (by rw [T.2]; norm_num)
      have haT : a ∉ T.1 := by
        intro h; have : a ∈ S.1 ∩ T.1 := Finset.mem_inter.mpr ⟨haS, h⟩; simp [h0] at this
      have hcS : c ∉ S.1 := by
        intro h; have : c ∈ S.1 ∩ T.1 := Finset.mem_inter.mpr ⟨h, hcT⟩; simp [h0] at this
      have hac : a ≠ c := fun h => haT (h ▸ hcT)
      let U : OMA.S_mo_384331.Vertex n := ⟨{a, c}, Finset.card_pair hac⟩
      have hSU : (OMA.S_mo_384331.johnsonGraph n).Adj S U :=
        W7_384331_inter S.1 a c haS hcS
      have hUT : (OMA.S_mo_384331.johnsonGraph n).Adj U T := by
        show (({a, c} : Finset (Fin n)) ∩ T.1).card = 1
        rw [Finset.inter_comm, Finset.pair_comm]
        exact W7_384331_inter T.1 c a hcT haT
      exact ⟨SimpleGraph.Walk.cons hSU (SimpleGraph.Walk.cons hUT SimpleGraph.Walk.nil),
        by simp⟩

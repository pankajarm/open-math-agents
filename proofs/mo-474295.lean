import OMAStatements.S_mo_474295

open OMA.S_mo_474295

private lemma exists_unprinted (f : List Bool →. List Bool) (n : ℕ) :
    ∃ w : List Bool, ∀ q : List Bool, w ∈ f q → n < q.length := by
  classical
  let Q : Set (List Bool) := {q : List Bool | q.length ≤ n}
  have hQ_fin : Q.Finite := by
    have hsub : Q ⊆ ⋃ k ∈ Finset.range (n + 1), {q : List Bool | q.length = k} := by
      intro q hq
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
      exact ⟨q.length, Nat.lt_succ_of_le hq, rfl⟩
    refine (Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => ?_).subset hsub
    have hbij : Set.Finite (Set.range (fun v : List.Vector Bool k => v.1)) := Set.finite_range _
    refine hbij.subset fun q hq => ⟨⟨q, hq⟩, rfl⟩
  let S : Set (List Bool) := {w : List Bool | ∃ q ∈ Q, w ∈ f q}
  have hS_fin : S.Finite := by
    let g : List Bool → Option (List Bool) := fun q =>
      if h : (f q).Dom then some ((f q).get h) else none
    have hsub : S ⊆ Option.some ⁻¹' (g '' Q) := by
      rintro w ⟨q, hqQ, hwf⟩
      refine ⟨q, hqQ, ?_⟩
      have hdom : (f q).Dom := Part.dom_iff_mem.mpr ⟨w, hwf⟩
      simp only [g, dif_pos hdom, Option.some.injEq]
      exact Part.get_eq_of_mem hwf hdom
    exact ((hQ_fin.image g).preimage (fun _ _ _ _ h => Option.some.inj h)).subset hsub
  have hinf : (Set.univ : Set (List Bool)).Infinite := Set.infinite_univ
  obtain ⟨w, -, hw⟩ := (hinf.sdiff hS_fin).nonempty
  refine ⟨w, fun q hwf => ?_⟩
  by_contra hle
  exact hw ⟨q, not_lt.mp hle, hwf⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474295.main) := by
  classical
  rintro ⟨⟨U, -, hU_opt⟩, -⟩
  choose w hw using fun n : ℕ => exists_unprinted (U ({n} : Set ℕ)) n
  let V : Set ℕ → List Bool →. List Bool := fun A p =>
    if h : ∃ n : ℕ, A = {n} then
      if p = [] then Part.some (w h.choose) else Part.none
    else Part.none
  have hV : OraclePrefixMachine V := by
    intro A
    constructor
    · by_cases hA : ∃ n : ℕ, A = {n}
      · have hVA : V A = fun p => if p = [] then Part.some (w hA.choose) else Part.none := by
          funext p; simp [V, hA]
        rw [hVA]
        have hpart : Partrec (fun p : List Bool => if p = [] then Part.some (w hA.choose) else Part.none) := by
          have hcond : Partrec (fun p : List Bool =>
              cond (decide (p = [])) (Part.some (w hA.choose)) Part.none) :=
            Partrec.cond (PrimrecPred.decide (Primrec.eq.comp Primrec.id (Primrec.const []))).to_comp
              (Computable.const (w hA.choose)).partrec Partrec.none
          exact hcond.of_eq fun p => by by_cases hp : p = [] <;> simp [hp]
        exact hpart.recursiveIn
      · have hVA : V A = fun _ => Part.none := by
          funext p; simp [V, hA]
        rw [hVA]
        exact Partrec.none.recursiveIn
    · intro p q hp hq _
      by_cases hA : ∃ n : ℕ, A = {n}
      · simp only [V, dif_pos hA] at hp hq
        have hp' : p = [] := by
          by_contra hne
          simp [hne] at hp
        have hq' : q = [] := by
          by_contra hne
          simp [hne] at hq
        rw [hp', hq']
      · simp [V, hA] at hp
  obtain ⟨c, hc⟩ := hU_opt V hV
  have hmem : w c ∈ V ({c} : Set ℕ) [] := by
    have hex : ∃ n : ℕ, ({c} : Set ℕ) = {n} := ⟨c, rfl⟩
    simp [V, dif_pos hex]
  obtain ⟨q, hqU, hqlen⟩ := hc ({c} : Set ℕ) [] (w c) hmem
  have hlt := hw c q hqU
  simp only [List.length_nil, zero_add] at hqlen
  omega

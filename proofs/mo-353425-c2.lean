import OMAStatements.S_mo_353425_c2

open OMA.S_mo_353425_c2 Finset
variable {n m : ℕ}

private def axis (i : Fin n) : Vec n := fun j => if i = j then 1 else 0

private theorem axis_mem (b : Bool) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    axis i ∈ points b S := by
  have h : normSqE (axis i) = 1 := by simp [normSqE, axis, ite_pow]
  refine ⟨?_, by cases b <;> simp [h]⟩
  intro j hj
  have hn : i ≠ j := fun e => hj (e ▸ hi)
  simp [axis, hn]

private theorem separate (b : Bool) {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T)
    {z : Vec n} (hz : z ∈ points b T) :
    (if b then 2 else 1 : ℝ) ≤ distanceSq (axis i) z := by
  have expand : distanceSq (axis i) z = 1 + normSqE z := by
    have term (j : Fin n) :
        (axis i j - z j)^2 = (if i = j then 1 else 0) + z j ^ 2 := by
      by_cases e : i = j
      · subst j
        simp [axis, hz.1 _ hi]
      · simp [axis, e]
    simp only [distanceSq, term, sum_add_distrib]
    simp [normSqE]
  rw [expand]
  have hn : 0 ≤ normSqE z := sum_nonneg (fun _ _ => sq_nonneg _)
  have hu := hz.2
  cases b <;> simp at hu ⊢ <;> linarith

private theorem triangleSq (x y z : Vec n) :
    distanceSq x z ≤ 2 * (distanceSq x y + distanceSq y z) := by
  unfold distanceSq
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  nlinarith [sq_nonneg (x i - 2*y i + z i)]

private theorem nested {b : Bool} {ε : ℝ} (he : 4 * ε^2 ≤ (if b then 2 else 1))
    {S T : Finset (Fin n)} {Y : Set (Vec n)}
    (hs : close ε (points b S) Y) (ht : close ε (points b T) Y) : S ⊆ T := by
  intro i hi
  by_contra hi'
  obtain ⟨y, hy, hxy⟩ := hs.1 _ (axis_mem b hi)
  obtain ⟨z, hz, hyz⟩ := ht.2 y hy
  linarith [separate b hi' hz, triangleSq (axis i) y z]

private theorem pack {b : Bool} {ε : ℝ} (he : 4 * ε^2 ≤ (if b then 2 else 1))
    {F : Finset (Finset (Fin n))} {C : Fin m → Set (Vec n)}
    (hc : covers b ε F C) : F.card ≤ m := by
  classical
  have h (s : ↥F) : ∃ j, close ε (points b s.val) (C j) := hc s.val s.property
  let f (s : ↥F) := Classical.choose (h s)
  have inj : Function.Injective f := by
    intro s t e
    have hs : close ε (points b s.val) (C (f s)) := Classical.choose_spec (h s)
    have ht : close ε (points b t.val) (C (f t)) := Classical.choose_spec (h t)
    rw [e] at hs
    exact Subtype.ext (Subset.antisymm (nested he hs ht) (nested he ht hs))
  simpa using Fintype.card_le_of_injective f inj

theorem OMA.solution : type_of% @OMA.S_mo_353425_c2.main := by
  intro n m b ε _ he C
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    simpa [card_powersetCard] using pack he hk
  · intro h
    simpa [card_erase_of_mem, card_powerset] using pack he h
  · intro h
    simpa [card_powerset] using pack he h

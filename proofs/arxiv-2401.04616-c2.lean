import OMAStatements.S_arxiv_2401_04616_c2

open OMA.S_arxiv_2401_04616_c2 OMA.S_arxiv_2401_04616_c2.Seg

private theorem member (a : Seg) : ∃ i, covers a i := by
  cases a with
  | neg s => exact ⟨s, Int.le_refl s⟩
  | pos r => exact ⟨r, Int.le_refl r⟩
  | fin r _ h => exact ⟨r, Int.le_refl r, h⟩

private theorem shift (a : Seg) (i : Int) : inside a (i+1) ↔ covers a i := by
  unfold inside
  rw [Int.add_sub_cancel]

private theorem entails {a b : Seg} (h : nested a b) : ∀ i, covers a i → covers b i :=
  fun i hi => (shift b i).mp (h _ ((shift a i).mpr hi))

private theorem gap {a b : Seg} (h : apart a b) :
    ∃ i j k, i ≤ j ∧ j ≤ k ∧ covers a i ∧ covers b k ∧ ¬covers a j ∧ ¬covers b j := by
  obtain ⟨i, hi⟩ := member a
  obtain ⟨k, hk⟩ := member b
  obtain ⟨t, left, right⟩ := h
  have l := left _ ((shift a i).mpr hi)
  have r := right _ ((shift b k).mpr hk)
  exact ⟨i, t-1, k, by omega, by omega, hi, hk,
    fun e => (Int.lt_irrefl t) (left t e), fun e => (Int.lt_irrefl t) (right t e)⟩

private theorem condition {a b : Seg} (h : compatible a b) : general a b := by
  intro interval
  rcases h with h|h|h|h
  · exact .inl (entails h)
  · exact .inr (entails h)
  · obtain ⟨i,j,k,u,v,h₁,h₂,n₁,n₂⟩ := gap h
    exact ((interval i j k u v (.inl h₁) (.inr h₂)).elim n₁ n₂).elim
  · obtain ⟨i,j,k,u,v,h₁,h₂,n₁,n₂⟩ := gap h
    exact ((interval i j k u v (.inr h₁) (.inl h₂)).elim n₂ n₁).elim

private theorem appendProd {R : Type} [CommRing R] (p : Seg → R) (xs ys : List Seg) :
    product p (xs ++ ys) = product p xs * product p ys := by
  induction xs with
  | nil => simp [product]
  | cons a xs ih => rw [List.cons_append, product, product, ih, mul_assoc]

private theorem distribute {R : Type} [CommRing R] {a b c d e f g i j k x : R}
    (h : (a*b)*(c*d) = x+(e*f)*(g*i)) (p : b*d = j+k*f*i)
    (t : a*c*k = e*g) : x = a*c*j := by
  grind

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04616_c2.main := by
  intro R _ X P w simple unit add hn hp ptolemy exchange fusion stable
  have image (a : Seg) : X a = w (twist a) * P a := by
    cases a with
    | neg s => exact hn s
    | pos r => exact hp r
    | fin r s h =>
      have e := ptolemy r s h
      rw [hn, hp, hn, hp] at e
      change X _ = w (s+1-r) * _
      rw [show s+1-r = (s+1)+(-r) by omega, add]
      apply distribute e (exchange r s h)
      rw [← add, ← add, ← add]
      congr 1
      omega
  have split (xs : List Seg) : ∃ i, product X xs = w i * product P xs := by
    induction xs with
    | nil => exact ⟨0, by simp [product, unit]⟩
    | cons a xs ih =>
      obtain ⟨i, hi⟩ := ih
      refine ⟨twist a + i, ?_⟩
      rw [product, product, image a, hi, add, mul_mul_mul_comm]
  have single (xs : List Seg) (h : ∀ a ∈ xs, ∀ b ∈ xs, compatible a b) :
      simple (product X xs) := by
    obtain ⟨i, hi⟩ := split xs
    rw [hi]
    exact stable _ _ (fusion xs fun a ha b hb => condition (h a ha b hb))
  refine ⟨image, fun xs h => ⟨single xs h, ?_⟩⟩
  rw [← appendProd]
  apply single
  simpa only [List.mem_append, or_self] using h

import OMAStatements.S_arxiv_2609_12311_c2

open OMA.S_arxiv_2609_12311_c2

variable {G : Type} [AddCommGroup G] [DecidableEq G]

private lemma replaceTerms {f g : G → Int} (x : G) (L : List (G × Int))
    (e : ∀ t ∈ L, f (x - t.1) = g (x - t.1)) : conv f x L = conv g x L := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rw [conv, conv, e t (by simp), ih (fun s hs => e s (by simp [hs]))]

private lemma vanish {f : G → Int} (x : G) (L : List (G × Int))
    (e : ∀ t ∈ L, f (x - t.1) = 0) : conv f x L = 0 := by
  rw [replaceTerms (g := fun _ => 0) x L e]
  clear e
  induction L with
  | nil => rfl
  | cons t L ih => simp [conv, ih]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_12311_c2.main := by
  intro G _ _ h a L hp
  have down (x : G) (t) (ht : t ∈ L) : h (x - t.1) < h x := by
    rw [map_sub]
    have := hp t ht
    omega
  have unit (f) (hf : inverse a L h f) : a = 1 ∨ a = -1 := by
    have hz := hf.2 0
    have e : conv f 0 L = 0 := vanish 0 L fun t ht =>
      hf.1 _ (by simpa using down 0 t ht)
    rw [e, Int.add_zero, delta, if_pos rfl] at hz
    exact Int.eq_one_or_neg_one_of_mul_eq_one hz
  constructor
  · constructor
    · rintro ⟨f,hf⟩
      exact unit f hf
    intro ha
    have neg (n : Nat) (x : G) (hx : h x < 0) : approx a L n x = 0 := by
      induction n generalizing x with
      | zero => rfl
      | succ n ih =>
        have ne : x ≠ 0 := by intro ex; simp [ex] at hx
        have e := vanish (f := approx a L n) x L
          (fun t ht => ih _ (Int.lt_trans (down x t ht) hx))
        simp [approx, e, delta, ne]
    have stable (m n : Nat) (x : G) (hm : h x < m) (hn : h x < n) :
        approx a L m x = approx a L n x := by
      induction m generalizing n x with
      | zero => exact (neg n x (by omega)).symm
      | succ m ih =>
        cases n with
        | zero => exact neg (m+1) x (by omega)
        | succ n =>
          rw [approx, approx]
          have e := replaceTerms (f := approx a L m) (g := approx a L n) x L
            (fun t ht => ih n _ (by have := down x t ht; omega)
              (by have := down x t ht; omega))
          rw [e]
    let f (x : G) := approx a L (h x + 1).toNat x
    refine ⟨f, fun x hx => neg _ x hx, ?_⟩
    intro x
    let n := (h x + 1).toNat
    have hx : h x < n := by dsimp [n]; omega
    have e : conv f x L = conv (approx a L n) x L :=
      replaceTerms x L fun t ht => stable _ _ _ (by omega) (Int.lt_trans (down x t ht) hx)
    have ef : f x = approx a L (n+1) x := stable _ _ x hx (by omega)
    rw [e, ef, approx]
    rcases ha with rfl|rfl <;> simp <;> omega
  · intro f hf n
    have hu := unit f hf
    induction n with
    | zero => exact fun x hx => hf.1 x (by omega)
    | succ n ih =>
      intro x hx
      have e : conv f x L = conv (approx a L n) x L :=
        replaceTerms x L fun t ht => ih _ (by have := down x t ht; omega)
      have eq := hf.2 x
      rw [approx, ← e]
      rcases hu with rfl|rfl <;> simp at eq ⊢ <;> omega

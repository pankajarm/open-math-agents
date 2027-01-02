import OMAStatements.S_mo_369026_c2

namespace RunCoding
open OMA.S_mo_369026_c2

variable {L : Type} [LinearOrder L]

private lemma cov (x y : L ×ₗ ℤ) :
    x ⋖ y ↔ x.1 = y.1 ∧ x.2 + 1 = y.2 := by
  rw [Prod.Lex.covBy_iff, Order.covBy_iff_add_one_eq]
  exact or_iff_left fun h => (not_isMax (ofLex x).2) h.2.1

private lemma fiber (x y : L ×ₗ ℤ) : linked x y ↔ x.1 = y.1 := by
  constructor
  · intro h
    apply h {z | x.1 = z.1} rfl
    intro a ha b hab
    exact Eq.trans ha (hab.elim (fun t => ((cov _ _).mp t).1)
      (fun t => ((cov _ _).mp t).1.symm))
  · intro h S hx hs
    have all (m : ℤ) : toLex (x.1,m) ∈ S := by
      refine Int.inductionOn' m x.2 hx ?_ ?_
      · intro k _ ih
        exact hs _ ih _ (Or.inl ((cov _ _).mpr ⟨rfl,rfl⟩))
      · intro k _ ih
        exact hs _ ih _ (Or.inr ((cov _ _).mpr ⟨rfl,sub_add_cancel k 1⟩))
    rw [h] at all
    exact all y.2

private lemma strict (x y : L ×ₗ ℤ) : before x y ↔ x.1 < y.1 := by
  rw [before, fiber, Prod.Lex.lt_iff]
  exact ⟨fun h => h.1.elim id (fun e => (h.2 e.1).elim), fun h => ⟨Or.inl h,h.ne⟩⟩

private lemma quotient (x y : L ×ₗ ℤ) : step x y ↔ x.1 ⋖ y.1 := by
  simp only [step, strict]
  exact ⟨fun h => ⟨h.1, fun {c} a b => h.2 ⟨toLex (c,0), a,b⟩⟩,
    fun h => ⟨h.1,fun ⟨_,a,b⟩ => h.2 a b⟩⟩

/-- Over index k realized in X, truncate to the interval [0,k+1].
All other rational indices support full copies of the integers. -/
private abbrev Blocks (X : ℕ → Prop) :=
  {z : ℚ ×ₗ ℤ // ∀ k : ℕ, z.1 = k → X k → 0 ≤ z.2 ∧ z.2 ≤ (k:ℤ)+1}

private abbrev M (X : ℕ → Prop) := Blocks X ×ₗ ℤ

variable {X : ℕ → Prop}

private def key (x : M X) := x.1.val.1
private def pos (x : M X) := x.1.val.2

private def pt (X : ℕ → Prop) (r : ℚ) (j : ℤ)
    (h : ∀ k : ℕ, r = k → X k → 0 ≤ j ∧ j ≤ (k:ℤ)+1) : M X :=
  toLex (⟨toLex (r,j),h⟩,0)

private lemma nxt (x y : M X) :
    step x y ↔ key x = key y ∧ pos x + 1 = pos y := by
  rw [quotient]
  have lt (a b : Blocks X) :
      a < b ↔ a.val.1 < b.val.1 ∨ a.val.1 = b.val.1 ∧ a.val.2 < b.val.2 :=
    Prod.Lex.lt_iff
  constructor
  · intro h
    rcases (lt _ _).mp h.1 with e | ⟨e,d⟩
    · obtain ⟨r,hr,hr'⟩ := exists_between e
      exact (h.2 (c := (pt X r 0 (by intros; omega)).1)
        ((lt _ _).mpr (.inl hr)) ((lt _ _).mpr (.inl hr'))).elim
    · refine ⟨e, ?_⟩
      change x.1.val.2 + 1 = y.1.val.2
      by_contra ne
      have hv : ∀ k : ℕ, key x = k → X k →
          0 ≤ pos x + 1 ∧ pos x + 1 ≤ (k:ℤ)+1 := by
        intro k a b
        have lx := x.1.property k a b
        have ly := y.1.property k (e.symm.trans a) b
        unfold pos
        omega
      apply h.2 (c := (pt X (key x) (pos x+1) hv).1)
      · exact (lt _ _).mpr (.inr ⟨rfl,lt_add_one _⟩)
      · exact (lt _ _).mpr (.inr ⟨e,show x.1.val.2+1 < y.1.val.2 by omega⟩)
  · rintro ⟨e,d⟩
    unfold pos at d
    unfold key at e
    refine ⟨(lt _ _).mpr (.inr ⟨e, by omega⟩), ?_⟩
    intro z hz hz'
    rw [lt] at hz hz'
    rcases hz with h|⟨h,i⟩ <;> rcases hz' with j|⟨j,l⟩
    · exact (h.trans j).ne e
    · exact (h.trans_eq j).ne e
    · exact (h.trans_lt j).ne e
    · omega

private lemma leftEnd (x : M X) :
    (¬ ∃ y, step y x) ↔ ∃ k : ℕ, key x = k ∧ X k ∧ pos x = 0 := by
  constructor
  · intro h
    by_contra bad
    have valid : ∀ k : ℕ, key x = k → X k → 0 ≤ pos x - 1 ∧ pos x - 1 ≤ (k:ℤ)+1 := by
      intro k e hk
      have hb := x.1.property k e hk
      have ne : pos x ≠ 0 := fun he => bad ⟨k,e,hk,he⟩
      unfold pos at *
      omega
    exact h ⟨pt X (key x) (pos x-1) valid,(nxt _ _).mpr ⟨rfl,sub_add_cancel _ _⟩⟩
  · rintro ⟨k,e,hk,hp⟩ ⟨y,hy⟩
    obtain ⟨ey,dy⟩ := (nxt _ _).mp hy
    have ly : 0 ≤ pos y := (y.1.property k (ey.trans e) hk).1
    omega

private lemma length (x : M X) (k : ℕ) (e : key x = k) (hk : X k) (n : ℕ) :
    tailLen n x ↔ pos x + n = (k:ℤ)+1 := by
  induction n generalizing x with
  | zero =>
    rw [tailLen]
    constructor
    · intro h
      by_contra ne
      have b : 0 ≤ pos x ∧ pos x ≤ (k:ℤ)+1 := x.1.property k e hk
      have valid : ∀ i : ℕ, key x = i → X i →
          0 ≤ pos x + 1 ∧ pos x + 1 ≤ (i:ℤ)+1 := by
        intro i hi _
        have eq : i = k := Nat.cast_injective (R := ℚ) (hi.symm.trans e)
        omega
      exact h ⟨pt X (key x) (pos x+1) valid,(nxt _ _).mpr ⟨rfl,rfl⟩⟩
    · rintro eq ⟨y,hy⟩
      obtain ⟨ey,dy⟩ := (nxt _ _).mp hy
      have b : pos y ≤ (k:ℤ)+1 := (y.1.property k (ey.symm.trans e) hk).2
      omega
  | succ n ih =>
    rw [tailLen]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨ey,dy⟩ := (nxt _ _).mp hy
      have t := (ih y (ey.symm.trans e)).mp h
      omega
    · intro eq
      have b : 0 ≤ pos x := (x.1.property k e hk).1
      have valid : ∀ i : ℕ, key x = i → X i →
          0 ≤ pos x + 1 ∧ pos x + 1 ≤ (i:ℤ)+1 := by
        intro i hi _
        have t : i = k := Nat.cast_injective (R := ℚ) (hi.symm.trans e)
        omega
      refine ⟨pt X (key x) (pos x+1) valid,(nxt _ _).mpr ⟨rfl,rfl⟩,(ih (pt X (key x) (pos x+1) valid) e).mpr ?_⟩
      change pos x + 1 + n = (k:ℤ)+1
      omega

private lemma decode (X : ℕ → Prop) (n : ℕ) : query (M X) n ↔ X n := by
  constructor
  · rintro ⟨x,h,t⟩
    obtain ⟨k,e,hk,hp⟩ := (leftEnd x).mp h
    have ht := (length x k e hk _).mp t
    have eq : n = k := by omega
    exact eq.symm ▸ hk
  · intro hn
    let x := pt X (n:ℚ) 0 (by intros; omega)
    refine ⟨x,(leftEnd x).mpr ⟨n,rfl,hn,rfl⟩,(length x n rfl hn _).mpr ?_⟩
    change 0 + ((n+1:ℕ):ℤ) = (n:ℤ)+1
    omega

end RunCoding

open RunCoding OMA.S_mo_369026_c2

theorem OMA.solution : type_of% @OMA.S_mo_369026_c2.main := by
  intro X
  refine ⟨M X,inferInstance,?_,⟨pt X 0 0 (by intros; omega)⟩,?_,decode X,?_⟩
  · exact Function.Injective.countable (f := (fun x : M X => ((ofLex x.1.val),x.2) : M X → (ℚ × ℤ) × ℤ))
      (fun x y h => by
        apply ofLex.injective
        exact Prod.ext (Subtype.ext (ofLex.injective (congrArg Prod.fst h))) (congrArg (fun z : (ℚ × ℤ) × ℤ => z.2) h))
  · intro x
    exact ⟨⟨toLex (x.1,x.2-1),(cov _ _).mpr ⟨rfl,sub_add_cancel _ _⟩⟩,
      ⟨toLex (x.1,x.2+1),(cov _ _).mpr ⟨rfl,rfl⟩⟩⟩
  · intro T code hc ht
    exact ⟨code,hc,fun n => ((ht n).trans (decode X n)).symm⟩

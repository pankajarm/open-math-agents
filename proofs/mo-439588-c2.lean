import OMAStatements.S_mo_439588_c2

open OMA.S_mo_439588_c2

namespace AlternatingSizes
variable {E : Type} {V : Domains E} {X Y Z : E}

private lemma inclusion (h : ∀ x, V.mem x X → V.mem x Y) : Embeds V X Y := by
  obtain ⟨G,hG⟩ := V.sepProd X Y (.eq .x .y)
  refine ⟨id,G,h,fun _ _ _ _ a => a, ?_⟩
  intro x y
  rw [hG]
  change (V.mem x X ∧ V.mem y Y ∧ x = y) ↔ (V.mem x X ∧ x = y)
  exact ⟨fun a => ⟨a.1,a.2.2⟩, fun a => ⟨a.1,a.2 ▸ h x a.1,a.2⟩⟩

private lemma reflE (x : E) : Embeds V x x := inclusion (fun _ a => a)

private lemma chain (a : Embeds V X Y) (b : Embeds V Y Z) : Embeds V X Z := by
  obtain ⟨f,F,hf,fi,fg⟩ := a
  obtain ⟨g,G,hg,gi,gg⟩ := b
  obtain ⟨H,hH⟩ := V.sepProd X Z (.exZ (.conj
    (.mem (.pair .x .z) (.param F)) (.mem (.pair .z .y) (.param G))))
  refine ⟨g ∘ f,H,fun x hx => hg _ (hf x hx),
    fun x y hx hy e => fi x y hx hy (gi _ _ (hf x hx) (hf y hy) e),?_⟩
  intro x y
  rw [hH]
  change (V.mem x X ∧ V.mem y Z ∧ ∃ w, V.mem (V.pair x w) F ∧ V.mem (V.pair w y) G) ↔
    (V.mem x X ∧ g (f x) = y)
  constructor
  · rintro ⟨hx,_,w,fw,gw⟩
    exact ⟨hx,(congrArg g ((fg x w).mp fw).2).trans ((gg w y).mp gw).2⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨hx,hg _ (hf x hx),f x,(fg _ _).mpr ⟨hx,rfl⟩,(gg _ _).mpr ⟨hf _ hx,rfl⟩⟩

-- Both the singleton map and the diagonal use only the specified separation
-- instances. No appeal to the comparability of external cardinals is needed.
private lemma intoPower (V : Domains E) (A : E) : Smaller V A (V.power A) := by
  constructor
  · obtain ⟨G,hG⟩ := V.sepProd A (V.power A) (.eq (.sing .x) .y)
    have hm : ∀ x, V.mem x A → V.mem (V.sing x) (V.power A) := by
      intro x hx
      apply (V.memPower _ _).mpr
      intro t ht
      rw [(V.memSing _ _).mp ht]
      exact hx
    refine ⟨V.sing,G,hm,?_,?_⟩
    · intro x y _ _ e
      exact (V.memSing x y).mp (e ▸ (V.memSing x x).mpr rfl)
    · intro x y
      rw [hG]
      change (V.mem x A ∧ V.mem y (V.power A) ∧ V.sing x = y) ↔ (V.mem x A ∧ V.sing x = y)
      exact ⟨fun a => ⟨a.1,a.2.2⟩, fun a => ⟨a.1,a.2 ▸ hm x a.1,a.2⟩⟩
  · rintro ⟨f,G,hf,fi,fg⟩
    obtain ⟨D,hD⟩ := V.sep A (.exZ (.conj
      (.mem (.pair .z .x) (.param G)) (.neg (.mem .x .z))))
    have eq (x : E) : V.mem x D ↔ V.mem x A ∧ ∃ y, V.mem (V.pair y x) G ∧ ¬ V.mem x y :=
      hD x
    have dp : V.mem D (V.power A) := (V.memPower _ _).mpr (fun t ht => ((eq t).mp ht).1)
    have no : ¬ V.mem (f D) D := by
      intro h
      obtain ⟨_,y,g,hn⟩ := (eq _).mp h
      obtain ⟨yp,hy⟩ := (fg _ _).mp g
      have e := fi y D yp dp hy
      exact hn (e.symm ▸ h)
    exact no ((eq _).mpr ⟨hf D dp,D,(fg _ _).mpr ⟨dp,rfl⟩,no⟩)

private lemma upper (V : Domains E) (X Y : E) : ∃ Z, Smaller V X Z ∧ Smaller V Y Z := by
  have a : Embeds V X (V.union X Y) := inclusion (fun t h => (V.memUnion t _ _).mpr (Or.inl h))
  have b : Embeds V Y (V.union X Y) := inclusion (fun t h => (V.memUnion t _ _).mpr (Or.inr h))
  have p := intoPower V (V.union X Y)
  exact ⟨_,⟨chain a p.1, fun e => p.2 (chain e a)⟩,⟨chain b p.1, fun e => p.2 (chain e b)⟩⟩

private lemma strictChain (a : Smaller V X Y) (b : Smaller V Y Z) : Smaller V X Z :=
  ⟨chain a.1 b.1, fun h => a.2 (chain b.1 h)⟩

private lemma descending {d : ℕ → E} (hd : ∀ n, Smaller V (d (n+1)) (d n))
    {m n : ℕ} (hlt : m < n) : Smaller V (d n) (d m) := by
  induction n, hlt using Nat.le_induction with
  | base => exact hd m
  | succ n _ ih => exact strictChain (hd n) ih

private lemma separated {P Q : E → Prop} (h : UnboundedPair V P Q)
    (x y : E) (hx : P x) (hy : Q y) (xy : Embeds V x y) : ¬ Embeds V y x :=
  fun yx => h.2.2.2.2 y (h.1 x y xy yx hx) hy

private lemma soundOfNoChain
    (no : ¬ ∃ d : ℕ → E, ∀ n, Smaller V (d (n+1)) (d n)) :
    Sound V := by
  intro P Q hu I _ X Y h
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f, hf⟩
  apply no
  refine ⟨X ∘ f, fun n => ?_⟩
  obtain ⟨p, q, a⟩ := h.1 (f (n+1))
  have b := h.2 _ _ (hf n)
  exact ⟨chain a b, fun e => separated hu _ _ p q a (chain b e)⟩

-- A well-ordered index gets an alternating array by recursion above the
-- union bound for the previous rows.
private lemma fill (start : E) {P Q : E → Prop} (pair : UnboundedPair V P Q)
    (I : Type) [LinearOrder I] (wf : WellFounded ((· < ·) : I → I → Prop))
    (bd : ∀ f : I → E, ∃ B, ∀ i, Embeds V (f i) B) :
    ∃ X Y : I → E, Alternates V P Q X Y := by
  classical
  have advance (i : I) (old : ∀ j, j < i → E × E) :
      ∃ r : E × E, P r.1 ∧ Q r.2 ∧ Embeds V r.1 r.2 ∧
        ∀ j (h : j < i), Embeds V (old j h).2 r.1 := by
    obtain ⟨b, hb⟩ := bd (fun j => if h : j < i then (old j h).2 else start)
    obtain ⟨x, bx, px⟩ := pair.2.2.1 b
    obtain ⟨y, xy, qy⟩ := pair.2.2.2.1 x
    refine ⟨(x,y), px, qy, xy, ?_⟩
    intro j hj
    have t := hb j
    rw [dif_pos hj] at t
    exact chain t bx
  let step (i : I) (old : ∀ j, j < i → E × E) := (advance i old).choose
  let rows : I → E × E := wf.fix step
  have spec (i : I) : P (rows i).1 ∧ Q (rows i).2 ∧ Embeds V (rows i).1 (rows i).2 ∧
      ∀ j, j < i → Embeds V (rows j).2 (rows i).1 := by
    have eq : rows i = step i (fun j _ => rows j) := wf.fix_eq step i
    rw [eq]
    exact (advance i (fun j _ => rows j)).choose_spec
  exact ⟨fun i => (rows i).1, fun i => (rows i).2,
    fun i => ⟨(spec i).1, (spec i).2.1, (spec i).2.2.1⟩,
    fun i j h => (spec j).2.2.2 i h⟩

private def patch (P : E → Prop) (d : ℕ → E) (r : ℕ) (X : E) : Prop :=
  (¬ Embeds V X (d 0) ∧ P X) ∨
  ∃ n, Embeds V X (d (2*n+r)) ∧ Embeds V (d (2*n+r)) X

private lemma patched {P : E → Prop} (hp : Spectrum V P)
    (d : ℕ → E) (r : ℕ) : Spectrum V (patch (V := V) P d r) := by
  rintro X Y a b (⟨nx, px⟩ | ⟨n, e, f⟩)
  · exact Or.inl ⟨fun t => nx (chain a t), hp X Y a b px⟩
  · exact Or.inr ⟨n, chain b e, chain f a⟩

private lemma cofinalPatch (up : ∀ X Y, ∃ Z, Smaller V X Z ∧ Smaller V Y Z)
    {P : E → Prop} (hp : Cofinal V P) (d : ℕ → E) (r : ℕ) :
    Cofinal V (patch (V := V) P d r) := by
  intro X
  obtain ⟨Z, xz, dz⟩ := up X (d 0)
  obtain ⟨T, zt, pt⟩ := hp Z
  exact ⟨T, chain xz.1 zt, Or.inl ⟨fun td => dz.2 (chain zt td), pt⟩⟩

private lemma under {d : ℕ → E} (hd : ∀ n, Smaller V (d (n+1)) (d n))
    (k : ℕ) : Embeds V (d k) (d 0) := by
  cases k with
  | zero => exact reflE (V := V) _
  | succ n => exact (descending hd (Nat.succ_pos n)).1

private lemma sameLarge {d : ℕ → E} (hd : ∀ n, Smaller V (d (n+1)) (d n))
    (P : E → Prop) (r : ℕ) (X : E) (large : ¬ Embeds V X (d 0)) :
    patch (V := V) P d r X ↔ P X := by
  constructor
  · rintro (⟨_, p⟩ | ⟨n, h, _⟩)
    · exact p
    · exact False.elim (large (chain h (under hd _)))
  · exact fun p => Or.inl ⟨large, p⟩

private lemma newPair (up : ∀ X Y, ∃ Z, Smaller V X Z ∧ Smaller V Y Z)
    {P Q : E → Prop} (pair : UnboundedPair V P Q)
    {d : ℕ → E} (hd : ∀ n, Smaller V (d (n+1)) (d n)) :
    UnboundedPair V (patch (V := V) P d 1) (patch (V := V) Q d 0) := by
  refine ⟨patched pair.1 d 1, patched pair.2.1 d 0,
    cofinalPatch up pair.2.2.1 d 1, cofinalPatch up pair.2.2.2.1 d 0, ?_⟩
  rintro X (⟨ha, pa⟩ | ⟨n, a, b⟩) (⟨hc, qc⟩ | ⟨m, c, e⟩)
  · exact pair.2.2.2.2 _ pa qc
  · exact ha (chain c (under hd _))
  · exact hc (chain a (under hd _))
  · by_cases h : 2*n+1 < 2*m+0
    · exact (descending hd h).2 (chain b c)
    · exact (descending hd (show 2*m+0 < 2*n+1 by omega)).2 (chain e a)

private lemma badModel (P Q : E → Prop) {d : ℕ → E}
    (hd : ∀ n, Smaller V (d (n+1)) (d n)) :
    Alternates V (patch (V := V) P d 1) (patch (V := V) Q d 0) (I := OrderDual ℕ)
      (fun i => d (2 * OrderDual.ofDual i + 1)) (fun i => d (2 * OrderDual.ofDual i)) := by
  constructor
  · intro i
    let k := OrderDual.ofDual i
    exact ⟨Or.inr ⟨k, reflE (V := V) _, reflE (V := V) _⟩, Or.inr ⟨k, reflE (V := V) _, reflE (V := V) _⟩, (hd (2*k)).1⟩
  · intro i j hij
    change OrderDual.ofDual j < OrderDual.ofDual i at hij
    exact (descending hd (show 2 * OrderDual.ofDual j + 1 < 2 * OrderDual.ofDual i by omega)).1

end AlternatingSizes
open AlternatingSizes

theorem OMA.solution : type_of% @OMA.S_mo_439588_c2.main := by
  intro E V hV P Q pair
  have up := upper V
  obtain ⟨start⟩ := hV
  refine ⟨⟨?_, soundOfNoChain⟩, ?_, fill start pair, separated pair⟩
  · rintro h ⟨d, hd⟩
    have w := h _ _ (newPair up pair hd) _ _ _ (badModel P Q hd)
    exact (wellFounded_iff_isEmpty_descending_chain.mp w).false
      ⟨OrderDual.toDual, fun n => Nat.lt_succ_self n⟩
  · intro d hd
    exact ⟨_, _, newPair up pair hd, fun X h =>
      ⟨sameLarge hd P 1 X h, sameLarge hd Q 0 X h⟩, badModel P Q hd⟩

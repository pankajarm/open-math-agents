import OMAStatements.S_arxiv_2302_00352_c2
import Mathlib

namespace GW2302

open FirstOrder OMA.S_arxiv_2302_00352_c2

section lower
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D : ℕ}

/-- vertices of degree `< D` -/
def bad (H : SimpleGraph (Fin n)) (D : ℕ) : Set (Fin n) := {x | {z | H.Adj x z}.ncard < D}

theorem bad_card (hG : ∀ x y, x ≠ y → 2 * D < {z | ¬ (G.Adj x z ↔ G.Adj y z)}.ncard)
    {k : ℕ} {H : SimpleGraph (Fin n)} (hH : IsFlip k G H) : (bad H D).ncard ≤ k := by
  obtain ⟨part, toggle, hsymm, hadj⟩ := hH
  have hinj : Set.InjOn part (bad H D) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hG x y hne
    have hsub : {z | ¬ (G.Adj x z ↔ G.Adj y z)} ⊆ ({z | H.Adj x z} ∪ {z | H.Adj y z}) ∪ {x, y} := by
      intro z hz
      by_cases hzx : z = x
      · exact Or.inr (Or.inl hzx)
      by_cases hzy : z = y
      · exact Or.inr (Or.inr hzy)
      left
      have h2 := hadj x z (Ne.symm hzx)
      have h3 := hadj y z (Ne.symm hzy)
      rw [hxy] at h2
      simp only [Set.mem_setOf_eq, Set.mem_union] at hz ⊢
      tauto
    have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h3 := Set.ncard_union_le ({z | H.Adj x z} ∪ {z | H.Adj y z}) {x, y}
    have h4 := Set.ncard_union_le {z | H.Adj x z} {z | H.Adj y z}
    have h5 := Set.ncard_pair hne
    have hx' : {z | H.Adj x z}.ncard < D := hx
    have hy' : {z | H.Adj y z}.ncard < D := hy
    omega
  have h := Set.ncard_le_ncard_of_injOn (t := (Set.univ : Set (Fin k))) part (fun _ _ => trivial) hinj
    (Set.toFinite _)
  simpa using h

theorem runner (hG : ∀ x y, x ≠ y → 2 * D < {z | ¬ (G.Adj x z ↔ G.Adj y z)}.ncard)
    {r k : ℕ} (hr : 1 ≤ r) (hk : k < D) {H : SimpleGraph (Fin n)} {v : Fin n}
    (h : Wins r k G H v) : D ≤ {z | H.Adj v z}.ncard → False := by
  induction h with
  | announce H H' v hH' _ ih =>
    intro hv
    have h1 := bad_card hG hH'
    obtain ⟨w, hw, hwb⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (lt_of_le_of_lt h1 (lt_of_lt_of_le hk hv)) (Set.toFinite _)
    have hw2 : D ≤ {z | H'.Adj w z}.ncard := not_lt.1 hwb
    have hne : {z | H'.Adj w z}.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    exact ih w ⟨SimpleGraph.Walk.cons hw SimpleGraph.Walk.nil, by simpa using hr⟩ hne hw2

theorem lower (hn : 2 ≤ n) (hG : ∀ x y, x ≠ y → 2 * D < {z | ¬ (G.Adj x z ↔ G.Adj y z)}.ncard)
    {r k : ℕ} (hr : 1 ≤ r) (h : FlipperWins r k G) : D ≤ k := by
  by_contra hk
  push Not at hk
  have hself : IsFlip 1 G G := ⟨fun _ => 0, fun _ _ => False, fun _ _ h => h, fun v w _ => by simp⟩
  have h1 := bad_card hG hself
  have h2 : ∃ v, v ∉ bad G D := by
    by_contra hall
    push Not at hall
    have h3 : bad G D = Set.univ := Set.eq_univ_of_forall hall
    rw [h3, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    omega
  obtain ⟨v, hv⟩ := h2
  exact runner hG hr hk (h v) (not_lt.1 hv)

end lower

section bits

abbrev W (n : ℕ) : Type := Fin n → ZMod 2

theorem zmod2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

theorem half (n : ℕ) (u : W n) (hu : u ≠ 0) :
    2 * {z : W n | u ⬝ᵥ z = 1}.ncard = 2 ^ n := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  have hi1 : u i = 1 := (zmod2 (u i)).resolve_left hi
  have hflip : ∀ z : W n, u ⬝ᵥ (z + Pi.single i 1) = u ⬝ᵥ z + 1 := by
    intro z; rw [dotProduct_add, dotProduct_single, mul_one, hi1]
  have hcomp : {z : W n | u ⬝ᵥ z = 1}ᶜ = (fun z => z + Pi.single i 1) '' {z : W n | u ⬝ᵥ z = 1} := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hz
      have hz0 := (zmod2 (u ⬝ᵥ z)).resolve_right hz
      refine ⟨z + Pi.single i 1, by rw [hflip, hz0, zero_add], ?_⟩
      funext l
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      simp only [Pi.add_apply, add_assoc, h2, add_zero]
    · rintro ⟨y, hy, rfl⟩
      rw [hflip, hy]; decide
  have h1 := Set.ncard_add_ncard_compl {z : W n | u ⬝ᵥ z = 1}
  rw [hcomp, Set.ncard_image_of_injective _ (add_left_injective _)] at h1
  have h2 : Nat.card (W n) = 2 ^ n := by simp [W]
  omega

/-- a graph on `2^n` vertices with pairwise very different neighbourhoods -/
theorem exists_graph (n : ℕ) : ∃ G : SimpleGraph (Fin (2 ^ n)),
    ∀ x y, x ≠ y → 2 ^ n ≤ 2 * {z | ¬ (G.Adj x z ↔ G.Adj y z)}.ncard + 4 := by
  classical
  have hc : Fintype.card (W n) = 2 ^ n := by simp [W]
  let e : Fin (2 ^ n) ≃ W n := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨SimpleGraph.fromRel fun x y => e x ⬝ᵥ e y = 1, fun x y hxy => ?_⟩
  have hu : e x - e y ≠ 0 := sub_ne_zero.2 (e.injective.ne hxy)
  have hhalf := half n _ hu
  have hsub : {z : W n | (e x - e y) ⬝ᵥ z = 1} ⊆ e '' ({z | ¬ ((SimpleGraph.fromRel
      fun x y => e x ⬝ᵥ e y = 1).Adj x z ↔ (SimpleGraph.fromRel fun x y => e x ⬝ᵥ e y = 1).Adj y z)}
      ∪ {x, y}) := by
    intro z hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    by_cases h1 : e.symm z = x
    · exact Or.inr (Or.inl h1)
    by_cases h2 : e.symm z = y
    · exact Or.inr (Or.inr h2)
    left
    simp only [Set.mem_setOf_eq, SimpleGraph.fromRel_adj, e.apply_symm_apply, dotProduct_comm z, or_self,
      ne_eq, Ne.symm h1, Ne.symm h2, not_false_eq_true, true_and]
    simp only [Set.mem_setOf_eq, sub_dotProduct] at hz
    intro h
    rcases zmod2 (e x ⬝ᵥ z) with h3 | h3 <;> rcases zmod2 (e y ⬝ᵥ z) with h4 | h4 <;>
      rw [h3, h4] at hz h <;> revert hz h <;> decide
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ e.injective] at h1
  have h2 := Set.ncard_union_le {z | ¬ ((SimpleGraph.fromRel
      fun x y => e x ⬝ᵥ e y = 1).Adj x z ↔ (SimpleGraph.fromRel fun x y => e x ⬝ᵥ e y = 1).Adj y z)}
      {x, y}
  have h3 := Set.ncard_pair hxy
  omega

end bits

section diversity

theorem nd_mono {m n N : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph (Fin N)} (f : H ↪g G)
    (h : NeighbourhoodDiversityLE m G) : NeighbourhoodDiversityLE m H := by
  obtain ⟨part, hp⟩ := h
  refine ⟨part ∘ f, fun x y hxy z hx hy => ?_⟩
  rw [← f.map_adj_iff, ← f.map_adj_iff]
  exact hp _ _ hxy _ (f.injective.ne hx) (f.injective.ne hy)

theorem nd_flip {m n : ℕ} {G : SimpleGraph (Fin n)} (h : NeighbourhoodDiversityLE m G) :
    IsFlip m G ⊥ := by
  obtain ⟨part, hp⟩ := h
  refine ⟨part, fun a b => ∃ x y, x ≠ y ∧ part x = a ∧ part y = b ∧ G.Adj x y, ?_, ?_⟩
  · rintro a b ⟨x, y, hxy, hx, hy, h⟩
    exact ⟨y, x, hxy.symm, hy, hx, h.symm⟩
  · intro v w hvw
    have key : (∃ x y, x ≠ y ∧ part x = part v ∧ part y = part w ∧ G.Adj x y) ↔ G.Adj v w := by
      constructor
      · rintro ⟨x, y, hxy, hx, hy, h⟩
        by_cases hvy : v = y
        · subst hvy
          by_cases hwx : w = x
          · subst hwx; exact h.symm
          · have h1 := (hp w x (hy.symm.trans hx.symm) v hvw (Ne.symm hxy)).2 h
            exact h1.symm
        · have h1 : G.Adj v y := (hp x v hx y hxy.symm (Ne.symm hvy)).1 h
          have h2 := (hp y w hy v hvy hvw).1 h1.symm
          exact h2.symm
      · intro h; exact ⟨v, w, hvw, rfl, rfl, h⟩
    change False ↔ (G.Adj v w ↔ ¬ (∃ x y, x ≠ y ∧ part x = part v ∧ part y = part w ∧ G.Adj x y))
    rw [key]; tauto

theorem nd_ab (m : ℕ) (𝒞 : GraphClass) (h : ∀ n, ∀ G ∈ 𝒞 n, NeighbourhoodDiversityLE m G) :
    AlmostBoundedFlipWidth 𝒞 := by
  intro r _ ε hε
  refine ⟨m, fun n N H G hG ⟨f⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, by rw [Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg le_rfl _), fun v => v.elim0⟩
  · refine ⟨m, ?_, fun v => ?_⟩
    · have : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · exact Wins.announce _ ⊥ _ (nd_flip (nd_mono f (h N G hG))) fun w _ ⟨u, hu⟩ => hu.elim

/-- swapping twins of the same colour is an automorphism of the coloured graph -/
theorem swap_holds {m c n : ℕ} (φ : (colLang c).Formula (Fin 2)) {G : SimpleGraph (Fin n)}
    (col : Fin n → Fin c) (part : Fin n → Fin m)
    (hp : ∀ x y, part x = part y → ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z))
    (x y : Fin n) (hxy : part x = part y) (hc : col x = col y) (a b : Fin n) :
    Holds φ G col (Equiv.swap x y a) (Equiv.swap x y b) ↔ Holds φ G col a b := by
  classical
  letI := colStructure G col
  have hadj : ∀ u v, G.Adj (Equiv.swap x y u) (Equiv.swap x y v) ↔ G.Adj u v := by
    intro u v
    have hq := hp x y hxy
    by_cases hux : u = x
    · subst hux
      by_cases hvx : v = u
      · subst hvx; simp
      · by_cases hvy : v = y
        · subst hvy; simp [G.adj_comm]
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hvx hvy]
          exact (hq v hvx hvy).symm
    · by_cases huy : u = y
      · subst huy
        by_cases hvy : v = u
        · subst hvy; simp
        · by_cases hvx : v = x
          · subst hvx; simp [G.adj_comm]
          · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hvx hvy]
            exact hq v hvx hvy
      · rw [Equiv.swap_apply_of_ne_of_ne hux huy]
        by_cases hvx : v = x
        · subst hvx
          rw [Equiv.swap_apply_left, G.adj_comm, G.adj_comm u]; exact (hq u hux huy).symm
        · by_cases hvy : v = y
          · subst hvy
            rw [Equiv.swap_apply_right, G.adj_comm, G.adj_comm u]; exact hq u hux huy
          · rw [Equiv.swap_apply_of_ne_of_ne hvx hvy]
  have hcol : ∀ u, col (Equiv.swap x y u) = col u := by
    intro u
    rcases Equiv.swap_apply_eq_iff.1 (rfl : Equiv.swap x y u = _) |> fun _ => em (u = x) with h | h
    · subst h; rw [Equiv.swap_apply_left, hc]
    · by_cases h' : u = y
      · subst h'; rw [Equiv.swap_apply_right, hc]
      · rw [Equiv.swap_apply_of_ne_of_ne h h']
  let g : (Fin n) ≃[colLang c] (Fin n) :=
    { Equiv.swap x y with
      map_fun' := fun f => Empty.elim f
      map_rel' := by
        intro k R z
        cases R with
        | adj => exact hadj _ _
        | color i =>
          change col (Equiv.swap x y (z 0)) = i ↔ col (z 0) = i
          rw [hcol] }
  have h := Language.StrongHomClass.realize_formula g φ (v := ![a, b])
  have e : (g ∘ ![a, b] : Fin 2 → Fin n) = ![Equiv.swap x y a, Equiv.swap x y b] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h

theorem nd_interpret {m c n : ℕ} (φ : (colLang c).Formula (Fin 2)) {G : SimpleGraph (Fin n)}
    (col : Fin n → Fin c) (h : NeighbourhoodDiversityLE m G) :
    NeighbourhoodDiversityLE (m * c) (interpret φ G col) := by
  obtain ⟨part, hp⟩ := h
  refine ⟨fun x => finProdFinEquiv (part x, col x), fun x y hxy z hx hy => ?_⟩
  have h1 := finProdFinEquiv.injective hxy
  have h2 := (Prod.mk.inj h1).1
  have h3 := (Prod.mk.inj h1).2
  have e1 := swap_holds φ col part hp x y h2 h3 x z
  have e2 := swap_holds φ col part hp x y h2 h3 z x
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx hy] at e1 e2
  simp only [interpret, SimpleGraph.fromRel_adj, e1, e2, ne_eq, Ne.symm hx, Ne.symm hy]

theorem nd_md (m : ℕ) (𝒞 : GraphClass) (h : ∀ n, ∀ G ∈ 𝒞 n, NeighbourhoodDiversityLE m G) :
    MonadicallyDependent 𝒞 := by
  rintro ⟨c, _, φ, hφ⟩
  obtain ⟨G, hG⟩ := exists_graph (m * c + 3)
  obtain ⟨N, G', col, hG', ⟨f⟩⟩ := hφ _ G trivial
  obtain ⟨part, hp⟩ := nd_mono f (nd_interpret φ col (h N G' hG'))
  have hlt : m * c < 2 ^ (m * c + 3) :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))
  obtain ⟨x, y, hxy, hpxy⟩ := Fintype.exists_ne_map_eq_of_card_lt part (by simpa using hlt)
  have h1 := hG x y hxy
  have h2 : {z | ¬ (G.Adj x z ↔ G.Adj y z)} ⊆ {x, y} := by
    intro z hz
    by_contra hz'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz'
    exact hz (hp x y hpxy z hz'.1 hz'.2)
  have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
  rw [Set.ncard_pair hxy] at h3
  have h4 : 2 ^ (m * c + 3) = 2 ^ (m * c) * 8 := by rw [pow_add]; norm_num
  have h5 : 1 ≤ 2 ^ (m * c) := Nat.one_le_two_pow
  have h6 : m * c = 0 := by
    by_contra h0
    have : 2 ^ 1 ≤ 2 ^ (m * c) := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.2 h0)
    omega
  have := (part x).isLt
  omega

end diversity

theorem all_not_ab : ¬ AlmostBoundedFlipWidth allGraphs := by
  intro h
  obtain ⟨C, hC⟩ := h 1 le_rfl (1 / 2) (by norm_num)
  obtain ⟨j, hj⟩ := exists_nat_gt (|C| + 2)
  have hj2 : (2 : ℝ) < j := by have := abs_nonneg C; linarith
  have hj2' : 2 < j := by exact_mod_cast hj2
  set n := 2 * j + 4 with hn
  obtain ⟨G, hG⟩ := exists_graph n
  obtain ⟨k, hk, hw⟩ := hC _ _ G G trivial ⟨SimpleGraph.Embedding.refl⟩
  have h2n : 2 ^ n = 16 * (2 ^ j * 2 ^ j) := by rw [hn]; ring
  have hjj : j < 2 ^ j := Nat.lt_two_pow_self
  have hlow : 2 ^ j * 2 ^ j ≤ k := by
    refine lower (D := 2 ^ j * 2 ^ j) ?_ (fun x y hxy => ?_) le_rfl hw
    · rw [h2n]; nlinarith
    · have := h2n.symm.le.trans (hG x y hxy)
      nlinarith
  have hs : ((2 ^ n : ℕ) : ℝ) ^ (1 / 2 : ℝ) = 4 * 2 ^ j := by
    rw [← Real.sqrt_eq_rpow, h2n]
    rw [show ((16 * (2 ^ j * 2 ^ j) : ℕ) : ℝ) = (4 * 2 ^ j) ^ 2 by push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hs] at hk
  have h3 : ((2 : ℝ) ^ j) * 2 ^ j ≤ k := by exact_mod_cast hlow
  have h4 : (0 : ℝ) < 2 ^ j := by positivity
  have h5 : (2 : ℝ) ^ j ≤ 4 * C := by
    have : (2 : ℝ) ^ j * 2 ^ j ≤ (4 * C) * 2 ^ j := by linarith
    exact le_of_mul_le_mul_right this h4
  -- `2 ^ j ≥ 4 (j - 2)` beats `4 C`
  have h6 : 4 * (j - 2) ≤ 2 ^ j := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    have := (Nat.lt_two_pow_self (n := i)).le
    rw [pow_add]; simp; omega
  have h7 : (4 : ℝ) * (j - 2) ≤ 2 ^ j := by
    have : ((4 * (j - 2) : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast h6
    push_cast [Nat.cast_sub hj2'.le] at this
    exact this
  have h8 := le_abs_self C
  linarith

theorem all_not_md : ¬ MonadicallyDependent allGraphs := by
  intro h
  apply h
  refine ⟨1, le_rfl, Language.Relations.formula₂ (L := colLang 1) (ColRel.adj : ColRel 1 2)
    (Language.Term.var 0) (Language.Term.var 1), fun n D _ => ⟨n, D, fun _ => 0, trivial, ?_⟩⟩
  have : interpret (Language.Relations.formula₂ (L := colLang 1) (ColRel.adj : ColRel 1 2)
    (Language.Term.var 0) (Language.Term.var 1)) D (fun _ => 0) = D := by
    ext a b
    letI := colStructure D (fun _ => (0 : Fin 1))
    have hh : ∀ a b, Holds (Language.Relations.formula₂ (L := colLang 1) (ColRel.adj : ColRel 1 2)
        (Language.Term.var 0) (Language.Term.var 1)) D (fun _ => 0) a b ↔ D.Adj a b := by
      intro a b
      exact Language.Formula.realize_rel₂
    rw [interpret, SimpleGraph.fromRel_adj, hh, hh]
    exact ⟨fun h => h.2.elim id fun h => h.symm, fun h => ⟨h.ne, Or.inl h⟩⟩
  rw [this]
  exact ⟨SimpleGraph.Embedding.refl⟩

end GW2302

open GW2302 OMA.S_arxiv_2302_00352_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00352_c2.main :=
  ⟨fun m 𝒞 h => ⟨nd_ab m 𝒞 h, nd_md m 𝒞 h⟩, ⟨all_not_ab, all_not_md⟩,
    fun _ _ _ _ _ hn hr hG h => lower hn hG hr h⟩

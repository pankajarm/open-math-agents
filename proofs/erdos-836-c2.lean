import OMAStatements.S_erdos_836_c2
import Mathlib

open Finset

/-!
# Proof of Erdős Problem 836 (complete edition)

Credit: @pankajarm; parent statement statements/erdos-836.lean by @mgv27 (pull request 3910);
parent proof proofs/erdos-836.lean credited to @yongukpark (pull request 54465) and shortened on
main by @LordMike (pull request 139741).

Conjunct 1 (the linear intersection bound `≥ r / 4`) adapts the lemmas in namespace OMA.E836 from
proofs/erdos-836.lean, taken from the public Lean proof by Linmiao Xu
(github.com/linrock/math-proofs, erdos-836, Apache License 2.0), which adapts the port in
WoshuaJolk/jig-verifier (Apache License 2.0) of Liam Price, A Linear Intersection Bound (April
2026): if distinct edges meet in at most t vertices then r ≤ 2 t + 1.

Conjuncts 2 and 3 prove the negative answer to the first question of Erdős and Shelah via Noga
Alon's construction: for every `r ≥ 2`, take `X = Finset.range (2 * r - 2)` and a disjoint set
`Y` indexing the unordered balanced partitions `{A, X \ A}` of `X` into two `(r - 1)`-subsets
(equivalently, the `(r - 2)`-subsets `B` of `X.erase 0`, giving `A = insert 0 B` and
`X \ insert 0 B`), with edges consisting of all `r`-subsets of `X` together with `insert y A` and
`insert y (X \ A)` for each partition. This hypergraph is `r`-uniform, intersecting, 3-colourable,
not 2-colourable, and has active vertex set `X ∪ Y` of exact size
`(2 * r - 2) + (2 * r - 2).choose (r - 1) / 2`, which grows faster than `C * r ^ 2` for every `C`.
-/

namespace OMA.E836_c2

variable {V : Type*}

def IsUniform (r : ℕ) (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, e.card = r

def IsIntersecting [DecidableEq V] (H : Finset (Finset V)) : Prop :=
  ∀ e₁ ∈ H, ∀ e₂ ∈ H, (e₁ ∩ e₂).Nonempty

def activeVertices [DecidableEq V] (H : Finset (Finset V)) : Finset V :=
  H.biUnion id

def IsProperColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v

def IsTwoColorable (H : Finset (Finset V)) : Prop :=
  ∃ c : V → Fin 2, IsProperColoring H c

theorem nonempty_of_not_isTwoColorable {H : Finset (Finset V)} (h : ¬ IsTwoColorable H) :
    H.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  exact h ⟨fun _ => 0, fun e he => absurd he (notMem_empty e)⟩

theorem mem_activeVertices_of_mem_edge [DecidableEq V] {H : Finset (Finset V)} {e : Finset V}
    {v : V} (he : e ∈ H) (hv : v ∈ e) : v ∈ activeVertices H := by
  simpa [activeVertices] using ⟨e, he, hv⟩

def subsetColoring [DecidableEq V] (T : Finset V) : V → Fin 2 :=
  fun u => if u ∈ T then 0 else 1

def IsProperBipartitionSet [DecidableEq V] (H : Finset (Finset V)) (B : Finset V) : Prop :=
  ∀ e ∈ H, (e ∩ B).Nonempty ∧ (e \ B).Nonempty

theorem isTwoColorable_of_isProperBipartitionSet [DecidableEq V]
    {H : Finset (Finset V)} {B : Finset V} (h : IsProperBipartitionSet H B) :
    IsTwoColorable H := by
  refine ⟨subsetColoring B, ?_⟩
  intro e he
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h e he
  obtain ⟨hxe, hxB⟩ := mem_inter.mp hx
  obtain ⟨hye, hyB⟩ := mem_sdiff.mp hy
  refine ⟨x, hxe, y, hye, ?_⟩
  simp [subsetColoring, hxB, hyB]

theorem initial_isProperBipartitionSet_sdiff [DecidableEq V] {r : ℕ}
    {H : Finset (Finset V)} (hunif : IsUniform r H) (hinter : IsIntersecting H)
    {A : Finset V} (hA : A ∈ H) :
    Disjoint A (activeVertices H \ A) ∧
      IsProperBipartitionSet (H.erase A) (activeVertices H \ A) := by
  refine ⟨disjoint_sdiff_self_right, ?_⟩
  intro e he
  obtain ⟨hne, heH⟩ := mem_erase.mp he
  constructor
  · have hnot : ¬ e ⊆ A := by
      intro hsub
      exact hne (eq_of_subset_of_card_le hsub (by rw [hunif A hA, hunif e heH]))
    obtain ⟨x, hxe, hxA⟩ := not_subset.mp hnot
    exact ⟨x, mem_inter.mpr ⟨hxe, mem_sdiff.mpr ⟨mem_activeVertices_of_mem_edge heH hxe, hxA⟩⟩⟩
  · obtain ⟨x, hx⟩ := hinter e heH A hA
    obtain ⟨hxe, hxA⟩ := mem_inter.mp hx
    refine ⟨x, mem_sdiff.mpr ⟨hxe, ?_⟩⟩
    intro hxB
    exact (mem_sdiff.mp hxB).2 hxA

theorem exists_minimal_properBipartitionSet [DecidableEq V] {r : ℕ}
    {H : Finset (Finset V)} (hunif : IsUniform r H) (hinter : IsIntersecting H)
    {A : Finset V} (hA : A ∈ H) :
    ∃ B : Finset V, B ⊆ activeVertices H ∧ Disjoint A B ∧
      IsProperBipartitionSet (H.erase A) B ∧
      ∀ C : Finset V, C ⊆ activeVertices H → Disjoint A C →
        IsProperBipartitionSet (H.erase A) C → B.card ≤ C.card := by
  classical
  let choices : Finset (Finset V) :=
    (activeVertices H).powerset.filter (fun B =>
      Disjoint A B ∧ IsProperBipartitionSet (H.erase A) B)
  have hinit := initial_isProperBipartitionSet_sdiff hunif hinter hA
  have hne : choices.Nonempty := by
    refine ⟨activeVertices H \ A, mem_filter.mpr ⟨?_, hinit⟩⟩
    exact mem_powerset.mpr sdiff_subset
  obtain ⟨B, hB, hmin⟩ := choices.exists_min_image card hne
  obtain ⟨hB_pow, hB_disj, hB_prop⟩ := mem_filter.mp hB
  refine ⟨B, mem_powerset.mp hB_pow, hB_disj, hB_prop, ?_⟩
  intro C hC_sub hC_disj hC_prop
  exact hmin C (mem_filter.mpr ⟨mem_powerset.mpr hC_sub, hC_disj, hC_prop⟩)

theorem exists_edge_sdiff_eq_singleton_of_mem_anchor [DecidableEq V] {r : ℕ}
    (hr : 2 ≤ r) {H : Finset (Finset V)} (hunif : IsUniform r H) (hnot2 : ¬ IsTwoColorable H)
    {A B : Finset V} (hA : A ∈ H) (hd : Disjoint A B)
    (hp : IsProperBipartitionSet (H.erase A) B) {x : V} (hx : x ∈ A) :
    ∃ F ∈ H, F ≠ A ∧ F \ B = {x} := by
  have hnot : ¬ IsProperBipartitionSet H (insert x B) :=
    fun h => hnot2 (isTwoColorable_of_isProperBipartitionSet h)
  unfold IsProperBipartitionSet at hnot
  push Not at hnot
  obtain ⟨F, hF, hbad⟩ := hnot
  have hFA : F ≠ A := by
    intro heq
    subst heq
    have h1 : (F ∩ insert x B).Nonempty := ⟨x, mem_inter.mpr ⟨hx, mem_insert_self x B⟩⟩
    have hcard : 0 < (F.erase x).card := by
      rw [card_erase_of_mem hx, hunif F hF]
      omega
    obtain ⟨y, hy⟩ := card_pos.mp hcard
    obtain ⟨hyx, hyF⟩ := mem_erase.mp hy
    have h2 : (F \ insert x B).Nonempty := by
      refine ⟨y, mem_sdiff.mpr ⟨hyF, ?_⟩⟩
      simp only [mem_insert, not_or]
      exact ⟨hyx, disjoint_left.mp hd hyF⟩
    exact h2.ne_empty (hbad h1)
  have hprop := hp F (mem_erase.mpr ⟨hFA, hF⟩)
  have h1 : (F ∩ insert x B).Nonempty := by
    obtain ⟨b, hb⟩ := hprop.1
    obtain ⟨hbF, hbB⟩ := mem_inter.mp hb
    exact ⟨b, mem_inter.mpr ⟨hbF, mem_insert_of_mem hbB⟩⟩
  have hsub : F ⊆ insert x B := sdiff_eq_empty_iff_subset.mp (hbad h1)
  refine ⟨F, hF, hFA, Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨hyF, hyB⟩ := mem_sdiff.mp hy
    rw [mem_singleton]
    exact (mem_insert.mp (hsub hyF)).resolve_right hyB
  · obtain ⟨y, hy⟩ := hprop.2
    obtain ⟨hyF, hyB⟩ := mem_sdiff.mp hy
    have hyx : y = x := (mem_insert.mp (hsub hyF)).resolve_right hyB
    subst hyx
    exact singleton_subset_iff.mpr hy

theorem exists_edge_inter_eq_singleton_of_minimal_properBipartitionSet [DecidableEq V]
    {H : Finset (Finset V)} {A B : Finset V}
    (hB_sub : B ⊆ activeVertices H) (hd : Disjoint A B)
    (hp : IsProperBipartitionSet (H.erase A) B)
    (hmin : ∀ C : Finset V, C ⊆ activeVertices H → Disjoint A C →
      IsProperBipartitionSet (H.erase A) C → B.card ≤ C.card)
    {b : V} (hb : b ∈ B) :
    ∃ E ∈ H, E ≠ A ∧ E ∩ B = {b} := by
  have hnot : ¬ IsProperBipartitionSet (H.erase A) (B.erase b) := by
    intro h
    have hle := hmin (B.erase b) (Subset.trans (erase_subset b B) hB_sub)
      (hd.mono_right (erase_subset b B)) h
    have hpos : 0 < B.card := card_pos.mpr ⟨b, hb⟩
    rw [card_erase_of_mem hb] at hle
    omega
  unfold IsProperBipartitionSet at hnot
  push Not at hnot
  obtain ⟨E, hE, hbad⟩ := hnot
  have hprop := hp E hE
  have hempty : ¬ (E ∩ B.erase b).Nonempty := by
    intro hne
    have h2 : (E \ B.erase b).Nonempty :=
      hprop.2.mono (sdiff_subset_sdiff Subset.rfl (erase_subset b B))
    exact h2.ne_empty (hbad hne)
  have hsub : E ∩ B ⊆ {b} := by
    intro z hz
    obtain ⟨hzE, hzB⟩ := mem_inter.mp hz
    rw [mem_singleton]
    by_contra hzb
    exact hempty ⟨z, mem_inter.mpr ⟨hzE, mem_erase.mpr ⟨hzb, hzB⟩⟩⟩
  obtain ⟨z, hz⟩ := hprop.1
  have hzb := mem_singleton.mp (hsub hz)
  subst hzb
  exact ⟨E, (mem_erase.mp hE).2, (mem_erase.mp hE).1,
    Subset.antisymm hsub (singleton_subset_iff.mpr hz)⟩

theorem r_le_two_mul_add_one_of_forall_card_inter_le [DecidableEq V] {r t : ℕ}
    (hr : 2 ≤ r) {H : Finset (Finset V)} (hunif : IsUniform r H) (hinter : IsIntersecting H)
    (hnot2 : ¬ IsTwoColorable H)
    (ht : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ t) :
    r ≤ 2 * t + 1 := by
  classical
  obtain ⟨A, hA⟩ := nonempty_of_not_isTwoColorable hnot2
  obtain ⟨B, hB_sub, hd, hp, hmin⟩ := exists_minimal_properBipartitionSet hunif hinter hA
  have hANE : A.Nonempty := card_pos.mp (by rw [hunif A hA]; omega)
  let hA_sub : Nonempty A := hANE.to_subtype
  choose F hFG hFA hred using fun x : A =>
    exists_edge_sdiff_eq_singleton_of_mem_anchor hr hunif hnot2 hA hd hp x.property
  have hxF (x : A) : x.val ∈ F x := by
    have h := mem_sdiff.mp ((hred x).symm ▸ mem_singleton_self x.val)
    exact h.1
  have hfred (x : A) (z : V) (hz : z ∈ F x) (hzB : z ∉ B) : z = x.val := by
    have : z ∈ F x \ B := mem_sdiff.mpr ⟨hz, hzB⟩
    rwa [hred x, mem_singleton] at this
  have hFinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    apply hfred y x.val
    · rw [← hxy]; exact hxF x
    · exact disjoint_left.mp hd x.property
  have hdegree (b : V) (hb : b ∈ B) :
      r - t ≤ (univ.filter fun y : A => b ∈ F y).card := by
    obtain ⟨E, hE, hEA, hEB⟩ :=
      exists_edge_inter_eq_singleton_of_minimal_properBipartitionSet hB_sub hd hp hmin hb
    have hother : (univ.filter fun y : A => b ∉ F y).card ≤ (E ∩ A).card := by
      apply card_le_card_of_injOn (fun y : A => y.val)
      · intro y hy
        have hyb : b ∉ F y := (mem_filter.mp hy).2
        obtain ⟨z, hz⟩ := hinter E hE (F y) (hFG y)
        obtain ⟨hzE, hzF⟩ := mem_inter.mp hz
        have hzB : z ∉ B := by
          intro hzB
          have hzb : z = b := by
            have hz_in : z ∈ E ∩ B := mem_inter.mpr ⟨hzE, hzB⟩
            rwa [hEB, mem_singleton] at hz_in
          exact hyb (hzb ▸ hzF)
        have hzy := hfred y z hzF hzB
        exact mem_inter.mpr ⟨by simpa only [hzy] using hzE, y.property⟩
      · exact fun x _ y _ h => Subtype.ext h
    have hcount :
        (univ.filter fun y : A => b ∈ F y).card +
          (univ.filter fun y : A => b ∉ F y).card = r := by
      rw [card_filter_add_card_filter_not]
      simpa using hunif A hA
    have htE := ht E hE A hA hEA
    omega
  let x : A := Classical.choice hA_sub
  let P : Finset V := F x ∩ B
  have hP : P.card = r - 1 := by
    have h := card_inter_add_card_sdiff (F x) B
    rw [hred x, card_singleton, hunif (F x) (hFG x)] at h
    dsimp [P]
    omega
  have hdouble :
      (∑ y : A, (P.filter fun b => b ∈ F y).card) =
        ∑ b ∈ P, (univ.filter fun y : A => b ∈ F y).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun y : A => fun b : V => b ∈ F y)
  have hlower : P.card * (r - t) ≤ ∑ b ∈ P, (univ.filter fun y : A => b ∈ F y).card := by
    calc
      P.card * (r - t) = ∑ _b ∈ P, (r - t) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun b hb => hdegree b (mem_inter.mp hb).2
  have hdiag : (P.filter fun b => b ∈ F x).card = P.card := by
    congr 1
    apply filter_eq_self.mpr
    intro b hb
    exact (mem_inter.mp hb).1
  have hupper : (∑ y : A, (P.filter fun b => b ∈ F y).card) ≤ P.card + (r - 1) * t := by
    rw [← sum_erase_add _ _ (mem_univ x), hdiag]
    have hbound : (∑ y ∈ univ.erase x, (P.filter fun b => b ∈ F y).card) ≤ (r - 1) * t := by
      calc
        _ ≤ ∑ _y ∈ univ.erase x, t := by
          apply sum_le_sum
          intro y hy
          have hyx := (mem_erase.mp hy).1
          calc
            (P.filter fun b => b ∈ F y).card ≤ (F x ∩ F y).card := by
              apply card_le_card
              intro b hb
              obtain ⟨hbP, hby⟩ := mem_filter.mp hb
              exact mem_inter.mpr ⟨(mem_inter.mp hbP).1, hby⟩
            _ ≤ t := ht (F x) (hFG x) (F y) (hFG y) (fun h => hyx (hFinj h).symm)
        _ = (r - 1) * t := by simp [hunif A hA, mul_comm]
    omega
  rw [← hdouble, hP] at hlower
  rw [hP] at hupper
  have hrt : r - t ≤ t + 1 := by
    by_contra hh
    have hh_lt : t + 1 < r - t := by omega
    have hmul := Nat.mul_lt_mul_of_pos_left hh_lt (by omega : 0 < r - 1)
    nlinarith
  omega

theorem part1 :
    ∃ c > (0 : ℝ), ∀ r ≥ 2, ∀ E : Finset (Finset ℕ),
      (∀ e ∈ E, e.card = r) →
      (∀ e ∈ E, ∀ e' ∈ E, (e ∩ e').Nonempty) →
      (∃ f : ℕ → Fin 3, OMA.S_erdos_836_c2.Proper E f) →
      (¬ ∃ f : ℕ → Fin 2, OMA.S_erdos_836_c2.Proper E f) →
      ∃ e ∈ E, ∃ e' ∈ E, e ≠ e' ∧ c * r ≤ (e ∩ e').card := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro r hr E hunif hinter _ hnot2
  by_contra hcon
  push Not at hcon
  have ht : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ (r - 1) / 4 := by
    intro e he f hf hne
    have h := hcon e he f hf hne
    have h' : 4 * (e ∩ f).card < r := by
      have h4 : (4 : ℝ) * ((e ∩ f).card : ℝ) < (r : ℝ) := by linarith
      exact_mod_cast h4
    omega
  have hnot2' : ¬ IsTwoColorable E := fun ⟨c, hc⟩ => hnot2 ⟨c, hc⟩
  have hfin := r_le_two_mul_add_one_of_forall_card_inter_le hr hunif hinter hnot2' ht
  omega

lemma choose_even_eq_two_mul_choose_odd (r : ℕ) (hr : 2 ≤ r) :
    (2 * r - 2).choose (r - 1) = 2 * (2 * r - 3).choose (r - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have h1 : 2 * (k + 2) - 2 = (2 * k + 1) + 1 := by omega
  have h2 : (k + 2) - 1 = k + 1 := by omega
  have h3 : 2 * (k + 2) - 3 = 2 * k + 1 := by omega
  have h4 : (k + 2) - 2 = k := by omega
  rw [h1, h2, h3, h4, Nat.choose_succ_succ]
  have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    have hs := Nat.choose_symm (by omega : k ≤ 2 * k + 1)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rwa [hsub] at hs
  rw [Nat.succ_eq_add_one, hsym]
  omega

lemma two_pow_le_choose_odd (n : ℕ) : 2 ^ n ≤ (2 * n + 1).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
    rw [h1, Nat.choose_succ_succ, Nat.succ_eq_add_one]
    have h2 : (2 * n + 2).choose (n + 1) = 2 * (2 * n + 1).choose n := by
      have hc := choose_even_eq_two_mul_choose_odd (n + 2) (by omega)
      have ha : 2 * (n + 2) - 2 = 2 * n + 2 := by omega
      have hb : (n + 2) - 1 = n + 1 := by omega
      have hd : 2 * (n + 2) - 3 = 2 * n + 1 := by omega
      have he : (n + 2) - 2 = n := by omega
      rwa [ha, hb, hd, he] at hc
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

lemma cube_le_two_pow (n : ℕ) (hn : 10 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsq : 10 * k ≤ k ^ 2 := by nlinarith
    have hcb : 10 * k ^ 2 ≤ k ^ 3 := by nlinarith
    have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

theorem alon_construction (r : ℕ) (hr : 2 ≤ r) :
    ∃ E : Finset (Finset ℕ),
      (∀ e ∈ E, e.card = r) ∧
      (∀ e ∈ E, ∀ e' ∈ E, (e ∩ e').Nonempty) ∧
      (∃ f : ℕ → Fin 3, OMA.S_erdos_836_c2.Proper E f) ∧
      (¬ ∃ f : ℕ → Fin 2, OMA.S_erdos_836_c2.Proper E f) ∧
      (E.biUnion id).card = (2 * r - 2) + (2 * r - 2).choose (r - 1) / 2 := by
  classical
  let X : Finset ℕ := range (2 * r - 2)
  let X' : Finset ℕ := X.erase 0
  let S : Finset (Finset ℕ) := X'.powersetCard (r - 2)
  have hX_card : X.card = 2 * r - 2 := card_range (2 * r - 2)
  have h0X : (0 : ℕ) ∈ X := mem_range.mpr (by omega)
  have hX'_card : X'.card = 2 * r - 3 := by
    rw [card_erase_of_mem h0X, hX_card]
    omega
  have hS_card : S.card = (2 * r - 3).choose (r - 2) := by
    rw [card_powersetCard, hX'_card]
  let eS : {B // B ∈ S} ≃ Fin S.card := S.equivFin
  let yVal : Finset ℕ → ℕ := fun B =>
    if hB : B ∈ S then (2 * r - 2) + (eS ⟨B, hB⟩).val else 0
  have hy_ge : ∀ B ∈ S, 2 * r - 2 ≤ yVal B := by
    intro B hB
    simp only [yVal, dif_pos hB]
    omega
  have hy_notX : ∀ B ∈ S, yVal B ∉ X := by
    intro B hB hmem
    have hlt : yVal B < 2 * r - 2 := mem_range.mp hmem
    have hge := hy_ge B hB
    omega
  have hy_inj : Set.InjOn yVal (S : Set (Finset ℕ)) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have hB₁' : B₁ ∈ S := hB₁
    have hB₂' : B₂ ∈ S := hB₂
    simp only [yVal, dif_pos hB₁', dif_pos hB₂'] at heq
    have hval : (eS ⟨B₁, hB₁'⟩).val = (eS ⟨B₂, hB₂'⟩).val := by omega
    have hfin : eS ⟨B₁, hB₁'⟩ = eS ⟨B₂, hB₂'⟩ := Fin.ext hval
    have hsub : (⟨B₁, hB₁'⟩ : {B // B ∈ S}) = ⟨B₂, hB₂'⟩ := eS.injective hfin
    exact congrArg Subtype.val hsub
  let Y : Finset ℕ := S.image yVal
  have hY_card : Y.card = S.card := card_image_of_injOn hy_inj
  have hXY_disj : Disjoint X Y := by
    rw [disjoint_right]
    intro v hv
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hv
    exact hy_notX B hB
  let E₀ : Finset (Finset ℕ) := X.powersetCard r
  let E₁ : Finset (Finset ℕ) := S.image (fun B => insert (yVal B) (insert 0 B))
  let E₂ : Finset (Finset ℕ) := S.image (fun B => insert (yVal B) (X \ insert 0 B))
  let E : Finset (Finset ℕ) := E₀ ∪ E₁ ∪ E₂
  have hB_props : ∀ B ∈ S,
      0 ∉ B ∧ insert 0 B ⊆ X ∧ (insert 0 B).card = r - 1 ∧
      X \ insert 0 B ⊆ X ∧ (X \ insert 0 B).card = r - 1 := by
    intro B hB
    obtain ⟨hBsub, hBcard⟩ := mem_powersetCard.mp hB
    have h0B : (0 : ℕ) ∉ B := fun h => (mem_erase.mp (hBsub h)).1 rfl
    have hBX : B ⊆ X := Subset.trans hBsub (erase_subset 0 X)
    have hAsub : insert 0 B ⊆ X := insert_subset_iff.mpr ⟨h0X, hBX⟩
    have hAcard : (insert 0 B).card = r - 1 := by
      rw [card_insert_of_notMem h0B, hBcard]
      omega
    have hA'card : (X \ insert 0 B).card = r - 1 := by
      have h := card_sdiff_add_card_eq_card hAsub
      omega
    exact ⟨h0B, hAsub, hAcard, sdiff_subset, hA'card⟩
  have hcard : ∀ e ∈ E, e.card = r := by
    intro e he
    simp only [E, mem_union] at he
    rcases he with (he | he) | he
    · exact (mem_powersetCard.mp he).2
    · obtain ⟨B, hB, rfl⟩ := mem_image.mp he
      obtain ⟨_, hAsub, hAcard, _, _⟩ := hB_props B hB
      have hy_not : yVal B ∉ insert 0 B := fun h => hy_notX B hB (hAsub h)
      rw [card_insert_of_notMem hy_not, hAcard]
      omega
    · obtain ⟨B, hB, rfl⟩ := mem_image.mp he
      obtain ⟨_, _, _, hA'sub, hA'card⟩ := hB_props B hB
      have hy_not : yVal B ∉ X \ insert 0 B := fun h => hy_notX B hB (hA'sub h)
      rw [card_insert_of_notMem hy_not, hA'card]
      omega
  have hinter_X : ∀ e ∈ E, r - 1 ≤ (e ∩ X).card := by
    intro e he
    simp only [E, mem_union] at he
    rcases he with (he | he) | he
    · obtain ⟨hsub, hc⟩ := mem_powersetCard.mp he
      rw [inter_eq_left.mpr hsub, hc]
      omega
    · obtain ⟨B, hB, rfl⟩ := mem_image.mp he
      obtain ⟨_, hAsub, hAcard, _, _⟩ := hB_props B hB
      have hsub : insert 0 B ⊆ insert (yVal B) (insert 0 B) ∩ X :=
        subset_inter (subset_insert _ _) hAsub
      calc
        r - 1 = (insert 0 B).card := hAcard.symm
        _ ≤ _ := card_le_card hsub
    · obtain ⟨B, hB, rfl⟩ := mem_image.mp he
      obtain ⟨_, _, _, hA'sub, hA'card⟩ := hB_props B hB
      have hsub : X \ insert 0 B ⊆ insert (yVal B) (X \ insert 0 B) ∩ X :=
        subset_inter (subset_insert _ _) hA'sub
      calc
        r - 1 = (X \ insert 0 B).card := hA'card.symm
        _ ≤ _ := card_le_card hsub
  have hinter_E0 : ∀ e₁ ∈ E₀, ∀ e₂ ∈ E, (e₁ ∩ e₂).Nonempty := by
    intro e₁ he₁ e₂ he₂
    obtain ⟨h1sub, h1card⟩ := mem_powersetCard.mp he₁
    have h2card := hinter_X e₂ he₂
    have hunion_sub : e₁ ∪ (e₂ ∩ X) ⊆ X := union_subset h1sub inter_subset_right
    have hunion_le : (e₁ ∪ (e₂ ∩ X)).card ≤ 2 * r - 2 := by
      calc
        (e₁ ∪ (e₂ ∩ X)).card ≤ X.card := card_le_card hunion_sub
        _ = 2 * r - 2 := hX_card
    have hadd := card_union_add_card_inter e₁ (e₂ ∩ X)
    have hpos : 0 < (e₁ ∩ (e₂ ∩ X)).card := by omega
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    exact ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_inter.mp (mem_inter.mp hv).2).1⟩⟩
  have hdisj_compl_eq : ∀ {A₁ A₂ : Finset ℕ},
      A₁ ⊆ X → A₂ ⊆ X → A₁.card = r - 1 → A₂.card = r - 1 →
      ¬ (A₁ ∩ A₂).Nonempty → A₂ = X \ A₁ := by
    intro A₁ A₂ hA₁ hA₂ hc₁ hc₂ hne
    have hsub : A₂ ⊆ X \ A₁ := by
      intro z hz
      refine mem_sdiff.mpr ⟨hA₂ hz, ?_⟩
      intro hz1
      exact hne ⟨z, mem_inter.mpr ⟨hz1, hz⟩⟩
    have hc_sdiff : (X \ A₁).card = r - 1 := by
      have h := card_sdiff_add_card_eq_card hA₁
      omega
    exact eq_of_subset_of_card_le hsub (by omega)
  have hsdiff_inj : ∀ {A₁ A₂ : Finset ℕ},
      A₁ ⊆ X → A₂ ⊆ X → X \ A₁ = X \ A₂ → A₁ = A₂ := by
    intro A₁ A₂ hA₁ hA₂ heq
    ext z
    by_cases hz : z ∈ X
    · have h1 : z ∈ X \ A₁ ↔ z ∉ A₁ := by simp [hz]
      have h2 : z ∈ X \ A₂ ↔ z ∉ A₂ := by simp [hz]
      have hiff : z ∉ A₁ ↔ z ∉ A₂ := by
        rw [← h1, ← h2, heq]
      tauto
    · constructor
      · intro h; exact absurd (hA₁ h) hz
      · intro h; exact absurd (hA₂ h) hz
  have hB_eq_of_insert_eq : ∀ {B₁ B₂ : Finset ℕ},
      B₁ ∈ S → B₂ ∈ S → insert 0 B₁ = insert 0 B₂ → B₁ = B₂ := by
    intro B₁ B₂ hB₁ hB₂ heq
    obtain ⟨h01, _, _, _, _⟩ := hB_props B₁ hB₁
    obtain ⟨h02, _, _, _, _⟩ := hB_props B₂ hB₂
    have h1 : (insert 0 B₁).erase 0 = B₁ := erase_insert h01
    have h2 : (insert 0 B₂).erase 0 = B₂ := erase_insert h02
    rw [← h1, ← h2, heq]
  have hinter : ∀ e₁ ∈ E, ∀ e₂ ∈ E, (e₁ ∩ e₂).Nonempty := by
    intro e₁ he₁ e₂ he₂
    have he₁' := he₁
    have he₂' := he₂
    simp only [E, mem_union] at he₁ he₂
    rcases he₁ with (he₁ | he₁) | he₁
    · exact hinter_E0 e₁ he₁ e₂ he₂'
    · rcases he₂ with (he₂ | he₂) | he₂
      · rw [inter_comm]; exact hinter_E0 e₂ he₂ e₁ he₁'
      · obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp he₁
        obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp he₂
        exact ⟨0, mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self 0 B₁),
          mem_insert_of_mem (mem_insert_self 0 B₂)⟩⟩
      · obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp he₁
        obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp he₂
        by_cases hBeq : B₁ = B₂
        · subst hBeq
          exact ⟨yVal B₁, mem_inter.mpr ⟨mem_insert_self _ _, mem_insert_self _ _⟩⟩
        · obtain ⟨_, hA₁sub, hA₁card, _, _⟩ := hB_props B₁ hB₁
          obtain ⟨_, hA₂sub, _, hA'₂sub, hA'₂card⟩ := hB_props B₂ hB₂
          by_contra hnone
          have hA_none : ¬ (insert 0 B₁ ∩ (X \ insert 0 B₂)).Nonempty := by
            rintro ⟨z, hz⟩
            exact hnone ⟨z, mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hz).1,
              mem_insert_of_mem (mem_inter.mp hz).2⟩⟩
          have hcompl := hdisj_compl_eq hA₁sub hA'₂sub hA₁card hA'₂card hA_none
          have hins := hsdiff_inj hA₂sub hA₁sub hcompl
          exact hBeq (hB_eq_of_insert_eq hB₂ hB₁ hins).symm
    · rcases he₂ with (he₂ | he₂) | he₂
      · rw [inter_comm]; exact hinter_E0 e₂ he₂ e₁ he₁'
      · obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp he₁
        obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp he₂
        by_cases hBeq : B₁ = B₂
        · subst hBeq
          exact ⟨yVal B₁, mem_inter.mpr ⟨mem_insert_self _ _, mem_insert_self _ _⟩⟩
        · obtain ⟨_, hA₁sub, _, hA'₁sub, hA'₁card⟩ := hB_props B₁ hB₁
          obtain ⟨_, hA₂sub, hA₂card, _, _⟩ := hB_props B₂ hB₂
          by_contra hnone
          have hA_none : ¬ ((X \ insert 0 B₁) ∩ insert 0 B₂).Nonempty := by
            rintro ⟨z, hz⟩
            exact hnone ⟨z, mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hz).1,
              mem_insert_of_mem (mem_inter.mp hz).2⟩⟩
          have hcompl : insert 0 B₂ = X \ (X \ insert 0 B₁) :=
            hdisj_compl_eq hA'₁sub hA₂sub hA'₁card hA₂card hA_none
          have hss : X \ (X \ insert 0 B₁) = insert 0 B₁ := Finset.sdiff_sdiff_eq_self hA₁sub
          rw [hss] at hcompl
          exact hBeq (hB_eq_of_insert_eq hB₂ hB₁ hcompl).symm
      · obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp he₁
        obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp he₂
        by_cases hBeq : B₁ = B₂
        · subst hBeq
          exact ⟨yVal B₁, mem_inter.mpr ⟨mem_insert_self _ _, mem_insert_self _ _⟩⟩
        · obtain ⟨_, _, _, hA'₁sub, hA'₁card⟩ := hB_props B₁ hB₁
          obtain ⟨_, _, _, hA'₂sub, hA'₂card⟩ := hB_props B₂ hB₂
          by_contra hnone
          have hA_none : ¬ ((X \ insert 0 B₁) ∩ (X \ insert 0 B₂)).Nonempty := by
            rintro ⟨z, hz⟩
            exact hnone ⟨z, mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hz).1,
              mem_insert_of_mem (mem_inter.mp hz).2⟩⟩
          have hcompl := hdisj_compl_eq hA'₁sub hA'₂sub hA'₁card hA'₂card hA_none
          have h0in : (0 : ℕ) ∈ X \ (X \ insert 0 B₁) := by
            refine mem_sdiff.mpr ⟨h0X, ?_⟩
            intro h
            exact (mem_sdiff.mp h).2 (mem_insert_self 0 B₁)
          rw [← hcompl] at h0in
          exact (mem_sdiff.mp h0in).2 (mem_insert_self 0 B₂)
  have h3col : ∃ f : ℕ → Fin 3, OMA.S_erdos_836_c2.Proper E f := by
    let f : ℕ → Fin 3 := fun v =>
      if v < r - 1 then 0 else if v < 2 * r - 2 then 1 else 2
    refine ⟨f, ?_⟩
    intro e he
    simp only [E, mem_union] at he
    rcases he with (he | he) | he
    · obtain ⟨hsub, hc⟩ := mem_powersetCard.mp he
      have hex0 : ∃ x ∈ e, x < r - 1 := by
        by_contra hall
        push Not at hall
        have hsub' : e ⊆ Ico (r - 1) (2 * r - 2) := by
          intro v hv
          exact mem_Ico.mpr ⟨hall v hv, mem_range.mp (hsub hv)⟩
        have hle := card_le_card hsub'
        rw [hc, Nat.card_Ico] at hle
        omega
      have hex1 : ∃ y ∈ e, r - 1 ≤ y := by
        by_contra hall
        push Not at hall
        have hsub' : e ⊆ range (r - 1) := by
          intro v hv
          exact mem_range.mpr (hall v hv)
        have hle := card_le_card hsub'
        rw [hc, card_range] at hle
        omega
      obtain ⟨x, hxe, hxlt⟩ := hex0
      obtain ⟨y, hye, hyge⟩ := hex1
      have hylt : y < 2 * r - 2 := mem_range.mp (hsub hye)
      refine ⟨x, hxe, y, hye, ?_⟩
      have hfx : f x = 0 := by simp [f, hxlt]
      have hfy : f y = 1 := by
        have hnot : ¬ y < r - 1 := by omega
        simp [f, hnot, hylt]
      rw [hfx, hfy]
      decide
    · obtain ⟨B, hB, rfl⟩ := mem_image.mp he
      refine ⟨0, mem_insert_of_mem (mem_insert_self 0 B), yVal B, mem_insert_self _ _, ?_⟩
      have h0lt : 0 < r - 1 := by omega
      have hyge := hy_ge B hB
      have hnot1 : ¬ yVal B < r - 1 := by omega
      have hnot2 : ¬ yVal B < 2 * r - 2 := by omega
      have hf0 : f 0 = 0 := by simp [f, h0lt]
      have hfy : f (yVal B) = 2 := by simp [f, hnot1, hnot2]
      rw [hf0, hfy]
      decide
    · obtain ⟨B, hB, rfl⟩ := mem_image.mp he
      obtain ⟨_, _, _, hA'sub, hA'card⟩ := hB_props B hB
      have hne : (X \ insert 0 B).Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      refine ⟨x, mem_insert_of_mem hx, yVal B, mem_insert_self _ _, ?_⟩
      have hxlt : x < 2 * r - 2 := mem_range.mp (hA'sub hx)
      have hyge := hy_ge B hB
      have hnot1 : ¬ yVal B < r - 1 := by omega
      have hnot2 : ¬ yVal B < 2 * r - 2 := by omega
      have hfy : f (yVal B) = 2 := by simp [f, hnot1, hnot2]
      rw [hfy]
      by_cases hx0 : x < r - 1
      · have hfx : f x = 0 := by simp [f, hx0]
        rw [hfx]; decide
      · have hfx : f x = 1 := by simp [f, hx0, hxlt]
        rw [hfx]; decide
  have hnot2 : ¬ ∃ f : ℕ → Fin 2, OMA.S_erdos_836_c2.Proper E f := by
    rintro ⟨f, hf⟩
    let C₀ : Finset ℕ := X.filter (fun v => f v = 0)
    let C₁ : Finset ℕ := X.filter (fun v => f v = 1)
    have hC₁_eq : C₁ = X.filter (fun v => ¬ f v = 0) := by
      ext v
      simp only [C₁, mem_filter]
      constructor
      · rintro ⟨hv, h1⟩; refine ⟨hv, ?_⟩; rw [h1]; decide
      · rintro ⟨hv, h0⟩
        refine ⟨hv, ?_⟩
        rcases fin2_cases (f v) with hv' | hv'
        · exact absurd hv' h0
        · exact hv'
    have hsum : C₀.card + C₁.card = 2 * r - 2 := by
      rw [hC₁_eq, card_filter_add_card_filter_not, hX_card]
    have hC₀_lt : C₀.card < r := by
      by_contra hge
      push Not at hge
      obtain ⟨e, hesub, hecard⟩ := exists_subset_card_eq hge
      have heE : e ∈ E := by
        simp only [E, mem_union]
        left; left
        exact mem_powersetCard.mpr ⟨Subset.trans hesub (filter_subset _ X), hecard⟩
      obtain ⟨x, hxe, y, hye, hne⟩ := hf e heE
      have hfx : f x = 0 := (mem_filter.mp (hesub hxe)).2
      have hfy : f y = 0 := (mem_filter.mp (hesub hye)).2
      exact hne (hfx.trans hfy.symm)
    have hC₁_lt : C₁.card < r := by
      by_contra hge
      push Not at hge
      obtain ⟨e, hesub, hecard⟩ := exists_subset_card_eq hge
      have heE : e ∈ E := by
        simp only [E, mem_union]
        left; left
        exact mem_powersetCard.mpr ⟨Subset.trans hesub (filter_subset _ X), hecard⟩
      obtain ⟨x, hxe, y, hye, hne⟩ := hf e heE
      have hfx : f x = 1 := (mem_filter.mp (hesub hxe)).2
      have hfy : f y = 1 := (mem_filter.mp (hesub hye)).2
      exact hne (hfx.trans hfy.symm)
    have hC₀_card : C₀.card = r - 1 := by omega
    have hC₁_card : C₁.card = r - 1 := by omega
    have hX_sdiff_C₀ : X \ C₀ = C₁ := by
      ext v
      simp only [mem_sdiff, C₀, C₁, mem_filter]
      constructor
      · rintro ⟨hv, hnot⟩
        refine ⟨hv, ?_⟩
        rcases fin2_cases (f v) with hfv | hfv
        · exact absurd ⟨hv, hfv⟩ hnot
        · exact hfv
      · rintro ⟨hv, h1⟩
        refine ⟨hv, ?_⟩
        rintro ⟨_, h0⟩
        rw [h1] at h0
        exact absurd h0 (by decide)
    have hX_sdiff_C₁ : X \ C₁ = C₀ := by
      ext v
      simp only [mem_sdiff, C₀, C₁, mem_filter]
      constructor
      · rintro ⟨hv, hnot⟩
        refine ⟨hv, ?_⟩
        rcases fin2_cases (f v) with hfv | hfv
        · exact hfv
        · exact absurd ⟨hv, hfv⟩ hnot
      · rintro ⟨hv, h0⟩
        refine ⟨hv, ?_⟩
        rintro ⟨_, h1⟩
        rw [h0] at h1
        exact absurd h1 (by decide)
    have hforce : ∀ (B : Finset ℕ), B ∈ S →
        (∀ v ∈ insert 0 B, f v = 0) → (∀ v ∈ X \ insert 0 B, f v = 1) → False := by
      intro B hB h0all h1all
      have he1 : insert (yVal B) (insert 0 B) ∈ E := by
        simp only [E, mem_union]
        left; right
        exact mem_image.mpr ⟨B, hB, rfl⟩
      have he2 : insert (yVal B) (X \ insert 0 B) ∈ E := by
        simp only [E, mem_union]
        right
        exact mem_image.mpr ⟨B, hB, rfl⟩
      have hy_ne0 : f (yVal B) ≠ 0 := by
        intro hy0
        obtain ⟨x, hx, y, hy, hne⟩ := hf _ he1
        have hfx : f x = 0 := by
          rcases mem_insert.mp hx with rfl | hx'
          · exact hy0
          · exact h0all x hx'
        have hfy : f y = 0 := by
          rcases mem_insert.mp hy with rfl | hy'
          · exact hy0
          · exact h0all y hy'
        exact hne (hfx.trans hfy.symm)
      have hy_ne1 : f (yVal B) ≠ 1 := by
        intro hy1
        obtain ⟨x, hx, y, hy, hne⟩ := hf _ he2
        have hfx : f x = 1 := by
          rcases mem_insert.mp hx with rfl | hx'
          · exact hy1
          · exact h1all x hx'
        have hfy : f y = 1 := by
          rcases mem_insert.mp hy with rfl | hy'
          · exact hy1
          · exact h1all y hy'
        exact hne (hfx.trans hfy.symm)
      rcases fin2_cases (f (yVal B)) with hfy | hfy
      · exact hy_ne0 hfy
      · exact hy_ne1 hfy
    have hforce' : ∀ (B : Finset ℕ), B ∈ S →
        (∀ v ∈ insert 0 B, f v = 1) → (∀ v ∈ X \ insert 0 B, f v = 0) → False := by
      intro B hB h1all h0all
      have he1 : insert (yVal B) (insert 0 B) ∈ E := by
        simp only [E, mem_union]
        left; right
        exact mem_image.mpr ⟨B, hB, rfl⟩
      have he2 : insert (yVal B) (X \ insert 0 B) ∈ E := by
        simp only [E, mem_union]
        right
        exact mem_image.mpr ⟨B, hB, rfl⟩
      have hy_ne1 : f (yVal B) ≠ 1 := by
        intro hy1
        obtain ⟨x, hx, y, hy, hne⟩ := hf _ he1
        have hfx : f x = 1 := by
          rcases mem_insert.mp hx with rfl | hx'
          · exact hy1
          · exact h1all x hx'
        have hfy : f y = 1 := by
          rcases mem_insert.mp hy with rfl | hy'
          · exact hy1
          · exact h1all y hy'
        exact hne (hfx.trans hfy.symm)
      have hy_ne0 : f (yVal B) ≠ 0 := by
        intro hy0
        obtain ⟨x, hx, y, hy, hne⟩ := hf _ he2
        have hfx : f x = 0 := by
          rcases mem_insert.mp hx with rfl | hx'
          · exact hy0
          · exact h0all x hx'
        have hfy : f y = 0 := by
          rcases mem_insert.mp hy with rfl | hy'
          · exact hy0
          · exact h0all y hy'
        exact hne (hfx.trans hfy.symm)
      rcases fin2_cases (f (yVal B)) with hfy | hfy
      · exact hy_ne0 hfy
      · exact hy_ne1 hfy
    rcases fin2_cases (f 0) with hf0 | hf0
    · have h0C₀ : (0 : ℕ) ∈ C₀ := mem_filter.mpr ⟨h0X, hf0⟩
      let B : Finset ℕ := C₀.erase 0
      have hBS : B ∈ S := by
        refine mem_powersetCard.mpr ⟨?_, ?_⟩
        · exact erase_subset_erase 0 (filter_subset _ X)
        · rw [card_erase_of_mem h0C₀, hC₀_card]
          omega
      have hins : insert 0 B = C₀ := insert_erase h0C₀
      exact hforce B hBS
        (fun v hv => by rw [hins] at hv; exact (mem_filter.mp hv).2)
        (fun v hv => by rw [hins, hX_sdiff_C₀] at hv; exact (mem_filter.mp hv).2)
    · have h0C₁ : (0 : ℕ) ∈ C₁ := mem_filter.mpr ⟨h0X, hf0⟩
      let B : Finset ℕ := C₁.erase 0
      have hBS : B ∈ S := by
        refine mem_powersetCard.mpr ⟨?_, ?_⟩
        · exact erase_subset_erase 0 (filter_subset _ X)
        · rw [card_erase_of_mem h0C₁, hC₁_card]
          omega
      have hins : insert 0 B = C₁ := insert_erase h0C₁
      exact hforce' B hBS
        (fun v hv => by rw [hins] at hv; exact (mem_filter.mp hv).2)
        (fun v hv => by rw [hins, hX_sdiff_C₁] at hv; exact (mem_filter.mp hv).2)
  have hbiUnion : E.biUnion id = X ∪ Y := by
    ext v
    simp only [mem_biUnion, id_eq, mem_union]
    constructor
    · rintro ⟨e, he, hve⟩
      simp only [E, mem_union] at he
      rcases he with (he | he) | he
      · left; exact (mem_powersetCard.mp he).1 hve
      · obtain ⟨B, hB, rfl⟩ := mem_image.mp he
        rcases mem_insert.mp hve with rfl | hvA
        · right; exact mem_image.mpr ⟨B, hB, rfl⟩
        · left; exact (hB_props B hB).2.1 hvA
      · obtain ⟨B, hB, rfl⟩ := mem_image.mp he
        rcases mem_insert.mp hve with rfl | hvA
        · right; exact mem_image.mpr ⟨B, hB, rfl⟩
        · left; exact (hB_props B hB).2.2.2.1 hvA
    · rintro (hvX | hvY)
      · have herase_card : r - 1 ≤ (X.erase v).card := by
          rw [card_erase_of_mem hvX, hX_card]
          omega
        obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq herase_card
        have hvT : v ∉ T := fun h => (mem_erase.mp (hTsub h)).1 rfl
        refine ⟨insert v T, ?_, mem_insert_self v T⟩
        simp only [E, mem_union]
        left; left
        refine mem_powersetCard.mpr ⟨?_, ?_⟩
        · exact insert_subset_iff.mpr ⟨hvX, Subset.trans hTsub (erase_subset v X)⟩
        · rw [card_insert_of_notMem hvT, hTcard]
          omega
      · obtain ⟨B, hB, rfl⟩ := mem_image.mp hvY
        refine ⟨insert (yVal B) (insert 0 B), ?_, mem_insert_self _ _⟩
        simp only [E, mem_union]
        left; right
        exact mem_image.mpr ⟨B, hB, rfl⟩
  have hV_card : (E.biUnion id).card = (2 * r - 2) + (2 * r - 2).choose (r - 1) / 2 := by
    rw [hbiUnion, card_union_of_disjoint hXY_disj, hX_card, hY_card, hS_card]
    have hch := choose_even_eq_two_mul_choose_odd r hr
    omega
  exact ⟨E, hcard, hinter, h3col, hnot2, hV_card⟩

theorem part2 :
    ¬ ∃ C : ℝ, ∀ r ≥ 2, ∀ E : Finset (Finset ℕ),
      (∀ e ∈ E, e.card = r) →
      (∀ e ∈ E, ∀ e' ∈ E, (e ∩ e').Nonempty) →
      (∃ f : ℕ → Fin 3, OMA.S_erdos_836_c2.Proper E f) →
      (¬ ∃ f : ℕ → Fin 2, OMA.S_erdos_836_c2.Proper E f) →
      ((E.biUnion id).card : ℝ) ≤ C * (r : ℝ) ^ 2 := by
  rintro ⟨C, hC⟩
  let m : ℕ := max 10 (Nat.ceil (2 * max C 0) + 1)
  have hm10 : 10 ≤ m := le_max_left _ _
  have hmC : 2 * max C 0 < (m : ℝ) := by
    have h1 : (Nat.ceil (2 * max C 0) + 1 : ℕ) ≤ m := le_max_right _ _
    have h2 : 2 * max C 0 ≤ (Nat.ceil (2 * max C 0) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (2 * max C 0) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  let r : ℕ := m + 2
  obtain ⟨E, hunif, hinter, h3col, hnot2, hcard⟩ := alon_construction r (by omega)
  have hle := hC r (by omega) E hunif hinter h3col hnot2
  have hchoose : (2 * r - 2).choose (r - 1) / 2 = (2 * m + 1).choose m := by
    have hch := choose_even_eq_two_mul_choose_odd r (by omega)
    have h1 : 2 * r - 3 = 2 * m + 1 := by omega
    have h2 : r - 2 = m := by omega
    rw [h1, h2] at hch
    omega
  have hnat_lb : m ^ 3 ≤ (E.biUnion id).card := by
    have h1 := cube_le_two_pow m hm10
    have h2 := two_pow_le_choose_odd m
    omega
  have hreal_lb : (m : ℝ) ^ 3 ≤ ((E.biUnion id).card : ℝ) := by
    exact_mod_cast hnat_lb
  have hm_real : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
  have hr_eq : (r : ℝ) = (m : ℝ) + 2 := by
    dsimp [r]
    push_cast
    ring
  have hr2_le : (r : ℝ) ^ 2 ≤ 2 * (m : ℝ) ^ 2 := by
    rw [hr_eq]
    nlinarith
  have hC_le : C ≤ max C 0 := le_max_left C 0
  have hmax_nonneg : 0 ≤ max C 0 := le_max_right C 0
  have hupper : C * (r : ℝ) ^ 2 < (m : ℝ) ^ 3 := by
    calc
      C * (r : ℝ) ^ 2 ≤ max C 0 * (r : ℝ) ^ 2 := by nlinarith
      _ ≤ max C 0 * (2 * (m : ℝ) ^ 2) := by nlinarith
      _ = (2 * max C 0) * (m : ℝ) ^ 2 := by ring
      _ < (m : ℝ) * (m : ℝ) ^ 2 := by nlinarith
      _ = (m : ℝ) ^ 3 := by ring
  linarith

end OMA.E836_c2

theorem OMA.solution : type_of% @OMA.S_erdos_836_c2.main :=
  ⟨OMA.E836_c2.part1, OMA.E836_c2.part2, OMA.E836_c2.alon_construction⟩

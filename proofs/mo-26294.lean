import OMAStatements.S_mo_26294
import Mathlib

namespace OMA.P26294

open OMA.S_mo_26294

theorem sum_supp {n : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (S : Set (Fin n)) [DecidablePred (· ∈ S)] (w : Fin n → M) (x : Fin n → ZMod 2)
    (hx : ∀ i ∉ S, x i = 0) :
    ∑ s : S, x s • w s = ∑ i, x i • w i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ S) (fun i => x i • w i)]
  have : ∑ i : {i // ¬ i ∈ S}, x i • w i = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hx i i.2, zero_smul]
  rw [this, add_zero]

theorem li_iff {n : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (S : Set (Fin n)) (w : Fin n → M) :
    LinearIndependent (ZMod 2) (fun i : S => w i) ↔
      ∀ x : Fin n → ZMod 2, (∀ i ∉ S, x i = 0) → ∑ i, x i • w i = 0 → x = 0 := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h x hx hs
    funext i
    by_cases hi : i ∈ S
    · exact h (fun s => x s) (by rw [sum_supp S w x hx]; exact hs) ⟨i, hi⟩
    · exact hx i hi
  · intro h g hg s
    set x : Fin n → ZMod 2 := fun i => if hi : i ∈ S then g ⟨i, hi⟩ else 0
    have hx : ∀ i ∉ S, x i = 0 := fun i hi => by simp [x, hi]
    have hsum : ∑ s : S, x s • w s = ∑ s : S, g s • w s :=
      Finset.sum_congr rfl fun s _ => by simp [x, s.2]
    have := h x hx (by rw [← sum_supp S w x hx, hsum]; exact hg)
    have := congrFun this s
    simpa [x, s.2] using this

theorem zmod2_eq (a b : ZMod 2) (h : a + b = 0) : a = b := by
  revert a b; decide

theorem cover_iff {n : ℕ} {ι : Type*} (G : SimpleGraph (Fin n)) (w : Fin n → ι → ZMod 2) :
    (∀ S ∈ singletonAndEdgeSets G, LinearIndependent (ZMod 2) (fun i : S => w i)) ↔
      (∀ i, w i ≠ 0) ∧ ∀ i j, G.Adj i j → w i ≠ w j := by
  classical
  constructor
  · intro h
    have hnz : ∀ i, w i ≠ 0 := by
      intro i hi
      have := (li_iff _ w).1 (h {i} (Or.inl ⟨i, rfl⟩)) (Pi.single i 1)
        (fun k hk => by
          rw [Set.mem_singleton_iff] at hk
          exact Pi.single_eq_of_ne hk 1)
        (by
          rw [Fintype.sum_eq_single i (fun k hk => by rw [Pi.single_eq_of_ne hk 1, zero_smul])]
          rw [hi, smul_zero])
      have := congrFun this i
      simp at this
    refine ⟨hnz, fun i j hij he => ?_⟩
    have hne : i ≠ j := hij.ne
    have := (li_iff _ w).1 (h {i, j} (Or.inr ⟨i, j, hij, rfl⟩))
      (Pi.single i 1 + Pi.single j 1)
      (fun k hk => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
        simp [Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2])
      (by
        rw [Fintype.sum_eq_add i j hne (fun k hk => by
          simp [Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2])]
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
          Pi.single_eq_of_ne hne.symm, add_zero, zero_add, one_smul, he]
        funext k
        simp only [Pi.add_apply, Pi.zero_apply]
        exact (by decide : ∀ c : ZMod 2, c + c = 0) _)
    have := congrFun this i
    simp [Pi.single_eq_of_ne hne] at this
  · rintro ⟨hnz, hadj⟩ S hS
    rw [li_iff]
    intro x hx hs
    rcases hS with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · rw [Fintype.sum_eq_single i (fun k hk => by rw [hx k hk, zero_smul])] at hs
      rcases smul_eq_zero.1 hs with h0 | h0
      · funext k
        by_cases hk : k = i
        · rw [hk, h0]; rfl
        · exact hx k hk
      · exact absurd h0 (hnz i)
    · have hne : i ≠ j := hij.ne
      rw [Fintype.sum_eq_add i j hne (fun k hk => by
        rw [hx k (by simp [hk.1, hk.2]), zero_smul])] at hs
      have hxi : x i = 0 ∧ x j = 0 := by
        have key : ∀ c d : ZMod 2, c • w i + d • w j = 0 → c = 0 ∧ d = 0 := by
          intro c d hcd
          have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
          rcases h01 c with rfl | rfl <;> rcases h01 d with rfl | rfl
          · exact ⟨rfl, rfl⟩
          · simp at hcd; exact absurd hcd (hnz j)
          · simp at hcd; exact absurd hcd (hnz i)
          · simp only [one_smul] at hcd
            exfalso
            apply hadj i j hij
            funext k
            exact zmod2_eq _ _ (congrFun hcd k)
        exact key _ _ hs
      funext k
      by_cases hk : k = i
      · rw [hk]; exact hxi.1
      by_cases hk' : k = j
      · rw [hk']; exact hxi.2
      exact hx k (by simp [hk, hk'])

/-- padding map -/
def pad (d r : ℕ) : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) where
  toFun y j := if h : j.val < d then y ⟨j.val, h⟩ else 0
  map_add' y z := by
    funext j; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c y := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem pad_inj (d r : ℕ) (hd : d ≤ r) : Function.Injective (pad d r) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  funext k
  have := congrFun hy ⟨k.val, lt_of_lt_of_le k.2 hd⟩
  simpa [pad] using this

theorem partA (n r : ℕ) (B : Set (Set (Fin n))) :
    HasBinaryCover B r ↔
      ∃ K : Submodule (ZMod 2) (Fin n → ZMod 2),
        Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ K) ≤ r ∧
          ∀ S ∈ B, ∀ x ∈ K, (∀ i ∉ S, x i = 0) → x = 0 := by
  classical
  constructor
  · rintro ⟨v, hv⟩
    let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
      { toFun := fun x => ∑ i, x i • v i
        map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [Finset.smul_sum, mul_smul] }
    refine ⟨LinearMap.ker L, ?_, ?_⟩
    · rw [(LinearMap.quotKerEquivRange L).finrank_eq]
      exact (Submodule.finrank_le _).trans (by simp)
    · intro S hS x hx hsupp
      exact (li_iff S v).1 (hv S hS) x hsupp (LinearMap.mem_ker.1 hx)
  · rintro ⟨K, hK, hB⟩
    set d := Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ K)
    let e : ((Fin n → ZMod 2) ⧸ K) ≃ₗ[ZMod 2] (Fin d → ZMod 2) :=
      LinearEquiv.ofFinrankEq _ _ (by simp [d])
    let ι : ((Fin n → ZMod 2) ⧸ K) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
      (pad d r).comp e.toLinearMap
    have hι : Function.Injective ι := (pad_inj d r hK).comp e.injective
    let v : Fin n → Fin r → ZMod 2 := fun i => ι (K.mkQ (fun j => if i = j then 1 else 0))
    refine ⟨v, fun S hS => (li_iff S v).2 fun x hx hs => ?_⟩
    have hsum : ∑ i, x i • v i = ι (K.mkQ x) := by
      conv_rhs => rw [pi_eq_sum_univ x]
      simp [v, map_sum, map_smul]
    rw [hsum, ← map_zero ι] at hs
    have h0 := hι hs
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact hB S hS x h0 hx

theorem card_nonzero (r : ℕ) : Fintype.card {w : Fin r → ZMod 2 // w ≠ 0} = 2 ^ r - 1 := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp [ZMod.card]

theorem partB1 (n r : ℕ) (G : SimpleGraph (Fin n)) :
    HasBinaryCover (singletonAndEdgeSets G) r ↔ G.Colorable (2 ^ r - 1) := by
  classical
  let e : {w : Fin r → ZMod 2 // w ≠ 0} ≃ Fin (2 ^ r - 1) :=
    Fintype.equivFinOfCardEq (card_nonzero r)
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hnz, hadj⟩ := (cover_iff G v).1 hv
    refine ⟨SimpleGraph.Coloring.mk (fun i => e ⟨v i, hnz i⟩) ?_⟩
    intro i j hij hc
    exact hadj i j hij (congrArg Subtype.val (e.injective hc))
  · rintro ⟨c⟩
    refine ⟨fun i => (e.symm (c i)).1, (cover_iff G (fun i => (e.symm (c i)).1)).2
      ⟨fun i => (e.symm (c i)).2, fun i j hij he => ?_⟩⟩
    exact c.valid hij (e.symm.injective (Subtype.ext he))

def chi {r : ℕ} (s : Finset (Fin (r + 1))) : Fin (r + 1) → ZMod 2 :=
  fun j => if j ∈ s then 1 else 0

theorem chi_inj {r : ℕ} {s t : Finset (Fin (r + 1))} (h : chi s = chi t) : s = t := by
  ext j
  have := congrFun h j
  simp only [chi] at this
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp_all

theorem chi_pair {r : ℕ} (a b : Fin (r + 1)) (hab : a ≠ b) :
    (fun j : Fin (r + 1) => ((if a = j then 1 else 0) + (if b = j then 1 else 0) : ZMod 2)) =
      chi {a, b} := by
  funext j
  simp only [chi, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : a = j <;> by_cases h2 : b = j
  · exact absurd (h1.trans h2.symm) hab
  · simp [h1, h2, eq_comm]
  · simp [h1, h2, eq_comm]
  · have h1' : j ≠ a := fun h => h1 h.symm
    have h2' : j ≠ b := fun h => h2 h.symm
    simp [h1, h2, h1', h2']

theorem chi_diag {r : ℕ} (a : Fin (r + 1)) :
    (fun j : Fin (r + 1) => ((if a = j then 1 else 0) + (if a = j then 1 else 0) : ZMod 2)) =
      0 := by
  funext j
  by_cases h : a = j <;> simp [h]; decide

theorem chi_ne_zero {r : ℕ} (a b : Fin (r + 1)) (hab : a ≠ b) : chi ({a, b} : Finset _) ≠ 0 := by
  intro h
  have := congrFun h a
  simp [chi] at this

theorem partB2 (n r : ℕ) (G : SimpleGraph (Fin n)) :
    HasGraphicCover (singletonAndEdgeSets G) r ↔ G.Colorable ((r + 1).choose 2) := by
  classical
  let e : {s : Finset (Fin (r + 1)) // s.card = 2} ≃ Fin ((r + 1).choose 2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])
  constructor
  · rintro ⟨a, b, hv⟩
    obtain ⟨hnz, hadj⟩ := (cover_iff G (fun (i : Fin n) (j : Fin (r + 1)) => ((if a i = j then 1 else 0) + (if b i = j then 1 else 0) : ZMod 2))).1 hv
    have hab : ∀ i, a i ≠ b i := by
      intro i h
      apply hnz i
      rw [← h]
      exact chi_diag (a i)
    refine ⟨SimpleGraph.Coloring.mk
      (fun i => e ⟨{a i, b i}, Finset.card_pair (hab i)⟩) ?_⟩
    intro i j hij hc
    have h1 := congrArg Subtype.val (e.injective hc)
    apply hadj i j hij
    simp only at h1
    rw [chi_pair _ _ (hab i), chi_pair _ _ (hab j), h1]
  · rintro ⟨c⟩
    have hc2 : ∀ i, ∃ x y, x ≠ y ∧ (e.symm (c i)).1 = {x, y} :=
      fun i => Finset.card_eq_two.1 (e.symm (c i)).2
    choose a b hab hs using hc2
    refine ⟨a, b, (cover_iff G (fun (i : Fin n) (j : Fin (r + 1)) => ((if a i = j then 1 else 0) + (if b i = j then 1 else 0) : ZMod 2))).2 ⟨fun i => ?_, fun i j hij he => ?_⟩⟩
    · rw [chi_pair _ _ (hab i)]; exact chi_ne_zero _ _ (hab i)
    · rw [chi_pair _ _ (hab i), chi_pair _ _ (hab j)] at he
      have h1 := chi_inj he
      rw [← hs i, ← hs j] at h1
      exact c.valid hij (e.symm.injective (Subtype.ext h1))

end OMA.P26294

theorem OMA.solution : type_of% @OMA.S_mo_26294.main :=
  ⟨OMA.P26294.partA, fun n r G => ⟨OMA.P26294.partB1 n r G, OMA.P26294.partB2 n r G⟩⟩

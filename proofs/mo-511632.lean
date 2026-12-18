import OMAStatements.S_mo_511632
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Group

open OMA.S_mo_511632

namespace OMA.P_mo_511632

section Averaging

variable {k G : Type} [Field k] [CharZero k] [Group G] {K : Subgroup G}

lemma act_zero (V : SmoothRep k G K) (g : G) : V.act g (0 : V.Carrier) = 0 := by
  have h1 : V.act g (0 : V.Carrier) = V.act g ((0 : k) • (0 : V.Carrier)) := by rw [zero_smul]
  rw [h1, V.act_smul, zero_smul]

lemma act_neg (V : SmoothRep k G K) (g : G) (v : V.Carrier) : V.act g (-v) = -V.act g v := by
  have h1 : V.act g (-v) = V.act g ((-1 : k) • v) := by rw [neg_one_smul]
  rw [h1, V.act_smul, neg_one_smul]

lemma act_sub (V : SmoothRep k G K) (g : G) (v w : V.Carrier) :
    V.act g (v - w) = V.act g v - V.act g w := by
  rw [sub_eq_add_neg, V.act_add, act_neg, ← sub_eq_add_neg]

lemma act_sum (V : SmoothRep k G K) (g : G) {ι : Type*} (s : Finset ι) (f : ι → V.Carrier) :
    V.act g (∑ i ∈ s, f i) = ∑ i ∈ s, V.act g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, V.act_add, ih, Finset.sum_insert ha]

/-- The `U`-orbit of a vector `v` in `V`, for any subgroup `U ≤ K`. -/
noncomputable def orbitFinset (V : SmoothRep k G K) (U : Subgroup G) (hUK : U ≤ K)
    (v : V.Carrier) : Finset V.Carrier :=
  ((V.smooth v).subset (t := { w : V.Carrier | ∃ h ∈ U, V.act h v = w }) (by
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨h, hUK hh, rfl⟩)).toFinset

lemma mem_orbitFinset (V : SmoothRep k G K) (U : Subgroup G) (hUK : U ≤ K)
    (v w : V.Carrier) :
    w ∈ orbitFinset V U hUK v ↔ ∃ h ∈ U, V.act h v = w := by
  simp [orbitFinset]

lemma self_mem_orbitFinset (V : SmoothRep k G K) (U : Subgroup G) (hUK : U ≤ K)
    (v : V.Carrier) : v ∈ orbitFinset V U hUK v := by
  rw [mem_orbitFinset]
  exact ⟨1, U.one_mem, V.act_one v⟩

lemma orbitFinset_nonempty (V : SmoothRep k G K) (U : Subgroup G) (hUK : U ≤ K)
    (v : V.Carrier) : (orbitFinset V U hUK v).Nonempty :=
  ⟨v, self_mem_orbitFinset V U hUK v⟩

/-- Averaging over a finite `U`-orbit of `v`. -/
noncomputable def avgU (V : SmoothRep k G K) (U : Subgroup G) (hUK : U ≤ K)
    (v : V.Carrier) : V.Carrier :=
  ((orbitFinset V U hUK v).card : k)⁻¹ • ∑ w ∈ orbitFinset V U hUK v, w

lemma avgU_act (V : SmoothRep k G K) (U : Subgroup G) (hUK : U ≤ K)
    (h : G) (hh : h ∈ U) (v : V.Carrier) :
    V.act h (avgU V U hUK v) = avgU V U hUK v := by
  unfold avgU
  rw [V.act_smul, act_sum]
  congr 1
  refine Finset.sum_bij (fun w _ => V.act h w) ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_orbitFinset] at hw ⊢
    rcases hw with ⟨u, hu, rfl⟩
    exact ⟨h * u, U.mul_mem hh hu, V.act_mul h u v⟩
  · intro w₁ _ w₂ _ heq
    have := congrArg (V.act h⁻¹) heq
    simpa [← V.act_mul, V.act_one] using this
  · intro w hw
    rw [mem_orbitFinset] at hw
    rcases hw with ⟨u, hu, rfl⟩
    refine ⟨V.act (h⁻¹ * u) v, ?_, ?_⟩
    · rw [mem_orbitFinset]
      exact ⟨h⁻¹ * u, U.mul_mem (U.inv_mem hh) hu, rfl⟩
    · rw [← V.act_mul, mul_inv_cancel_left]
  · intro _ _; rfl

lemma avgU_mem_fixedBy (V : SmoothRep k G K) (U : Subgroup G) (hUK : U ≤ K)
    (v : V.Carrier) : avgU V U hUK v ∈ V.fixedBy U :=
  fun h hh => avgU_act V U hUK h hh v

lemma avgU_eq_self_of_fixed (V : SmoothRep k G K) (U : Subgroup G) (hUK : U ≤ K)
    {v : V.Carrier} (hv : v ∈ V.fixedBy U) : avgU V U hUK v = v := by
  have horb : orbitFinset V U hUK v = {v} := by
    ext w
    rw [mem_orbitFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨h, hh, rfl⟩; exact hv h hh
    · rintro rfl; exact ⟨1, U.one_mem, V.act_one w⟩
  unfold avgU
  rw [horb]
  simp

lemma avgU_act_eq (V : SmoothRep k G K) (U : Subgroup G) (hUK : U ≤ K)
    (h : G) (hh : h ∈ U) (v : V.Carrier) :
    avgU V U hUK (V.act h v) = avgU V U hUK v := by
  have horb : orbitFinset V U hUK (V.act h v) = orbitFinset V U hUK v := by
    ext w
    rw [mem_orbitFinset, mem_orbitFinset]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u * h, U.mul_mem hu hh, V.act_mul u h v⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u * h⁻¹, U.mul_mem hu (U.inv_mem hh), by rw [← V.act_mul, inv_mul_cancel_right]⟩
  unfold avgU
  rw [horb]

/-- Any finite-index subgroup `U₀ ≤ U` stabilizing `v` computes `avgU V U hUK v` via a finite
set of coset representatives of `U / U₀`. -/
lemma stabilizer_hasFiniteIndex (V : SmoothRep k G K) (U : Subgroup G) (hUK : U ≤ K)
    (v : V.Carrier) :
    HasFiniteIndex U {
      carrier := { h ∈ U | V.act h v = v }
      mul_mem' := fun {a b} ha hb => ⟨U.mul_mem ha.1 hb.1, by rw [V.act_mul, hb.2, ha.2]⟩
      one_mem' := ⟨U.one_mem, V.act_one v⟩
      inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, by
        have := congrArg (V.act a⁻¹) ha.2
        simpa [← V.act_mul, V.act_one] using this.symm⟩
    } := by
  classical
  refine ⟨fun h hh => hh.1, ?_⟩
  let O := orbitFinset V U hUK v
  have hpick : ∀ w : O, ∃ h ∈ U, V.act h v = w.1 := fun w => (mem_orbitFinset V U hUK v w.1).mp w.2
  let f : O → G := fun w => Classical.choose (hpick w)
  have hfU : ∀ w : O, f w ∈ U := fun w => (Classical.choose_spec (hpick w)).1
  have hfV : ∀ w : O, V.act (f w) v = w.1 := fun w => (Classical.choose_spec (hpick w)).2
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨w, _, rfl⟩
    exact hfU w
  · intro h hh
    have hw : V.act h v ∈ O := (mem_orbitFinset V U hUK v _).mpr ⟨h, hh, rfl⟩
    refine ⟨f ⟨V.act h v, hw⟩, Finset.mem_image_of_mem f (Finset.mem_univ _), ?_⟩
    refine ⟨U.mul_mem (U.inv_mem (hfU _)) hh, ?_⟩
    have hfv : V.act (f ⟨V.act h v, hw⟩) v = V.act h v := hfV ⟨V.act h v, hw⟩
    rw [V.act_mul]
    calc V.act (f ⟨V.act h v, hw⟩)⁻¹ (V.act h v)
        = V.act (f ⟨V.act h v, hw⟩)⁻¹ (V.act (f ⟨V.act h v, hw⟩) v) := congrArg _ hfv.symm
      _ = v := by rw [← V.act_mul, inv_mul_cancel, V.act_one]

lemma hasFiniteIndex_inf {U U₁ U₂ : Subgroup G}
    (h1 : HasFiniteIndex U U₁) (h2 : HasFiniteIndex U U₂) :
    HasFiniteIndex U (U₁ ⊓ U₂) := by
  classical
  rcases h1 with ⟨hU1, S1, hS1U, hS1⟩
  rcases h2 with ⟨hU2, S2, hS2U, hS2⟩
  refine ⟨fun h hh => hU1 hh.1, ?_⟩
  -- For each pair (s1, s2) in S1 × S2, pick an element in (s1 * U1) ∩ (s2 * U2) if nonempty
  let P := S1 ×ˢ S2
  let pick : G × G → G := fun p =>
    if h : ∃ g ∈ U, p.1⁻¹ * g ∈ U₁ ∧ p.2⁻¹ * g ∈ U₂ then Classical.choose h else 1
  refine ⟨P.image pick, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
    dsimp only [pick]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact U.one_mem
  · intro h hh
    rcases hS1 h hh with ⟨s1, hs1, h1'⟩
    rcases hS2 h hh with ⟨s2, hs2, h2'⟩
    have hex : ∃ g ∈ U, s1⁻¹ * g ∈ U₁ ∧ s2⁻¹ * g ∈ U₂ := ⟨h, hh, h1', h2'⟩
    refine ⟨pick (s1, s2), Finset.mem_image_of_mem pick (Finset.mem_product.mpr ⟨hs1, hs2⟩), ?_⟩
    have hspec : pick (s1, s2) ∈ U ∧ s1⁻¹ * pick (s1, s2) ∈ U₁ ∧ s2⁻¹ * pick (s1, s2) ∈ U₂ := by
      dsimp only [pick]
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    constructor
    · have : (pick (s1, s2))⁻¹ * h = (s1⁻¹ * pick (s1, s2))⁻¹ * (s1⁻¹ * h) := by group
      rw [this]
      exact U₁.mul_mem (U₁.inv_mem hspec.2.1) h1'
    · have : (pick (s1, s2))⁻¹ * h = (s2⁻¹ * pick (s1, s2))⁻¹ * (s2⁻¹ * h) := by group
      rw [this]
      exact U₂.mul_mem (U₂.inv_mem hspec.2.2) h2'

/-- Average of `v` over any finite-index subgroup `U₀ ≤ U` stabilizing `v` equals `avgU V U hUK v`. -/
lemma avgU_eq_coset_avg (V : SmoothRep k G K) (U U₀ : Subgroup G) (hUK : U ≤ K)
    (hU₀ : U₀ ≤ U) (S : Finset G) (hSU : ∀ s ∈ S, s ∈ U)
    (hScover : ∀ h ∈ U, ∃! s ∈ S, s⁻¹ * h ∈ U₀)
    (v : V.Carrier) (hv : ∀ u ∈ U₀, V.act u v = v) :
    avgU V U hUK v = (S.card : k)⁻¹ • ∑ s ∈ S, V.act s v := by
  classical
  -- Map S → orbitFinset V U hUK v via s ↦ V.act s v; every fiber has the same cardinality!
  let O := orbitFinset V U hUK v
  have hS_ne : S.Nonempty := by
    rcases hScover 1 U.one_mem with ⟨s, hs, _⟩
    exact ⟨s, hs.1⟩
  have hmap : ∀ s ∈ S, V.act s v ∈ O := fun s hs =>
    (mem_orbitFinset V U hUK v _).mpr ⟨s, hSU s hs, rfl⟩
  -- For any w ∈ O, its fiber in S has the same size as the fiber of v in S
  let fib (w : V.Carrier) : Finset G := S.filter (fun s => V.act s v = w)
  have hfib_card : ∀ w ∈ O, (fib w).card = (fib v).card := by
    intro w hw
    rcases (mem_orbitFinset V U hUK v w).mp hw with ⟨g, hgU, rfl⟩
    -- Bijection between fib v and fib (V.act g v): s ↦ unique s' ∈ S with s'⁻¹ * (g * s) ∈ U₀
    have hbij : ∀ s ∈ fib v, ∃! s' ∈ S, s'⁻¹ * (g * s) ∈ U₀ := fun s hs =>
      hScover (g * s) (U.mul_mem hgU (hSU s (Finset.mem_filter.mp hs).1))
    let F : G → G := fun s =>
      if h : ∃ s' ∈ S, s'⁻¹ * (g * s) ∈ U₀ then Classical.choose h else 1
    refine (Finset.card_bij (fun s _ => F s) ?_ ?_ ?_).symm
    · intro s hs
      have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
      have hsv : V.act s v = v := (Finset.mem_filter.mp hs).2
      have hex : ∃ s' ∈ S, s'⁻¹ * (g * s) ∈ U₀ := by
        rcases hbij s hs with ⟨s', hs', _⟩; exact ⟨s', hs'⟩
      have hspec : F s ∈ S ∧ (F s)⁻¹ * (g * s) ∈ U₀ := by
        dsimp only [F]; rw [dif_pos hex]; exact Classical.choose_spec hex
      rw [Finset.mem_filter]
      refine ⟨hspec.1, ?_⟩
      have h1 := hv _ hspec.2
      rw [V.act_mul, V.act_mul, hsv] at h1
      have h2 := congrArg (V.act (F s)) h1
      simpa [← V.act_mul, V.act_one] using h2.symm
    · intro s₁ hs₁ s₂ hs₂ heq
      have hs₁S := (Finset.mem_filter.mp hs₁).1
      have hs₂S := (Finset.mem_filter.mp hs₂).1
      have hex₁ : ∃ s' ∈ S, s'⁻¹ * (g * s₁) ∈ U₀ := by
        rcases hbij s₁ hs₁ with ⟨s', hs', _⟩; exact ⟨s', hs'⟩
      have hex₂ : ∃ s' ∈ S, s'⁻¹ * (g * s₂) ∈ U₀ := by
        rcases hbij s₂ hs₂ with ⟨s', hs', _⟩; exact ⟨s', hs'⟩
      have hspec₁ : F s₁ ∈ S ∧ (F s₁)⁻¹ * (g * s₁) ∈ U₀ := by
        dsimp only [F]; rw [dif_pos hex₁]; exact Classical.choose_spec hex₁
      have hspec₂ : F s₂ ∈ S ∧ (F s₂)⁻¹ * (g * s₂) ∈ U₀ := by
        dsimp only [F]; rw [dif_pos hex₂]; exact Classical.choose_spec hex₂
      rw [heq] at hspec₁
      have hdiff : s₂⁻¹ * s₁ ∈ U₀ := by
        have : s₂⁻¹ * s₁ = ((F s₂)⁻¹ * (g * s₂))⁻¹ * ((F s₂)⁻¹ * (g * s₁)) := by group
        rw [this]
        exact U₀.mul_mem (U₀.inv_mem hspec₂.2) hspec₁.2
      rcases hScover s₁ (hSU s₁ hs₁S) with ⟨s₀, ⟨hs₀S, hs₀⟩, huniq⟩
      have h1 : s₁ = s₀ := huniq s₁ ⟨hs₁S, by simp [U₀.one_mem]⟩
      have h2 : s₂ = s₀ := huniq s₂ ⟨hs₂S, hdiff⟩
      rw [h1, h2]
    · intro s' hs'
      have hs'S := (Finset.mem_filter.mp hs').1
      have hs'v : V.act s' v = V.act g v := (Finset.mem_filter.mp hs').2
      rcases hScover (g⁻¹ * s') (U.mul_mem (U.inv_mem hgU) (hSU s' hs'S)) with ⟨s, ⟨hsS, hsU₀⟩, _⟩
      have hsv : V.act s v = v := by
        have h1 := hv _ hsU₀
        rw [V.act_mul, V.act_mul, hs'v, ← V.act_mul g⁻¹ g, inv_mul_cancel, V.act_one] at h1
        have h2 := congrArg (V.act s) h1
        simpa [← V.act_mul, V.act_one] using h2.symm
      have hs_fib : s ∈ fib v := Finset.mem_filter.mpr ⟨hsS, hsv⟩
      refine ⟨s, hs_fib, ?_⟩
      have hex : ∃ s'' ∈ S, s''⁻¹ * (g * s) ∈ U₀ := by
        rcases hbij s hs_fib with ⟨s'', hs'', _⟩; exact ⟨s'', hs''⟩
      have hspec : F s ∈ S ∧ (F s)⁻¹ * (g * s) ∈ U₀ := by
        dsimp only [F]; rw [dif_pos hex]; exact Classical.choose_spec hex
      have hs'_mem : s'⁻¹ * (g * s) ∈ U₀ := by
        have : s'⁻¹ * (g * s) = (s⁻¹ * (g⁻¹ * s'))⁻¹ := by group
        rw [this]
        exact U₀.inv_mem hsU₀
      rcases hbij s hs_fib with ⟨s₀, _, huniq⟩
      have h1 : F s = s₀ := huniq (F s) hspec
      have h2 : s' = s₀ := huniq s' ⟨hs'S, hs'_mem⟩
      rw [h1, h2]
  have hsum : ∑ s ∈ S, V.act s v = ((fib v).card : k) • ∑ w ∈ O, w := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro w hw
    have hcongr : ∑ s ∈ S with V.act s v = w, V.act s v = ∑ _s ∈ fib w, w := by
      refine Finset.sum_congr rfl ?_
      intro s hs
      exact (Finset.mem_filter.mp hs).2
    rw [hcongr, Finset.sum_const, hfib_card w hw, ← Nat.cast_smul_eq_nsmul k]
  have hcard : S.card = O.card * (fib v).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise hmap
    rw [h1]
    have h2 : ∑ w ∈ O, (S.filter (fun s => V.act s v = w)).card = ∑ _w ∈ O, (fib v).card :=
      Finset.sum_congr rfl (fun w hw => hfib_card w hw)
    rw [h2, Finset.sum_const, smul_eq_mul]
  have hfib_pos : 0 < (fib v).card := by
    rcases hScover 1 U.one_mem with ⟨s, ⟨hsS, hsU₀⟩, _⟩
    refine Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, ?_⟩⟩
    have h1 := hv _ hsU₀
    rw [mul_one] at h1
    have h2 := congrArg (V.act s) h1
    simpa [← V.act_mul, V.act_one] using h2.symm
  have hfib_ne : ((fib v).card : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hfib_pos)
  unfold avgU
  rw [hsum, hcard, Nat.cast_mul, mul_inv, smul_smul]
  congr 1
  field_simp [hfib_ne]
  rfl

lemma exists_coset_reps {U U₀ : Subgroup G} (h : HasFiniteIndex U U₀) :
    ∃ S : Finset G, (∀ s ∈ S, s ∈ U) ∧ ∀ g ∈ U, ∃! s ∈ S, s⁻¹ * g ∈ U₀ := by
  classical
  rcases h with ⟨hU₀, T, hTU, hT⟩
  -- Deduplicate T modulo U₀ by taking one representative per equivalence class in U ⧸ U₀
  -- Map T → (U ⧸ U₀) and pick a representative for each image element
  let q : G → G ⧸ U₀ := QuotientGroup.mk
  let imgs := T.image q
  have hpick : ∀ x ∈ imgs, ∃ s ∈ T, q s = x := fun x hx => Finset.mem_image.mp hx
  let pick : G ⧸ U₀ → G := fun x =>
    if h : ∃ s ∈ T, q s = x then Classical.choose h else 1
  refine ⟨imgs.image pick, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
    have hex := hpick x hx
    dsimp only [pick]
    rw [dif_pos hex]
    exact hTU _ (Classical.choose_spec hex).1
  · intro g hg
    rcases hT g hg with ⟨t, htT, htg⟩
    have hx : q t ∈ imgs := Finset.mem_image_of_mem q htT
    have hex : ∃ s ∈ T, q s = q t := ⟨t, htT, rfl⟩
    have hspec : pick (q t) ∈ T ∧ q (pick (q t)) = q t := by
      dsimp only [pick]; rw [dif_pos hex]; exact Classical.choose_spec hex
    refine ⟨pick (q t), ⟨Finset.mem_image_of_mem pick hx, ?_⟩, ?_⟩
    · have hq : q (pick (q t)) = q g := by
        rw [hspec.2]
        exact QuotientGroup.eq.mpr htg
      exact QuotientGroup.eq.mp hq
    · rintro s' ⟨hs'mem, hs'g⟩
      rcases Finset.mem_image.mp hs'mem with ⟨x', hx', rfl⟩
      have hex' := hpick x' hx'
      have hspec' : pick x' ∈ T ∧ q (pick x') = x' := by
        dsimp only [pick]; rw [dif_pos hex']; exact Classical.choose_spec hex'
      have hqx : x' = q t := by
        rw [← hspec'.2]
        have h1 : q (pick x') = q g := QuotientGroup.eq.mpr hs'g
        have h2 : q t = q g := QuotientGroup.eq.mpr htg
        rw [h1, h2]
      rw [hqx]

lemma avgU_add (V : SmoothRep k G K) (U : Subgroup G) (hUK : U ≤ K) (v w : V.Carrier) :
    avgU V U hUK (v + w) = avgU V U hUK v + avgU V U hUK w := by
  let Uv : Subgroup G := {
    carrier := { h ∈ U | V.act h v = v }
    mul_mem' := fun {a b} ha hb => ⟨U.mul_mem ha.1 hb.1, by rw [V.act_mul, hb.2, ha.2]⟩
    one_mem' := ⟨U.one_mem, V.act_one v⟩
    inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, by
      have := congrArg (V.act a⁻¹) ha.2
      simpa [← V.act_mul, V.act_one] using this.symm⟩
  }
  let Uw : Subgroup G := {
    carrier := { h ∈ U | V.act h w = w }
    mul_mem' := fun {a b} ha hb => ⟨U.mul_mem ha.1 hb.1, by rw [V.act_mul, hb.2, ha.2]⟩
    one_mem' := ⟨U.one_mem, V.act_one w⟩
    inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, by
      have := congrArg (V.act a⁻¹) ha.2
      simpa [← V.act_mul, V.act_one] using this.symm⟩
  }
  have h1 : HasFiniteIndex U Uv := stabilizer_hasFiniteIndex V U hUK v
  have h2 : HasFiniteIndex U Uw := stabilizer_hasFiniteIndex V U hUK w
  have h12 : HasFiniteIndex U (Uv ⊓ Uw) := hasFiniteIndex_inf h1 h2
  rcases exists_coset_reps h12 with ⟨S, hSU, hScover⟩
  have hv : ∀ u ∈ Uv ⊓ Uw, V.act u v = v := fun u hu => hu.1.2
  have hw : ∀ u ∈ Uv ⊓ Uw, V.act u w = w := fun u hu => hu.2.2
  have hvw : ∀ u ∈ Uv ⊓ Uw, V.act u (v + w) = v + w := fun u hu => by
    rw [V.act_add, hv u hu, hw u hu]
  rw [avgU_eq_coset_avg V U (Uv ⊓ Uw) hUK h12.1 S hSU hScover (v + w) hvw,
      avgU_eq_coset_avg V U (Uv ⊓ Uw) hUK h12.1 S hSU hScover v hv,
      avgU_eq_coset_avg V U (Uv ⊓ Uw) hUK h12.1 S hSU hScover w hw,
      ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun s _ => V.act_add s v w)

lemma avgU_smul (V : SmoothRep k G K) (U : Subgroup G) (hUK : U ≤ K) (c : k) (v : V.Carrier) :
    avgU V U hUK (c • v) = c • avgU V U hUK v := by
  let Uv : Subgroup G := {
    carrier := { h ∈ U | V.act h v = v }
    mul_mem' := fun {a b} ha hb => ⟨U.mul_mem ha.1 hb.1, by rw [V.act_mul, hb.2, ha.2]⟩
    one_mem' := ⟨U.one_mem, V.act_one v⟩
    inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, by
      have := congrArg (V.act a⁻¹) ha.2
      simpa [← V.act_mul, V.act_one] using this.symm⟩
  }
  have h1 : HasFiniteIndex U Uv := stabilizer_hasFiniteIndex V U hUK v
  rcases exists_coset_reps h1 with ⟨S, hSU, hScover⟩
  have hv : ∀ u ∈ Uv, V.act u v = v := fun u hu => hu.2
  have hcv : ∀ u ∈ Uv, V.act u (c • v) = c • v := fun u hu => by
    rw [V.act_smul, hv u hu]
  rw [avgU_eq_coset_avg V U Uv hUK h1.1 S hSU hScover (c • v) hcv,
      avgU_eq_coset_avg V U Uv hUK h1.1 S hSU hScover v hv]
  have hsum : ∑ s ∈ S, V.act s (c • v) = c • ∑ s ∈ S, V.act s v := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun s _ => V.act_smul s c v)
  rw [hsum, smul_comm]

lemma avgU_mem_subrep (V : SmoothRep k G K) (U : Subgroup G) (hUK : U ≤ K)
    (W : Subrep V) {v : V.Carrier} (hv : v ∈ W.toSubmodule) :
    avgU V U hUK v ∈ W.toSubmodule := by
  unfold avgU
  refine W.toSubmodule.smul_mem _ (W.toSubmodule.sum_mem ?_)
  intro w hw
  rcases (mem_orbitFinset V U hUK v w).mp hw with ⟨h, _, rfl⟩
  exact W.invariant h v hv

lemma avgU_sub_mem (V : SmoothRep k G K) (U : Subgroup G) (hUK : U ≤ K)
    (W : Submodule k V.Carrier) (v : V.Carrier)
    (hdiff : ∀ h ∈ U, V.act h v - v ∈ W) :
    avgU V U hUK v - v ∈ W := by
  have hcard_ne : ((orbitFinset V U hUK v).card : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (orbitFinset_nonempty V U hUK v)).ne'
  have heq : avgU V U hUK v - v =
      ((orbitFinset V U hUK v).card : k)⁻¹ • ∑ w ∈ orbitFinset V U hUK v, (w - v) := by
    unfold avgU
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul k,
        smul_sub, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  rw [heq]
  refine W.smul_mem _ (W.sum_mem ?_)
  intro w hw
  rcases (mem_orbitFinset V U hUK v w).mp hw with ⟨h, hh, rfl⟩
  exact hdiff h hh

/-- Averaging over `K` itself. -/
noncomputable def avgK (V : SmoothRep k G K) (v : V.Carrier) : V.Carrier :=
  avgU V K le_rfl v

lemma avgK_mem_fixed (V : SmoothRep k G K) (v : V.Carrier) : avgK V v ∈ V.fixedSubspace :=
  avgU_mem_fixedBy V K le_rfl v

lemma avgK_eq_self (V : SmoothRep k G K) {v : V.Carrier} (hv : v ∈ V.fixedSubspace) :
    avgK V v = v :=
  avgU_eq_self_of_fixed V K le_rfl hv

lemma avgK_add (V : SmoothRep k G K) (v w : V.Carrier) :
    avgK V (v + w) = avgK V v + avgK V w :=
  avgU_add V K le_rfl v w

lemma avgK_smul (V : SmoothRep k G K) (c : k) (v : V.Carrier) :
    avgK V (c • v) = c • avgK V v :=
  avgU_smul V K le_rfl c v

lemma avgK_mem_subrep (V : SmoothRep k G K) (W : Subrep V) {v : V.Carrier}
    (hv : v ∈ W.toSubmodule) : avgK V v ∈ W.toSubmodule :=
  avgU_mem_subrep V K le_rfl W hv

lemma avgK_sub_mem (V : SmoothRep k G K) (W : Submodule k V.Carrier) (v : V.Carrier)
    (hdiff : ∀ h ∈ K, V.act h v - v ∈ W) : avgK V v - v ∈ W :=
  avgU_sub_mem V K le_rfl W v hdiff

lemma avgK_act_eq (V : SmoothRep k G K) (h : G) (hh : h ∈ K) (v : V.Carrier) :
    avgK V (V.act h v) = avgK V v :=
  avgU_act_eq V K le_rfl h hh v

end Averaging

/-! ### Part 1: Characterization of subquotient `K`-fixed conditions -/

section Part1

variable {k G : Type} [Field k] [CharZero k] [Group G] {K : Subgroup G}

lemma subrep_ext {V : SmoothRep k G K} {W₁ W₂ : Subrep V}
    (h : W₁.toSubmodule = W₂.toSubmodule) : W₁ = W₂ := by
  cases W₁; cases W₂; congr

lemma kGeneratedSubrep_le {V : SmoothRep k G K} (W : Subrep V) :
    W.kGeneratedSubrep.toSubmodule ≤ W.toSubmodule := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, v, hv, rfl⟩
  exact W.invariant g v hv.1

lemma fixedSubspace_le_kGenerated {V : SmoothRep k G K} (W : Subrep V) :
    W.fixedSubspace ≤ W.kGeneratedSubrep.toSubmodule := by
  intro v hv
  exact Submodule.subset_span ⟨1, v, hv, V.act_one v⟩

theorem part1_iff_kGenerated (V : SmoothRep k G K) :
    AllSubquotientsKNonzero V ↔ AllSubrepsKGenerated V := by
  constructor
  · intro hAll W
    apply subrep_ext
    refine le_antisymm (kGeneratedSubrep_le W) ?_
    by_contra hnot
    have hlt : W.kGeneratedSubrep.toSubmodule < W.toSubmodule :=
      lt_of_le_of_ne (kGeneratedSubrep_le W) (fun heq => hnot (le_of_eq heq.symm))
    rcases hAll W W.kGeneratedSubrep hlt with ⟨v, hvW, hvnot, hdiff⟩
    have havgW : avgK V v ∈ W.kGeneratedSubrep.toSubmodule :=
      fixedSubspace_le_kGenerated W ⟨avgK_mem_subrep V W hvW, avgK_mem_fixed V v⟩
    have hsub : avgK V v - v ∈ W.kGeneratedSubrep.toSubmodule :=
      avgK_sub_mem V W.kGeneratedSubrep.toSubmodule v hdiff
    have hvmem : v ∈ W.kGeneratedSubrep.toSubmodule := by
      have : v = avgK V v - (avgK V v - v) := by abel
      rw [this]
      exact W.kGeneratedSubrep.toSubmodule.sub_mem havgW hsub
    exact hvnot hvmem
  · intro hGen W₁ W₂ hlt
    have hnotle : ¬ W₁.toSubmodule ≤ W₂.toSubmodule := not_le_of_gt hlt
    have h1eq : W₁.kGeneratedSubrep = W₁ := hGen W₁
    have hnotfix : ¬ W₁.fixedSubspace ≤ W₂.toSubmodule := by
      intro hle
      apply hnotle
      rw [← h1eq]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, v, hv, rfl⟩
      exact W₂.invariant g v (hle hv)
    rcases Set.not_subset.mp hnotfix with ⟨v, hv1, hv2⟩
    refine ⟨v, hv1.1, hv2, ?_⟩
    intro h hh
    rw [hv1.2 h hh, sub_self]
    exact W₂.toSubmodule.zero_mem

theorem part1_iff_fixedZero (V : SmoothRep k G K) :
    AllSubquotientsKZero V ↔ V.fixedSubspace = ⊥ := by
  constructor
  · intro hZero
    rw [eq_bot_iff]
    intro v hv
    by_contra hv0
    let Wtop : Subrep V := ⟨⊤, fun _ _ _ => trivial⟩
    let Wbot : Subrep V := ⟨⊥, fun g _ hx => by
      have hx0 : _ = (0 : V.Carrier) := hx
      rw [hx0, act_zero]; exact rfl⟩
    refine hZero Wtop Wbot bot_le ⟨v, trivial, ?_, ?_⟩
    · simpa [Wbot] using hv0
    · intro h hh
      rw [hv h hh, sub_self]
      exact Wbot.toSubmodule.zero_mem
  · intro hbot W₁ W₂ _ hhas
    rcases hhas with ⟨v, _, hvnot, hdiff⟩
    have havg0 : avgK V v = 0 := by
      have hmem := avgK_mem_fixed V v
      rw [hbot] at hmem
      exact hmem
    have hsub := avgK_sub_mem V W₂.toSubmodule v hdiff
    rw [havg0, zero_sub] at hsub
    exact hvnot (by simpa using W₂.toSubmodule.neg_mem hsub)

end Part1

/-! ### Part 2: Uniqueness and canonical identification of splitting -/

section Part2

variable {k G : Type} [Field k] [CharZero k] [Group G] {K : Subgroup G}

/-- Lift a `Subrep V` contained in `W` to a `Subrep W.asRep`. -/
def subrepRestrict {V : SmoothRep k G K} {W : Subrep V} (U : Subrep V)
    (hUW : U.toSubmodule ≤ W.toSubmodule) : Subrep W.asRep where
  toSubmodule := U.toSubmodule.comap W.toSubmodule.subtype
  invariant g v hv := U.invariant g v.1 hv

/-- Push a `Subrep W.asRep` forward to a `Subrep V`. -/
def subrepPush {V : SmoothRep k G K} {W : Subrep V} (U : Subrep W.asRep) : Subrep V where
  toSubmodule := U.toSubmodule.map W.toSubmodule.subtype
  invariant g v hv := by
    rcases hv with ⟨u, hu, rfl⟩
    exact ⟨W.asRep.act g u, U.invariant g u hu, rfl⟩

lemma asRep_fixedSubspace_eq_bot {V : SmoothRep k G K} {W : Subrep V} :
    W.asRep.fixedSubspace = ⊥ ↔ W.fixedSubspace = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro v hv
    have hv' : (⟨v, hv.1⟩ : W.toSubmodule) ∈ W.asRep.fixedSubspace :=
      fun g hg => Subtype.ext (hv.2 g hg)
    rw [h] at hv'
    exact congrArg Subtype.val hv'
  · intro h
    rw [eq_bot_iff]
    intro v hv
    have hv' : v.1 ∈ W.fixedSubspace := ⟨v.2, fun g hg => congrArg Subtype.val (hv g hg)⟩
    rw [h] at hv'
    exact Subtype.ext hv'

lemma asRep_kGenerated_top {V : SmoothRep k G K} {W : Subrep V}
    (h : AllSubquotientsKNonzero W.asRep) : W.kGeneratedSubrep = W := by
  have hGen := (part1_iff_kGenerated W.asRep).mp h
  let Wtop : Subrep W.asRep := ⟨⊤, fun _ _ _ => trivial⟩
  have heq := hGen Wtop
  apply subrep_ext
  refine le_antisymm (kGeneratedSubrep_le W) ?_
  intro v hv
  have hvtop : (⟨v, hv⟩ : W.asRep.Carrier) ∈ Wtop.kGeneratedSubrep.toSubmodule := by
    rw [heq]; trivial
  refine Submodule.span_induction
    (p := fun (x : W.asRep.Carrier) _ => x.1 ∈ W.kGeneratedSubrep.toSubmodule)
    ?_ ?_ ?_ ?_ hvtop
  · rintro _ ⟨g, u, hu, rfl⟩
    exact Submodule.subset_span ⟨g, u.1, ⟨u.2, fun h' hh' => congrArg Subtype.val (hu.2 h' hh')⟩, rfl⟩
  · exact Submodule.zero_mem _
  · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; exact Submodule.smul_mem _ c hx

theorem part2_uniqueness (V : SmoothRep k G K) (V₁ V₂ : Subrep V)
    (hS : IsSplitting V V₁ V₂) :
    V₁ = V.kGeneratedSubrep ∧
    (∀ W : Subrep V, W.fixedSubspace = ⊥ → W.toSubmodule ≤ V₂.toSubmodule) ∧
    (∀ V₁' V₂' : Subrep V, IsSplitting V V₁' V₂' → V₁' = V₁ ∧ V₂' = V₂) := by
  rcases hS with ⟨hCompl, h1, h2⟩
  have hV₂fix : V₂.fixedSubspace = ⊥ :=
    asRep_fixedSubspace_eq_bot.mp ((part1_iff_fixedZero V₂.asRep).mp h2)
  have hV₁gen : V₁.kGeneratedSubrep = V₁ := asRep_kGenerated_top h1
  have hfix_le : V.fixedSubspace ≤ V₁.toSubmodule := by
    intro v hv
    have hmem : v ∈ V₁.toSubmodule ⊔ V₂.toSubmodule := by
      rw [hCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    have hv₁fix : avgK V v₁ ∈ V₁.toSubmodule := avgK_mem_subrep V V₁ hv₁
    have hv₂fix : avgK V v₂ ∈ V₂.fixedSubspace := ⟨avgK_mem_subrep V V₂ hv₂, avgK_mem_fixed V v₂⟩
    rw [hV₂fix] at hv₂fix
    have h20 : avgK V v₂ = 0 := hv₂fix
    have hsum : v₁ + v₂ = avgK V v₁ := by
      have := avgK_eq_self V hv
      rw [avgK_add, h20, add_zero] at this
      exact this.symm
    rw [hsum]
    exact hv₁fix
  have hV₁eq : V₁ = V.kGeneratedSubrep := by
    apply subrep_ext
    refine le_antisymm ?_ ?_
    · rw [← hV₁gen]
      refine Submodule.span_mono ?_
      rintro _ ⟨g, v, hv, rfl⟩
      exact ⟨g, v, hv.2, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, v, hv, rfl⟩
      exact V₁.invariant g v (hfix_le hv)
  have hmax : ∀ W : Subrep V, W.fixedSubspace = ⊥ → W.toSubmodule ≤ V₂.toSubmodule := by
    intro W hWfix
    -- Project W → V₁ along V = V₁ ⊕ V₂; its image is a subrep of V₁ with zero K-fixed vectors
    let Im : Subrep V := {
      toSubmodule := {
        carrier := { v₁ ∈ V₁.toSubmodule | ∃ v₂ ∈ V₂.toSubmodule, v₁ + v₂ ∈ W.toSubmodule }
        zero_mem' := ⟨V₁.toSubmodule.zero_mem, 0, V₂.toSubmodule.zero_mem, by simp⟩
        add_mem' := fun {a b} ⟨ha1, a2, ha2, haW⟩ ⟨hb1, b2, hb2, hbW⟩ =>
          ⟨V₁.toSubmodule.add_mem ha1 hb1, a2 + b2, V₂.toSubmodule.add_mem ha2 hb2, by
            have : (a + b) + (a2 + b2) = (a + a2) + (b + b2) := by abel
            rw [this]
            exact W.toSubmodule.add_mem haW hbW⟩
        smul_mem' := fun c {a} ⟨ha1, a2, ha2, haW⟩ =>
          ⟨V₁.toSubmodule.smul_mem c ha1, c • a2, V₂.toSubmodule.smul_mem c ha2, by
            rw [← smul_add]
            exact W.toSubmodule.smul_mem c haW⟩
      }
      invariant := fun g v₁ ⟨hv1, v₂, hv2, hvW⟩ =>
        ⟨V₁.invariant g v₁ hv1, V.act g v₂, V₂.invariant g v₂ hv2, by
          rw [← V.act_add]; exact W.invariant g _ hvW⟩
    }
    have hIm_le : Im.toSubmodule ≤ V₁.toSubmodule := fun _ h => h.1
    have hIm_fix : Im.fixedSubspace = ⊥ := by
      rw [eq_bot_iff]
      rintro v₁ ⟨⟨hv1, v₂, hv2, hvW⟩, hv1fix⟩
      have havgW : avgK V (v₁ + v₂) ∈ W.fixedSubspace :=
        ⟨avgK_mem_subrep V W hvW, avgK_mem_fixed V _⟩
      rw [hWfix] at havgW
      have havg2 : avgK V v₂ ∈ V₂.fixedSubspace :=
        ⟨avgK_mem_subrep V V₂ hv2, avgK_mem_fixed V v₂⟩
      rw [hV₂fix] at havg2
      have h1 : avgK V (v₁ + v₂) = 0 := havgW
      have h2' : avgK V v₂ = 0 := havg2
      rw [avgK_add, avgK_eq_self V hv1fix, h2', add_zero] at h1
      exact h1
    have hIm_bot : Im.toSubmodule = ⊥ := by
      have hGen := (part1_iff_kGenerated V₁.asRep).mp h1
      let Im' : Subrep V₁.asRep := subrepRestrict Im hIm_le
      have hIm'fix : Im'.fixedSubspace = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        have hx' : x.1 ∈ Im.fixedSubspace := ⟨hx.1, fun h hh => congrArg Subtype.val (hx.2 h hh)⟩
        rw [hIm_fix] at hx'
        exact Subtype.ext hx'
      have hIm'eq := hGen Im'
      rw [eq_bot_iff]
      intro v₁ hv₁
      have hv₁' : (⟨v₁, hIm_le hv₁⟩ : V₁.asRep.Carrier) ∈ Im'.kGeneratedSubrep.toSubmodule := by
        rw [hIm'eq]; exact hv₁
      have hspan_bot : Im'.kGeneratedSubrep.toSubmodule = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨g, u, hu, rfl⟩
          rw [hIm'fix] at hu
          have hu0 : u = 0 := hu
          rw [hu0, act_zero]
          exact Submodule.zero_mem _
        · exact Submodule.zero_mem _
        · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; exact Submodule.smul_mem _ c ha
      rw [hspan_bot] at hv₁'
      exact congrArg Subtype.val hv₁'
    intro w hw
    have hmem : w ∈ V₁.toSubmodule ⊔ V₂.toSubmodule := by
      rw [hCompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    have hv₁Im : v₁ ∈ Im.toSubmodule := ⟨hv₁, v₂, hv₂, hw⟩
    rw [hIm_bot] at hv₁Im
    have hv₁0 : v₁ = 0 := hv₁Im
    rw [hv₁0, zero_add]
    exact hv₂
  refine ⟨hV₁eq, hmax, ?_⟩
  intro V₁' V₂' hS'
  have hV₁'eq : V₁' = V.kGeneratedSubrep := by
    have hS'2 := hS'.2.2
    have hV₂'fix : V₂'.fixedSubspace = ⊥ :=
      asRep_fixedSubspace_eq_bot.mp ((part1_iff_fixedZero V₂'.asRep).mp hS'2)
    have hV₁'gen : V₁'.kGeneratedSubrep = V₁' := asRep_kGenerated_top hS'.2.1
    have hfix'_le : V.fixedSubspace ≤ V₁'.toSubmodule := by
      intro v hv
      have hmem : v ∈ V₁'.toSubmodule ⊔ V₂'.toSubmodule := by
        rw [hS'.1.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      have hv₂fix : avgK V v₂ ∈ V₂'.fixedSubspace := ⟨avgK_mem_subrep V V₂' hv₂, avgK_mem_fixed V v₂⟩
      rw [hV₂'fix] at hv₂fix
      have hv₂0 : avgK V v₂ = 0 := hv₂fix
      have hsum : v₁ + v₂ = avgK V v₁ := by
        have := avgK_eq_self V hv
        rw [avgK_add, hv₂0, add_zero] at this
        exact this.symm
      rw [hsum]
      exact avgK_mem_subrep V V₁' hv₁
    apply subrep_ext
    refine le_antisymm ?_ ?_
    · rw [← hV₁'gen]
      refine Submodule.span_mono ?_
      rintro _ ⟨g, v, hv, rfl⟩
      exact ⟨g, v, hv.2, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, v, hv, rfl⟩
      exact V₁'.invariant g v (hfix'_le hv)
  refine ⟨by rw [hV₁'eq, ← hV₁eq], ?_⟩
  have hV₂'fix : V₂'.fixedSubspace = ⊥ :=
    asRep_fixedSubspace_eq_bot.mp ((part1_iff_fixedZero V₂'.asRep).mp hS'.2.2)
  have hle : V₂'.toSubmodule ≤ V₂.toSubmodule := hmax V₂' hV₂'fix
  -- By symmetry, V₂ ≤ V₂' (since V₁' = V₁ and both are complements of V₁)
  apply subrep_ext
  refine le_antisymm hle ?_
  intro v hv
  have hmem : v ∈ V₁'.toSubmodule ⊔ V₂'.toSubmodule := by
    rw [hS'.1.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hmem with ⟨v₁, hv₁, v₂, hv₂, hsum⟩
  have hv₁' : v₁ ∈ V₁.toSubmodule := by rw [hV₁eq, ← hV₁'eq]; exact hv₁
  have hv₁_in_V₂ : v₁ ∈ V₂.toSubmodule := by
    have : v₁ = v - v₂ := by rw [← hsum]; abel
    rw [this]
    exact V₂.toSubmodule.sub_mem hv (hle hv₂)
  have hv₁0 : v₁ = 0 := by
    have : v₁ ∈ V₁.toSubmodule ⊓ V₂.toSubmodule := ⟨hv₁', hv₁_in_V₂⟩
    rw [hCompl.inf_eq_bot] at this
    exact this
  rw [← hsum, hv₁0, zero_add]
  exact hv₂

end Part2

/-! ### Part 3: Bernstein–Bushnell–Kutzko criterion -/

section Part3

variable {k G : Type} [Field k] [CharZero k] [Group G] {K : Subgroup G}

/-- A `G`-equivariant `k`-linear map between smooth representations. -/
structure RepHom (V W : SmoothRep k G K) where
  toLinearMap : V.Carrier →ₗ[k] W.Carrier
  map_act : ∀ g v, toLinearMap (V.act g v) = W.act g (toLinearMap v)

/-- Universal property of `c-Ind_K^G(1)`: any `K`-fixed vector `v ∈ V^K` induces a `G`-equivariant
map `c-Ind_K^G(1) → V` sending `δ_{1K} ↦ v`. -/
noncomputable def indEval (hHK : IsHeckePair K) (V : SmoothRep k G K)
    (v : V.Carrier) (hv : v ∈ V.fixedSubspace) :
    RepHom (compactInd k G K hHK) V where
  toLinearMap := Finsupp.linearCombination k (fun q : G ⧸ K =>
    Quotient.liftOn' q (fun g => V.act g v) (fun g₁ g₂ h => by
      rw [QuotientGroup.leftRel_apply] at h
      have h1 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      rw [h1, V.act_mul, hv _ h]))
  map_act g f := by
    change Finsupp.linearCombination k _ (f.mapDomain (leftMulCoset g)) =
      V.act g (Finsupp.linearCombination k _ f)
    induction f using Finsupp.induction_linear with
    | zero => simp [act_zero]
    | add f₁ f₂ ih₁ ih₂ =>
      rw [Finsupp.mapDomain_add, map_add, map_add, V.act_add, ih₁, ih₂]
    | single q c =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, V.act_smul]
      congr 1
      induction q using Quotient.inductionOn' with
      | h x =>
        change V.act (g * x) v = V.act g (V.act x v)
        exact V.act_mul g x v

lemma indEval_single_one (hHK : IsHeckePair K) (V : SmoothRep k G K)
    (v : V.Carrier) (hv : v ∈ V.fixedSubspace) :
    (indEval hHK V v hv).toLinearMap (Finsupp.single (QuotientGroup.mk 1) 1) = v := by
  change Finsupp.linearCombination k _ (Finsupp.single (QuotientGroup.mk 1) 1) = v
  rw [Finsupp.linearCombination_single, one_smul]
  exact V.act_one v

lemma compactInd_kGenerated (hHK : IsHeckePair K) :
    (compactInd k G K hHK).kGeneratedSubrep.toSubmodule = ⊤ := by
  rw [eq_top_iff]
  intro f _
  induction f using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f₁ f₂ ih₁ ih₂ => exact Submodule.add_mem _ (ih₁ trivial) (ih₂ trivial)
  | single q c =>
    have h1 : Finsupp.single (QuotientGroup.mk (s := K) (1 : G)) (1 : k) ∈
        (compactInd k G K hHK).fixedSubspace := by
      intro h hh
      change (Finsupp.single _ (1 : k)).mapDomain (leftMulCoset h) = _
      rw [Finsupp.mapDomain_single]
      congr 1
      change QuotientGroup.mk (h * 1) = QuotientGroup.mk (1 : G)
      rw [mul_one]
      exact QuotientGroup.eq.mpr (by simpa using K.inv_mem hh)
    induction q using Quotient.inductionOn' with
    | h g =>
      have hact : (compactInd k G K hHK).act g
          (Finsupp.single (QuotientGroup.mk (s := K) (1 : G)) (1 : k)) =
          Finsupp.single (QuotientGroup.mk g) 1 := by
        change (Finsupp.single _ (1 : k)).mapDomain (leftMulCoset g) = _
        rw [Finsupp.mapDomain_single]
        congr 1
        change QuotientGroup.mk (g * 1) = QuotientGroup.mk g
        rw [mul_one]
      have hmem : Finsupp.single (QuotientGroup.mk g) (1 : k) ∈
          (compactInd k G K hHK).kGeneratedSubrep.toSubmodule :=
        Submodule.subset_span ⟨g, _, h1, hact⟩
      have hsc : Finsupp.single (QuotientGroup.mk (s := K) g) c =
          c • Finsupp.single (QuotientGroup.mk (s := K) g) (1 : k) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsc]
      exact Submodule.smul_mem _ c hmem

/-- `AllSubquotientsKNonzero` passes to quotients (surjective `RepHom`). -/
lemma allSubquotientsKNonzero_of_surjective {V W : SmoothRep k G K}
    (φ : RepHom V W) (hsurj : Function.Surjective φ.toLinearMap)
    (hV : AllSubquotientsKNonzero V) : AllSubquotientsKNonzero W := by
  intro W₁ W₂ hlt
  let U₁ : Subrep V := {
    toSubmodule := W₁.toSubmodule.comap φ.toLinearMap
    invariant := fun g v hv => by
      change φ.toLinearMap (V.act g v) ∈ W₁.toSubmodule
      rw [φ.map_act]
      exact W₁.invariant g _ hv
  }
  let U₂ : Subrep V := {
    toSubmodule := W₂.toSubmodule.comap φ.toLinearMap
    invariant := fun g v hv => by
      change φ.toLinearMap (V.act g v) ∈ W₂.toSubmodule
      rw [φ.map_act]
      exact W₂.invariant g _ hv
  }
  have hUlt : U₂.toSubmodule < U₁.toSubmodule := by
    refine lt_of_le_of_ne (Submodule.comap_mono hlt.le) ?_
    intro heq
    rcases Set.not_subset.mp (not_le_of_gt hlt) with ⟨w, hw1, hw2⟩
    rcases hsurj w with ⟨v, rfl⟩
    have hv1 : v ∈ U₁.toSubmodule := hw1
    rw [← heq] at hv1
    exact hw2 hv1
  rcases hV U₁ U₂ hUlt with ⟨v, hv1, hv2, hdiff⟩
  refine ⟨φ.toLinearMap v, hv1, hv2, ?_⟩
  intro h hh
  have hd := hdiff h hh
  change φ.toLinearMap (V.act h v - v) ∈ W₂.toSubmodule at hd
  rw [map_sub, φ.map_act] at hd
  exact hd

/-- `AllSubquotientsKNonzero` is closed under finite direct products (hence finite direct sums). -/
abbrev repProd (V W : SmoothRep k G K) : SmoothRep k G K where
  Carrier := V.Carrier × W.Carrier
  addCommGroup := inferInstance
  module := inferInstance
  act g p := (V.act g p.1, W.act g p.2)
  act_one p := Prod.ext (V.act_one p.1) (W.act_one p.2)
  act_mul g h p := Prod.ext (V.act_mul g h p.1) (W.act_mul g h p.2)
  act_add g p q := Prod.ext (V.act_add g p.1 q.1) (W.act_add g p.2 q.2)
  act_smul g c p := Prod.ext (V.act_smul g c p.1) (W.act_smul g c p.2)
  smooth p := by
    refine ((V.smooth p.1).prod (W.smooth p.2)).subset ?_
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨⟨h, hh, rfl⟩, ⟨h, hh, rfl⟩⟩

lemma allSubquotientsKNonzero_prod {V W : SmoothRep k G K}
    (hV : AllSubquotientsKNonzero V) (hW : AllSubquotientsKNonzero W) :
    AllSubquotientsKNonzero (repProd V W) := by
  intro U₁ U₂ hlt
  -- Consider projections onto W; if U₂.snd < U₁.snd, lift from W, else U₁ ∩ (V × 0) > U₂ ∩ (V × 0)
  let π₂ : (V.Carrier × W.Carrier) →ₗ[k] W.Carrier := LinearMap.snd k V.Carrier W.Carrier
  let P₁ : Subrep W := {
    toSubmodule := U₁.toSubmodule.map π₂
    invariant := fun g w hw => by
      rcases hw with ⟨p, hp, rfl⟩
      exact ⟨(repProd V W).act g p, U₁.invariant g p hp, rfl⟩
  }
  let P₂ : Subrep W := {
    toSubmodule := U₂.toSubmodule.map π₂
    invariant := fun g w hw => by
      rcases hw with ⟨p, hp, rfl⟩
      exact ⟨(repProd V W).act g p, U₂.invariant g p hp, rfl⟩
  }
  by_cases hP : P₂.toSubmodule < P₁.toSubmodule
  · rcases hW P₁ P₂ hP with ⟨w, ⟨p, hp1, rfl⟩, hw2, hdiff⟩
    -- Lift via averaging? Even better: take U₁' = U₁ ∩ (V × P₂) ? No, just check p!
    -- Wait: if w = p.2 ∈ P₁ \ P₂ with h·w - w ∈ P₂, then avgK W w ∈ P₁^K \ P₂,
    -- and (avgK (repProd V W) p).2 = avgK W p.2? Let's check!
    -- Even simpler: avgK (repProd V W) p ∈ U₁^K, and its snd component is in P₁ \ P₂!
    -- Wait: is (avgK (repProd V W) p).2 = avgK W p.2?
    -- YES! By avgU_eq_coset_avg with a common stabilizer U₀ of p!
    let Up : Subgroup G := {
      carrier := { h ∈ K | (repProd V W).act h p = p }
      mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, by rw [(repProd V W).act_mul, hb.2, ha.2]⟩
      one_mem' := ⟨K.one_mem, (repProd V W).act_one p⟩
      inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1, by
        have := congrArg ((repProd V W).act a⁻¹) ha.2
        rw [← (repProd V W).act_mul, inv_mul_cancel, (repProd V W).act_one] at this
        exact this.symm⟩
    }
    have h1 : HasFiniteIndex K Up := stabilizer_hasFiniteIndex (repProd V W) K le_rfl p
    rcases exists_coset_reps h1 with ⟨S, hSK, hScover⟩
    have hp_stab : ∀ u ∈ Up, (repProd V W).act u p = p := fun u hu => hu.2
    have hp2_stab : ∀ u ∈ Up, W.act u p.2 = p.2 := fun u hu => congrArg Prod.snd (hu.2)
    have havg_eq : (avgK (repProd V W) p).2 = avgK W p.2 := by
      unfold avgK
      rw [avgU_eq_coset_avg (repProd V W) K Up le_rfl h1.1 S hSK hScover p hp_stab,
          avgU_eq_coset_avg W K Up le_rfl h1.1 S hSK hScover p.2 hp2_stab]
      simp [Prod.snd_sum]
    have havg1 : avgK (repProd V W) p ∈ U₁.toSubmodule := avgK_mem_subrep (repProd V W) U₁ hp1
    have havg_fix : avgK (repProd V W) p ∈ (repProd V W).fixedSubspace :=
      avgK_mem_fixed (repProd V W) p
    have havg_not2 : avgK (repProd V W) p ∉ U₂.toSubmodule := by
      intro hmem2
      have h2mem : (avgK (repProd V W) p).2 ∈ P₂.toSubmodule := ⟨_, hmem2, rfl⟩
      rw [havg_eq] at h2mem
      have hsub := avgK_sub_mem W P₂.toSubmodule p.2 hdiff
      have hp2mem : p.2 ∈ P₂.toSubmodule := by
        have : p.2 = avgK W p.2 - (avgK W p.2 - p.2) := by abel
        rw [this]
        exact P₂.toSubmodule.sub_mem h2mem hsub
      exact hw2 hp2mem
    refine ⟨avgK (repProd V W) p, havg1, havg_not2, ?_⟩
    intro h hh
    rw [havg_fix h hh, sub_self]
    exact U₂.toSubmodule.zero_mem
  · -- P₁ = P₂, so U₁ ∩ (V × 0) > U₂ ∩ (V × 0)
    have hPeq : P₁.toSubmodule = P₂.toSubmodule := by
      by_contra hne
      exact hP (lt_of_le_of_ne (Submodule.map_mono hlt.le) (Ne.symm hne))
    let ι₁ : V.Carrier →ₗ[k] (V.Carrier × W.Carrier) := LinearMap.inl k V.Carrier W.Carrier
    let K₁ : Subrep V := {
      toSubmodule := U₁.toSubmodule.comap ι₁
      invariant := fun g v hv => by
        change (V.act g v, (0 : W.Carrier)) ∈ U₁.toSubmodule
        have h0 : (V.act g v, (0 : W.Carrier)) = (repProd V W).act g (v, 0) :=
          Prod.ext rfl (act_zero W g).symm
        rw [h0]
        exact U₁.invariant g (v, 0) hv
    }
    let K₂ : Subrep V := {
      toSubmodule := U₂.toSubmodule.comap ι₁
      invariant := fun g v hv => by
        change (V.act g v, (0 : W.Carrier)) ∈ U₂.toSubmodule
        have h0 : (V.act g v, (0 : W.Carrier)) = (repProd V W).act g (v, 0) :=
          Prod.ext rfl (act_zero W g).symm
        rw [h0]
        exact U₂.invariant g (v, 0) hv
    }
    have hKlt : K₂.toSubmodule < K₁.toSubmodule := by
      refine lt_of_le_of_ne (Submodule.comap_mono hlt.le) ?_
      intro heq
      rcases Set.not_subset.mp (not_le_of_gt hlt) with ⟨p, hp1, hp2⟩
      have hp2_in : p.2 ∈ P₂.toSubmodule := by
        rw [← hPeq]; exact ⟨p, hp1, rfl⟩
      rcases hp2_in with ⟨q, hq2, hqp⟩
      have hdiff1 : p - (q : (repProd V W).Carrier) ∈ U₁.toSubmodule :=
        U₁.toSubmodule.sub_mem hp1 (hlt.le hq2)
      have hdiff_snd : (p - (q : (repProd V W).Carrier)).2 = 0 := sub_eq_zero.mpr hqp.symm
      have hmemK1 : p.1 - q.1 ∈ K₁.toSubmodule := by
        change (p.1 - q.1, (0 : W.Carrier)) ∈ U₁.toSubmodule
        have : (p.1 - q.1, (0 : W.Carrier)) = p - (q : (repProd V W).Carrier) :=
          Prod.ext rfl hdiff_snd.symm
        rw [this]; exact hdiff1
      rw [← heq] at hmemK1
      have hdiff2 : p - (q : (repProd V W).Carrier) ∈ U₂.toSubmodule := by
        have : p - (q : (repProd V W).Carrier) = (p.1 - q.1, (0 : W.Carrier)) :=
          Prod.ext rfl hdiff_snd
        rw [this]; exact hmemK1
      have : p = (p - (q : (repProd V W).Carrier)) + (q : (repProd V W).Carrier) := by abel
      rw [this] at hp2
      exact hp2 (U₂.toSubmodule.add_mem hdiff2 hq2)
    rcases hV K₁ K₂ hKlt with ⟨v, hv1, hv2, hdiff⟩
    refine ⟨((v, 0) : (repProd V W).Carrier), hv1, hv2, ?_⟩
    intro h hh
    have hd := hdiff h hh
    change (V.act h v - v, (0 : W.Carrier)) ∈ U₂.toSubmodule at hd
    have : (repProd V W).act h ((v, 0) : (repProd V W).Carrier) - ((v, 0) : (repProd V W).Carrier) =
        ((V.act h v - v, (0 : W.Carrier)) : (repProd V W).Carrier) := by
      ext
      · rfl
      · change W.act h 0 - 0 = 0
        rw [act_zero, sub_zero]
    rw [this]
    exact hd

lemma allSubrepsKGenerated_of_kGenerated (hHK : IsHeckePair K)
    (hInd : AllSubrepsKGenerated (compactInd k G K hHK))
    (V : SmoothRep k G K) (hVgen : V.kGeneratedSubrep.toSubmodule = ⊤) :
    AllSubrepsKGenerated V := by
  intro W
  apply subrep_ext
  refine le_antisymm (kGeneratedSubrep_le W) ?_
  intro w hwW
  -- Since V is K-generated, w is a finite sum of g_i • v_i with v_i ∈ V^K
  have hwV : w ∈ V.kGeneratedSubrep.toSubmodule := by rw [hVgen]; trivial
  -- Find a finite list of K-fixed vectors whose generated subrep contains w
  have hex : ∃ (n : ℕ) (vs : Fin n → V.Carrier),
      (∀ i, vs i ∈ V.fixedSubspace) ∧
      w ∈ Submodule.span k { x : V.Carrier | ∃ (g : G) (i : Fin n), V.act g (vs i) = x } := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hwV
    · rintro _ ⟨g, v, hv, rfl⟩
      exact ⟨1, fun _ => v, fun _ => hv, Submodule.subset_span ⟨g, 0, rfl⟩⟩
    · exact ⟨0, Fin.elim0, fun i => i.elim0, Submodule.zero_mem _⟩
    · rintro x y _ _ ⟨n₁, vs₁, hvs₁, hx⟩ ⟨n₂, vs₂, hvs₂, hy⟩
      refine ⟨n₁ + n₂, Fin.append vs₁ vs₂, ?_, ?_⟩
      · intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa using hvs₁ j
        · simpa using hvs₂ j
      · refine Submodule.add_mem _ ?_ ?_
        · refine Submodule.span_mono ?_ hx
          rintro _ ⟨g, i, rfl⟩
          exact ⟨g, Fin.castAdd n₂ i, by simp⟩
        · refine Submodule.span_mono ?_ hy
          rintro _ ⟨g, j, rfl⟩
          exact ⟨g, Fin.natAdd n₁ j, by simp⟩
    · rintro c x _ ⟨n, vs, hvs, hx⟩
      exact ⟨n, vs, hvs, Submodule.smul_mem _ c hx⟩
  rcases hex with ⟨n, vs, hvs, hwin⟩
  -- Build a RepHom from n-fold product of compactInd to V whose image contains w
  have hInd_nz : AllSubquotientsKNonzero (compactInd k G K hHK) :=
    (part1_iff_kGenerated _).mpr hInd
  -- Induct on n to build a RepHom from a rep P with AllSubquotientsKNonzero P to V
  -- whose image contains the span of G·vs
  have hbuild : ∀ (m : ℕ) (us : Fin m → V.Carrier), (∀ i, us i ∈ V.fixedSubspace) →
      ∃ (P : SmoothRep k G K) (φ : RepHom P V),
        AllSubquotientsKNonzero P ∧
        Submodule.span k { x : V.Carrier | ∃ (g : G) (i : Fin m), V.act g (us i) = x } ≤
          LinearMap.range φ.toLinearMap := by
    intro m
    induction m with
    | zero =>
      intro us _
      let P0 : SmoothRep k G K := {
        Carrier := PUnit
        addCommGroup := inferInstance
        module := inferInstance
        act := fun _ _ => PUnit.unit
        act_one := fun _ => rfl
        act_mul := fun _ _ _ => rfl
        act_add := fun _ _ _ => rfl
        act_smul := fun _ _ _ => rfl
        smooth := fun _ => Set.toFinite _
      }
      refine ⟨P0, ⟨0, fun _ _ => (act_zero V _).symm⟩, ?_, ?_⟩
      · intro W₁ W₂ hlt
        exfalso
        rcases Set.not_subset.mp (not_le_of_gt hlt) with ⟨x, _, hx2⟩
        exact hx2 (W₂.toSubmodule.zero_mem)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨_, i, _⟩
        exact i.elim0
    | succ m ih =>
      intro us hus
      rcases ih (fun i => us i.succ) (fun i => hus i.succ) with ⟨P, φ, hP, hspan⟩
      let φ₀ := indEval hHK V (us 0) (hus 0)
      let ψ : RepHom (repProd (compactInd k G K hHK) P) V := {
        toLinearMap := φ₀.toLinearMap.coprod φ.toLinearMap
        map_act := fun g p => by
          change φ₀.toLinearMap ((compactInd k G K hHK).act g p.1) +
              φ.toLinearMap (P.act g p.2) =
            V.act g (φ₀.toLinearMap p.1 + φ.toLinearMap p.2)
          rw [φ₀.map_act, φ.map_act, V.act_add]
      }
      refine ⟨repProd (compactInd k G K hHK) P, ψ, allSubquotientsKNonzero_prod hInd_nz hP, ?_⟩
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, i, rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · let e₁ : (compactInd k G K hHK).Carrier := Finsupp.single (QuotientGroup.mk 1) 1
        refine ⟨((compactInd k G K hHK).act g e₁, 0), ?_⟩
        change φ₀.toLinearMap ((compactInd k G K hHK).act g e₁) + φ.toLinearMap 0 = V.act g (us 0)
        rw [φ₀.map_act, indEval_single_one, map_zero, add_zero]
      · have hmem : V.act g (us j.succ) ∈ LinearMap.range φ.toLinearMap :=
          hspan (Submodule.subset_span ⟨g, j, rfl⟩)
        rcases hmem with ⟨p, hp⟩
        refine ⟨(0, p), ?_⟩
        change φ₀.toLinearMap 0 + φ.toLinearMap p = V.act g (us j.succ)
        rw [map_zero, zero_add, hp]
  rcases hbuild n vs hvs with ⟨P, φ, hP, hspan⟩
  let ImV : Subrep V := {
    toSubmodule := LinearMap.range φ.toLinearMap
    invariant := fun g _ ⟨p, hp⟩ => ⟨P.act g p, by rw [φ.map_act, hp]⟩
  }
  let φ' : RepHom P ImV.asRep := {
    toLinearMap := {
      toFun := fun p => ⟨φ.toLinearMap p, p, rfl⟩
      map_add' := fun a b => Subtype.ext (map_add φ.toLinearMap a b)
      map_smul' := fun c a => Subtype.ext (map_smul φ.toLinearMap c a)
    }
    map_act := fun g p => Subtype.ext (φ.map_act g p)
  }
  have hIm_nz : AllSubquotientsKNonzero ImV.asRep :=
    allSubquotientsKNonzero_of_surjective φ' (fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩) hP
  have hIm_gen : AllSubrepsKGenerated ImV.asRep := (part1_iff_kGenerated _).mp hIm_nz
  let W' : Subrep ImV.asRep := {
    toSubmodule := W.toSubmodule.comap ImV.toSubmodule.subtype
    invariant := fun g x hx => W.invariant g x.1 hx
  }
  have hW'eq : W'.kGeneratedSubrep = W' := hIm_gen W'
  have hwIm : w ∈ ImV.toSubmodule := hspan hwin
  have hwW' : (⟨w, hwIm⟩ : ImV.asRep.Carrier) ∈ W'.kGeneratedSubrep.toSubmodule := by
    rw [hW'eq]; exact hwW
  refine Submodule.span_induction
    (p := fun (x : ImV.asRep.Carrier) _ => x.1 ∈ W.kGeneratedSubrep.toSubmodule)
    ?_ ?_ ?_ ?_ hwW'
  · rintro _ ⟨g, u, hu, rfl⟩
    exact Submodule.subset_span ⟨g, u.1, ⟨hu.1, fun h hh => congrArg Subtype.val (hu.2 h hh)⟩, rfl⟩
  · exact Submodule.zero_mem _
  · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; exact Submodule.smul_mem _ c hx

/-- From `IsHeckePair K`, for any `g : G`, `K ∩ g K g⁻¹` has finite index in `K`. -/
lemma hecke_conj_finiteIndex (hHK : IsHeckePair K) (g : G) :
    HasFiniteIndex K {
      carrier := { h ∈ K | g⁻¹ * h * g ∈ K }
      mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, by
        have : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by group
        rw [this]; exact K.mul_mem ha.2 hb.2⟩
      one_mem' := ⟨K.one_mem, by simp [K.one_mem]⟩
      inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1, by
        have : g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ := by group
        rw [this]; exact K.inv_mem ha.2⟩
    } := by
  classical
  refine ⟨fun h hh => hh.1, ?_⟩
  let O := (hHK g).toFinset
  have hpick : ∀ q : O, ∃ h ∈ K, QuotientGroup.mk (h * g) = q.1 := by
    intro q
    exact (hHK g).mem_toFinset.mp q.2
  let f : O → G := fun q => Classical.choose (hpick q)
  have hfK : ∀ q : O, f q ∈ K := fun q => (Classical.choose_spec (hpick q)).1
  have hfQ : ∀ q : O, QuotientGroup.mk (f q * g) = q.1 := fun q => (Classical.choose_spec (hpick q)).2
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨q, _, rfl⟩
    exact hfK q
  · intro h hh
    have hq : QuotientGroup.mk (h * g) ∈ O := (Set.Finite.mem_toFinset _).mpr ⟨h, hh, rfl⟩
    refine ⟨f ⟨_, hq⟩, Finset.mem_image_of_mem f (Finset.mem_univ _), ?_⟩
    refine ⟨K.mul_mem (K.inv_mem (hfK _)) hh, ?_⟩
    have hEq : QuotientGroup.mk (s := K) (f ⟨_, hq⟩ * g) = QuotientGroup.mk (h * g) := hfQ ⟨_, hq⟩
    have hrel := QuotientGroup.eq.mp hEq
    have : g⁻¹ * ((f ⟨_, hq⟩)⁻¹ * h) * g = (f ⟨_, hq⟩ * g)⁻¹ * (h * g) := by group
    rw [this]
    exact hrel

/-- If `U ≤ K` has finite index in `K`, then `K ∩ g U g⁻¹` has finite index in `K`. -/
lemma hecke_conj_sub_finiteIndex (hHK : IsHeckePair K) (g : G) {U : Subgroup G}
    (hU : HasFiniteIndex K U) :
    HasFiniteIndex K {
      carrier := { h ∈ K | g⁻¹ * h * g ∈ U }
      mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, by
        have : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by group
        rw [this]; exact U.mul_mem ha.2 hb.2⟩
      one_mem' := ⟨K.one_mem, by simp [U.one_mem]⟩
      inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1, by
        have : g⁻¹ * a⁻¹ * g = (g⁻¹ * a * g)⁻¹ := by group
        rw [this]; exact U.inv_mem ha.2⟩
    } := by
  classical
  rcases hecke_conj_finiteIndex hHK g with ⟨_, S1, hS1K, hS1⟩
  rcases hU with ⟨hUK, S2, hS2K, hS2⟩
  refine ⟨fun h hh => hh.1, ?_⟩
  let P := S1 ×ˢ S2
  let pick : G × G → G := fun p =>
    if h : ∃ x ∈ K, p.1⁻¹ * x ∈ { h ∈ K | g⁻¹ * h * g ∈ K } ∧
        p.2⁻¹ * (g⁻¹ * (p.1⁻¹ * x) * g) ∈ U
    then Classical.choose h else 1
  refine ⟨P.image pick, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
    dsimp only [pick]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact K.one_mem
  · intro h hh
    rcases hS1 h hh with ⟨s1, hs1, h1'⟩
    rcases hS2 (g⁻¹ * (s1⁻¹ * h) * g) h1'.2 with ⟨s2, hs2, h2'⟩
    have hex : ∃ x ∈ K, s1⁻¹ * x ∈ { h ∈ K | g⁻¹ * h * g ∈ K } ∧
        s2⁻¹ * (g⁻¹ * (s1⁻¹ * x) * g) ∈ U := ⟨h, hh, h1', h2'⟩
    refine ⟨pick (s1, s2), Finset.mem_image_of_mem pick (Finset.mem_product.mpr ⟨hs1, hs2⟩), ?_⟩
    have hspec : pick (s1, s2) ∈ K ∧
        s1⁻¹ * pick (s1, s2) ∈ { h ∈ K | g⁻¹ * h * g ∈ K } ∧
        s2⁻¹ * (g⁻¹ * (s1⁻¹ * pick (s1, s2)) * g) ∈ U := by
      dsimp only [pick]; rw [dif_pos hex]; exact Classical.choose_spec hex
    refine ⟨K.mul_mem (K.inv_mem hspec.1) hh, ?_⟩
    have : g⁻¹ * ((pick (s1, s2))⁻¹ * h) * g =
        (s2⁻¹ * (g⁻¹ * (s1⁻¹ * pick (s1, s2)) * g))⁻¹ * (s2⁻¹ * (g⁻¹ * (s1⁻¹ * h) * g)) := by
      group
    rw [this]
    exact U.mul_mem (U.inv_mem hspec.2.2) h2'

/-- The underlying submodule of smooth linear functionals on `V`. -/
def smoothDualSubmodule (V : SmoothRep k G K) : Submodule k (Module.Dual k V.Carrier) where
  carrier := { φ : Module.Dual k V.Carrier |
    ∃ U : Subgroup G, HasFiniteIndex K U ∧ ∀ h ∈ U, ∀ v, φ (V.act h⁻¹ v) = φ v }
  zero_mem' := ⟨K, ⟨le_rfl, {1}, by simp [K.one_mem], fun h hh => ⟨1, by simp, by simpa using hh⟩⟩,
    fun _ _ _ => rfl⟩
  add_mem' := fun {φ₁ φ₂} ⟨U₁, hU₁, h1⟩ ⟨U₂, hU₂, h2⟩ =>
    ⟨U₁ ⊓ U₂, hasFiniteIndex_inf hU₁ hU₂, fun h hh v => by
      simp [h1 h hh.1 v, h2 h hh.2 v]⟩
  smul_mem' := fun c {φ} ⟨U, hU, h1⟩ =>
    ⟨U, hU, fun h hh v => by simp [h1 h hh v]⟩

/-- Action of `G` on `smoothDualSubmodule V`. -/
def smoothDualAct (hHK : IsHeckePair K) (V : SmoothRep k G K) (g : G)
    (φ : smoothDualSubmodule V) : smoothDualSubmodule V :=
  ⟨{
    toFun := fun v => φ.1 (V.act g⁻¹ v)
    map_add' := fun v w => by rw [V.act_add, map_add]
    map_smul' := fun c v => by rw [V.act_smul, map_smul]; rfl
  }, by
    rcases φ.2 with ⟨U, hU, hφ⟩
    refine ⟨_, hecke_conj_sub_finiteIndex hHK g hU, ?_⟩
    intro h hh v
    change φ.1 (V.act g⁻¹ (V.act h⁻¹ v)) = φ.1 (V.act g⁻¹ v)
    have hinv : (g⁻¹ * h * g)⁻¹ = g⁻¹ * h⁻¹ * g := by group
    have h1 := hφ (g⁻¹ * h * g) hh.2 (V.act g⁻¹ v)
    rw [hinv, ← V.act_mul] at h1
    have h2 : g⁻¹ * h⁻¹ * g * g⁻¹ = g⁻¹ * h⁻¹ := by group
    rw [h2, V.act_mul] at h1
    exact h1⟩

/-- The smooth contragredient (dual) representation `Ṽ` of `V`. -/
noncomputable def smoothDual (hHK : IsHeckePair K) (V : SmoothRep k G K) : SmoothRep k G K where
  Carrier := smoothDualSubmodule V
  addCommGroup := inferInstance
  module := inferInstance
  act g φ := smoothDualAct hHK V g φ
  act_one φ := by
    refine Subtype.ext (LinearMap.ext fun v => ?_)
    change φ.1 (V.act (1 : G)⁻¹ v) = φ.1 v
    simp [V.act_one]
  act_mul g h φ := by
    refine Subtype.ext (LinearMap.ext fun v => ?_)
    change φ.1 (V.act (g * h)⁻¹ v) = φ.1 (V.act h⁻¹ (V.act g⁻¹ v))
    rw [mul_inv_rev, V.act_mul]
  act_add g φ₁ φ₂ := by refine Subtype.ext (LinearMap.ext fun v => rfl)
  act_smul g c φ := by refine Subtype.ext (LinearMap.ext fun v => rfl)
  smooth φ := by
    rcases φ.2 with ⟨U, hU, hφ⟩
    rcases hU with ⟨hUK, S, hSK, hS⟩
    refine (S.finite_toSet.image (fun s => smoothDualAct hHK V s φ)).subset ?_
    rintro _ ⟨h, hh, rfl⟩
    rcases hS h hh with ⟨s, hsS, hsh⟩
    refine ⟨s, hsS, ?_⟩
    refine Subtype.ext (LinearMap.ext fun v => ?_)
    change φ.1 (V.act s⁻¹ v) = φ.1 (V.act h⁻¹ v)
    have h1 := hφ (s⁻¹ * h) hsh (V.act s⁻¹ v)
    rw [mul_inv_rev, inv_inv, ← V.act_mul, mul_inv_cancel_right] at h1
    exact h1.symm

lemma admissible_splitting (hHK : IsHeckePair K)
    (hInd : AllSubrepsKGenerated (compactInd k G K hHK))
    (V : SmoothRep k G K) (hAdm : IsAdmissible V) :
    ∃ V₁ V₂, IsSplitting V V₁ V₂ := by
  let V₁ : Subrep V := V.kGeneratedSubrep
  let V₂ : Subrep V := {
    toSubmodule := {
      carrier := { v : V.Carrier | ∀ g : G, avgK V (V.act g v) = 0 }
      zero_mem' := fun g => by rw [act_zero, avgK_eq_self V (V.fixedSubspace.zero_mem)]
      add_mem' := fun {x y} hx hy g => by rw [V.act_add, avgK_add, hx g, hy g, add_zero]
      smul_mem' := fun c {x} hx g => by rw [V.act_smul, avgK_smul, hx g, smul_zero]
    }
    invariant := fun g v hv g' => by rw [← V.act_mul]; exact hv (g' * g)
  }
  have hV₁_gen : V₁.asRep.kGeneratedSubrep.toSubmodule = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨v, hv⟩ _
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨g, u, hu, rfl⟩
      have hu1 : u ∈ V₁.toSubmodule := Submodule.subset_span ⟨1, u, hu, V.act_one u⟩
      exact Submodule.subset_span ⟨g, ⟨u, hu1⟩, fun h hh => Subtype.ext (hu h hh), rfl⟩
    · exact Submodule.zero_mem _
    · intro x y hx hy hx' hy'; exact Submodule.add_mem _ hx' hy'
    · intro c x hx hx'; exact Submodule.smul_mem _ c hx'
  have hV₁_all : AllSubrepsKGenerated V₁.asRep :=
    allSubrepsKGenerated_of_kGenerated hHK hInd V₁.asRep hV₁_gen
  have hV₁_nz : AllSubquotientsKNonzero V₁.asRep := (part1_iff_kGenerated _).mpr hV₁_all
  have hV₂_fix : V₂.fixedSubspace = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv2, hvfix⟩
    have h1 := hv2 1
    rw [V.act_one, avgK_eq_self V hvfix] at h1
    exact h1
  have hV₂_zero : AllSubquotientsKZero V₂.asRep :=
    (part1_iff_fixedZero V₂.asRep).mpr (asRep_fixedSubspace_eq_bot.mpr hV₂_fix)
  -- Disjointness: V₁ ⊓ V₂ = ⊥
  have hinf : V₁.toSubmodule ⊓ V₂.toSubmodule = ⊥ := by
    let I : Subrep V₁.asRep := {
      toSubmodule := V₂.toSubmodule.comap V₁.toSubmodule.subtype
      invariant := fun g x hx => V₂.invariant g x.1 hx
    }
    have hIfix : I.fixedSubspace = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hx' : x.1 ∈ V₂.fixedSubspace := ⟨hx.1, fun h hh => congrArg Subtype.val (hx.2 h hh)⟩
      rw [hV₂_fix] at hx'
      exact Subtype.ext hx'
    have hIeq := hV₁_all I
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    have hvI : (⟨v, hv1⟩ : V₁.toSubmodule) ∈ I.kGeneratedSubrep.toSubmodule := by
      rw [hIeq]; exact hv2
    have hspan_bot : I.kGeneratedSubrep.toSubmodule = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨g, u, hu, rfl⟩
        rw [hIfix] at hu
        have hu0 : u = 0 := hu
        rw [hu0, act_zero]
        exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; exact Submodule.smul_mem _ c ha
    rw [hspan_bot] at hvI
    exact congrArg Subtype.val hvI
  -- Spanning: V₁ ⊔ V₂ = ⊤ via smoothDual and finite-dimensionality of V^U
  have hsup : V₁.toSubmodule ⊔ V₂.toSubmodule = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let Vd := smoothDual hHK V
    let Wd : Subrep Vd := Vd.kGeneratedSubrep
    let A : Subrep Vd := {
      toSubmodule := {
        carrier := { φ : Vd.Carrier | ∀ x ∈ V₁.toSubmodule, φ.1 x = 0 }
        zero_mem' := fun _ _ => rfl
        add_mem' := fun {a b} ha hb x hx => by
          change a.1 x + b.1 x = 0; rw [ha x hx, hb x hx, add_zero]
        smul_mem' := fun c {a} ha x hx => by
          change c * a.1 x = 0; rw [ha x hx, mul_zero]
      }
      invariant := fun g φ hφ x hx => by
        change φ.1 (V.act g⁻¹ x) = 0
        exact hφ _ (V₁.invariant g⁻¹ x hx)
    }
    -- A^K = ⊥
    have hAfix : A.fixedSubspace = ⊥ := by
      rw [eq_bot_iff]
      rintro φ ⟨hφA, hφK⟩
      refine Subtype.ext (LinearMap.ext fun w => ?_)
      have h1 := stabilizer_hasFiniteIndex V K le_rfl w
      rcases exists_coset_reps h1 with ⟨S, hSK, hScover⟩
      have hw_stab : ∀ u ∈ ({
        carrier := { h ∈ K | V.act h w = w }
        mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, by rw [V.act_mul, hb.2, ha.2]⟩
        one_mem' := ⟨K.one_mem, V.act_one w⟩
        inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1, by
          have := congrArg (V.act a⁻¹) ha.2
          simpa [← V.act_mul, V.act_one] using this.symm⟩
      } : Subgroup G), V.act u w = w := fun u hu => hu.2
      have havgw : avgK V w ∈ V₁.toSubmodule :=
        Submodule.subset_span ⟨1, avgK V w, avgK_mem_fixed V w, V.act_one _⟩
      have h0 : φ.1 (avgK V w) = 0 := hφA _ havgw
      unfold avgK at h0
      rw [avgU_eq_coset_avg V K _ le_rfl h1.1 S hSK hScover w hw_stab, map_smul, map_sum] at h0
      have hconst : ∀ s ∈ S, φ.1 (V.act s w) = φ.1 w := by
        intro s hs
        have := congrArg (fun (ψ : Vd.Carrier) => ψ.1 w) (hφK s⁻¹ (K.inv_mem (hSK s hs)))
        simpa [Vd, smoothDual, smoothDualAct] using this
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, smul_eq_mul, ← mul_assoc] at h0
      have hS_ne : S.Nonempty := by
        rcases hScover 1 K.one_mem with ⟨s, hs, _⟩; exact ⟨s, hs.1⟩
      have hcard_ne : (S.card : k) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS_ne).ne'
      rw [inv_mul_cancel₀ hcard_ne, one_mul] at h0
      exact h0
    -- Wd ⊓ A = ⊥
    have hWd_gen : Wd.asRep.kGeneratedSubrep.toSubmodule = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨φ, hφ⟩ _
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
      · rintro _ ⟨g, ψ, hψ, rfl⟩
        have hψ1 : ψ ∈ Wd.toSubmodule := Submodule.subset_span ⟨1, ψ, hψ, Vd.act_one ψ⟩
        exact Submodule.subset_span ⟨g, ⟨ψ, hψ1⟩, fun h hh => Subtype.ext (hψ h hh), rfl⟩
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; exact Submodule.smul_mem _ c ha
    have hWd_all : AllSubrepsKGenerated Wd.asRep :=
      allSubrepsKGenerated_of_kGenerated hHK hInd Wd.asRep hWd_gen
    have hWdA_bot : Wd.toSubmodule ⊓ A.toSubmodule = ⊥ := by
      let I : Subrep Wd.asRep := {
        toSubmodule := A.toSubmodule.comap Wd.toSubmodule.subtype
        invariant := fun g x hx => A.invariant g x.1 hx
      }
      have hIfix : I.fixedSubspace = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        have hx' : x.1 ∈ A.fixedSubspace := ⟨hx.1, fun h hh => congrArg Subtype.val (hx.2 h hh)⟩
        rw [hAfix] at hx'
        exact Subtype.ext hx'
      have hIeq := hWd_all I
      rw [eq_bot_iff]
      rintro φ ⟨hφW, hφA⟩
      have hφI : (⟨φ, hφW⟩ : Wd.toSubmodule) ∈ I.kGeneratedSubrep.toSubmodule := by
        rw [hIeq]; exact hφA
      have hspan_bot : I.kGeneratedSubrep.toSubmodule = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨g, u, hu, rfl⟩
          rw [hIfix] at hu
          have hu0 : u = 0 := hu
          rw [hu0, act_zero]
          exact Submodule.zero_mem _
        · exact Submodule.zero_mem _
        · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; exact Submodule.smul_mem _ c ha
      rw [hspan_bot] at hφI
      exact congrArg Subtype.val hφI
    -- Now let U = Stab_K(v); V^U is finite-dimensional!
    have hU := stabilizer_hasFiniteIndex V K le_rfl v
    let U : Subgroup G := {
      carrier := { h ∈ K | V.act h v = v }
      mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, by rw [V.act_mul, hb.2, ha.2]⟩
      one_mem' := ⟨K.one_mem, V.act_one v⟩
      inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1, by
        have := congrArg (V.act a⁻¹) ha.2
        simpa [← V.act_mul, V.act_one] using this.symm⟩
    }
    have hU_fin : HasFiniteIndex K U := hU
    have hUK : U ≤ K := hU_fin.1
    have : FiniteDimensional k (V.fixedBy U) := hAdm U hU_fin
    let E := V.fixedBy U
    let E₁ : Submodule k E := V₁.toSubmodule.comap E.subtype
    let E₂ : Submodule k E := V₂.toSubmodule.comap E.subtype
    have hvE : v ∈ E := fun h hh => hh.2
    -- Suffices to show E₁ ⊔ E₂ = ⊤ in E
    suffices hE : E₁ ⊔ E₂ = ⊤ by
      have hv_in : (⟨v, hvE⟩ : E) ∈ E₁ ⊔ E₂ := by rw [hE]; trivial
      rcases Submodule.mem_sup.mp hv_in with ⟨x₁, hx₁, x₂, hx₂, hsum⟩
      have : v = x₁.1 + x₂.1 := (congrArg Subtype.val hsum).symm
      rw [this]
      exact Submodule.add_mem_sup hx₁ hx₂
    -- By finite-dimensionality, if E₁ ⊔ E₂ ≠ ⊤, there is a nonzero φ : Dual k E vanishing on E₁ ⊔ E₂
    by_contra hEne
    have hne_top : (E₁ ⊔ E₂) ≠ ⊤ := hEne
    obtain ⟨φ, hφ_ne, hφ_zero⟩ : ∃ φ : Module.Dual k E, φ ≠ 0 ∧ ∀ x ∈ E₁ ⊔ E₂, φ x = 0 := by
      rcases Submodule.exists_le_ker_of_lt_top (E₁ ⊔ E₂) (lt_top_iff_ne_top.mpr hne_top) with ⟨φ, hφne, hφle⟩
      exact ⟨φ, hφne, fun x hx => LinearMap.mem_ker.mp (hφle hx)⟩
    -- Lift φ to φ̃ ∈ Vd via avgU V U hUK
    let avgU_lm : V.Carrier →ₗ[k] E := {
      toFun := fun w => ⟨avgU V U hUK w, avgU_mem_fixedBy V U hUK w⟩
      map_add' := fun x y => Subtype.ext (avgU_add V U hUK x y)
      map_smul' := fun c x => Subtype.ext (avgU_smul V U hUK c x)
    }
    let φt : Vd.Carrier := ⟨φ.comp avgU_lm, ⟨U, hU_fin, fun h hh w => by
      change φ ⟨avgU V U hUK (V.act h⁻¹ w), _⟩ = φ ⟨avgU V U hUK w, _⟩
      exact congrArg φ (Subtype.ext (avgU_act_eq V U hUK h⁻¹ (U.inv_mem hh) w))⟩⟩
    -- φt ∈ A (vanishes on V₁)
    have hφtA : φt ∈ A.toSubmodule := by
      intro x hx
      change φ ⟨avgU V U hUK x, _⟩ = 0
      exact hφ_zero _ (Submodule.mem_sup_left (avgU_mem_subrep V U hUK V₁ hx))
    -- Show φ ∈ res(Wd^U) using finite-dimensional double annihilator!
    -- Let res : Vd → Dual k E be restriction to E.
    let res : Vd.Carrier →ₗ[k] Module.Dual k E := {
      toFun := fun ψ => ψ.1.comp E.subtype
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl
    }
    let S : Submodule k (Module.Dual k E) := (Wd.toSubmodule ⊓ Vd.fixedBy U).map res
    -- Every x ∈ E with ∀ ψ ∈ S, ψ x = 0 lies in E₂!
    have hS_ann : ∀ x : E, (∀ ψ ∈ S, ψ x = 0) → x ∈ E₂ := by
      intro x hxS
      -- Need: ∀ g : G, avgK V (V.act g x.1) = 0
      intro g
      by_contra hne0
      -- Extend a functional on V^K nonzero at avgK V (V.act g x.1) to a K-fixed functional on V!
      let y := avgK V (V.act g x.1)
      have hyK : y ∈ V.fixedSubspace := avgK_mem_fixed V _
      obtain ⟨η, hη⟩ : ∃ η : Module.Dual k V.Carrier, η y ≠ 0 := by
        rcases Submodule.exists_isCompl (Submodule.span k {y}) with ⟨C, hC⟩
        have hyC : y ∉ C := by
          intro hmem
          have hbot : y ∈ Submodule.span k {y} ⊓ C := ⟨Submodule.subset_span rfl, hmem⟩
          rw [hC.inf_eq_bot] at hbot
          exact hne0 hbot
        have hClt : C < ⊤ := lt_top_iff_ne_top.mpr (fun htop => hyC (by rw [htop]; trivial))
        rcases Submodule.exists_le_ker_of_lt_top C hClt with ⟨η, hηne, hηC⟩
        refine ⟨η, fun hηy => hηne ?_⟩
        ext z
        have hz : z ∈ Submodule.span k {y} ⊔ C := by rw [hC.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
        rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
        rw [map_add, map_smul, hηy, smul_zero, zero_add, LinearMap.mem_ker.mp (hηC hb)]
        rfl
      let avgK_lm : V.Carrier →ₗ[k] V.Carrier := {
        toFun := avgK V
        map_add' := avgK_add V
        map_smul' := avgK_smul V
      }
      let ηK : Vd.Carrier := ⟨η.comp avgK_lm, ⟨K, ⟨le_rfl, {1}, by simp [K.one_mem],
        fun h hh => ⟨1, by simp, by simpa using hh⟩⟩, fun h hh w => by
          change η (avgK V (V.act h⁻¹ w)) = η (avgK V w)
          rw [avgK_act_eq V h⁻¹ (K.inv_mem hh) w]⟩⟩
      have hηK_fix : ηK ∈ Vd.fixedSubspace := by
        intro h hh
        refine Subtype.ext (LinearMap.ext fun w => ?_)
        change η (avgK V (V.act h⁻¹ w)) = η (avgK V w)
        rw [avgK_act_eq V h⁻¹ (K.inv_mem hh) w]
      have hact_mem : Vd.act g⁻¹ ηK ∈ Wd.toSubmodule :=
        Submodule.subset_span ⟨g⁻¹, ηK, hηK_fix, rfl⟩
      let ψU : Vd.Carrier := avgU Vd U hUK (Vd.act g⁻¹ ηK)
      have hψU_mem : ψU ∈ Wd.toSubmodule ⊓ Vd.fixedBy U :=
        ⟨avgU_mem_subrep Vd U hUK Wd hact_mem, avgU_mem_fixedBy Vd U hUK _⟩
      have h0 : res ψU x = 0 := hxS (res ψU) ⟨ψU, hψU_mem, rfl⟩
      -- Compute res ψU x = (Vd.act g⁻¹ ηK).1 x.1 = η y ≠ 0!
      have heval : res ψU x = η y := by
        change ψU.1 x.1 = η y
        have h1 := stabilizer_hasFiniteIndex Vd U hUK (Vd.act g⁻¹ ηK)
        rcases exists_coset_reps h1 with ⟨T, hTU, hTcover⟩
        have hstab : ∀ u ∈ ({
          carrier := { h ∈ U | Vd.act h (Vd.act g⁻¹ ηK) = Vd.act g⁻¹ ηK }
          mul_mem' := fun {a b} ha hb => ⟨U.mul_mem ha.1 hb.1, by rw [Vd.act_mul, hb.2, ha.2]⟩
          one_mem' := ⟨U.one_mem, Vd.act_one _⟩
          inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, by
            have := congrArg (Vd.act a⁻¹) ha.2
            simpa [← Vd.act_mul, Vd.act_one] using this.symm⟩
        } : Subgroup G), Vd.act u (Vd.act g⁻¹ ηK) = Vd.act g⁻¹ ηK := fun u hu => hu.2
        have hψeq : ψU = (T.card : k)⁻¹ • ∑ t ∈ T, Vd.act t (Vd.act g⁻¹ ηK) :=
          avgU_eq_coset_avg Vd U _ hUK h1.1 T hTU hTcover _ hstab
        rw [hψeq]
        have hsum_eval : ((T.card : k)⁻¹ • ∑ t ∈ T, Vd.act t (Vd.act g⁻¹ ηK)).1 x.1 =
            (T.card : k)⁻¹ * ∑ t ∈ T, (Vd.act t (Vd.act g⁻¹ ηK)).1 x.1 := by
          let ev : Vd.Carrier →ₗ[k] k := {
            toFun := fun ξ => ξ.1 x.1
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
          }
          change ev ((T.card : k)⁻¹ • ∑ t ∈ T, Vd.act t (Vd.act g⁻¹ ηK)) = _
          rw [map_smul, map_sum, smul_eq_mul]
          rfl
        rw [hsum_eval]
        have hconst : ∀ t ∈ T, (Vd.act t (Vd.act g⁻¹ ηK)).1 x.1 = η y := by
          intro t ht
          change η (avgK V (V.act (g⁻¹)⁻¹ (V.act t⁻¹ x.1))) = η y
          rw [inv_inv, x.2 t⁻¹ (U.inv_mem (hTU t ht))]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hT_ne : T.Nonempty := by
          rcases hTcover 1 U.one_mem with ⟨t, ht, _⟩; exact ⟨t, ht.1⟩
        have hcard_ne : (T.card : k) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hT_ne).ne'
        field_simp [hcard_ne]
      rw [heval] at h0
      exact hη h0
    -- By finite-dimensional double annihilator, φ ∈ S!
    have hφ_in_S : φ ∈ S := by
      -- S.dualCoannihilator ≤ E₂, and φ vanishes on E₂, so φ ∈ S.dualCoannihilator.dualAnnihilator = S
      have hle : S.dualCoannihilator ≤ E₂ := fun x hx =>
        hS_ann x (fun ψ hψ => by
          unfold Submodule.dualCoannihilator at hx
          rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator] at hx
          exact hx ψ hψ)
      have hφ_ann : φ ∈ S.dualCoannihilator.dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        intro x hx
        exact hφ_zero x (Submodule.mem_sup_right (hle hx))
      rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at hφ_ann
    rcases hφ_in_S with ⟨ψ, ⟨hψW, hψU⟩, hres⟩
    -- Since res ψ = φ and both ψ and φt are U-fixed in Vd, we have ψ = φt!
    have hψ_eq : ψ = φt := by
      refine Subtype.ext (LinearMap.ext fun w => ?_)
      have h1 := stabilizer_hasFiniteIndex V U hUK w
      rcases exists_coset_reps h1 with ⟨T, hTU, hTcover⟩
      have hw_stab : ∀ u ∈ ({
        carrier := { h ∈ U | V.act h w = w }
        mul_mem' := fun {a b} ha hb => ⟨U.mul_mem ha.1 hb.1, by rw [V.act_mul, hb.2, ha.2]⟩
        one_mem' := ⟨U.one_mem, V.act_one w⟩
        inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, by
          have := congrArg (V.act a⁻¹) ha.2
          simpa [← V.act_mul, V.act_one] using this.symm⟩
      } : Subgroup G), V.act u w = w := fun u hu => hu.2
      have havgw : avgU V U hUK w = (T.card : k)⁻¹ • ∑ t ∈ T, V.act t w :=
        avgU_eq_coset_avg V U _ hUK h1.1 T hTU hTcover w hw_stab
      have hψ_avg : ψ.1 (avgU V U hUK w) = ψ.1 w := by
        rw [havgw, map_smul, map_sum]
        have hconst : ∀ t ∈ T, ψ.1 (V.act t w) = ψ.1 w := by
          intro t ht
          have := congrArg (fun (ξ : Vd.Carrier) => ξ.1 w) (hψU t⁻¹ (U.inv_mem (hTU t ht)))
          simpa [Vd, smoothDual, smoothDualAct] using this
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
        have hT_ne : T.Nonempty := by
          rcases hTcover 1 U.one_mem with ⟨t, ht, _⟩; exact ⟨t, ht.1⟩
        have hcard_ne : (T.card : k) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hT_ne).ne'
        rw [inv_mul_cancel₀ hcard_ne, one_mul]
      rw [← hψ_avg]
      exact congrArg (fun (f : Module.Dual k E) => f ⟨avgU V U hUK w, avgU_mem_fixedBy V U hUK w⟩) hres
    have hφtW : φt ∈ Wd.toSubmodule := hψ_eq ▸ hψW
    have hφt0 : φt = 0 := by
      have hmem : φt ∈ Wd.toSubmodule ⊓ A.toSubmodule := ⟨hφtW, hφtA⟩
      rw [hWdA_bot] at hmem
      exact hmem
    apply hφ_ne
    ext x
    have h0 := congrArg (fun (ξ : Vd.Carrier) => ξ.1 x.1) hφt0
    change φ ⟨avgU V U hUK x.1, _⟩ = 0 at h0
    have hxfix : avgU V U hUK x.1 = x.1 := avgU_eq_self_of_fixed V U hUK x.2
    have hsub : (⟨avgU V U hUK x.1, avgU_mem_fixedBy V U hUK x.1⟩ : E) = x := Subtype.ext hxfix
    rw [hsub] at h0
    exact h0
  exact ⟨V₁, V₂, ⟨⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩, hV₁_nz, hV₂_zero⟩⟩

theorem part3_bbk (hHK : IsHeckePair K) :
    (AllSubrepsKGenerated (compactInd k G K hHK) ↔
      ∀ V : SmoothRep k G K, V.kGeneratedSubrep.toSubmodule = ⊤ → AllSubrepsKGenerated V) ∧
    (AllSubrepsKGenerated (compactInd k G K hHK) →
      ∀ V : SmoothRep k G K, IsAdmissible V → ∃ V₁ V₂, IsSplitting V V₁ V₂) ∧
    ((∀ V : SmoothRep k G K, ∃ V₁ V₂, IsSplitting V V₁ V₂) →
      AllSubrepsKGenerated (compactInd k G K hHK)) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hInd V hVgen
      exact allSubrepsKGenerated_of_kGenerated hHK hInd V hVgen
    · intro hAll
      exact hAll (compactInd k G K hHK) (compactInd_kGenerated hHK)
  · intro hInd V hAdm
    exact admissible_splitting hHK hInd V hAdm
  · intro hAllSplit
    rcases hAllSplit (compactInd k G K hHK) with ⟨V₁, V₂, hS⟩
    have hV₁eq : V₁ = (compactInd k G K hHK).kGeneratedSubrep :=
      (part2_uniqueness _ V₁ V₂ hS).1
    have hV₁top : V₁.toSubmodule = ⊤ := by rw [hV₁eq]; exact compactInd_kGenerated hHK
    -- Since V₁.toSubmodule = ⊤, AllSubquotientsKNonzero V₁.asRep implies AllSubquotientsKNonzero compactInd
    have hnz : AllSubquotientsKNonzero (compactInd k G K hHK) := by
      intro W₁ W₂ hlt
      let W₁' : Subrep V₁.asRep := subrepRestrict W₁ (by rw [hV₁top]; exact le_top)
      let W₂' : Subrep V₁.asRep := subrepRestrict W₂ (by rw [hV₁top]; exact le_top)
      have hlt' : W₂'.toSubmodule < W₁'.toSubmodule := by
        refine lt_of_le_of_ne (Submodule.comap_mono hlt.le) ?_
        intro heq
        rcases Set.not_subset.mp (not_le_of_gt hlt) with ⟨x, hx1, hx2⟩
        have hxV1 : x ∈ V₁.toSubmodule := by rw [hV₁top]; trivial
        have h1 : (⟨x, hxV1⟩ : V₁.toSubmodule) ∈ W₁'.toSubmodule := hx1
        rw [← heq] at h1
        exact hx2 h1
      rcases hS.2.1 W₁' W₂' hlt' with ⟨x, hx1, hx2, hdiff⟩
      exact ⟨x.1, hx1, hx2, fun h hh => hdiff h hh⟩
    exact (part1_iff_kGenerated _).mp hnz

end Part3

/-! ### Part 4: Necessity and non-vacuity -/

section Part4

/-- Infinite dihedral group `D_∞ = ℤ × Bool` with `(m, b) * (n, c) = (m + (-1)^b * n, b ^^ c)`. -/
structure DInf where
  z : ℤ
  b : Bool

instance : Group DInf where
  mul x y := ⟨x.z + (if x.b then -y.z else y.z), xor x.b y.b⟩
  one := ⟨0, false⟩
  inv x := ⟨if x.b then x.z else -x.z, x.b⟩
  mul_assoc x y z := by
    rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
    cases b <;> cases d <;> cases f <;> simp [HMul.hMul, Mul.mul] <;> omega
  one_mul x := by
    rcases x with ⟨a, b⟩
    cases b <;> (change DInf.mk (0 + a) (xor false _) = DInf.mk a _; simp)
  mul_one x := by
    rcases x with ⟨a, b⟩
    cases b <;> (change DInf.mk (a + 0) (xor _ false) = DInf.mk a _; simp)
  inv_mul_cancel x := by
    rcases x with ⟨a, b⟩
    cases b <;> change DInf.mk _ _ = DInf.mk _ _ <;> simp

def K_DInf : Subgroup DInf where
  carrier := { x : DInf | x.z = 0 }
  mul_mem' {a b} ha hb := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    change a1 = 0 at ha; change b1 = 0 at hb; subst ha; subst hb
    cases a2 <;> simp [HMul.hMul, Mul.mul]
  one_mem' := rfl
  inv_mem' {a} ha := by
    rcases a with ⟨a1, a2⟩; change a1 = 0 at ha; subst ha
    cases a2 <;> simp [Inv.inv]

lemma K_DInf_finite : (K_DInf : Set DInf).Finite := by
  refine ((Set.finite_singleton (⟨0, true⟩ : DInf)).insert ⟨0, false⟩).subset ?_
  rintro ⟨a, b⟩ ha
  change a = 0 at ha; subst ha
  cases b <;> simp

lemma K_DInf_hecke : IsHeckePair K_DInf := by
  intro g
  refine (K_DInf_finite.image (fun h => QuotientGroup.mk (s := K_DInf) (h * g))).subset ?_
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨h, hh, rfl⟩

/-- 2-dimensional representation of `D_∞` on `Fin 2 → ℚ`:
`(n, false) · (x, y) = (x + n * y, y)`, `(n, true) · (x, y) = (x - n * y, -y)`. -/
def V_DInf : SmoothRep ℚ DInf K_DInf where
  Carrier := Fin 2 → ℚ
  addCommGroup := inferInstance
  module := inferInstance
  act g p := ![p 0 + (if g.b then -((g.z : ℚ) * p 1) else (g.z : ℚ) * p 1),
               if g.b then -p 1 else p 1]
  act_one p := by
    funext i
    fin_cases i
    · change p 0 + ((0 : ℤ) : ℚ) * p 1 = p 0; simp
    · rfl
  act_mul g h p := by
    rcases g with ⟨m, b⟩; rcases h with ⟨n, c⟩
    funext i
    fin_cases i
    · cases b <;> cases c
      · change p 0 + ((m + n : ℤ) : ℚ) * p 1 = p 0 + (n : ℚ) * p 1 + (m : ℚ) * p 1
        push_cast; ring
      · change p 0 + -(((m + n : ℤ) : ℚ) * p 1) = p 0 + -((n : ℚ) * p 1) + (m : ℚ) * (-p 1)
        push_cast; ring
      · change p 0 + -(((m + -n : ℤ) : ℚ) * p 1) = p 0 + (n : ℚ) * p 1 + -((m : ℚ) * p 1)
        push_cast; ring
      · change p 0 + ((m + -n : ℤ) : ℚ) * p 1 = p 0 + -((n : ℚ) * p 1) + -((m : ℚ) * (-p 1))
        push_cast; ring
    · cases b <;> cases c <;> simp [HMul.hMul, Mul.mul]
  act_add g p q := by
    rcases g with ⟨m, b⟩
    funext i
    fin_cases i <;> cases b <;> simp <;> ring
  act_smul g c p := by
    rcases g with ⟨m, b⟩
    funext i
    fin_cases i <;> cases b <;> simp <;> ring
  smooth p := by
    refine (K_DInf_finite.image (fun h =>
      ![p 0 + (if h.b then -((h.z : ℚ) * p 1) else (h.z : ℚ) * p 1),
        if h.b then -p 1 else p 1])).subset ?_
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨h, hh, rfl⟩

lemma part4_necessity :
    ∃ (G : Type) (_ : Group G) (K : Subgroup G) (_ : IsHeckePair K)
      (V : SmoothRep ℚ G K),
      IsAdmissible V ∧ ¬ ∃ V₁ V₂, IsSplitting V V₁ V₂ := by
  refine ⟨DInf, inferInstance, K_DInf, K_DInf_hecke, V_DInf, ?_, ?_⟩
  · intro U _
    have : FiniteDimensional ℚ V_DInf.Carrier := Module.Finite.pi
    exact inferInstance
  · rintro ⟨V₁, V₂, hS⟩
    have hV₁eq : V₁ = V_DInf.kGeneratedSubrep := (part2_uniqueness V_DInf V₁ V₂ hS).1
    have hV₂fix : V₂.fixedSubspace = ⊥ :=
      asRep_fixedSubspace_eq_bot.mp ((part1_iff_fixedZero V₂.asRep).mp hS.2.2)
    -- Every element of V_DInf^K has second coordinate 0
    have hfix_snd : ∀ p : V_DInf.Carrier, p ∈ V_DInf.fixedSubspace → p 1 = 0 := by
      intro p hp
      have h1 := congrFun (hp ⟨0, true⟩ rfl) 1
      dsimp [V_DInf] at h1
      linarith
    -- Therefore every element of V₁ has second coordinate 0
    have hV₁_snd : ∀ p : V_DInf.Carrier, p ∈ V₁.toSubmodule → p 1 = 0 := by
      rw [hV₁eq]
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨⟨m, b⟩, u, hu, rfl⟩
        have hu2 := hfix_snd u hu
        cases b <;> simp [V_DInf, hu2]
      · rfl
      · intro x y _ _ hx hy; change x 1 + y 1 = 0; rw [hx, hy, add_zero]
      · intro c x _ hx; change c * x 1 = 0; rw [hx, mul_zero]
    -- Every element of V₂ has second coordinate 0!
    -- Because if (x, y) ∈ V₂, then (1, false)·(x, y) - (x, y) = (y, 0) ∈ V₂ ∩ V^K = ⊥, so y = 0!
    have hV₂_snd : ∀ p : V_DInf.Carrier, p ∈ V₂.toSubmodule → p 1 = 0 := by
      intro p hp
      have hact : V_DInf.act ⟨1, false⟩ p ∈ V₂.toSubmodule := V₂.invariant ⟨1, false⟩ p hp
      have hdiff : V_DInf.act ⟨1, false⟩ p - p ∈ V₂.toSubmodule :=
        V₂.toSubmodule.sub_mem hact hp
      have hdiff_eq : V_DInf.act ⟨1, false⟩ p - p = (![p 1, 0] : V_DInf.Carrier) := by
        funext i
        fin_cases i
        · change (p 0 + ((1 : ℤ) : ℚ) * p 1) - p 0 = p 1; norm_num
        · change p 1 - p 1 = 0; ring
      rw [hdiff_eq] at hdiff
      have hfix : (![p 1, (0 : ℚ)] : V_DInf.Carrier) ∈ V_DInf.fixedSubspace := by
        rintro ⟨m, b⟩ hm
        change m = 0 at hm; subst hm
        funext i; fin_cases i <;> cases b <;> simp [V_DInf]
      have hmem : (![p 1, (0 : ℚ)] : V_DInf.Carrier) ∈ V₂.fixedSubspace := ⟨hdiff, hfix⟩
      rw [hV₂fix] at hmem
      have h0 := congrFun hmem 0
      exact h0
    -- Contradiction: ![0, 1] ∈ V₁ ⊔ V₂ must have second coordinate 0!
    let v01 : V_DInf.Carrier := ![0, 1]
    have h01 : v01 ∈ V₁.toSubmodule ⊔ V₂.toSubmodule := by
      rw [hS.1.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp h01 with ⟨p₁, hp₁, p₂, hp₂, hsum⟩
    have h1 := congrFun hsum 1
    change p₁ 1 + p₂ 1 = 1 at h1
    rw [hV₁_snd p₁ hp₁, hV₂_snd p₂ hp₂, add_zero] at h1
    norm_num at h1

/-- Non-vacuity: `GKlein = Bool × Bool` under componentwise `xor`, `K_Klein = { x | x.b = false }`. -/
structure GKlein where
  a : Bool
  b : Bool

instance : CommGroup GKlein where
  mul x y := ⟨xor x.a y.a, xor x.b y.b⟩
  one := ⟨false, false⟩
  inv x := x
  mul_assoc x y z := by
    rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩; rcases z with ⟨a3, b3⟩
    cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  one_mul x := by rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl
  mul_one x := by rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl
  inv_mul_cancel x := by rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl
  mul_comm x y := by
    rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

def K_Klein : Subgroup GKlein where
  carrier := { x : GKlein | x.b = false }
  mul_mem' {x y} hx hy := by
    change x.b = false at hx; change y.b = false at hy
    change xor x.b y.b = false; rw [hx, hy]; rfl
  one_mem' := rfl
  inv_mem' {x} hx := hx

lemma K_Klein_finite : (K_Klein : Set GKlein).Finite := by
  refine ((Set.finite_singleton (⟨true, false⟩ : GKlein)).insert ⟨false, false⟩).subset ?_
  rintro ⟨a, b⟩ hb
  change b = false at hb; subst hb
  cases a <;> simp

lemma K_Klein_hecke : IsHeckePair K_Klein := by
  intro g
  refine (K_Klein_finite.image (fun h => QuotientGroup.mk (s := K_Klein) (h * g))).subset ?_
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨h, hh, rfl⟩

lemma part4_nonvacuity :
    ∃ (G : Type) (_ : Group G) (K : Subgroup G) (_ : IsHeckePair K),
      K ≠ ⊥ ∧ K ≠ ⊤ ∧ ∀ V : SmoothRep ℚ G K, ∃ V₁ V₂, IsSplitting V V₁ V₂ := by
  refine ⟨GKlein, inferInstance, K_Klein, K_Klein_hecke, ?_, ?_, ?_⟩
  · intro hbot
    have hmem : (⟨true, false⟩ : GKlein) ∈ K_Klein := rfl
    rw [hbot] at hmem
    have h1 : (⟨true, false⟩ : GKlein) = ⟨false, false⟩ := hmem
    exact Bool.noConfusion (congrArg GKlein.a h1)
  · intro htop
    have hmem : (⟨false, true⟩ : GKlein) ∈ K_Klein := by rw [htop]; trivial
    exact Bool.noConfusion hmem
  · intro V
    -- Since GKlein is abelian, K_Klein is normal, so avgK commutes with GKlein!
    have hcomm : ∀ g : GKlein, ∀ v : V.Carrier, V.act g (avgK V v) = avgK V (V.act g v) := by
      intro g v
      have h1 := stabilizer_hasFiniteIndex V K_Klein le_rfl v
      rcases exists_coset_reps h1 with ⟨S, hSK, hScover⟩
      have hv_stab : ∀ u ∈ ({
        carrier := { h ∈ K_Klein | V.act h v = v }
        mul_mem' := fun {a b} ha hb => ⟨K_Klein.mul_mem ha.1 hb.1, by rw [V.act_mul, hb.2, ha.2]⟩
        one_mem' := ⟨K_Klein.one_mem, V.act_one v⟩
        inv_mem' := fun {a} ha => ⟨K_Klein.inv_mem ha.1, by
          have := congrArg (V.act a⁻¹) ha.2
          simpa [← V.act_mul, V.act_one] using this.symm⟩
      } : Subgroup GKlein), V.act u v = v := fun u hu => hu.2
      have hgv_stab : ∀ u ∈ ({
        carrier := { h ∈ K_Klein | V.act h v = v }
        mul_mem' := fun {a b} ha hb => ⟨K_Klein.mul_mem ha.1 hb.1, by rw [V.act_mul, hb.2, ha.2]⟩
        one_mem' := ⟨K_Klein.one_mem, V.act_one v⟩
        inv_mem' := fun {a} ha => ⟨K_Klein.inv_mem ha.1, by
          have := congrArg (V.act a⁻¹) ha.2
          simpa [← V.act_mul, V.act_one] using this.symm⟩
      } : Subgroup GKlein), V.act u (V.act g v) = V.act g v := by
        intro u hu
        rw [← V.act_mul, mul_comm u g, V.act_mul, hv_stab u hu]
      unfold avgK
      rw [avgU_eq_coset_avg V K_Klein _ le_rfl h1.1 S hSK hScover v hv_stab,
          avgU_eq_coset_avg V K_Klein _ le_rfl h1.1 S hSK hScover (V.act g v) hgv_stab,
          V.act_smul, act_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro s _
      rw [← V.act_mul, ← V.act_mul, mul_comm g s]
    let V₁ : Subrep V := {
      toSubmodule := V.fixedSubspace
      invariant := fun g v hv h hh => by
        rw [← V.act_mul, mul_comm h g, V.act_mul, hv h hh]
    }
    let V₂ : Subrep V := {
      toSubmodule := {
        carrier := { v : V.Carrier | avgK V v = 0 }
        zero_mem' := avgK_eq_self V V.fixedSubspace.zero_mem
        add_mem' := fun {x y} hx hy => by
          change avgK V (x + y) = 0; rw [avgK_add, hx, hy, add_zero]
        smul_mem' := fun c {x} hx => by
          change avgK V (c • x) = 0; rw [avgK_smul, hx, smul_zero]
      }
      invariant := fun g v hv => by
        change avgK V (V.act g v) = 0
        rw [← hcomm g v, hv, act_zero]
    }
    refine ⟨V₁, V₂, ⟨⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩, ?_, ?_⟩⟩
    · rw [eq_bot_iff]
      rintro v ⟨hv1, hv2⟩
      have h1 : avgK V v = 0 := hv2
      rw [avgK_eq_self V hv1] at h1
      exact h1
    · rw [eq_top_iff]
      intro v _
      have hv1 : avgK V v ∈ V₁.toSubmodule := avgK_mem_fixed V v
      have hv2 : v - avgK V v ∈ V₂.toSubmodule := by
        change avgK V (v - avgK V v) = 0
        rw [sub_eq_add_neg, avgK_add, ← neg_one_smul ℚ, avgK_smul, neg_one_smul,
            avgK_eq_self V hv1, add_neg_cancel]
      have : v = avgK V v + (v - avgK V v) := by abel
      rw [this]
      exact Submodule.add_mem_sup hv1 hv2
    · rw [part1_iff_kGenerated]
      intro W
      apply subrep_ext
      refine le_antisymm (kGeneratedSubrep_le W) ?_
      intro x hx
      exact Submodule.subset_span ⟨1, x, ⟨hx, fun h hh => Subtype.ext (x.2 h hh)⟩, V₁.asRep.act_one x⟩
    · rw [part1_iff_fixedZero, asRep_fixedSubspace_eq_bot]
      rw [eq_bot_iff]
      rintro v ⟨hv2, hvfix⟩
      have h1 : avgK V v = 0 := hv2
      rw [avgK_eq_self V hvfix] at h1
      exact h1

end Part4

end OMA.P_mo_511632

theorem OMA.solution : type_of% @OMA.S_mo_511632.main :=
  ⟨fun V => ⟨OMA.P_mo_511632.part1_iff_kGenerated V, OMA.P_mo_511632.part1_iff_fixedZero V⟩,
   fun V V₁ V₂ hS => OMA.P_mo_511632.part2_uniqueness V V₁ V₂ hS,
   fun hHK => OMA.P_mo_511632.part3_bbk hHK,
   ⟨OMA.P_mo_511632.part4_necessity, OMA.P_mo_511632.part4_nonvacuity⟩⟩

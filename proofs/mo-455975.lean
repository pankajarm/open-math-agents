import OMAStatements.S_mo_455975
import Mathlib

namespace OMA.W215

open OMA.S_mo_455975 Set Topology

section general

variable {W : Type} [LinearOrder W] [WellFoundedLT W]

def PP (a : W) : Prop :=
  ∃ S : Set W, S.Countable ∧ (∀ s ∈ S, s < a) ∧ ∀ b, b < a → ∃ s ∈ S, b ≤ s

variable (H1 : ∀ S : Set W, S.Countable → ∃ b, ∀ s ∈ S, s < b)

include H1

omit [WellFoundedLT W] in
lemma nomax (a : W) : (Ioi a).Nonempty := by
  obtain ⟨b, hb⟩ := H1 {a} (countable_singleton a)
  exact ⟨b, hb a rfl⟩

noncomputable def sc (a : W) : W := wellFounded_lt.min (Ioi a) (nomax H1 a)

lemma lt_sc (a : W) : a < sc H1 a := wellFounded_lt.min_mem (Ioi a) (nomax H1 a)

lemma sc_le {a c : W} (h : a < c) : sc H1 a ≤ c :=
  not_lt.1 (wellFounded_lt.not_lt_min (Ioi a) (show c ∈ Ioi a from h))

lemma Iio_sc (a : W) : Iio (sc H1 a) = Iic a := by
  ext c
  constructor
  · intro hc
    by_contra hn
    exact absurd (sc_le H1 (not_le.1 hn)) (not_le.2 hc)
  · intro hc
    exact lt_of_le_of_lt hc (lt_sc H1 a)

lemma PP_sc (a : W) : PP (sc H1 a) := by
  refine ⟨{a}, countable_singleton a, ?_, ?_⟩
  · rintro s rfl
    exact lt_sc H1 s
  · intro b hb
    have : b ∈ Iic a := by rw [← Iio_sc H1]; exact hb
    exact ⟨a, rfl, this⟩

lemma sc_inj : Function.Injective (fun a : W => (⟨sc H1 a, PP_sc H1 a⟩ : {a : W // PP a})) := by
  intro a b h
  have h' : sc H1 a = sc H1 b := congrArg Subtype.val h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd (lt_of_le_of_lt (sc_le H1 hab) (lt_sc H1 b)) (by rw [h']; exact lt_irrefl _)
  · exact hab
  · exact absurd (lt_of_le_of_lt (sc_le H1 hab) (lt_sc H1 a)) (by rw [h']; exact lt_irrefl _)

variable [TopologicalSpace W] [OrderTopology W]

lemma pointsG : PointsGδ {a : W // PP a} := by
  intro a
  obtain ⟨S, hS, hlt, hcof⟩ := a.2
  have e : ({a} : Set {a : W // PP a}) =
      (Subtype.val ⁻¹' Iio (sc H1 a.1)) ∩ ⋂ s ∈ S, (Subtype.val ⁻¹' Ioi s) := by
    ext x
    simp only [mem_singleton_iff, mem_inter_iff, mem_preimage, mem_Iio, mem_iInter, mem_Ioi]
    constructor
    · rintro rfl
      exact ⟨lt_sc H1 _, hlt⟩
    · rintro ⟨h1, h2⟩
      have h3 : x.1 ≤ a.1 := by
        have : x.1 ∈ Iio (sc H1 a.1) := h1
        rw [Iio_sc] at this
        exact this
      apply Subtype.ext
      rcases lt_or_eq_of_le h3 with h4 | h4
      · obtain ⟨s, hs, hxs⟩ := hcof x.1 h4
        exact absurd (h2 s hs) (not_lt.2 hxs)
      · exact h4
  rw [e]
  exact ((isOpen_Iio.preimage continuous_subtype_val).isGδ).inter
    (IsGδ.biInter hS (fun s _ => (isOpen_Ioi.preimage continuous_subtype_val).isGδ))

lemma extent : CountableExtent {a : W // PP a} := by
  intro D hDc hDd
  by_contra hnc
  have hinf : D.Infinite := fun hfin => hnc hfin.countable
  have : Infinite D := hinf.to_subtype
  let f : ℕ ↪ D := Infinite.natEmbedding D
  let w : ℕ → W := fun n => ((f n : D) : {a : W // PP a}).1
  have winj : Function.Injective w := by
    intro m n h
    exact f.injective (Subtype.ext (Subtype.ext h))
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) w
  · set d : ℕ → W := fun n => w (g n) with hd
    have dmono : ∀ m n, m < n → d m < d n := hg
    obtain ⟨b0, hb0⟩ := H1 (range d) (countable_range d)
    have hne : {b : W | ∀ n, d n < b}.Nonempty := ⟨b0, fun n => hb0 _ ⟨n, rfl⟩⟩
    set as : W := wellFounded_lt.min {b : W | ∀ n, d n < b} hne with has
    have h1 : ∀ n, d n < as := wellFounded_lt.min_mem {b : W | ∀ n, d n < b} hne
    have h2 : ∀ l, l < as → ∃ n, l < d n := by
      intro l hl
      have h3 : l ∉ {b : W | ∀ n, d n < b} := fun hmem =>
        wellFounded_lt.not_lt_min {b : W | ∀ n, d n < b} hmem hl
      simp only [mem_ofPred_eq, not_forall, not_lt] at h3
      obtain ⟨n, hn⟩ := h3
      exact ⟨n + 1, lt_of_le_of_lt hn (dmono n (n + 1) (Nat.lt_succ_self n))⟩
    have hP : PP as := by
      refine ⟨range d, countable_range d, ?_, ?_⟩
      · rintro s ⟨n, rfl⟩
        exact h1 n
      · intro b hb
        obtain ⟨n, hn⟩ := h2 b hb
        exact ⟨d n, ⟨n, rfl⟩, hn.le⟩
    set xs : {a : W // PP a} := ⟨as, hP⟩ with hxs
    have acc : ∀ t ∈ 𝓝 xs, ∃ n, ((f (g n) : D) : {a : W // PP a}) ∈ t := by
      intro t ht
      obtain ⟨u, hu, hut⟩ := (mem_nhds_induced Subtype.val xs t).1 ht
      obtain ⟨l, hl, hlu⟩ := exists_Ioc_subset_of_mem_nhds hu ⟨d 0, h1 0⟩
      obtain ⟨n, hn⟩ := h2 l hl
      refine ⟨n, hut ?_⟩
      show d n ∈ u
      exact hlu ⟨hn, (h1 n).le⟩
    have hxD : xs ∈ D := by
      rw [← hDc.closure_eq, mem_closure_iff_nhds]
      intro t ht
      obtain ⟨n, hn⟩ := acc t ht
      exact ⟨_, hn, (f (g n)).2⟩
    have hopen : IsOpen ({⟨xs, hxD⟩} : Set D) := isOpen_discrete _
    rw [isOpen_induced_iff] at hopen
    obtain ⟨t, ht, hpre⟩ := hopen
    have hxt : xs ∈ t := by
      have : (⟨xs, hxD⟩ : D) ∈ Subtype.val ⁻¹' t := by rw [hpre]; rfl
      exact this
    obtain ⟨n, hn⟩ := acc t (ht.mem_nhds hxt)
    have h5 : f (g n) ∈ Subtype.val ⁻¹' t := hn
    rw [hpre] at h5
    have h6 : f (g n) = ⟨xs, hxD⟩ := h5
    have h7 : d n = as := by
      show ((f (g n) : D) : {a : W // PP a}).1 = as
      rw [h6]
    exact absurd (h1 n) (by rw [h7]; exact lt_irrefl _)
  · have hanti : StrictAnti (fun n => w (g n)) := by
      intro m n hmn
      have h1 := not_lt.1 (hg m n hmn)
      rcases lt_or_eq_of_le h1 with h2 | h2
      · exact h2
      · have := g.injective (winj h2)
        omega
    exact not_strictAnti_of_wellFoundedLT _ hanti

end general

open Cardinal in
lemma bigH1 : ∀ S : Set (Order.succ Cardinal.continuum.{0}).ord.ToType, S.Countable →
    ∃ b, ∀ s ∈ S, s < b := by
  intro S hS
  by_contra hcon
  have h : ∀ b, ∃ s ∈ S, b ≤ s := by
    intro b
    by_contra hb
    apply hcon
    refine ⟨b, fun s hs => ?_⟩
    by_contra hsb
    exact hb ⟨s, hs, not_lt.1 hsb⟩
  have hW : Cardinal.mk (Order.succ Cardinal.continuum.{0}).ord.ToType = Order.succ Cardinal.continuum.{0} := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hcov : (Set.univ : Set (Order.succ Cardinal.continuum.{0}).ord.ToType) ⊆
      ⋃ s : S, Set.Iic (s : (Order.succ Cardinal.continuum.{0}).ord.ToType) := by
    intro b _
    obtain ⟨s, hs, hbs⟩ := h b
    exact Set.mem_iUnion.2 ⟨⟨s, hs⟩, hbs⟩
  have hIic : ∀ s : S, Cardinal.mk (Set.Iic (s : (Order.succ Cardinal.continuum.{0}).ord.ToType)) ≤
      Cardinal.continuum.{0} := by
    intro s
    rw [← Set.Iio_insert]
    have h1 : Cardinal.mk (Set.Iio (s : (Order.succ Cardinal.continuum.{0}).ord.ToType)) <
        Order.succ Cardinal.continuum.{0} := by
      simpa using Cardinal.mk_Iio_lt (s : (Order.succ Cardinal.continuum.{0}).ord.ToType)
    have h2 := Order.lt_succ_iff.1 h1
    calc _ ≤ Cardinal.mk (Set.Iio (s : (Order.succ Cardinal.continuum.{0}).ord.ToType)) + 1 :=
          Cardinal.mk_insert_le
      _ ≤ Cardinal.continuum + 1 := by gcongr
      _ = Cardinal.continuum := Cardinal.add_one_of_aleph0_le Cardinal.aleph0_le_continuum
  have hfin : Order.succ Cardinal.continuum.{0} ≤ Cardinal.continuum.{0} := by
    calc Order.succ Cardinal.continuum.{0}
        = Cardinal.mk (Set.univ : Set (Order.succ Cardinal.continuum.{0}).ord.ToType) := by
          rw [Cardinal.mk_univ, hW]
      _ ≤ Cardinal.mk (⋃ s : S, Set.Iic (s : (Order.succ Cardinal.continuum.{0}).ord.ToType)) :=
          Cardinal.mk_le_mk_of_subset hcov
      _ ≤ Cardinal.sum fun s : S =>
            Cardinal.mk (Set.Iic (s : (Order.succ Cardinal.continuum.{0}).ord.ToType)) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum fun _ : S => Cardinal.continuum.{0} := Cardinal.sum_le_sum _ _ hIic
      _ = Cardinal.mk S * Cardinal.continuum := Cardinal.sum_const' _ _
      _ ≤ Cardinal.aleph0 * Cardinal.continuum := by
          gcongr
          exact hS.le_aleph0
      _ = Cardinal.continuum := Cardinal.aleph0_mul_continuum
  exact absurd (Order.lt_succ Cardinal.continuum.{0}) (not_lt.2 hfin)

end OMA.W215

open OMA.S_mo_455975 OMA.W215 in
theorem OMA.solution : type_of% @OMA.S_mo_455975.main := by
  let _ : TopologicalSpace (Order.succ Cardinal.continuum.{0}).ord.ToType :=
    Preorder.topology _
  have : OrderTopology (Order.succ Cardinal.continuum.{0}).ord.ToType := ⟨rfl⟩
  refine ⟨{a : (Order.succ Cardinal.continuum.{0}).ord.ToType // PP a}, inferInstance,
    inferInstance, extent bigH1, pointsG bigH1, ?_⟩
  have h1 := Cardinal.mk_le_of_injective (sc_inj bigH1)
  rw [Cardinal.mk_toType, Cardinal.card_ord] at h1
  exact lt_of_lt_of_le (Order.lt_succ Cardinal.continuum.{0}) h1

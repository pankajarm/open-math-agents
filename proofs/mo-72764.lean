import OMAStatements.S_mo_72764
import Mathlib
-- Credit: @pankajarm

namespace OMA.X72764

open Filter Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]

/-- An open set containing the fibre over `o` eventually contains every nearby fibre. -/
theorem fibres_eventually_in (f : X → T) (o : T) (hcl : IsClosedMap f) (S : Set X)
    (hS : IsOpen S) (hfib : ∀ x, f x = o → x ∈ S) :
    ∀ᶠ t in 𝓝 o, ∀ x, f x = t → x ∈ S := by
  have hc : IsClosed (f '' Sᶜ) := hcl _ hS.isClosed_compl
  have ho : o ∉ f '' Sᶜ := by
    rintro ⟨x, hx, hxo⟩
    exact hx (hfib x hxo)
  filter_upwards [hc.isOpen_compl.mem_nhds ho] with t ht x hx
  by_contra hxS
  exact ht ⟨x, hxS, hx⟩

theorem slice_connected (f : X → T) (o : T) (hf : Continuous f) (hcl : IsClosedMap f)
    (hloc : OMA.S_mo_72764.LocalArcs f o) (Wi : Set X) (hWi : IsOpen Wi)
    (Wo : Set X) (hWo : IsOpen Wo) (hdisj : Disjoint Wi Wo)
    (hcov : ∀ x, f x = o → x ∈ Wi ∨ x ∈ Wo)
    (hA : IsConnected (OMA.S_mo_72764.slice f Wi o)) :
    ∀ᶠ t in 𝓝 o, IsConnected (OMA.S_mo_72764.slice f Wi t) := by
  classical
  obtain ⟨x0, hx0⟩ := hA.nonempty
  obtain ⟨U0, hU0o, hx0U0, hU0W, hU0ev⟩ := hloc x0 hx0.2 Wi hWi hx0.1
  let p : T → X := fun t =>
    if h : (OMA.S_mo_72764.slice f U0 t).Nonempty then h.some else x0
  let K : T → Set X := fun t =>
    connectedComponentIn (OMA.S_mo_72764.slice f Wi t) (p t)
  have hsl_mono : ∀ {U V : Set X}, U ⊆ V → ∀ t,
      OMA.S_mo_72764.slice f U t ⊆ OMA.S_mo_72764.slice f V t :=
    fun hUV t y hy => ⟨hUV hy.1, hy.2⟩
  -- key lemma: a connected slice of a subset of Wi meeting K t lies in K t
  have hinK : ∀ (S : Set X) t, IsPreconnected S → S ⊆ OMA.S_mo_72764.slice f Wi t →
      (S ∩ K t).Nonempty → S ⊆ K t := by
    intro S t hS hSW ⟨y, hyS, hyK⟩
    have h1 := hS.subset_connectedComponentIn hyS hSW
    rw [← connectedComponentIn_eq hyK] at h1
    exact h1
  have hU0K : ∀ᶠ t in 𝓝 o, OMA.S_mo_72764.slice f U0 t ⊆ K t ∧
      p t ∈ OMA.S_mo_72764.slice f Wi t := by
    filter_upwards [hU0ev] with t ht
    have hne := ht.nonempty
    have hp : p t ∈ OMA.S_mo_72764.slice f U0 t := by
      simp only [p, dif_pos hne]
      exact hne.some_mem
    exact ⟨ht.isPreconnected.subset_connectedComponentIn hp (hsl_mono hU0W t),
      hsl_mono hU0W t hp⟩
  let u : Set X := {z | ∃ U : Set X, IsOpen U ∧ z ∈ U ∧
    ∀ᶠ t in 𝓝 o, OMA.S_mo_72764.slice f U t ⊆ K t}
  let v : Set X := {z | ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ U ⊆ Wi ∧
    (∀ᶠ t in 𝓝 o, IsConnected (OMA.S_mo_72764.slice f U t)) ∧
    ¬ ∀ᶠ t in 𝓝 o, OMA.S_mo_72764.slice f U t ⊆ K t}
  have hu : IsOpen u := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨U, hU, hzU, hev⟩
    exact ⟨U, fun y hy => ⟨U, hU, hy, hev⟩, hU, hzU⟩
  have hv : IsOpen v := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨U, hU, hzU, hUW, hev, hn⟩
    exact ⟨U, fun y hy => ⟨U, hU, hy, hUW, hev, hn⟩, hU, hzU⟩
  have hAuv : OMA.S_mo_72764.slice f Wi o ⊆ u ∪ v := by
    intro z hz
    obtain ⟨U, hU, hzU, hUW, hev⟩ := hloc z hz.2 Wi hWi hz.1
    by_cases h : ∀ᶠ t in 𝓝 o, OMA.S_mo_72764.slice f U t ⊆ K t
    · exact Or.inl ⟨U, hU, hzU, h⟩
    · exact Or.inr ⟨U, hU, hzU, hUW, hev, h⟩
  have hAdisj : ∀ z ∈ OMA.S_mo_72764.slice f Wi o, z ∈ u → z ∉ v := by
    rintro z hz ⟨U1, hU1, hzU1, hev1⟩ ⟨U2, hU2, hzU2, hU2W, hev2, hn⟩
    apply hn
    obtain ⟨U', hU', hzU', hU'sub, hev'⟩ :=
      hloc z hz.2 (U1 ∩ U2) (hU1.inter hU2) ⟨hzU1, hzU2⟩
    filter_upwards [hev1, hev2, hev'] with t h1 h2 h3
    obtain ⟨y, hy⟩ := h3.nonempty
    apply hinK _ t h2.isPreconnected (hsl_mono hU2W t)
    exact ⟨y, hsl_mono (fun a ha => (hU'sub ha).2) t hy,
      h1 (hsl_mono (fun a ha => (hU'sub ha).1) t hy)⟩
  have hx0u : x0 ∈ u := ⟨U0, hU0o, hx0U0, hU0K.mono fun t ht => ht.1⟩
  have hAu : OMA.S_mo_72764.slice f Wi o ⊆ u := by
    rcases isPreconnected_iff_subset_of_disjoint.mp hA.isPreconnected u v hu hv hAuv
      (by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hz hzu hzv
        exact hAdisj z hz hzu hzv) with h | h
    · exact h
    · exact absurd (h hx0) (hAdisj x0 hx0 hx0u)
  -- the good set
  let G : Set X := {z | ∃ V : Set X, IsOpen V ∧ z ∈ V ∧ ∀ y ∈ V, y ∈ Wi → y ∈ K (f y)}
  have hG : IsOpen G := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨V, hV, hzV, hgood⟩
    exact ⟨V, fun y hy => ⟨V, hV, hy, hgood⟩, hV, hzV⟩
  have hfibG : ∀ x, f x = o → x ∈ G := by
    intro z hz
    rcases hcov z hz with hzW | hzW
    · obtain ⟨U, hU, hzU, hev⟩ := hAu ⟨hzW, hz⟩
      obtain ⟨N, hN, hNo, hNo'⟩ := mem_nhds_iff.mp hev
      refine ⟨U ∩ f ⁻¹' N, hU.inter (hNo.preimage hf), ⟨hzU, by simpa [hz] using hNo'⟩, ?_⟩
      rintro y ⟨hyU, hyN⟩ _
      exact hN hyN ⟨hyU, rfl⟩
    · refine ⟨Wo, hWo, hzW, fun y hy hyW => ?_⟩
      exact absurd hy (Set.disjoint_left.mp hdisj hyW)
  filter_upwards [fibres_eventually_in f o hcl G hG hfibG, hU0K] with t hGt hK
  have heq : OMA.S_mo_72764.slice f Wi t = K t := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨V, _, hyV, hgood⟩ := hGt y hy.2
      have := hgood y hyV hy.1
      rwa [hy.2] at this
    · exact connectedComponentIn_subset _ _
  rw [heq]
  exact isConnected_connectedComponentIn_iff.mpr hK.2

theorem solution' :
    ∀ {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
      (f : X → T) (o : T) (n : ℕ) (W : Fin n → Set X),
    Continuous f → IsClosedMap f → OMA.S_mo_72764.LocalArcs f o →
    (∀ i, IsOpen (W i)) → (∀ i j x, x ∈ W i → x ∈ W j → i = j) →
    (∀ x, f x = o → ∃ i, x ∈ W i) →
    (∀ i, IsConnected (OMA.S_mo_72764.slice f (W i) o)) →
    ∀ᶠ t in 𝓝 o,
      (∀ x, f x = t → ∃ i, x ∈ W i) ∧
      (∀ i, IsConnected (OMA.S_mo_72764.slice f (W i) t)) ∧
      (∀ i, ∀ x ∈ OMA.S_mo_72764.slice f (W i) t,
        connectedComponentIn (f ⁻¹' {t}) x = OMA.S_mo_72764.slice f (W i) t) ∧
      (∀ c g : ℕ, c ≤ n → (n : ℤ) - OMA.S_mo_72764.chi c g n ≤ 2 →
        (c = n ∧ g = 0 ∧ OMA.S_mo_72764.chi c g n = n) ∨
        (c + 1 = n ∧ g = 0 ∧ OMA.S_mo_72764.chi c g n = (n : ℤ) - 2) ∨
        (c = n ∧ g = 1 ∧ OMA.S_mo_72764.chi c g n = (n : ℤ) - 2)) := by
  intro X T _ _ f o n W hf hcl hloc hWo hWd hcov hconn
  have hUo : IsOpen (⋃ i, W i) := isOpen_iUnion hWo
  have ha := fibres_eventually_in f o hcl (⋃ i, W i) hUo
    (fun x hx => Set.mem_iUnion.mpr (hcov x hx))
  have hb : ∀ᶠ t in 𝓝 o, ∀ i, IsConnected (OMA.S_mo_72764.slice f (W i) t) := by
    rw [eventually_all]
    intro i
    apply slice_connected f o hf hcl hloc (W i) (hWo i) (⋃ j ∈ ({i}ᶜ : Set (Fin n)), W j)
      (isOpen_biUnion fun j _ => hWo j)
    · rw [Set.disjoint_left]
      intro x hx hx'
      simp only [Set.mem_iUnion] at hx'
      obtain ⟨j, hj, hxj⟩ := hx'
      exact hj (hWd j i x hxj hx)
    · intro x hx
      obtain ⟨j, hj⟩ := hcov x hx
      by_cases hji : j = i
      · subst hji; exact Or.inl hj
      · right
        simp only [Set.mem_iUnion]
        exact ⟨j, hji, hj⟩
    · exact hconn i
  filter_upwards [ha, hb] with t hat hbt
  refine ⟨fun x hx => Set.mem_iUnion.mp (hat x hx), hbt, ?_, ?_⟩
  · intro i x hx
    apply Set.Subset.antisymm
    · have hpre := isPreconnected_connectedComponentIn (F := f ⁻¹' {t}) (x := x)
      have hsub : connectedComponentIn (f ⁻¹' {t}) x ⊆
          W i ∪ (⋃ j ∈ ({i}ᶜ : Set (Fin n)), W j) := by
        intro y hy
        have hyt : f y = t := (connectedComponentIn_subset _ _ hy : y ∈ f ⁻¹' {t})
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hat y hyt)
        by_cases hji : j = i
        · subst hji; exact Or.inl hj
        · right
          simp only [Set.mem_iUnion]
          exact ⟨j, hji, hj⟩
      have hWi := hpre.subset_left_of_subset_union (hWo i)
        (isOpen_biUnion fun j _ => hWo j)
        (by
          rw [Set.disjoint_left]
          intro y hy hy'
          simp only [Set.mem_iUnion] at hy'
          obtain ⟨j, hj, hyj⟩ := hy'
          exact hj (hWd j i y hyj hy)) hsub
        ⟨x, mem_connectedComponentIn hx.2, hx.1⟩
      intro y hy
      exact ⟨hWi hy, connectedComponentIn_subset _ _ hy⟩
    · exact (hbt i).isPreconnected.subset_connectedComponentIn hx (fun y hy => hy.2)
  · intro c g hc h
    unfold OMA.S_mo_72764.chi at *
    omega

end OMA.X72764

theorem OMA.solution : type_of% @OMA.S_mo_72764.main := @OMA.X72764.solution'

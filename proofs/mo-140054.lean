import OMAStatements.S_mo_140054
import Mathlib

namespace OMA_H_S
open Cardinal OMA.S_mo_140054

lemma restr (Y : Type) (κ : Cardinal.{0}) (μ : Measures Y) (A : Set (ℕ → ℕ)) (W : Set Y)
    (h : Represents κ μ A) (hW : ∀ n s, {f : Fin n → Y | ∀ i, f i ∈ W} ∈ μ n s) :
    ∃ ν : Measures W, Represents κ ν A := by
  obtain ⟨hc, hcomp, hA⟩ := h
  let g : ∀ n, (Fin n → W) → (Fin n → Y) := fun n f i => (f i).1
  have inj : ∀ n, Function.Injective (g n) := fun n a b hab =>
    funext fun i => Subtype.ext (congrFun hab i)
  have large : ∀ n s, Set.range (g n) ∈ μ n s := fun n s =>
    Filter.mem_of_superset (hW n s) (fun f hf => ⟨fun i => ⟨f i, hf i⟩, rfl⟩)
  let ν : Measures W := fun n s => (μ n s).comap (inj n) (large n s)
  have memν : ∀ n s (S : Set (Fin n → W)), S ∈ ν n s ↔ g n '' S ∈ μ n s :=
    fun n s S => Ultrafilter.mem_comap _ (inj n) (large n s)
  have mapν : ∀ n s, Filter.map (g n) (ν n s : Filter (Fin n → W)) = (μ n s : Filter _) := by
    intro n s
    change Filter.map (g n) (Filter.comap (g n) (μ n s : Filter _)) = _
    exact Filter.map_comap_of_mem (large n s)
  have pre : ∀ n s (Z : Set (Fin n → Y)), Z ∈ μ n s → g n ⁻¹' Z ∈ ν n s := by
    intro n s Z hZ
    rw [memν, Set.image_preimage_eq_inter_range]
    exact Filter.inter_mem hZ (large n s)
  refine ⟨ν, ?_, ?_, ?_⟩
  · intro m n hmn s
    apply Ultrafilter.coe_injective
    apply Filter.map_injective (inj m)
    rw [mapν, Ultrafilter.coe_map, Filter.map_map]
    have : g m ∘ (fun f : Fin n → W => f ∘ Fin.castLE hmn)
        = (fun f : Fin n → Y => f ∘ Fin.castLE hmn) ∘ g n := rfl
    rw [this, ← Filter.map_map, mapν, ← Ultrafilter.coe_map, hc m n hmn s]
  · intro n s
    have := hcomp n s
    constructor
    intro S hS hmem
    change ⋂₀ S ∈ ν n s
    rw [memν]
    have h1 : (⋂ t ∈ S, g n '' t) ∈ (μ n s : Filter _) :=
      (Filter.cardinal_bInter_mem hS).2 (fun t ht => (memν n s t).1 (hmem t ht))
    refine Filter.mem_of_superset (Filter.inter_mem h1 (large n s)) ?_
    rintro y ⟨hy, a, rfl⟩
    refine ⟨a, fun t ht => ?_, rfl⟩
    obtain ⟨b, hb, hab⟩ := Set.mem_iInter₂.1 hy t ht
    exact inj n hab ▸ hb
  · rw [hA]
    ext x
    constructor
    · intro hx Z hZ
      obtain ⟨f, hf⟩ := hx (fun n => g n '' Z n) (fun n => (memν _ _ _).1 (hZ n))
      have hfW : ∀ i, f i ∈ W := by
        intro i
        obtain ⟨a, _, ha⟩ := hf (i+1)
        have := congrFun ha (Fin.last i)
        simp [g] at this
        rw [← this]
        exact (a _).2
      refine ⟨fun i => ⟨f i, hfW i⟩, fun n => ?_⟩
      obtain ⟨a, ha, hab⟩ := hf n
      have : a = fun i : Fin n => (⟨f i, hfW i⟩ : W) := inj n hab
      exact this ▸ ha
    · intro hx Z hZ
      obtain ⟨f, hf⟩ := hx (fun n => g n ⁻¹' Z n) (fun n => pre _ _ _ (hZ n))
      exact ⟨fun i => (f i).1, fun n => hf n⟩

end OMA_H_S

open Cardinal OMA.S_mo_140054 in
theorem OMA.solution : type_of% @OMA.S_mo_140054.main := by
  refine ⟨?_, OMA_H_S.restr, ?_, ?_⟩
  · intro Y κ μ A h hκ
    classical
    obtain ⟨hc, hcomp, hA⟩ := h
    have hW : ∀ x : ℕ → ℕ, ∃ W : ∀ n : ℕ, Set (Fin n → Y), (∀ n, W n ∈ μ n (fun i => x i)) ∧
        (x ∉ A → ¬ ∃ f : ℕ → Y, ∀ n, (fun i : Fin n => f i) ∈ W n) := by
      intro x
      by_cases hx : x ∈ A
      · exact ⟨fun _ => Set.univ, fun _ => Filter.univ_mem, fun h => absurd hx h⟩
      · have : ¬ TowerComplete μ x := by
          rw [hA] at hx
          exact hx
        unfold TowerComplete at this
        push Not at this
        obtain ⟨Z, hZ, hn⟩ := this
        refine ⟨Z, hZ, fun _ ⟨f, hf⟩ => ?_⟩
        obtain ⟨n, hn⟩ := hn f
        exact hn (hf n)
    choose W hW1 hW2 using hW
    have hR : #(ℕ → ℕ) < κ := by
      have : #(ℕ → ℕ) = continuum := by simp
      rwa [this]
    refine ⟨fun n s => ⋂ x : ℕ → ℕ, if (fun i : Fin n => x i) = s then W x n else Set.univ, ?_, ?_⟩
    · intro n s
      have := hcomp n s
      refine (Filter.cardinal_iInter_mem (l := (μ n s).toFilter) hR).2 (fun x => ?_)
      split_ifs with h
      · subst h
        exact hW1 x n
      · exact Filter.univ_mem
    · intro x
      constructor
      · intro hx
        rw [hA] at hx
        refine hx _ (fun n => ?_)
        have := hcomp n (fun i => x i)
        refine (Filter.cardinal_iInter_mem (l := (μ n (fun i => x i)).toFilter) hR).2 (fun y => ?_)
        split_ifs with h
        · rw [← h]
          exact hW1 y n
        · exact Filter.univ_mem
      · rintro ⟨f, hf⟩
        by_contra hx
        refine hW2 x hx ⟨f, fun n => ?_⟩
        have := Set.mem_iInter.1 (hf n) x
        simpa using this
  · intro κ lam A hreg hunc
    constructor
    · rintro ⟨Y, μ, _, hn, h⟩
      refine ⟨Y, μ, h, fun n s => ⟨Set.univ, Filter.univ_mem, ?_⟩⟩
      rw [Cardinal.mk_univ]
      exact hn n
    · rintro ⟨Y, μ, h, hE⟩
      choose E hE1 hE2 using hE
      let W : Set Y := ⋃ p : (Σ n : ℕ, (Fin n → ℕ)), ⋃ f ∈ E p.1 p.2, Set.range f
      have hW : #W < lam := by
        refine (card_iUnion_lt_iff_forall_of_isRegular hreg
          (lt_of_le_of_lt Cardinal.mk_le_aleph0 hunc)).2 (fun p => ?_)
        refine (card_biUnion_lt_iff_forall_of_isRegular hreg (hE2 _ _)).2 (fun f _ => ?_)
        exact lt_trans (Set.finite_range f).lt_aleph0 hunc
      obtain ⟨ν, hν⟩ := OMA_H_S.restr Y κ μ A W h (fun n s =>
        Filter.mem_of_superset (hE1 n s) (fun f hf i =>
          Set.mem_iUnion.2 ⟨⟨n, s⟩, Set.mem_iUnion₂.2 ⟨f, hf, i, rfl⟩⟩))
      refine ⟨W, ν, hW, fun n => ?_, hν⟩
      rw [Cardinal.mk_arrow]
      simp only [Cardinal.lift_id, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.power_natCast]
      rcases lt_or_ge (#W) ℵ₀ with h0 | h0
      · exact (Cardinal.power_lt_aleph0 h0 (Cardinal.natCast_lt_aleph0)).trans hunc
      · exact (Cardinal.power_nat_le h0).trans_lt hW
  · intro X κ u hu hs E hE
    by_contra hlt
    have h1 : (⋂ y ∈ E, ({y}ᶜ : Set X)) ∈ (u : Filter X) :=
      (Filter.cardinal_bInter_mem (not_le.1 hlt)).2 (fun y _ => Ultrafilter.compl_mem_iff_notMem.2 (hs y))
    obtain ⟨z, hz, hzE⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem h1 hE)
    exact Set.mem_iInter₂.1 hz z hzE rfl

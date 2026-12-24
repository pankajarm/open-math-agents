import OMAStatements.S_mo_462104
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462104.main := by
  intro k G U V W H _ _ _ _ _ _ _ _ _ _ R D E q a b c hED hq hker hbD hEb hb1 hbm hreg
  have hmem : ∀ g (x : LinearMap.ker E), b g x.val ∈ LinearMap.ker E := by
    intro g x
    rw [LinearMap.mem_ker, hEb, LinearMap.mem_ker.mp x.2, map_zero]
  let B : G → LinearMap.ker E →ₗ[k] LinearMap.ker E := fun g =>
    LinearMap.codRestrict (LinearMap.ker E) ((b g).comp (LinearMap.ker E).subtype) (hmem g)
  have hB : ∀ g x, (B g x).val = b g x.val := fun _ _ => rfl
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hqs : ∀ x, q (s x) = x := fun x => by
    have := LinearMap.congr_fun hs x
    simpa using this
  have hwd : ∀ g x y, q x = q y → q (B g x) = q (B g y) := by
    intro g x y h
    have h0 : q (x - y) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨u, hu⟩ := (hker _).mp h0
    have : q (B g (x - y)) = 0 := by
      apply (hker _).mpr
      refine ⟨a g u, ?_⟩
      rw [hB, ← hu, hbD]
    rw [map_sub, map_sub, sub_eq_zero] at this
    exact this
  let r : G → H →ₗ[k] H := fun g => q.comp ((B g).comp s)
  have hr : ∀ g x, r g (q x) = q (B g x) := fun g x => hwd g _ _ (hqs _)
  refine ⟨r, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g x y h
    rw [hr]
    congr 1
    exact Subtype.ext h
  · intro x
    obtain ⟨y, rfl⟩ := hq x
    rw [hr]
    congr 1
    exact Subtype.ext (hb1 _)
  · intro g h x
    obtain ⟨y, rfl⟩ := hq x
    rw [hr, hr, hr]
    congr 1
    exact Subtype.ext (hbm _ _ _)
  · intro x l
    obtain ⟨L, hL⟩ := LinearMap.exists_extend (l.comp q)
    have : (fun g => l (r g x)) = fun g => L (b g (s x).val) := by
      funext g
      have := LinearMap.congr_fun hL (B g (s x))
      simpa [r, hB] using this.symm
    rw [this]
    exact hreg _ _
  · intro r' hr'
    funext g
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := hq x
    rw [hr]
    exact hr'.1 g y (B g y) rfl

import OMAStatements.S_mo_406268
import Mathlib.Topology.Maps.Basic

theorem OMA.solution : type_of% @OMA.S_mo_406268.main := by
  intro T M F K _ _ q hq a ha n hn hper flag hflag i j hij hai pl iso null realizes trivial
    H1 H2 H3 H4 H5 H6
  have hs := hq.surjective
  let s := Function.surjInv hs
  have hqs : ∀ m, q (s m) = m := Function.surjInv_eq hs
  let gf : M → M := fun m => q (a (s m))
  let hf : M → M := fun m => q (a.symm (s m))
  have hgf : ∀ x, gf (q x) = q (a x) := fun x => (ha _ _).mp (hqs (q x))
  have hhf : ∀ x, hf (q x) = q (a.symm x) := fun x => by
    show q (a.symm (s (q x))) = q (a.symm x)
    rw [ha, a.apply_symm_apply, a.apply_symm_apply]
    exact hqs (q x)
  have hgc : Continuous gf := by
    rw [hq.continuous_iff]
    have : gf ∘ q = q ∘ a := funext hgf
    rw [this]
    exact hq.continuous.comp a.continuous
  have hhc : Continuous hf := by
    rw [hq.continuous_iff]
    have : hf ∘ q = q ∘ a.symm := funext hhf
    rw [this]
    exact hq.continuous.comp a.symm.continuous
  let g : M ≃ₜ M :=
    { toFun := gf
      invFun := hf
      left_inv := fun m => by
        obtain ⟨x, rfl⟩ := hs m
        rw [hgf, hhf, a.symm_apply_apply]
      right_inv := fun m => by
        obtain ⟨x, rfl⟩ := hs m
        rw [hhf, hgf, a.apply_symm_apply]
      continuous_toFun := hgc
      continuous_invFun := hhc }
  have hg : ∀ x, g (q x) = q (a x) := hgf
  have hgit : ∀ (k : Nat) x, (⇑g)^[k] (q x) = q ((⇑a)^[k] x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, hg, Function.iterate_succ_apply' a]
  have hgn : ∀ y, (⇑g)^[n] y = y := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    rw [hgit, hper]
  have hnull : ¬ null g := by
    intro hng
    obtain ⟨b, h, hiso, hbh⟩ := H2 g (H1 g hg) ⟨n, hn, hgn⟩
    have hnh := H3 g b h hng hbh
    have hid := H4 h hiso hnh
    have hgid : ∀ y, g y = y := fun y => b.injective (by rw [hbh, hid])
    apply hij
    apply hflag
    show q (flag i) = q (flag j)
    rw [← hai, ← hg, hgid]
  obtain ⟨k, hk⟩ := H5 g
  exact ⟨g, k, hg, hgn, hnull, hk, fun ht => hnull (H6 k g hk ht)⟩

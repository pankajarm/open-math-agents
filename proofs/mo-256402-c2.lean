import OMAStatements.S_mo_256402_c2
import Mathlib.Algebra.Module.Torsion.Free

open OMA.S_mo_256402_c2

namespace AbelianLayer

private lemma torsion {X Q : Type} [Group X] [AddCommGroup Q] [Module ℚ Q]
    (w : X → Q) (hw : Layer w)
    (h : Subgroup.closure {x : X | ∃ n : ℕ, n ≠ 0 ∧ x^n = 1} = ⊤) : Subsingleton Q := by
  have one : w 1 = 0 := by simpa using hw.1 1 1
  have val (x : X) : w x = 0 := by
    have hx : x ∈ Subgroup.closure {x : X | ∃ n : ℕ, n ≠ 0 ∧ x^n = 1} := by
      rw [h]; exact Subgroup.mem_top _
    refine Subgroup.closure_induction (p := fun t _ => w t = 0) ?_ one ?_ ?_ hx
    · rintro y ⟨n, hn, hy⟩
      have scale (m : ℕ) : w (y^m) = (m : ℚ) • w y := by
        induction m with
        | zero => simp [one]
        | succ m ih => rw [pow_succ, hw.1, ih, Nat.cast_succ, add_smul, one_smul]
      have he := scale n
      rw [hy, one] at he
      exact (smul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr hn)
    · intro y z _ _ hy hz
      rw [hw.1, hy, hz, add_zero]
    · intro y _ hy
      have e := hw.1 y⁻¹ y
      simpa [hy, one] using e.symm
  have idzero : (LinearMap.id : Q →ₗ[ℚ] Q) = 0 :=
    (hw.2 Q w hw.1).unique (fun _ => rfl) (fun x => (val x).symm)
  exact ⟨fun x y => (DFunLike.congr_fun idzero x).trans (DFunLike.congr_fun idzero y).symm⟩

end AbelianLayer

open AbelianLayer

theorem OMA.solution : type_of% @OMA.S_mo_256402_c2.main := by
  intro G H X V U _ _ _ _ _ _ _ p a b u v A B hp co hu hv ha hb N
  have surj := hp
  choose s hs using hp
  let w : X → (V ⧸ N) := fun x => N.mkQ (u (s x))
  have comp (g) : w (p g) = N.mkQ (u g) := by
    obtain ⟨t, ht, ht'⟩ := (co _ _).mp (hs (p g))
    apply sub_eq_zero.mp
    change N.mkQ (u (s (p g))) - N.mkQ (u g) = 0
    rw [← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨v t, by rw [LinearMap.sub_apply, ha, hb, ht, ht']⟩
  have hw : Layer w := by
    constructor
    · intro x y
      obtain ⟨g, rfl⟩ := surj x
      obtain ⟨h, rfl⟩ := surj y
      rw [← map_mul, comp, comp, comp, hu.1, map_add]
    · intro W _ _ f hf
      obtain ⟨l, hl, unique⟩ := hu.2 W (f ∘ p) (fun g h => by
        simp only [Function.comp_apply, map_mul, hf])
      have same : l.comp A = l.comp B := by
        have eq := hv.2 W (f ∘ p ∘ a) (fun g h => by
          simp only [Function.comp_apply, map_mul, hf])
        refine eq.unique (fun t => ?_) (fun t => ?_)
        · rw [LinearMap.comp_apply, ha, hl]; rfl
        · rw [LinearMap.comp_apply, hb, hl]
          exact congrArg f ((co _ _).mpr ⟨t,rfl,rfl⟩).symm
      have hk : N ≤ l.ker := by
        rintro _ ⟨y, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, sub_eq_zero]
        exact DFunLike.congr_fun same y
      refine ⟨N.liftQ l hk, ?_, ?_⟩
      · intro x
        obtain ⟨g, rfl⟩ := surj x
        rw [comp]
        exact hl g
      · intro l' hl'
        have he : l'.comp N.mkQ = l :=
          unique _ (fun g => by rw [LinearMap.comp_apply, ← comp, hl']; rfl)
        apply LinearMap.ext
        intro y
        obtain ⟨z, rfl⟩ := N.mkQ_surjective y
        exact DFunLike.congr_fun he z
  exact ⟨⟨w, hw, comp⟩, torsion w hw⟩

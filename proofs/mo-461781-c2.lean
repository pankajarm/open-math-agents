import OMAStatements.S_mo_461781_c2
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Basic

open OMA.S_mo_461781_c2

theorem OMA.solution : type_of% @OMA.S_mo_461781_c2.main := by
  classical
  intro G k _ _ B K χ n F w iw mono h0 _ cov hw nw fw avg
  have line (a : G → k) (ha : a ∈ F n) (fa : ∀ u : K, ∀ x, a (x * u.val) = a x) :
      a = a 1 • w := by
    funext g
    obtain ⟨b, u, rfl⟩ := iw g
    rw [Pi.smul_apply, smul_eq_mul, fa, fw]
    have e := cov a ha b 1
    have d := cov w hw b 1
    rw [mul_one] at e
    rw [mul_one, nw, mul_one] at d
    rw [e, d, mul_comm]
  have jump (i : ℕ) (hi : i < n) :
      spherical K F i ↔ w ∈ F (i+1) ∧ w ∉ F i := by
    constructor
    · rintro ⟨v, hv, nv, fv⟩
      obtain ⟨a, ha, fa, diff⟩ := avg v (mono hi hv)
      have hd : a - v ∈ F i :=
        Submodule.span_le.mpr (show Set.range (fun u : K => fun x => v (x * u.val) - v x)
          ⊆ F i from by rintro _ ⟨u, rfl⟩; exact fv u) diff
      have hnext : a ∈ F (i+1) := by
        simpa using (F (i+1)).add_mem (mono (Nat.le_succ i) hd) hv
      have hn : a ∉ F i := fun h => nv (by simpa using (F i).sub_mem h hd)
      have he := line a ha fa
      have nz : a 1 ≠ 0 := by
        intro z
        apply hn
        rw [he, z, zero_smul]
        exact (F i).zero_mem
      refine ⟨?_, fun h => hn (he.symm ▸ (F i).smul_mem (a 1) h)⟩
      have hh := (F (i+1)).smul_mem (a 1)⁻¹ hnext
      rw [show (a 1)⁻¹ • a = w by
        calc
          _ = (a 1)⁻¹ • (a 1 • w) := congrArg (fun x => (a 1)⁻¹ • x) he
          _ = _ := inv_smul_smul₀ nz w] at hh
      exact hh
    · rintro ⟨h, h'⟩
      refine ⟨w, h, h', fun u => ?_⟩
      have he : (fun x => w (x * u.val) - w x) = 0 := funext fun x => sub_eq_zero.mpr (fw u x)
      rw [he]
      exact (F i).zero_mem
  constructor
  · have hex : ∃ j, w ∈ F j := ⟨n, hw⟩
    have lo : Nat.find hex ≠ 0 := by
      intro h
      have hh := Nat.find_spec hex
      rw [h, h0, Submodule.mem_bot] at hh
      exact zero_ne_one ((congrFun hh 1).symm.trans nw)
    have hi := Nat.find_min' hex hw
    let i := Nat.find hex - 1
    have ei : i+1 = Nat.find hex := by dsimp [i]; omega
    have il : i < n := by omega
    have hnext : w ∈ F (i+1) := ei.symm ▸ Nat.find_spec hex
    have hn : w ∉ F i := Nat.find_min hex (by omega)
    refine ⟨i, ⟨il, (jump i il).mpr ⟨hnext, hn⟩⟩, ?_⟩
    rintro j ⟨jl, hj⟩
    obtain ⟨hu, hv⟩ := (jump j jl).mp hj
    rcases lt_trichotomy j i with h|h|h
    · exact (hn (mono h hu)).elim
    · exact h
    · exact (hv (mono h hnext)).elim
  · intro T Ω Rep Φ q p sat L hq hrel hL t
    have uniq (π : Rep) (hπ : L π = p t) : π = sat.symm (q t) := by
      obtain ⟨s, hs⟩ := hq (sat π)
      have he : sat.symm (q s) = π := by rw [hs, sat.symm_apply_apply]
      rw [← he, hL] at hπ
      rw [← he, (hrel s t).mp hπ]
    refine ⟨⟨_, hL t, uniq⟩, ?_⟩
    rintro hn ⟨e⟩
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have h : a = b := e.injective (Subtype.ext
      ((uniq _ (e a).property).trans (uniq _ (e b).property).symm))
    exact Nat.zero_ne_one (congrArg Fin.val h)

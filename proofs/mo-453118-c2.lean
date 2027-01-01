import OMAStatements.S_mo_453118_c2
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_453118_c2

private theorem kill {k : ℕ} (z : ZMod k) : k • z = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem unitFix {M : Type} [AddCommGroup M] {m n : ℕ} {r s : ℤ}
    (h : r*(m:ℤ)+s*n = 1) {x : M} (hx : n • x = 0) :
    (r*(m:ℤ)) • x = x := by
  have he := congrArg (fun i : ℤ => i • x) h
  change (r*(m:ℤ)+s*n) • x = (1:ℤ) • x at he
  rw [add_smul, mul_smul s, Nat.cast_smul_eq_nsmul, hx, smul_zero, add_zero, one_smul] at he
  exact he

theorem OMA.solution : type_of% @OMA.S_mo_453118_c2.main := by
  intro m n r s _ _ h K _ α σ hi hs hex
  have toN : ∀ x, σ x = 0 → n • x = 0 := by
    intro x hx
    obtain ⟨a,rfl⟩ := (hex x).mp hx
    rw [← map_nsmul, kill, map_zero]
  have proj : ∀ x, σ ((r*(m:ℤ)) • x) = 0 := by
    intro x
    rw [map_zsmul, mul_smul, Nat.cast_smul_eq_nsmul, kill, smul_zero]
  have crit : ∀ x, σ x = 0 ↔ n • x = 0 := by
    intro x
    refine ⟨toN x, fun hx => ?_⟩
    exact (congrArg σ (unitFix h hx)).symm.trans (proj x)
  have lift : ∀ x, ∃ a, α a = (r*(m:ℤ)) • x := fun x => (hex _).mp (proj x)
  let g := fun x => Classical.choose (lift x)
  have hg : ∀ x, α (g x) = (r*(m:ℤ)) • x := fun x => Classical.choose_spec (lift x)
  let ρ : K →+ ZMod n := {
    toFun := g
    map_zero' := hi (by rw [hg, smul_zero, map_zero])
    map_add' x y := hi (by rw [hg, map_add, hg, hg, smul_add]) }
  have un : ∀ φ : K →+ ZMod n, (∀ a, φ (α a) = a) → φ = ρ := by
    intro φ hφ
    apply AddMonoidHom.ext
    intro x
    have e := hφ (g x)
    rw [hg, map_zsmul, unitFix h (kill _)] at e
    exact e
  have h' : s*(n:ℤ) + r*m = 1 := (add_comm _ _).trans h
  have tor : ∀ x, m • ((s*(n:ℤ)) • x) = 0 ∧ σ ((s*(n:ℤ)) • x) = σ x := by
    intro x
    have hmx : n • (m • x) = 0 := toN _ (by rw [map_nsmul, kill])
    constructor
    · rw [smul_comm, mul_smul s, Nat.cast_smul_eq_nsmul, hmx, smul_zero]
    · rw [map_zsmul, unitFix h' (kill _)]
  refine ⟨crit, ⟨ρ, ?_, un⟩, ?_, ?_, tor⟩
  · intro a
    apply hi
    exact (hg (α a)).trans (unitFix h (by rw [← map_nsmul,kill,map_zero]))
  · intro φ hφ
    rw [un φ hφ]
    exact hg
  · intro c
    obtain ⟨x,rfl⟩ := hs c
    refine ⟨_, tor x, ?_⟩
    rintro y ⟨hy,he⟩
    have hk := toN (y-x) (by rw [map_sub,he,sub_self])
    have hz : (s*(n:ℤ)) • (y-x) = 0 := by
      rw [mul_smul, Nat.cast_smul_eq_nsmul, hk, smul_zero]
    rw [smul_sub, unitFix h' hy, sub_eq_zero] at hz
    exact hz

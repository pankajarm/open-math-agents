import OMAStatements.S_mo_333699_c2
import Mathlib

open OMA.S_mo_333699_c2

namespace W333699

variable {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

lemma pow_comm (N : V →ₗ[K] V) (N' : V' →ₗ[K] V') (f : V ≃ₗ[K] V') (c : K)
    (h : ∀ v, f (N v) = c • N' (f v)) (m : ℕ) (v : V) :
    f ((N ^ m) v) = c ^ m • (N' ^ m) (f v) := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, h, map_smul, smul_smul, ← pow_succ, pow_succ N',
      Module.End.mul_apply]

lemma map_ker (N : V →ₗ[K] V) (N' : V' →ₗ[K] V') (f : V ≃ₗ[K] V') (c : K) (hc : c ≠ 0)
    (h : ∀ v, f (N v) = c • N' (f v)) (m : ℕ) :
    (LinearMap.ker (N ^ m)).map (f : V →ₗ[K] V') = LinearMap.ker (N' ^ m) := by
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have := pow_comm N N' f c h m v
    rw [hv, map_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hc)
  · intro hw
    refine ⟨f.symm w, ?_, by simp⟩
    have := pow_comm N N' f c h m (f.symm w)
    rw [LinearEquiv.apply_symm_apply, hw, smul_zero] at this
    exact f.injective (by rw [this, map_zero])

lemma map_range (N : V →ₗ[K] V) (N' : V' →ₗ[K] V') (f : V ≃ₗ[K] V') (c : K) (hc : c ≠ 0)
    (h : ∀ v, f (N v) = c • N' (f v)) (m : ℕ) :
    (LinearMap.range (N ^ m)).map (f : V →ₗ[K] V') = LinearMap.range (N' ^ m) := by
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨c ^ m • f v, by rw [map_smul, pow_comm N N' f c h]⟩
  · rintro ⟨u, rfl⟩
    refine ⟨(N ^ m) ((c ^ m)⁻¹ • f.symm u), ⟨_, rfl⟩, ?_⟩
    rw [pow_comm N N' f c h, map_smul, LinearEquiv.apply_symm_apply, map_smul, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ hc), one_smul]

lemma pow_eq_zero_of_le (N : V →ₗ[K] V) (n m : ℕ) (hn : N ^ n = 0) (h : n ≤ m) : N ^ m = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, hn, zero_mul]

end W333699

open W333699 in
theorem OMA.solution : type_of% @OMA.S_mo_333699_c2.main := by
  intro K V V' _ _ _ _ _ N N' f c hc h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    unfold wmf
    simp only [Submodule.map_iSup]
    refine iSup_congr fun j => iSup_congr fun _ => ?_
    rw [Submodule.map_inf _ f.injective, map_ker N N' f c hc h, map_range N N' f c hc h]
  · intro k
    unfold wmf
    refine iSup₂_le fun j hj => ?_
    have hj' : k + 1 ≤ ((j + 1 : ℕ) : ℤ) := by push_cast; omega
    refine le_trans ?_ (le_iSup₂ (f := fun (j : ℕ) (_ : k + 1 ≤ (j : ℤ)) =>
      LinearMap.ker (N ^ (j + 1)) ⊓ LinearMap.range (N ^ ((j : ℤ) - (k + 1)).toNat)) (j + 1) hj')
    have he : (((j + 1 : ℕ) : ℤ) - (k + 1)).toNat = ((j : ℤ) - k).toNat := by
      push_cast; congr 1; ring
    rw [he]
    refine inf_le_inf_right _ ?_
    intro x hx
    simp only [LinearMap.mem_ker] at hx ⊢
    change ((N ^ (j + 1)) * N) x = 0
    rw [← pow_succ, pow_succ', Module.End.mul_apply, hx, map_zero]
  · intro k
    unfold wmf
    rw [Submodule.map_iSup]
    refine iSup_le fun j => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hj => ?_
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mem_range] at hx1 hx2
    obtain ⟨y, rfl⟩ := hx2
    cases j with
    | zero =>
      simp only [zero_add, pow_one, Nat.cast_zero, zero_sub] at hx1 ⊢
      rw [hx1]
      exact Submodule.zero_mem _
    | succ i =>
      have hi : k - 2 ≤ (i : ℤ) := by push_cast at hj; omega
      refine (le_iSup₂ (f := fun (j : ℕ) (_ : k - 2 ≤ (j : ℤ)) =>
        LinearMap.ker (N ^ (j + 1)) ⊓ LinearMap.range (N ^ ((j : ℤ) - (k - 2)).toNat)) i hi) ?_
      refine ⟨?_, ?_⟩
      · simp only [SetLike.mem_coe, LinearMap.mem_ker]
        rw [← Module.End.mul_apply, ← pow_succ]
        exact hx1
      · simp only [SetLike.mem_coe, LinearMap.mem_range]
        refine ⟨y, ?_⟩
        have he : ((i : ℤ) - (k - 2)).toNat = (((i + 1 : ℕ) : ℤ) - k).toNat + 1 := by
          push_cast at hj ⊢; omega
        rw [he, pow_succ', Module.End.mul_apply]
  · intro n hn
    refine ⟨?_, ?_⟩
    · intro k hk
      unfold wmf
      refine eq_top_iff.2 ?_
      refine le_trans ?_ (le_iSup₂ (f := fun (j : ℕ) (_ : (k : ℤ) ≤ (j : ℤ)) =>
        LinearMap.ker (N ^ (j + 1)) ⊓ LinearMap.range (N ^ ((j : ℤ) - (k : ℤ)).toNat)) k le_rfl)
      simp only [sub_self, Int.toNat_zero, pow_zero]
      rw [pow_eq_zero_of_le N n (k + 1) hn hk]
      simp [Module.End.one_eq_id]
    · intro k hk
      unfold wmf
      refine eq_bot_iff.2 (iSup₂_le fun j hj => ?_)
      have h0 : N ^ ((j : ℤ) - k).toNat = 0 := pow_eq_zero_of_le N n _ hn (by omega)
      rw [h0, LinearMap.range_zero]
      exact inf_le_right

import OMAStatements.S_mo_49402_c2
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Group

open MulAction OMA.S_mo_49402_c2

theorem OMA.solution : type_of% @OMA.S_mo_49402_c2.main := by
  classical
  intro G I K _ _ _ _ o r hr N hn h χ hχ sep
  let A (g : G) : Module.End K (I → K) :=
    { toFun := fun v i => (χ (step r hr g i) : K) * v (g⁻¹ • i)
      map_add' := by intro u v; funext i; exact mul_add _ _ _
      map_smul' := by
        intro c v
        funext i
        exact mul_left_comm _ c _ }
  have coc (a b : G) (i) :
      step r hr (a*b) i = step r hr a i * step r hr b (a⁻¹ • i) := by
    apply Subtype.ext
    change (r i)⁻¹ * (a*b) * r ((a*b)⁻¹ • i) =
      ((r i)⁻¹ * a * r (a⁻¹ • i)) * ((r (a⁻¹ • i))⁻¹ * b * r (b⁻¹ • a⁻¹ • i))
    rw [mul_inv_rev,mul_smul]
    group
  let ρ : G →* Module.End K (I → K) :=
    { toFun := A
      map_one' := by
        apply LinearMap.ext
        intro v
        funext i
        have e : step r hr 1 i = 1 := by apply Subtype.ext; simp [step]
        change (χ (step r hr 1 i) : K) * v ((1 : G)⁻¹ • i) = v i
        simp [e]
      map_mul' := by
        intro a b
        apply LinearMap.ext
        intro v
        funext i
        change (χ (step r hr (a*b) i) : K) * v ((a*b)⁻¹ • i) =
          (χ (step r hr a i) : K) * ((χ (step r hr b (a⁻¹ • i)) : K) * v (b⁻¹ • a⁻¹ • i))
        rw [coc,map_mul,Units.val_mul,mul_assoc,mul_inv_rev,mul_smul] }
  let w (n : N) i : K := χ (weight r N h n i)
  have diag (n : N) (v : I → K) (i : I) : ρ n.val v i = w n i * v i := by
    have fix : (r i)⁻¹ • (n.val • i) = o := by
      have H := mem_stabilizer_iff.mp (weight r N h n i).property
      change ((r i)⁻¹ * n.val * r i) • o = o at H
      rwa [mul_smul,hr,mul_smul] at H
    have e : n.val⁻¹ • i = i :=
      inv_smul_eq_iff.mpr ((inv_smul_eq_iff.mp fix).trans (hr i)).symm
    have t : step r hr n.val i = weight r N h n i := by
      apply Subtype.ext
      simp only [step,weight,e]
    change (χ (step r hr n.val i) : K) * v (n.val⁻¹ • i) = _
    rw [t,e]
  refine ⟨ρ,fun _ _ _ => rfl,diag,?_,?_⟩
  · intro v hv
    funext i
    obtain ⟨n,hn'⟩ := hχ
    let m : N := ⟨r i * n.val * (r i)⁻¹, hn.conj_mem _ n.property _⟩
    have ne : w m i ≠ 1 := by
      have e : weight r N h m i = ⟨n.val,h n.property⟩ := by
        apply Subtype.ext
        change (r i)⁻¹ * (r i * n.val * (r i)⁻¹) * r i = n.val
        group
      intro hw
      apply hn'
      rw [← e]
      exact Units.ext hw
    have he := (diag m v i).symm.trans (congrFun (hv m) i)
    exact (mul_eq_zero.mp (show (w m i - 1) * v i = 0 by rw [sub_mul,he,one_mul,sub_self])).resolve_left
      (sub_ne_zero.mpr ne)
  · intro W hw
    by_cases hW : W = ⊥
    · exact Or.inl hW
    right
    obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! e
      exact hv0 (funext e)
    have one (i : I) (c : K) : Pi.single i c ∈ W := by
      have kill (s : Finset I) : ∃ z ∈ W, z i ≠ 0 ∧ ∀ k ∈ s, i ≠ k → z k = 0 := by
        induction s using Finset.induction_on with
        | empty =>
          let g := r i * (r j)⁻¹
          have e : g⁻¹ • i = j := by
            rw [inv_smul_eq_iff,show g = r i * (r j)⁻¹ from rfl,mul_smul,show (r j)⁻¹ • j = o from
              inv_smul_eq_iff.mpr (hr j).symm,hr]
          refine ⟨ρ g v, hw _ _ hv, ?_, by simp⟩
          change (χ (step r hr g i) : K) * v (g⁻¹ • i) ≠ 0
          rw [e]
          exact mul_ne_zero (Units.ne_zero _) hj
        | insert l s _ ih =>
          obtain ⟨z,hz,hzi,hs⟩ := ih
          by_cases il : i = l
          · subst l
            exact ⟨z,hz,hzi,fun k hk ik => hs k ((Finset.mem_insert.mp hk).resolve_left (Ne.symm ik)) ik⟩
          obtain ⟨n,hn'⟩ := sep i l il
          refine ⟨ρ n.val z - w n l • z, W.sub_mem (hw _ _ hz) (W.smul_mem _ hz),?_,?_⟩
          · rw [Pi.sub_apply,diag,Pi.smul_apply,smul_eq_mul,← sub_mul]
            exact mul_ne_zero (sub_ne_zero.mpr (fun e => hn' (Units.ext e))) hzi
          · intro k hk ik
            rw [Pi.sub_apply,diag,Pi.smul_apply,smul_eq_mul]
            rcases Finset.mem_insert.mp hk with rfl|hk
            · rw [sub_self]
            · rw [hs k hk ik,mul_zero,mul_zero,sub_self]
      obtain ⟨z,hz,hzi,hs⟩ := kill Finset.univ
      have eq : Pi.single i c = (c / z i) • z := by
        funext k
        by_cases ik : i = k
        · subst k
          rw [Pi.single_eq_same,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hzi]
        · rw [Pi.single_eq_of_ne (Ne.symm ik),Pi.smul_apply,hs k (Finset.mem_univ _) ik,smul_zero]
      rw [eq]
      exact W.smul_mem _ hz
    apply top_unique
    intro y _
    rw [← Finset.univ_sum_single y]
    exact W.sum_mem fun i _ => one i (y i)

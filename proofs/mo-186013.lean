import OMAStatements.S_mo_186013
import Mathlib

open scoped Manifold ContDiff Topology unitInterval
open Filter Set OMA.S_mo_186013.SemiFlat

theorem OMA.solution : type_of% @OMA.S_mo_186013.main := by
  classical
  intro E _ _ H _ J V _ _ _ ι L D hc
  rcases hc with ⟨B, hB, P, hp, p, cov, ⟨r, rn, rl, rg⟩, fixed⟩
  have nz i a (ha : p a ∈ B.U i) : r i a ≠ 0 := by
    intro he
    simpa [he] using rn i a ha
  have lg i j x (hi : x ∈ B.U i) (hj : x ∈ B.U j) :
      B.g i j =ᶠ[𝓝 x] fun _ => B.g i j x := by
    rcases fixed x with ⟨a, _⟩
    have ha : p a.val = x := a.property
    have hai : p a.val ∈ B.U i := by simpa only [ha] using hi
    have haj : p a.val ∈ B.U j := by simpa only [ha] using hj
    have hh : ∀ᶠ b in 𝓝 a.val, p b ∈ B.U i ∧ p b ∈ B.U j ∧
        r i b = r i a.val ∧ r j b = r j a.val :=
      ((B.opened i).mem_nhds hai |> cov.continuous.continuousAt.eventually).and
        (((B.opened j).mem_nhds haj |> cov.continuous.continuousAt.eventually).and
          ((rl i _ hai).and (rl j _ haj)))
    rcases mem_nhds_iff.mp hh with ⟨U, hU, hUo, haU⟩
    have hxU : x ∈ p '' U := ⟨a.val, haU, ha⟩
    filter_upwards [(cov.isOpenMap U hUo).mem_nhds hxU] with y hy
    rcases hy with ⟨b, hb, rfl⟩
    obtain ⟨bi, bj, ei, ej⟩ := hU hb
    have h₁ := rg i j b bi bj
    rw [ei, ej] at h₁
    have h₂ := rg i j a.val hai haj
    rw [ha] at h₂
    exact mul_right_cancel₀ (nz j _ haj) (h₁.symm.trans h₂)
  let C : Connection B :=
    { A := fun _ _ => 0
      smooth := by
        intro i
        simpa only [ContinuousLinearMap.zero_apply] using
          (contMDiffOn_const (c := (0 : ℂ)) :
            ContMDiffOn J.tangent 𝓘(ℝ, ℂ) ∞ (fun _ : TangentBundle J V => (0 : ℂ))
              {q | q.1 ∈ B.U i})
      skew := by simp
      glue := by
        intro i j x hi hj v
        have hd : mfderiv J 𝓘(ℝ, ℂ) (B.g i j) x =
            mfderiv J 𝓘(ℝ, ℂ) (fun _ => B.g i j x) x :=
          (lg i j x hi hj).mfderiv_eq
        simp [mvfderiv, hd, mfderiv_const] }
  refine ⟨B, hB, C, ?_⟩
  intro x
  let γ := D.orbit x
  rcases fixed x with ⟨a, ha⟩
  have hpa : p a.val = x := a.property
  let η := cov.liftPath γ a.val (γ.source.trans hpa.symm)
  have lift_eq (t : I) : p (η t) = γ t :=
    congr_fun (cov.liftPath_lifts γ a.val (γ.source.trans hpa.symm)) t
  have lift_zero : η 0 = a.val := cov.liftPath_zero ..
  have lift_one : η 1 = a.val := by
    exact congrArg Subtype.val ha
  have rend (i : ι) (t : I) (ht : γ t ∈ B.U i) :
      ∀ᶠ s in 𝓝 t, r i (η s) = r i (η t) :=
    η.continuous.continuousAt.eventually (rl i (η t) (by simpa only [lift_eq t] using ht))
  have rgl (i j : ι) (t : I) (hi : γ t ∈ B.U i) (hj : γ t ∈ B.U j) :
      r i (η t) = B.g i j (γ t) * r j (η t) := by
    have h := rg i j (η t) (by simpa only [lift_eq t] using hi) (by simpa only [lift_eq t] using hj)
    rwa [lift_eq] at h
  have rne (i : ι) (t : I) (ht : γ t ∈ B.U i) : r i (η t) ≠ 0 :=
    nz i (η t) (by simpa only [lift_eq t] using ht)
  have horiz (z : ι → I → ℂ) : Horizontal C γ z ↔
      (∀ i j t, γ t ∈ B.U i → γ t ∈ B.U j → z i t = B.g i j (γ t) * z j t) ∧
      ∀ i t, γ t ∈ B.U i → ∀ᶠ s in 𝓝 t, z i s = z i t := by
    simp [Horizontal, C, intervalIntegrable_const]
  change IdentityHolonomy C γ
  intro i hi w
  have hi0 : γ 0 ∈ B.U i := by simpa only [γ.source] using hi
  have hi1 : γ 1 ∈ B.U i := by simpa only [γ.target] using hi
  refine ⟨?_, ?_⟩
  · let k := w / r i (η 0)
    refine ⟨fun j t => r j (η t) * k, horiz _ |>.2 ⟨?_, ?_⟩, ?_⟩
    · intro j l t hj hl
      rw [rgl j l t hj hl, mul_assoc]
    · intro j t hj
      filter_upwards [rend j t hj] with s hs
      rw [hs]
    · dsimp [k]
      field_simp [rne i 0 hi0] <;> ring
  · intro z hz hz0
    obtain ⟨zg, zl⟩ := (horiz z).1 hz
    let j (t : I) := (B.cover (γ t)).choose
    have hj (t : I) : γ t ∈ B.U (j t) := (B.cover (γ t)).choose_spec
    let f (t : I) := z (j t) t / r (j t) (η t)
    have fe (l : ι) (t : I) (ht : γ t ∈ B.U l) :
        f t = z l t / r l (η t) := by
      dsimp [f]
      rw [zg l (j t) t ht (hj t), rgl l (j t) t ht (hj t)]
      have hn : B.g l (j t) (γ t) ≠ 0 := by
        intro h
        simpa [h] using B.unitary l (j t) (γ t) ht (hj t)
      field_simp [hn, rne (j t) t (hj t)] <;> ring
    have fl : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 (by
      intro t
      have ht : ∀ᶠ s in 𝓝 t, γ s ∈ B.U (j t) :=
        γ.continuous.continuousAt.eventually ((B.opened _).mem_nhds (hj t))
      filter_upwards [ht, zl (j t) t (hj t), rend (j t) t (hj t)] with s hs hzs hrs
      rw [fe (j t) s hs, fe (j t) t (hj t), hzs, hrs])
    have eq := fl.apply_eq_of_isPreconnected isPreconnected_univ
      (mem_univ (1 : I)) (mem_univ (0 : I))
    rw [fe i 1 hi1, fe i 0 hi0, lift_one, lift_zero, hz0] at eq
    have hne : r i a.val ≠ 0 := nz i _ (by simpa only [hpa] using hi)
    exact (div_left_inj' hne).mp eq

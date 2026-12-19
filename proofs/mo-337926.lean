import OMAStatements.S_mo_337926
import Mathlib

open OMA.S_mo_337926

universe u

lemma W45_diag {G : Type u} [Group G] {ω : Associator G} {n : ℕ}
    (M : ModuleData G ω n) (g : G) (f : Fin n → ℂ) (i : Fin n) :
    diagonal M g f i = f (M.action g⁻¹ i) := by
  unfold diagonal
  calc (↑((M.compare g g⁻¹ i)⁻¹) : ℂ) * f (M.action g⁻¹ i) * (M.compare g g⁻¹ i : ℂ)
      = f (M.action g⁻¹ i) * ((↑((M.compare g g⁻¹ i)⁻¹) : ℂ) * (M.compare g g⁻¹ i : ℂ)) := by
        ring
    _ = f (M.action g⁻¹ i) := by rw [Units.inv_mul, mul_one]

lemma W45_single {G : Type u} [Group G] {n : ℕ} (σ : G →* Equiv.Perm (Fin n)) (g : G)
    (i j : Fin n) : (Pi.single i (1:ℂ) : Fin n → ℂ) (σ g⁻¹ j) = (Pi.single (σ g i) (1:ℂ) : Fin n → ℂ) j := by
  simp only [Pi.single_apply, map_inv, Equiv.Perm.inv_eq_iff_eq]

noncomputable def W45M {G : Type u} [Group G] {n : ℕ} (p : G →* Equiv.Perm (Fin n)) :
    ModuleData G (untwisted G) n where
  action := p
  compare := fun _ _ _ => 1
  one_left := fun _ _ => rfl
  one_right := fun _ _ => rfl
  pentagon := by intro g h k i; simp [untwisted]

lemma W45_partA {G : Type u} [Group G] {V : Type u} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    Realized (untwisted G) ρ ↔ PermutedBasis ρ := by
  constructor
  · rintro ⟨n, M, e, he⟩
    refine ⟨n, Module.Basis.ofEquivFun e, M.action, ?_⟩
    intro g i
    apply e.injective
    funext j
    rw [he, W45_diag]
    simp only [Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
    exact W45_single M.action g i j
  · rintro ⟨n, b, p, hb⟩
    refine ⟨n, W45M p, b.equivFun, ?_⟩
    intro g v i
    rw [W45_diag]
    have h := b.ext (f₁ := (LinearMap.proj i) ∘ₗ b.equivFun.toLinearMap ∘ₗ ρ g)
      (f₂ := (LinearMap.proj (p g⁻¹ i)) ∘ₗ b.equivFun.toLinearMap) (by
        intro j
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          LinearMap.coe_proj, Function.eval, hb, Module.Basis.equivFun_self]
        have key : (p g) j = i ↔ j = (p g⁻¹) i := by
          rw [map_inv]
          constructor
          · rintro rfl
            simp
          · rintro rfl
            simp
        simp only [key])
    exact LinearMap.congr_fun h v

def W45K (G : Type u) [Fintype G] : Submodule ℂ (G → ℂ) where
  carrier := {f | ∑ x, f x = 0}
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_setOf_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    rw [hf, hg, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    rw [hf, mul_zero]

lemma W45K_mem {G : Type u} [Group G] [Fintype G] (g : G) (f : G → ℂ) (hf : f ∈ W45K G) :
    (fun x => f (g⁻¹ * x)) ∈ W45K G := by
  show ∑ x, f (g⁻¹ * x) = 0
  have hf' : ∑ x, f x = 0 := hf
  rw [← hf']
  exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) f

noncomputable def W45rep (G : Type u) [Group G] [Fintype G] :
    Representation ℂ G (W45K G) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.1 (g⁻¹ * x), W45K_mem g f.1 f.2⟩
      map_add' := by intro f f'; rfl
      map_smul' := by intro c f; rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    simp
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    simp [mul_assoc]

lemma W45_not_realized (G : Type u) [Group G] [Fintype G] (a b : G) (hab : a ≠ b) :
    ¬ Realized (untwisted G) (W45rep G) := by
  classical
  rintro ⟨n, M, e, he⟩
  have hw : ∃ w : W45K G, w ≠ 0 := by
    refine ⟨⟨(Pi.single a (1:ℂ) : G → ℂ) - Pi.single b 1, ?_⟩, ?_⟩
    · show ∑ x, (Pi.single a (1:ℂ) - Pi.single b 1 : G → ℂ) x = 0
      simp [Finset.sum_sub_distrib]
    · intro h
      have := congrArg (fun w : W45K G => (w : G → ℂ) a) h
      simp only [Submodule.mk_eq_zero, Pi.sub_apply, Pi.single_eq_same] at this
      simp [Pi.single_eq_of_ne hab] at this
  obtain ⟨w0, hw0⟩ := hw
  cases n with
  | zero =>
    apply hw0
    apply e.injective
    funext i
    exact i.elim0
  | succ n =>
    set w := e.symm (fun _ => 1) with hwdef
    have hinv : ∀ g, W45rep G g w = w := by
      intro g
      apply e.injective
      funext i
      rw [he, W45_diag]
      simp [w]
    have hconst : ∀ x, (w : G → ℂ) x = (w : G → ℂ) 1 := by
      intro x
      have := congrArg (fun v : W45K G => (v : G → ℂ) 1) (hinv x⁻¹)
      simpa [W45rep] using this
    have hsum : ∑ x, (w : G → ℂ) x = 0 := w.2
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hcard : (Fintype.card G : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hw1 : (w : G → ℂ) 1 = 0 := by
      rcases mul_eq_zero.mp hsum with h | h
      · exact absurd h hcard
      · exact h
    have hw0' : w = 0 := by
      apply Subtype.ext
      funext x
      rw [hconst, hw1]
      rfl
    have := congrFun (congrArg e hw0') 0
    simp [w] at this

noncomputable def W45nrm (z : ℂˣ) : Circle :=
  ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), by
    show _ ∈ Metric.sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.mpr z.ne_zero)]⟩

lemma W45nrm_mul (z w : ℂˣ) : W45nrm (z * w) = W45nrm z * W45nrm w := by
  apply Circle.ext
  show ((z * w : ℂˣ) : ℂ) / (‖((z * w : ℂˣ) : ℂ)‖ : ℂ) =
    (z : ℂ) / (‖(z : ℂ)‖ : ℂ) * ((w : ℂ) / (‖(w : ℂ)‖ : ℂ))
  rw [Units.val_mul, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

lemma W45nrm_one : W45nrm 1 = 1 := by
  apply Circle.ext
  show ((1 : ℂˣ) : ℂ) / (‖((1 : ℂˣ) : ℂ)‖ : ℂ) = 1
  simp

lemma W45nrm_toUnits (c : Circle) : W45nrm (Circle.toUnits c) = c := by
  apply Circle.ext
  show ((Circle.toUnits c : ℂˣ) : ℂ) / (‖((Circle.toUnits c : ℂˣ) : ℂ)‖ : ℂ) = c
  simp [Circle.norm_coe]

theorem OMA.solution : type_of% @OMA.S_mo_337926.main := by
  intro G _ _
  obtain ⟨_⟩ := nonempty_fintype G
  refine ⟨fun V _ _ _ ρ => W45_partA ρ, ⟨?_, ?_⟩, fun ω => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro hall
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    obtain ⟨a, b, hab⟩ := exists_pair_ne G
    exact W45_not_realized G a b hab (hall _ (W45rep G))
  · intro hsub V _ _ _ ρ
    rw [W45_partA]
    refine ⟨Module.finrank ℂ V, Module.finBasis ℂ V, 1, ?_⟩
    intro g i
    have hg : g = 1 := Subsingleton.elim g 1
    subst hg
    simp
  · rintro ⟨M⟩
    refine ⟨fun g h => W45nrm (M.compare g h 0), ?_, ?_, ?_⟩
    · intro h
      show W45nrm (M.compare 1 h 0) = 1
      rw [M.one_left, W45nrm_one]
    · intro g
      show W45nrm (M.compare g 1 0) = 1
      rw [M.one_right, W45nrm_one]
    · intro g h k
      have hp := M.pentagon g h k 0
      have h0 : M.action k 0 = 0 := Subsingleton.elim _ _
      rw [h0] at hp
      have := congrArg W45nrm hp
      simpa only [W45nrm_mul, W45nrm_toUnits] using this
  · rintro ⟨c, hc1, hc2, hc⟩
    refine ⟨{ action := 1
              compare := fun g h _ => Circle.toUnits (c g h)
              one_left := ?_
              one_right := ?_
              pentagon := ?_ }⟩
    · intro h i
      simp [hc1]
    · intro g i
      simp [hc2]
    · intro g h k i
      have := congrArg Circle.toUnits (hc g h k)
      simpa only [map_mul] using this
  · intro n M g f i
    exact W45_diag M g f i

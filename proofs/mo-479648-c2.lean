import OMAStatements.S_mo_479648_c2
import Mathlib.Order.Zorn

/-!
# Proof of `OMA.S_mo_479648_c2.main`

Credit: @pankajarm (corrected edition); parent statement `mo-479648` by
@yhay81 (PR #133668); first proof by @cdev9 / @chimeric-potato (PR #182960);
shorter proof on upstream main by @adamwoodland-personal (PR #207743).
-/

open OMA.S_mo_479648_c2

namespace OMA.S_mo_479648_c2_Proof

/-!
## Part 1. Parent single-atom statement `mo-479648`
Preserves the short proof on upstream main by `@adamwoodland-personal` (PR #207743).
-/

private lemma part1_parent :
    (∀ (W : Type) [Preorder W] (V : W → Prop), (∀ u v, u ≤ v → V u → V v) →
      ((∀ u v, u ≤ v → (V u ↔ V v)) ↔ ∀ w, V w ∨ ∀ v, w ≤ v → ¬ V v)) ∧
    ∃ (W : Type) (_ : Preorder W) (V : W → Prop), (∀ u v, u ≤ v → V u → V v) ∧
      ∃ w, ¬ (V w ∨ ∀ v, w ≤ v → ¬ V v) :=
  ⟨by grind, Prop, _, id, fun _ _ => id, False, (·.elim id (· True nofun ⟨⟩))⟩

/-!
## Section 2. Kripke semantics: monotonicity, renaming, substitution, and soundness
-/

private lemma eval_inc {L : Sig} (M : KripkeModel L) {u v : M.W} (h : M.preorder.le u v)
    {n : ℕ} (ρ : Fin n → M.D u) (t : Term L n) :
    M.inc h (M.eval u ρ t) = M.eval v (fun i => M.inc h (ρ i)) t := by
  cases t with
  | var i => rfl
  | const c => exact M.const_mono h c

private lemma forces_mono {L : Sig} (M : KripkeModel L) :
    ∀ {n : ℕ} (φ : Formula L n) {u v : M.W} (h : M.preorder.le u v)
      (ρ : Fin n → M.D u),
      M.forces u ρ φ → M.forces v (fun i => M.inc h (ρ i)) φ
  | _, .bot, _, _, _, _, h => h
  | _, .rel r ts, u, v, huv, ρ, h => by
      dsimp only [KripkeModel.forces] at h ⊢
      have hm := M.rel_mono huv r (fun i => M.eval u ρ (ts i)) h
      have heq : (fun i => M.inc huv (M.eval u ρ (ts i))) =
          (fun i => M.eval v (fun j => M.inc huv (ρ j)) (ts i)) := by
        funext i
        exact eval_inc M huv ρ (ts i)
      rw [← heq]
      exact hm
  | _, .and φ ψ, _, _, huv, ρ, h =>
      ⟨forces_mono M φ huv ρ h.1, forces_mono M ψ huv ρ h.2⟩
  | _, .or φ ψ, _, _, huv, ρ, h =>
      h.elim (fun h1 => Or.inl (forces_mono M φ huv ρ h1))
        (fun h2 => Or.inr (forces_mono M ψ huv ρ h2))
  | _, .imp φ ψ, u, v, huv, ρ, h => by
      intro w hvw hφ
      have huw := M.preorder.le_trans u v w huv hvw
      have hrho : (fun i => M.inc hvw (M.inc huv (ρ i))) =
          (fun i => M.inc huw (ρ i)) := by
        funext i
        exact (M.inc_trans huv hvw (ρ i)).symm
      rw [hrho] at hφ ⊢
      exact h w huw hφ
  | _, .ex φ, u, v, huv, ρ, h => by
      rcases h with ⟨d, hd⟩
      refine ⟨M.inc huv d, ?_⟩
      have h1 := forces_mono M φ huv (Fin.cases d ρ) hd
      have hrho : (fun i => M.inc huv (Fin.cases d ρ i)) =
          Fin.cases (M.inc huv d) (fun i => M.inc huv (ρ i)) := by
        funext i
        refine Fin.cases rfl (fun _ => rfl) i
      rw [← hrho]
      exact h1
  | _, .all φ, u, v, huv, ρ, h => by
      intro w hvw d
      have huw := M.preorder.le_trans u v w huv hvw
      have hrho : (fun i => M.inc hvw (M.inc huv (ρ i))) =
          (fun i => M.inc huw (ρ i)) := by
        funext i
        exact (M.inc_trans huv hvw (ρ i)).symm
      rw [hrho]
      exact h w huw d

private lemma eval_rename {L : Sig} (M : KripkeModel L) (w : M.W)
    {n m : ℕ} (f : Fin n → Fin m) (ρ : Fin m → M.D w) (t : Term L n) :
    M.eval w ρ (t.rename f) = M.eval w (fun i => ρ (f i)) t := by
  cases t <;> rfl

private lemma forces_rename {L : Sig} (M : KripkeModel L) :
    ∀ {n m : ℕ} (φ : Formula L n) (f : Fin n → Fin m) (w : M.W) (ρ : Fin m → M.D w),
      M.forces w ρ (φ.rename f) ↔ M.forces w (fun i => ρ (f i)) φ
  | _, _, .bot, _, _, _ => Iff.rfl
  | _, _, .rel r ts, f, w, ρ => by
      simp only [Formula.rename, KripkeModel.forces, eval_rename]
  | _, _, .and φ ψ, f, w, ρ => by
      simp only [Formula.rename, KripkeModel.forces, forces_rename M φ, forces_rename M ψ]
  | _, _, .or φ ψ, f, w, ρ => by
      simp only [Formula.rename, KripkeModel.forces, forces_rename M φ, forces_rename M ψ]
  | _, _, .imp φ ψ, f, w, ρ => by
      simp only [Formula.rename, KripkeModel.forces]
      constructor
      · intro h v hv hφ
        have h1 := (forces_rename M φ f v (fun i => M.inc hv (ρ i))).mpr hφ
        exact (forces_rename M ψ f v (fun i => M.inc hv (ρ i))).mp (h v hv h1)
      · intro h v hv hφ
        have h1 := (forces_rename M φ f v (fun i => M.inc hv (ρ i))).mp hφ
        exact (forces_rename M ψ f v (fun i => M.inc hv (ρ i))).mpr (h v hv h1)
  | _, _, .ex φ, f, w, ρ => by
      simp only [Formula.rename, KripkeModel.forces]
      constructor
      · rintro ⟨d, hd⟩
        refine ⟨d, ?_⟩
        have h1 := (forces_rename M φ (liftRen f) w (Fin.cases d ρ)).mp hd
        have heq : (fun i => Fin.cases d ρ (liftRen f i)) = Fin.cases d (fun i => ρ (f i)) := by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        rw [← heq]
        exact h1
      · rintro ⟨d, hd⟩
        refine ⟨d, ?_⟩
        have heq : (fun i => Fin.cases d ρ (liftRen f i)) = Fin.cases d (fun i => ρ (f i)) := by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        rw [← heq] at hd
        exact (forces_rename M φ (liftRen f) w (Fin.cases d ρ)).mpr hd
  | _, _, .all φ, f, w, ρ => by
      simp only [Formula.rename, KripkeModel.forces]
      constructor
      · intro h v hv d
        have h1 := (forces_rename M φ (liftRen f) v
          (Fin.cases d (fun i => M.inc hv (ρ i)))).mp (h v hv d)
        have heq : (fun i => Fin.cases d (fun j => M.inc hv (ρ j)) (liftRen f i)) =
            Fin.cases d (fun i => M.inc hv (ρ (f i))) := by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        rw [← heq]
        exact h1
      · intro h v hv d
        have h1 := h v hv d
        have heq : (fun i => Fin.cases d (fun j => M.inc hv (ρ j)) (liftRen f i)) =
            Fin.cases d (fun i => M.inc hv (ρ (f i))) := by
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        rw [← heq] at h1
        exact (forces_rename M φ (liftRen f) v (Fin.cases d (fun i => M.inc hv (ρ i)))).mpr h1

private lemma forces_weaken {L : Sig} (M : KripkeModel L) {n : ℕ} (φ : Formula L n)
    (w : M.W) (d : M.D w) (ρ : Fin n → M.D w) :
    M.forces w (Fin.cases d ρ) φ.weaken ↔ M.forces w ρ φ := by
  exact forces_rename M φ Fin.succ w (Fin.cases d ρ)

private lemma eval_subst {L : Sig} (M : KripkeModel L) (w : M.W)
    {n m : ℕ} (σ : Fin n → Term L m) (ρ : Fin m → M.D w) (t : Term L n) :
    M.eval w ρ (t.subst σ) = M.eval w (fun i => M.eval w ρ (σ i)) t := by
  cases t <;> rfl

private lemma forces_subst {L : Sig} (M : KripkeModel L) :
    ∀ {n m : ℕ} (φ : Formula L n) (σ : Fin n → Term L m) (w : M.W) (ρ : Fin m → M.D w),
      M.forces w ρ (φ.subst σ) ↔ M.forces w (fun i => M.eval w ρ (σ i)) φ
  | _, _, .bot, _, _, _ => Iff.rfl
  | _, _, .rel r ts, σ, w, ρ => by
      simp only [Formula.subst, KripkeModel.forces, eval_subst]
  | _, _, .and φ ψ, σ, w, ρ => by
      simp only [Formula.subst, KripkeModel.forces, forces_subst M φ, forces_subst M ψ]
  | _, _, .or φ ψ, σ, w, ρ => by
      simp only [Formula.subst, KripkeModel.forces, forces_subst M φ, forces_subst M ψ]
  | _, _, .imp φ ψ, σ, w, ρ => by
      simp only [Formula.subst, KripkeModel.forces]
      constructor
      · intro h v hv hφ
        have heq : (fun i => M.eval v (fun j => M.inc hv (ρ j)) (σ i)) =
            (fun i => M.inc hv (M.eval w ρ (σ i))) := by
          funext i
          exact (eval_inc M hv ρ (σ i)).symm
        have h1 := (forces_subst M φ σ v (fun j => M.inc hv (ρ j))).mpr (by rw [heq]; exact hφ)
        have h2 := (forces_subst M ψ σ v (fun j => M.inc hv (ρ j))).mp (h v hv h1)
        rw [heq] at h2
        exact h2
      · intro h v hv hφ
        have heq : (fun i => M.eval v (fun j => M.inc hv (ρ j)) (σ i)) =
            (fun i => M.inc hv (M.eval w ρ (σ i))) := by
          funext i
          exact (eval_inc M hv ρ (σ i)).symm
        have h1 := (forces_subst M φ σ v (fun j => M.inc hv (ρ j))).mp hφ
        rw [heq] at h1
        have h2 := h v hv h1
        rw [← heq] at h2
        exact (forces_subst M ψ σ v (fun j => M.inc hv (ρ j))).mpr h2
  | _, _, .ex φ, σ, w, ρ => by
      simp only [Formula.subst, KripkeModel.forces]
      constructor
      · rintro ⟨d, hd⟩
        refine ⟨d, ?_⟩
        have h1 := (forces_subst M φ (liftSubst σ) w (Fin.cases d ρ)).mp hd
        have heq : (fun i => M.eval w (Fin.cases d ρ) (liftSubst σ i)) =
            Fin.cases d (fun i => M.eval w ρ (σ i)) := by
          funext i
          refine Fin.cases rfl (fun j => ?_) i
          exact eval_rename M w Fin.succ (Fin.cases d ρ) (σ j)
        rw [← heq]
        exact h1
      · rintro ⟨d, hd⟩
        refine ⟨d, ?_⟩
        have heq : (fun i => M.eval w (Fin.cases d ρ) (liftSubst σ i)) =
            Fin.cases d (fun i => M.eval w ρ (σ i)) := by
          funext i
          refine Fin.cases rfl (fun j => ?_) i
          exact eval_rename M w Fin.succ (Fin.cases d ρ) (σ j)
        rw [← heq] at hd
        exact (forces_subst M φ (liftSubst σ) w (Fin.cases d ρ)).mpr hd
  | _, _, .all φ, σ, w, ρ => by
      simp only [Formula.subst, KripkeModel.forces]
      constructor
      · intro h v hv d
        have h1 := (forces_subst M φ (liftSubst σ) v
          (Fin.cases d (fun j => M.inc hv (ρ j)))).mp (h v hv d)
        have heq : (fun i => M.eval v (Fin.cases d (fun j => M.inc hv (ρ j))) (liftSubst σ i)) =
            Fin.cases d (fun i => M.inc hv (M.eval w ρ (σ i))) := by
          funext i
          refine Fin.cases rfl (fun j => ?_) i
          dsimp [liftSubst]
          rw [eval_rename]
          exact (eval_inc M hv ρ (σ j)).symm
        rw [← heq]
        exact h1
      · intro h v hv d
        have h1 := h v hv d
        have heq : (fun i => M.eval v (Fin.cases d (fun j => M.inc hv (ρ j))) (liftSubst σ i)) =
            Fin.cases d (fun i => M.inc hv (M.eval w ρ (σ i))) := by
          funext i
          refine Fin.cases rfl (fun j => ?_) i
          dsimp [liftSubst]
          rw [eval_rename]
          exact (eval_inc M hv ρ (σ j)).symm
        rw [← heq] at h1
        exact (forces_subst M φ (liftSubst σ) v (Fin.cases d (fun j => M.inc hv (ρ j)))).mpr h1

private lemma forces_inst0 {L : Sig} (M : KripkeModel L) {n : ℕ}
    (t : Term L n) (φ : Formula L (n + 1)) (w : M.W) (ρ : Fin n → M.D w) :
    M.forces w ρ (φ.inst0 t) ↔ M.forces w (Fin.cases (M.eval w ρ t) ρ) φ := by
  have h := forces_subst M φ (Fin.cases t Term.var) w ρ
  have heq : (fun i => M.eval w ρ (Fin.cases t Term.var i)) = Fin.cases (M.eval w ρ t) ρ := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  rw [heq] at h
  exact h

private lemma nd_sound {L : Sig} {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L n}
    (h : ND Γ φ) :
    ∀ (M : KripkeModel L) (w : M.W) (ρ : Fin n → M.D w),
      (∀ γ ∈ Γ, M.forces w ρ γ) → M.forces w ρ φ := by
  induction h with
  | ax hmem =>
      intro M w ρ hΓ
      exact hΓ _ hmem
  | bot_elim _ ih =>
      intro M w ρ hΓ
      exact False.elim (ih M w ρ hΓ)
  | and_intro _ _ ih1 ih2 =>
      intro M w ρ hΓ
      exact ⟨ih1 M w ρ hΓ, ih2 M w ρ hΓ⟩
  | and_left _ ih =>
      intro M w ρ hΓ
      exact (ih M w ρ hΓ).1
  | and_right _ ih =>
      intro M w ρ hΓ
      exact (ih M w ρ hΓ).2
  | or_left _ ih =>
      intro M w ρ hΓ
      exact Or.inl (ih M w ρ hΓ)
  | or_right _ ih =>
      intro M w ρ hΓ
      exact Or.inr (ih M w ρ hΓ)
  | or_elim _ _ _ ih1 ih2 ih3 =>
      intro M w ρ hΓ
      rcases ih1 M w ρ hΓ with hφ | hψ
      · exact ih2 M w ρ (by rintro γ (rfl | hγ); exact hφ; exact hΓ γ hγ)
      · exact ih3 M w ρ (by rintro γ (rfl | hγ); exact hψ; exact hΓ γ hγ)
  | imp_intro _ ih =>
      intro M w ρ hΓ v hv hφ
      refine ih M v (fun i => M.inc hv (ρ i)) ?_
      rintro γ (rfl | hγ)
      · exact hφ
      · exact forces_mono M γ hv ρ (hΓ γ hγ)
  | imp_elim _ _ ih1 ih2 =>
      intro M w ρ hΓ
      have h1 := ih1 M w ρ hΓ w (M.preorder.le_refl w)
      have hrho : (fun i => M.inc (M.preorder.le_refl w) (ρ i)) = ρ := by
        funext i
        exact M.inc_refl (ρ i)
      rw [hrho] at h1
      exact h1 (ih2 M w ρ hΓ)
  | all_intro _ ih =>
      intro M w ρ hΓ v hv d
      refine ih M v (Fin.cases d (fun i => M.inc hv (ρ i))) ?_
      rintro _ ⟨γ, hγ, rfl⟩
      exact (forces_weaken M γ v d (fun i => M.inc hv (ρ i))).mpr (forces_mono M γ hv ρ (hΓ γ hγ))
  | all_elim t _ ih =>
      intro M w ρ hΓ
      have h1 := ih M w ρ hΓ w (M.preorder.le_refl w) (M.eval w ρ t)
      have hrho : (fun i => M.inc (M.preorder.le_refl w) (ρ i)) = ρ := by
        funext i
        exact M.inc_refl (ρ i)
      rw [hrho] at h1
      exact (forces_inst0 M t _ w ρ).mpr h1
  | ex_intro t _ ih =>
      intro M w ρ hΓ
      exact ⟨M.eval w ρ t, (forces_inst0 M t _ w ρ).mp (ih M w ρ hΓ)⟩
  | ex_elim _ _ ih1 ih2 =>
      intro M w ρ hΓ
      rcases ih1 M w ρ hΓ with ⟨d, hd⟩
      have h2 := ih2 M w (Fin.cases d ρ) (by
        rintro _ (rfl | ⟨γ, hγ, rfl⟩)
        · exact hd
        · exact (forces_weaken M γ w d ρ).mpr (hΓ γ hγ))
      exact (forces_weaken M _ w d ρ).mp h2
  | nonempty_elim _ ih =>
      intro M w ρ hΓ
      obtain ⟨d⟩ := M.nonempty w
      have h2 := ih M w (Fin.cases d ρ) (by
        rintro _ ⟨γ, hγ, rfl⟩
        exact (forces_weaken M γ w d ρ).mpr (hΓ γ hγ))
      exact (forces_weaken M _ w d ρ).mp h2

private lemma provable_sound {L : Sig} {φ : Formula L 0} (h : Provable φ)
    (M : KripkeModel L) (w : M.W) : M.forces w Fin.elim0 φ :=
  nd_sound h M w Fin.elim0 (fun _ hmem => False.elim hmem)

/-!
## Part 2. First-order substructure characterization and refutation (Jeřábek)
-/

private lemma substructure_qf_invariance {L : Sig} (M : KripkeModel L) (hsub : M.IsSubstructure) :
    ∀ {n : ℕ} (φ : Formula L n), φ.QuantifierFree →
      ∀ {u v : M.W} (h : M.preorder.le u v) (ρ : Fin n → M.D u),
        M.forces u ρ φ ↔ M.forces v (fun i => M.inc h (ρ i)) φ
  | _, .bot, _, _, _, _, _ => Iff.rfl
  | _, .rel r ts, _, u, v, huv, ρ => by
      dsimp only [KripkeModel.forces]
      have h1 := hsub huv r (fun i => M.eval u ρ (ts i))
      have heq : (fun i => M.inc huv (M.eval u ρ (ts i))) =
          (fun i => M.eval v (fun j => M.inc huv (ρ j)) (ts i)) := by
        funext i
        exact eval_inc M huv ρ (ts i)
      rw [heq] at h1
      exact h1
  | _, .and φ ψ, hqf, _, _, huv, ρ => by
      dsimp only [KripkeModel.forces]
      rw [substructure_qf_invariance M hsub φ hqf.1 huv ρ,
        substructure_qf_invariance M hsub ψ hqf.2 huv ρ]
  | _, .or φ ψ, hqf, _, _, huv, ρ => by
      dsimp only [KripkeModel.forces]
      rw [substructure_qf_invariance M hsub φ hqf.1 huv ρ,
        substructure_qf_invariance M hsub ψ hqf.2 huv ρ]
  | _, .imp φ ψ, hqf, u, v, huv, ρ => by
      constructor
      · exact forces_mono M (.imp φ ψ) huv ρ
      · intro hv w huw hφw
        have hφu : M.forces u ρ φ := (substructure_qf_invariance M hsub φ hqf.1 huw ρ).mpr hφw
        have hφv : M.forces v (fun i => M.inc huv (ρ i)) φ :=
          (substructure_qf_invariance M hsub φ hqf.1 huv ρ).mp hφu
        have hψv : M.forces v (fun i => M.inc huv (ρ i)) ψ := by
          have htmp := hv v (M.preorder.le_refl v)
          have hrho : (fun i => M.inc (M.preorder.le_refl v) (M.inc huv (ρ i))) =
              (fun i => M.inc huv (ρ i)) := by
            funext i
            exact M.inc_refl _
          rw [hrho] at htmp
          exact htmp hφv
        have hψu : M.forces u ρ ψ := (substructure_qf_invariance M hsub ψ hqf.2 huv ρ).mpr hψv
        exact (substructure_qf_invariance M hsub ψ hqf.2 huw ρ).mp hψu
  | _, .ex _, hqf, _, _, _, _ => False.elim hqf
  | _, .all _, hqf, _, _, _, _ => False.elim hqf

private lemma part2_substructure_iff (L : Sig) (M : KripkeModel L) :
    M.IsSubstructure ↔
      ∀ {n : ℕ} (φ : Formula L n), φ.QuantifierFree →
        ∀ (w : M.W) (ρ : Fin n → M.D w), M.forces w ρ (φ.or φ.neg) := by
  constructor
  · intro hsub n φ hqf w ρ
    by_cases hw : M.forces w ρ φ
    · exact Or.inl hw
    · refine Or.inr ?_
      intro v hv hφv
      exact hw ((substructure_qf_invariance M hsub φ hqf hv ρ).mpr hφv)
  · intro hlem u v huv r a
    constructor
    · exact M.rel_mono huv r a
    · intro hv
      rcases hlem (.rel r Term.var) trivial u a with hu | hnu
      · exact hu
      · exfalso
        exact hnu v huv hv

private lemma part2_lem_pc :
    sentLEM_PC.ForallFree ∧
    (∀ (M : KripkeModel sigPC), M.IsSubstructure →
      ∀ w, M.forces w Fin.elim0 sentLEM_PC) ∧
    ¬ Provable sentLEM_PC := by
  refine ⟨⟨trivial, trivial, trivial⟩, ?_, ?_⟩
  · intro M hsub w
    exact (part2_substructure_iff sigPC M).mp hsub
      (.rel () (fun _ => .const ())) (by trivial) w Fin.elim0
  · intro hprov
    let M : ConstDomainModel sigPC :=
      { W := Bool
        preorder := inferInstance
        D := Unit
        nonempty := ⟨()⟩
        const := fun _ => ()
        rel := fun w _ _ => w = true
        rel_mono := fun h _ _ ha => h ha }
    have hf := provable_sound hprov M.toKripkeModel false
    rcases hf with h1 | h2
    · exact Bool.noConfusion h1
    · exact h2 true (fun _ => rfl) rfl

private lemma part2_lem_ex :
    sentLEM_ex.ForallFree ∧
    (∀ (M : KripkeModel sigP), M.IsSubstructure →
      ∀ w, M.forces w Fin.elim0 sentLEM_ex) ∧
    ¬ Provable sentLEM_ex := by
  refine ⟨⟨trivial, trivial, trivial⟩, ?_, ?_⟩
  · intro M hsub w
    obtain ⟨d⟩ := M.nonempty w
    refine ⟨d, ?_⟩
    exact (part2_substructure_iff sigP M).mp hsub
      (.rel () (fun _ => .var 0)) (by trivial) w (Fin.cases d Fin.elim0)
  · intro hprov
    let M : ConstDomainModel sigP :=
      { W := Bool
        preorder := inferInstance
        D := Unit
        nonempty := ⟨()⟩
        const := Empty.elim
        rel := fun w _ _ => w = true
        rel_mono := fun h _ _ ha => h ha }
    have hf := provable_sound hprov M.toKripkeModel false
    rcases hf with ⟨_, h1 | h2⟩
    · exact Bool.noConfusion h1
    · exact h2 true (fun _ => rfl) rfl

/-!
## Part 3. Model-theoretic constant-domain transfer for ∀-free formulas
-/

section CDTransfer

open Classical in
private abbrev CDDom {L : Sig} (M : KripkeModel L) : Type :=
  L.Const ⊕ (ℕ × Σ w : M.W, M.D w)

private structure CDWorld {L : Sig} (M : KripkeModel L) where
  w : M.W
  f : CDDom M → Option (M.D w)
  hconst : ∀ c : L.Const, f (Sum.inl c) = some (M.const w c)
  hsurj : ∀ d : M.D w, ∃ x : CDDom M, f x = some d
  hbound : ∃ N : ℕ, ∀ m ≥ N, ∀ u : Σ w : M.W, M.D w, f (Sum.inr (m, u)) = none

private def cdLe {L : Sig} (M : KripkeModel L) (p q : CDWorld M) : Prop :=
  ∃ h : M.preorder.le p.w q.w, ∀ x d, p.f x = some d → q.f x = some (M.inc h d)

private def cdTransferModel {L : Sig} (M : KripkeModel L) (w₀ : M.W) : ConstDomainModel L where
  W := CDWorld M
  preorder :=
    { le := cdLe M
      le_refl := fun p => ⟨M.preorder.le_refl p.w, fun _ d hd => by rw [M.inc_refl]; exact hd⟩
      le_trans := fun p q r hpq hqr => by
        rcases hpq with ⟨h1, hfg⟩
        rcases hqr with ⟨h2, hgh⟩
        refine ⟨M.preorder.le_trans p.w q.w r.w h1 h2, fun x d hd => ?_⟩
        rw [M.inc_trans]
        exact hgh x (M.inc h1 d) (hfg x d hd) }
  D := CDDom M
  nonempty :=
    let ⟨d₀⟩ := M.nonempty w₀
    ⟨Sum.inr (0, ⟨w₀, d₀⟩)⟩
  const := Sum.inl
  rel p r a := ∃ d : Fin (L.arity r) → M.D p.w,
    (∀ i, p.f (a i) = some (d i)) ∧ M.rel p.w r d
  rel_mono := by
    rintro p q ⟨hpq, hfg⟩ r a ⟨d, hfd, hrel⟩
    exact ⟨fun i => M.inc hpq (d i), fun i => hfg (a i) (d i) (hfd i), M.rel_mono hpq r d hrel⟩

open Classical in
private noncomputable def cdExtendWorld {L : Sig} (M : KripkeModel L)
    (p : CDWorld M) {v : M.W} (h : M.preorder.le p.w v) : CDWorld M where
  w := v
  f := fun x =>
    let N := Classical.choose p.hbound
    match x with
    | Sum.inl c => some (M.const v c)
    | Sum.inr (m, u) =>
        if m < N then (p.f (Sum.inr (m, u))).map (M.inc h)
        else if m = N then
          if hu : u.1 = v then some (hu ▸ u.2) else none
        else none
  hconst := fun _ => rfl
  hsurj := fun d => ⟨Sum.inr (Classical.choose p.hbound, ⟨v, d⟩), by simp⟩
  hbound := ⟨Classical.choose p.hbound + 1, fun m hm u => by
    have h1 : ¬ m < Classical.choose p.hbound := Nat.not_lt.mpr (Nat.le_of_succ_le hm)
    have h2 : m ≠ Classical.choose p.hbound := Nat.ne_of_gt (Nat.lt_of_succ_le hm)
    simp [h1, h2]⟩

private lemma cdExtendWorld_le {L : Sig} (M : KripkeModel L)
    (p : CDWorld M) {v : M.W} (h : M.preorder.le p.w v) :
    cdLe M p (cdExtendWorld M p h) := by
  classical
  refine ⟨h, ?_⟩
  intro x d hx
  cases x with
  | inl c =>
      have hc : d = M.const p.w c := Option.some.inj (hx.symm.trans (p.hconst c))
      subst hc
      dsimp [cdExtendWorld]
      rw [M.const_mono h c]
  | inr mu =>
      rcases mu with ⟨m, u⟩
      dsimp [cdExtendWorld]
      have hN := Classical.choose_spec p.hbound
      have hlt : m < Classical.choose p.hbound := by
        by_contra hge
        have hnone := hN m (Nat.le_of_not_lt hge) u
        rw [hnone] at hx
        cases hx
      simp [hlt, hx]

open Classical in
private noncomputable def cdAssignFresh {L : Sig} (M : KripkeModel L)
    (p : CDWorld M) (x : CDDom M) (hx : p.f x = none) (d₀ : M.D p.w) : CDWorld M where
  w := p.w
  f := fun y => if y = x then some d₀ else p.f y
  hconst := fun c => by
    have hne : Sum.inl c ≠ x := by
      intro heq
      subst heq
      have hc := p.hconst c
      rw [hx] at hc
      cases hc
    simp [hne, p.hconst c]
  hsurj := fun d => by
    obtain ⟨y, hy⟩ := p.hsurj d
    refine ⟨y, ?_⟩
    have hne : y ≠ x := by
      intro heq
      subst heq
      rw [hx] at hy
      cases hy
    simp [hne, hy]
  hbound := by
    obtain ⟨N, hN⟩ := p.hbound
    cases x with
    | inl c =>
        exfalso
        have hc := p.hconst c
        rw [hx] at hc
        cases hc
    | inr mu =>
        rcases mu with ⟨m₀, u₀⟩
        refine ⟨max N (m₀ + 1), ?_⟩
        intro m hm u
        have hmN : m ≥ N := le_trans (le_max_left N (m₀ + 1)) hm
        have hmm : m ≥ m₀ + 1 := le_trans (le_max_right N (m₀ + 1)) hm
        have hne : (Sum.inr (m, u) : CDDom M) ≠ Sum.inr (m₀, u₀) := by
          intro heq
          have : m = m₀ := congrArg Prod.fst (Sum.inr.inj heq)
          omega
        simp [hne, hN m hmN u]

private lemma cdAssignFresh_le {L : Sig} (M : KripkeModel L)
    (p : CDWorld M) (x : CDDom M) (hx : p.f x = none) (d₀ : M.D p.w) :
    cdLe M p (cdAssignFresh M p x hx d₀) := by
  classical
  refine ⟨M.preorder.le_refl p.w, ?_⟩
  intro y d hy
  have hne : y ≠ x := by
    intro heq
    subst heq
    rw [hx] at hy
    cases hy
  dsimp [cdAssignFresh]
  simp [hne, hy, M.inc_refl]

private lemma cdTransfer_eval {L : Sig} (M : KripkeModel L) (w₀ : M.W)
    (p : CDWorld M) {n : ℕ} (ρ' : Fin n → CDDom M) (ρ : Fin n → M.D p.w)
    (hρ : ∀ i, p.f (ρ' i) = some (ρ i)) (t : Term L n) :
    p.f ((cdTransferModel M w₀).toKripkeModel.eval p ρ' t) = some (M.eval p.w ρ t) := by
  cases t with
  | var i => exact hρ i
  | const c => exact p.hconst c

private lemma cdTransfer_forces {L : Sig} (M : KripkeModel L) (w₀ : M.W) :
    ∀ {n : ℕ} (φ : Formula L n), φ.ForallFree →
      ∀ (p : CDWorld M) (ρ' : Fin n → CDDom M) (ρ : Fin n → M.D p.w),
        (∀ i, p.f (ρ' i) = some (ρ i)) →
        ((cdTransferModel M w₀).toKripkeModel.forces p ρ' φ ↔ M.forces p.w ρ φ)
  | _, .bot, _, _, _, _, _ => Iff.rfl
  | _, .rel r ts, _, p, ρ', ρ, hρ => by
      dsimp only [KripkeModel.forces, ConstDomainModel.toKripkeModel, cdTransferModel]
      constructor
      · rintro ⟨d, hfd, hrel⟩
        have heq : d = (fun i => M.eval p.w ρ (ts i)) := by
          funext i
          have h1 := hfd i
          have h2 := cdTransfer_eval M w₀ p ρ' ρ hρ (ts i)
          exact Option.some.inj (h1.symm.trans h2)
        rw [← heq]
        exact hrel
      · intro hrel
        exact ⟨fun i => M.eval p.w ρ (ts i),
          fun i => cdTransfer_eval M w₀ p ρ' ρ hρ (ts i), hrel⟩
  | _, .and φ ψ, h, p, ρ', ρ, hρ => by
      dsimp only [KripkeModel.forces]
      rw [cdTransfer_forces M w₀ φ h.1 p ρ' ρ hρ,
        cdTransfer_forces M w₀ ψ h.2 p ρ' ρ hρ]
  | _, .or φ ψ, h, p, ρ', ρ, hρ => by
      dsimp only [KripkeModel.forces]
      rw [cdTransfer_forces M w₀ φ h.1 p ρ' ρ hρ,
        cdTransfer_forces M w₀ ψ h.2 p ρ' ρ hρ]
  | _, .imp φ ψ, h, p, ρ', ρ, hρ => by
      dsimp only [KripkeModel.forces]
      constructor
      · intro hp v hv hφv
        let q := cdExtendWorld M p hv
        have hpq : (cdTransferModel M w₀).toKripkeModel.preorder.le p q :=
          cdExtendWorld_le M p hv
        have hρq : ∀ i, q.f (ρ' i) = some (M.inc hv (ρ i)) :=
          fun i => (cdExtendWorld_le M p hv).2 (ρ' i) (ρ i) (hρ i)
        have hφq : (cdTransferModel M w₀).toKripkeModel.forces q ρ' φ :=
          (cdTransfer_forces M w₀ φ h.1 q ρ' (fun i => M.inc hv (ρ i)) hρq).mpr hφv
        have hψq : (cdTransferModel M w₀).toKripkeModel.forces q ρ' ψ := hp q hpq hφq
        exact (cdTransfer_forces M w₀ ψ h.2 q ρ' (fun i => M.inc hv (ρ i)) hρq).mp hψq
      · intro hp q hpq hφq
        rcases hpq with ⟨hpw, hfg⟩
        have hρq : ∀ i, q.f (ρ' i) = some (M.inc hpw (ρ i)) :=
          fun i => hfg (ρ' i) (ρ i) (hρ i)
        have hφw : M.forces q.w (fun i => M.inc hpw (ρ i)) φ :=
          (cdTransfer_forces M w₀ φ h.1 q ρ' (fun i => M.inc hpw (ρ i)) hρq).mp hφq
        have hψw : M.forces q.w (fun i => M.inc hpw (ρ i)) ψ := hp q.w hpw hφw
        exact (cdTransfer_forces M w₀ ψ h.2 q ρ' (fun i => M.inc hpw (ρ i)) hρq).mpr hψw
  | _, .ex φ, hφ, p, ρ', ρ, hρ => by
      dsimp only [KripkeModel.forces]
      constructor
      · rintro ⟨x, hx⟩
        cases hfx : p.f x with
        | some d =>
            refine ⟨d, ?_⟩
            have hρ' : ∀ i, p.f (Fin.cases x ρ' i) = some (Fin.cases d ρ i) :=
              fun i => Fin.cases hfx hρ i
            exact (cdTransfer_forces M w₀ φ hφ p (Fin.cases x ρ') (Fin.cases d ρ) hρ').mp hx
        | none =>
            obtain ⟨d₀⟩ := M.nonempty p.w
            let x' : CDDom M := x
            let q : CDWorld M := cdAssignFresh M p x' hfx d₀
            have hpq : (cdTransferModel M w₀).toKripkeModel.preorder.le p q :=
              cdAssignFresh_le M p x' hfx d₀
            have hxq : (cdTransferModel M w₀).toKripkeModel.forces q (Fin.cases x' ρ') φ := by
              have hmono := forces_mono (cdTransferModel M w₀).toKripkeModel φ hpq (Fin.cases x' ρ') hx
              have heq : (fun i => (cdTransferModel M w₀).toKripkeModel.inc hpq (Fin.cases x' ρ' i)) =
                  Fin.cases x' ρ' := rfl
              rw [heq] at hmono
              exact hmono
            let ρq : Fin _ → M.D q.w := Fin.cases d₀ ρ
            have hρq : ∀ i, q.f (Fin.cases x' ρ' i) = some (ρq i) := by
              intro i
              refine Fin.cases ?_ (fun j => ?_) i
              · exact if_pos rfl
              · have hne : ρ' j ≠ x' := by
                  intro heq
                  have hj := hρ j
                  rw [heq, hfx] at hj
                  cases hj
                exact (if_neg hne).trans (hρ j)
            have hres := (cdTransfer_forces M w₀ φ hφ q (Fin.cases x' ρ') ρq hρq).mp hxq
            exact ⟨d₀, hres⟩
      · rintro ⟨d, hd⟩
        obtain ⟨x, hx⟩ := p.hsurj d
        refine ⟨x, ?_⟩
        have hρ' : ∀ i, p.f (Fin.cases x ρ' i) = some (Fin.cases d ρ i) :=
          fun i => Fin.cases hx hρ i
        exact (cdTransfer_forces M w₀ φ hφ p (Fin.cases x ρ') (Fin.cases d ρ) hρ').mpr hd
  | _, .all _, hff, _, _, _, _ => False.elim hff

open Classical in
private noncomputable def cdInitWorld {L : Sig} (M : KripkeModel L) (w₀ : M.W) : CDWorld M where
  w := w₀
  f := fun x => match x with
    | Sum.inl c => some (M.const w₀ c)
    | Sum.inr (0, u) => if hu : u.1 = w₀ then some (hu ▸ u.2) else none
    | Sum.inr (_ + 1, _) => none
  hconst := fun _ => rfl
  hsurj := fun d => ⟨Sum.inr (0, ⟨w₀, d⟩), by simp⟩
  hbound := ⟨1, fun m hm u => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rfl⟩

private lemma part3_transfer (L : Sig) (M : KripkeModel L) (w₀ : M.W) (n : ℕ)
    (ρ₀ : Fin n → M.D w₀) :
    ∃ (M' : ConstDomainModel L) (w₀' : M'.W) (ρ₀' : Fin n → M'.D),
      ∀ (φ : Formula L n), φ.ForallFree →
        (M'.toKripkeModel.forces w₀' ρ₀' φ ↔ M.forces w₀ ρ₀ φ) := by
  classical
  refine ⟨cdTransferModel M w₀, cdInitWorld M w₀, fun i => Sum.inr (0, ⟨w₀, ρ₀ i⟩), ?_⟩
  intro φ hφ
  refine cdTransfer_forces M w₀ φ hφ (cdInitWorld M w₀)
    (fun i => Sum.inr (0, ⟨w₀, ρ₀ i⟩)) ρ₀ ?_
  intro i
  dsimp [cdInitWorld]
  simp

end CDTransfer

/-!
## Part 4. Kripke completeness of `ND` and Fitting's Theorem 6.1
-/

section Completeness

/-! ### 4a. Structural and compactness lemmas for `ND` -/

private lemma nd_mono {L : Sig} {n : ℕ} {Γ Δ : Set (Formula L n)} {φ : Formula L n}
    (h : ND Γ φ) : Γ ⊆ Δ → ND Δ φ := by
  induction h with
  | ax hmem => intro hsub; exact ND.ax (hsub hmem)
  | bot_elim _ ih => intro hsub; exact ND.bot_elim (ih hsub)
  | and_intro _ _ ih1 ih2 => intro hsub; exact ND.and_intro (ih1 hsub) (ih2 hsub)
  | and_left _ ih => intro hsub; exact ND.and_left (ih hsub)
  | and_right _ ih => intro hsub; exact ND.and_right (ih hsub)
  | or_left _ ih => intro hsub; exact ND.or_left (ih hsub)
  | or_right _ ih => intro hsub; exact ND.or_right (ih hsub)
  | or_elim _ _ _ ih1 ih2 ih3 =>
      intro hsub
      exact ND.or_elim (ih1 hsub)
        (ih2 (fun x hx => hx.elim Or.inl (fun h => Or.inr (hsub h))))
        (ih3 (fun x hx => hx.elim Or.inl (fun h => Or.inr (hsub h))))
  | imp_intro _ ih =>
      intro hsub
      exact ND.imp_intro (ih (fun x hx => hx.elim Or.inl (fun h => Or.inr (hsub h))))
  | imp_elim _ _ ih1 ih2 =>
      intro hsub
      exact ND.imp_elim (ih1 hsub) (ih2 hsub)
  | all_intro _ ih =>
      intro hsub
      exact ND.all_intro (ih (Set.image_mono hsub))
  | all_elim t _ ih =>
      intro hsub
      exact ND.all_elim t (ih hsub)
  | ex_intro t _ ih =>
      intro hsub
      exact ND.ex_intro t (ih hsub)
  | ex_elim _ _ ih1 ih2 =>
      intro hsub
      exact ND.ex_elim (ih1 hsub)
        (ih2 (fun x hx => hx.elim Or.inl (fun h => Or.inr (Set.image_mono hsub h))))
  | nonempty_elim _ ih =>
      intro hsub
      exact ND.nonempty_elim (ih (Set.image_mono hsub))

private lemma nd_cut {L : Sig} {n : ℕ} {Γ : Set (Formula L n)} {φ ψ : Formula L n}
    (h1 : ND Γ φ) (h2 : ND (insert φ Γ) ψ) : ND Γ ψ :=
  ND.imp_elim (ND.imp_intro h2) h1

private lemma list_pullback_image {α β : Type} (f : α → β) (S : Set α) :
    ∀ (l : List β), (∀ y ∈ l, y ∈ Set.image f S) →
      ∃ l' : List α, (∀ x ∈ l', x ∈ S) ∧ ∀ y ∈ l, y ∈ Set.image f {x | x ∈ l'}
  | [], _ => ⟨[], fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | y :: ys, h => by
      obtain ⟨x, hxS, rfl⟩ := h y (List.mem_cons_self ..)
      obtain ⟨l', hl'S, hl'img⟩ := list_pullback_image f S ys
        (fun z hz => h z (List.mem_cons_of_mem _ hz))
      refine ⟨x :: l', ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hxS
        · exact hl'S a ha'
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ⟨x, List.mem_cons_self .., rfl⟩
        · obtain ⟨a, ha, rfl⟩ := hl'img b hb'
          exact ⟨a, List.mem_cons_of_mem _ ha, rfl⟩

private lemma list_pullback_insert_image {α β : Type} (f : α → β) (a₀ : β) (S : Set α) :
    ∀ (l : List β), (∀ y ∈ l, y ∈ insert a₀ (Set.image f S)) →
      ∃ l' : List α, (∀ x ∈ l', x ∈ S) ∧
        ∀ y ∈ l, y ∈ insert a₀ (Set.image f {x | x ∈ l'})
  | [], _ => ⟨[], fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | y :: ys, h => by
      obtain ⟨l', hl'S, hl'img⟩ := list_pullback_insert_image f a₀ S ys
        (fun z hz => h z (List.mem_cons_of_mem _ hz))
      rcases h y (List.mem_cons_self ..) with rfl | ⟨x, hxS, rfl⟩
      · refine ⟨l', hl'S, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact Or.inl rfl
        · exact hl'img b hb'
      · refine ⟨x :: l', ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hxS
          · exact hl'S a ha'
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact Or.inr ⟨x, List.mem_cons_self .., rfl⟩
          · rcases hl'img b hb' with rfl | ⟨a, ha, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, rfl⟩

private lemma list_filter_insert {α : Type} (a₀ : α) (S : Set α) :
    ∀ (l : List α), (∀ y ∈ l, y ∈ insert a₀ S) →
      ∃ l' : List α, (∀ x ∈ l', x ∈ S) ∧ ∀ y ∈ l, y ∈ insert a₀ {x | x ∈ l'}
  | [], _ => ⟨[], fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | y :: ys, h => by
      obtain ⟨l', hl'S, hl'sub⟩ := list_filter_insert a₀ S ys
        (fun z hz => h z (List.mem_cons_of_mem _ hz))
      rcases h y (List.mem_cons_self ..) with rfl | hyS
      · refine ⟨l', hl'S, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact Or.inl rfl
        · exact hl'sub b hb'
      · refine ⟨y :: l', ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hyS
          · exact hl'S a ha'
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact Or.inr (List.mem_cons_self ..)
          · rcases hl'sub b hb' with rfl | hb''
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ hb'')

private lemma nd_compact {L : Sig} {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L n}
    (h : ND Γ φ) :
    ∃ l : List (Formula L n), (∀ x ∈ l, x ∈ Γ) ∧ ND {x | x ∈ l} φ := by
  induction h with
  | @ax n Γ φ hmem =>
      refine ⟨[φ], ?_, ND.ax (List.mem_cons_self ..)⟩
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact hmem
  | bot_elim _ ih =>
      obtain ⟨l, hl, hd⟩ := ih
      exact ⟨l, hl, ND.bot_elim hd⟩
  | and_intro _ _ ih1 ih2 =>
      obtain ⟨l1, hl1, hd1⟩ := ih1
      obtain ⟨l2, hl2, hd2⟩ := ih2
      refine ⟨l1 ++ l2, ?_, ND.and_intro
        (nd_mono hd1 (fun x hx => List.mem_append_left l2 hx))
        (nd_mono hd2 (fun x hx => List.mem_append_right l1 hx))⟩
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hl1 x h1
      · exact hl2 x h2
  | and_left _ ih =>
      obtain ⟨l, hl, hd⟩ := ih
      exact ⟨l, hl, ND.and_left hd⟩
  | and_right _ ih =>
      obtain ⟨l, hl, hd⟩ := ih
      exact ⟨l, hl, ND.and_right hd⟩
  | or_left _ ih =>
      obtain ⟨l, hl, hd⟩ := ih
      exact ⟨l, hl, ND.or_left hd⟩
  | or_right _ ih =>
      obtain ⟨l, hl, hd⟩ := ih
      exact ⟨l, hl, ND.or_right hd⟩
  | or_elim _ _ _ ih1 ih2 ih3 =>
      obtain ⟨l1, hl1, hd1⟩ := ih1
      obtain ⟨l2, hl2, hd2⟩ := ih2
      obtain ⟨l3, hl3, hd3⟩ := ih3
      obtain ⟨l2', hl2'Γ, hl2'sub⟩ := list_filter_insert _ _ l2 hl2
      obtain ⟨l3', hl3'Γ, hl3'sub⟩ := list_filter_insert _ _ l3 hl3
      refine ⟨l1 ++ l2' ++ l3', ?_, ND.or_elim
        (nd_mono hd1 (fun x hx => List.mem_append_left l3' (List.mem_append_left l2' hx)))
        (nd_mono hd2 (fun x hx => by
          rcases hl2'sub x hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_left l3' (List.mem_append_right l1 hx'))))
        (nd_mono hd3 (fun x hx => by
          rcases hl3'sub x hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_right (l1 ++ l2') hx')))⟩
      intro x hx
      rcases List.mem_append.mp hx with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hl1 x h1
        · exact hl2'Γ x h2
      · exact hl3'Γ x h3
  | imp_intro _ ih =>
      obtain ⟨l, hl, hd⟩ := ih
      obtain ⟨l', hl'Γ, hl'sub⟩ := list_filter_insert _ _ l hl
      exact ⟨l', hl'Γ, ND.imp_intro (nd_mono hd hl'sub)⟩
  | imp_elim _ _ ih1 ih2 =>
      obtain ⟨l1, hl1, hd1⟩ := ih1
      obtain ⟨l2, hl2, hd2⟩ := ih2
      refine ⟨l1 ++ l2, ?_, ND.imp_elim
        (nd_mono hd1 (fun x hx => List.mem_append_left l2 hx))
        (nd_mono hd2 (fun x hx => List.mem_append_right l1 hx))⟩
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hl1 x h1
      · exact hl2 x h2
  | all_intro _ ih =>
      obtain ⟨l, hl, hd⟩ := ih
      obtain ⟨l', hl'Γ, hl'img⟩ := list_pullback_image Formula.weaken _ l hl
      exact ⟨l', hl'Γ, ND.all_intro (nd_mono hd hl'img)⟩
  | all_elim t _ ih =>
      obtain ⟨l, hl, hd⟩ := ih
      exact ⟨l, hl, ND.all_elim t hd⟩
  | ex_intro t _ ih =>
      obtain ⟨l, hl, hd⟩ := ih
      exact ⟨l, hl, ND.ex_intro t hd⟩
  | ex_elim _ _ ih1 ih2 =>
      obtain ⟨l1, hl1, hd1⟩ := ih1
      obtain ⟨l2, hl2, hd2⟩ := ih2
      obtain ⟨l2', hl2'Γ, hl2'img⟩ := list_pullback_insert_image Formula.weaken _ _ l2 hl2
      refine ⟨l1 ++ l2', ?_, ND.ex_elim
        (nd_mono hd1 (fun x hx => List.mem_append_left l2' hx))
        (nd_mono hd2 (fun x hx => by
          rcases hl2'img x hx with rfl | ⟨a, ha, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨a, List.mem_append_right l1 ha, rfl⟩))⟩
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hl1 x h1
      · exact hl2'Γ x h2
  | nonempty_elim _ ih =>
      obtain ⟨l, hl, hd⟩ := ih
      obtain ⟨l', hl'Γ, hl'img⟩ := list_pullback_image Formula.weaken _ l hl
      exact ⟨l', hl'Γ, ND.nonempty_elim (nd_mono hd hl'img)⟩

/-! ### 4b. Substitution composition and constant-to-variable abstraction -/

private lemma liftRen_comp {n m p : ℕ} (f : Fin n → Fin m) (g : Fin m → Fin p) :
    (fun i => liftRen g (liftRen f i)) = liftRen (fun i => g (f i)) := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

private lemma term_rename_comp {L : Sig} {n m p : ℕ}
    (f : Fin n → Fin m) (g : Fin m → Fin p) (t : Term L n) :
    (t.rename f).rename g = t.rename (fun i => g (f i)) := by
  cases t <;> rfl

private lemma term_rename_subst {L : Sig} {n m p : ℕ}
    (f : Fin n → Fin m) (σ : Fin m → Term L p) (t : Term L n) :
    (t.rename f).subst σ = t.subst (fun i => σ (f i)) := by
  cases t <;> rfl

private lemma term_subst_rename {L : Sig} {n m p : ℕ}
    (σ : Fin n → Term L m) (f : Fin m → Fin p) (t : Term L n) :
    (t.subst σ).rename f = t.subst (fun i => (σ i).rename f) := by
  cases t <;> rfl

private lemma term_subst_comp {L : Sig} {n m p : ℕ}
    (σ : Fin n → Term L m) (τ : Fin m → Term L p) (t : Term L n) :
    (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ) := by
  cases t <;> rfl

private lemma liftSubst_comp {L : Sig} {n m p : ℕ}
    (σ : Fin n → Term L m) (τ : Fin m → Term L p) :
    (fun i => (liftSubst σ i).subst (liftSubst τ)) =
      liftSubst (fun i => (σ i).subst τ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  dsimp [liftSubst]
  rw [term_rename_subst, term_subst_rename]
  rfl

private lemma formula_subst_comp {L : Sig} :
    ∀ {n m p : ℕ} (φ : Formula L n) (σ : Fin n → Term L m) (τ : Fin m → Term L p),
      (φ.subst σ).subst τ = φ.subst (fun i => (σ i).subst τ)
  | _, _, _, .bot, _, _ => rfl
  | _, _, _, .rel r ts, σ, τ => by
      dsimp [Formula.subst]
      congr 1
      funext i
      exact term_subst_comp σ τ (ts i)
  | _, _, _, .and φ ψ, σ, τ => by
      dsimp [Formula.subst]
      rw [formula_subst_comp φ, formula_subst_comp ψ]
  | _, _, _, .or φ ψ, σ, τ => by
      dsimp [Formula.subst]
      rw [formula_subst_comp φ, formula_subst_comp ψ]
  | _, _, _, .imp φ ψ, σ, τ => by
      dsimp [Formula.subst]
      rw [formula_subst_comp φ, formula_subst_comp ψ]
  | _, _, _, .ex φ, σ, τ => by
      dsimp [Formula.subst]
      rw [formula_subst_comp φ, liftSubst_comp]
  | _, _, _, .all φ, σ, τ => by
      dsimp [Formula.subst]
      rw [formula_subst_comp φ, liftSubst_comp]

private lemma inst0_subst_lift {L : Sig} {n m : ℕ} (φ : Formula L (n + 1))
    (σ : Fin n → Term L m) (t : Term L m) :
    (φ.subst (liftSubst σ)).inst0 t = φ.subst (Fin.cases t σ) := by
  dsimp [Formula.inst0]
  rw [formula_subst_comp]
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  dsimp [liftSubst]
  rw [term_rename_subst]
  cases σ j <;> rfl

/-- Signature homomorphism that preserves relation symbols and arities, sending
each constant either to a constant in `L₂` or (`none`) to a fresh variable. -/
private def skipFin {n : ℕ} (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < k.val then ⟨i.val, Nat.lt_trans h k.isLt⟩ else i.succ

private lemma skipFin_zero {n : ℕ} (i : Fin n) : skipFin (0 : Fin (n + 1)) i = i.succ := by
  dsimp [skipFin]

private lemma liftRen_skipFin {n : ℕ} (k : Fin (n + 1)) :
    liftRen (skipFin k) = skipFin k.succ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · dsimp [liftRen, skipFin]
  · dsimp [liftRen, skipFin]
    by_cases hj : j.val < k.val
    · simp [hj]
    · simp [hj]

/-- Signature with identical relation symbols and arities, replacing `Const` with `C`. -/
private abbrev withConst (L : Sig) (C : Type) : Sig where
  Rel := L.Rel
  arity := L.arity
  Const := C

private def mapTermToVar {L : Sig} {C₁ C₂ : Type} (θ : C₁ → Option C₂)
    {n : ℕ} (k : Fin (n + 1)) : Term (withConst L C₁) n → Term (withConst L C₂) (n + 1)
  | .var i => .var (skipFin k i)
  | .const c => match θ c with
      | some c' => .const c'
      | none => .var k

private def mapFormToVar {L : Sig} {C₁ C₂ : Type} (θ : C₁ → Option C₂) :
    ∀ {n : ℕ}, Fin (n + 1) → Formula (withConst L C₁) n → Formula (withConst L C₂) (n + 1)
  | _, _, .bot => .bot
  | _, k, .rel r ts => .rel r (fun i => mapTermToVar θ k (ts i))
  | _, k, .and φ ψ => .and (mapFormToVar θ k φ) (mapFormToVar θ k ψ)
  | _, k, .or φ ψ => .or (mapFormToVar θ k φ) (mapFormToVar θ k ψ)
  | _, k, .imp φ ψ => .imp (mapFormToVar θ k φ) (mapFormToVar θ k ψ)
  | _, k, .ex φ => .ex (mapFormToVar θ k.succ φ)
  | _, k, .all φ => .all (mapFormToVar θ k.succ φ)

private lemma mapTermToVar_rename_succ {L : Sig} {C₁ C₂ : Type} (θ : C₁ → Option C₂)
    {n : ℕ} (k : Fin (n + 1)) (t : Term (withConst L C₁) n) :
    mapTermToVar θ k.succ (t.rename Fin.succ) = (mapTermToVar θ k t).rename Fin.succ := by
  cases t with
  | var i =>
      dsimp [Term.rename, mapTermToVar]
      have h := congrFun (liftRen_skipFin k) i.succ
      exact congrArg Term.var h.symm
  | const c =>
      dsimp [Term.rename, mapTermToVar]
      cases θ c <;> rfl

private lemma mapFormToVar_rename_gen {L : Sig} {C₁ C₂ : Type} (θ : C₁ → Option C₂) :
    ∀ {n m : ℕ} (φ : Formula (withConst L C₁) n)
      (k : Fin (n + 1)) (l : Fin (m + 1))
      (f : Fin n → Fin m) (g : Fin (n + 1) → Fin (m + 1)),
      g k = l → (∀ i, g (skipFin k i) = skipFin l (f i)) →
      mapFormToVar θ l (φ.rename f) = (mapFormToVar θ k φ).rename g
  | _, _, .bot, _, _, _, _, _, _ => rfl
  | _, _, .rel r ts, k, l, f, g, hkl, hskip => by
      dsimp [Formula.rename, mapFormToVar]
      congr 1
      funext i
      cases ts i with
      | var j =>
          dsimp [Term.rename, mapTermToVar]
          exact congrArg Term.var (hskip j).symm
      | const c =>
          dsimp [Term.rename, mapTermToVar]
          cases θ c with
          | some _ => rfl
          | none => exact congrArg Term.var hkl.symm
  | _, _, .and φ ψ, k, l, f, g, hkl, hskip => by
      dsimp [Formula.rename, mapFormToVar]
      rw [mapFormToVar_rename_gen θ φ k l f g hkl hskip,
        mapFormToVar_rename_gen θ ψ k l f g hkl hskip]
  | _, _, .or φ ψ, k, l, f, g, hkl, hskip => by
      dsimp [Formula.rename, mapFormToVar]
      rw [mapFormToVar_rename_gen θ φ k l f g hkl hskip,
        mapFormToVar_rename_gen θ ψ k l f g hkl hskip]
  | _, _, .imp φ ψ, k, l, f, g, hkl, hskip => by
      dsimp [Formula.rename, mapFormToVar]
      rw [mapFormToVar_rename_gen θ φ k l f g hkl hskip,
        mapFormToVar_rename_gen θ ψ k l f g hkl hskip]
  | _, _, .ex φ, k, l, f, g, hkl, hskip => by
      dsimp [Formula.rename, mapFormToVar]
      congr 1
      refine mapFormToVar_rename_gen θ φ k.succ l.succ (liftRen f) (liftRen g) ?_ ?_
      · dsimp [liftRen]; exact congrArg Fin.succ hkl
      · intro i
        rw [← liftRen_skipFin k, ← liftRen_skipFin l]
        refine Fin.cases rfl (fun j => ?_) i
        dsimp [liftRen]
        exact congrArg Fin.succ (hskip j)
  | _, _, .all φ, k, l, f, g, hkl, hskip => by
      dsimp [Formula.rename, mapFormToVar]
      congr 1
      refine mapFormToVar_rename_gen θ φ k.succ l.succ (liftRen f) (liftRen g) ?_ ?_
      · dsimp [liftRen]; exact congrArg Fin.succ hkl
      · intro i
        rw [← liftRen_skipFin k, ← liftRen_skipFin l]
        refine Fin.cases rfl (fun j => ?_) i
        dsimp [liftRen]
        exact congrArg Fin.succ (hskip j)

private lemma mapFormToVar_weaken {L : Sig} {C₁ C₂ : Type} (θ : C₁ → Option C₂)
    {n : ℕ} (k : Fin (n + 1)) (φ : Formula (withConst L C₁) n) :
    mapFormToVar θ k.succ φ.weaken = (mapFormToVar θ k φ).weaken := by
  refine mapFormToVar_rename_gen θ φ k k.succ Fin.succ Fin.succ rfl ?_
  intro i
  have h := congrFun (liftRen_skipFin k) i.succ
  exact h

private lemma mapFormToVar_subst_gen {L : Sig} {C₁ C₂ : Type} (θ : C₁ → Option C₂) :
    ∀ {n m : ℕ} (φ : Formula (withConst L C₁) n)
      (k : Fin (n + 1)) (l : Fin (m + 1))
      (σ : Fin n → Term (withConst L C₁) m)
      (τ : Fin (n + 1) → Term (withConst L C₂) (m + 1)),
      τ k = .var l → (∀ i, τ (skipFin k i) = mapTermToVar θ l (σ i)) →
      mapFormToVar θ l (φ.subst σ) = (mapFormToVar θ k φ).subst τ
  | _, _, .bot, _, _, _, _, _, _ => rfl
  | _, _, .rel r ts, k, l, σ, τ, hkl, hskip => by
      dsimp [Formula.subst, mapFormToVar]
      congr 1
      funext i
      cases ts i with
      | var j =>
          dsimp [Term.subst, mapTermToVar]
          exact (hskip j).symm
      | const c =>
          dsimp [Term.subst, mapTermToVar]
          cases θ c with
          | some _ => rfl
          | none => exact hkl.symm
  | _, _, .and φ ψ, k, l, σ, τ, hkl, hskip => by
      dsimp [Formula.subst, mapFormToVar]
      rw [mapFormToVar_subst_gen θ φ k l σ τ hkl hskip,
        mapFormToVar_subst_gen θ ψ k l σ τ hkl hskip]
  | _, _, .or φ ψ, k, l, σ, τ, hkl, hskip => by
      dsimp [Formula.subst, mapFormToVar]
      rw [mapFormToVar_subst_gen θ φ k l σ τ hkl hskip,
        mapFormToVar_subst_gen θ ψ k l σ τ hkl hskip]
  | _, _, .imp φ ψ, k, l, σ, τ, hkl, hskip => by
      dsimp [Formula.subst, mapFormToVar]
      rw [mapFormToVar_subst_gen θ φ k l σ τ hkl hskip,
        mapFormToVar_subst_gen θ ψ k l σ τ hkl hskip]
  | _, _, .ex φ, k, l, σ, τ, hkl, hskip => by
      dsimp [Formula.subst, mapFormToVar]
      congr 1
      refine mapFormToVar_subst_gen θ φ k.succ l.succ (liftSubst σ) (liftSubst τ) ?_ ?_
      · dsimp [liftSubst]; rw [hkl]; rfl
      · intro i
        rw [← liftRen_skipFin k]
        refine Fin.cases ?_ (fun j => ?_) i
        · dsimp [liftRen, liftSubst, mapTermToVar, skipFin]
        · dsimp [liftRen, liftSubst]
          rw [hskip j, mapTermToVar_rename_succ]
  | _, _, .all φ, k, l, σ, τ, hkl, hskip => by
      dsimp [Formula.subst, mapFormToVar]
      congr 1
      refine mapFormToVar_subst_gen θ φ k.succ l.succ (liftSubst σ) (liftSubst τ) ?_ ?_
      · dsimp [liftSubst]; rw [hkl]; rfl
      · intro i
        rw [← liftRen_skipFin k]
        refine Fin.cases ?_ (fun j => ?_) i
        · dsimp [liftRen, liftSubst, mapTermToVar, skipFin]
        · dsimp [liftRen, liftSubst]
          rw [hskip j, mapTermToVar_rename_succ]

private lemma mapFormToVar_inst0 {L : Sig} {C₁ C₂ : Type} (θ : C₁ → Option C₂)
    {n : ℕ} (k : Fin (n + 1)) (t : Term (withConst L C₁) n)
    (φ : Formula (withConst L C₁) (n + 1)) :
    mapFormToVar θ k (φ.inst0 t) =
      (mapFormToVar θ k.succ φ).inst0 (mapTermToVar θ k t) := by
  refine mapFormToVar_subst_gen θ φ k.succ k (Fin.cases t Term.var)
    (Fin.cases (mapTermToVar θ k t) Term.var) rfl ?_
  intro i
  rw [← liftRen_skipFin k]
  refine Fin.cases rfl (fun j => rfl) i

private lemma nd_mapFormToVar {L : Sig} {C₁ C₂ : Type} (θ : C₁ → Option C₂)
    {n : ℕ} {Γ : Set (Formula (withConst L C₁) n)} {φ : Formula (withConst L C₁) n}
    (h : ND Γ φ) :
    ∀ (k : Fin (n + 1)),
      ND (Set.image (mapFormToVar θ k) Γ) (mapFormToVar θ k φ) := by
  induction h with
  | ax hmem =>
      intro k
      exact ND.ax ⟨_, hmem, rfl⟩
  | bot_elim _ ih =>
      intro k
      exact ND.bot_elim (ih k)
  | and_intro _ _ ih1 ih2 =>
      intro k
      exact ND.and_intro (ih1 k) (ih2 k)
  | and_left _ ih =>
      intro k
      exact ND.and_left (ih k)
  | and_right _ ih =>
      intro k
      exact ND.and_right (ih k)
  | or_left _ ih =>
      intro k
      exact ND.or_left (ih k)
  | or_right _ ih =>
      intro k
      exact ND.or_right (ih k)
  | or_elim _ _ _ ih1 ih2 ih3 =>
      intro k
      have h2 := ih2 k
      have h3 := ih3 k
      rw [Set.image_insert_eq] at h2 h3
      exact ND.or_elim (ih1 k) h2 h3
  | imp_intro _ ih =>
      intro k
      have h1 := ih k
      rw [Set.image_insert_eq] at h1
      exact ND.imp_intro h1
  | imp_elim _ _ ih1 ih2 =>
      intro k
      exact ND.imp_elim (ih1 k) (ih2 k)
  | all_intro _ ih =>
      intro k
      refine ND.all_intro ?_
      have h1 := ih k.succ
      rw [Set.image_image] at h1
      have heq : (fun (x : Formula (withConst L C₁) _) => mapFormToVar θ k.succ x.weaken) =
          (fun x => (mapFormToVar θ k x).weaken) := by
        funext x
        exact mapFormToVar_weaken θ k x
      rw [heq, ← Set.image_image] at h1
      exact h1
  | all_elim t _ ih =>
      intro k
      rw [mapFormToVar_inst0]
      exact ND.all_elim (mapTermToVar θ k t) (ih k)
  | ex_intro t _ ih =>
      intro k
      have h1 := ih k
      rw [mapFormToVar_inst0] at h1
      exact ND.ex_intro (mapTermToVar θ k t) h1
  | ex_elim _ _ ih1 ih2 =>
      intro k
      refine ND.ex_elim (ih1 k) ?_
      have h2 := ih2 k.succ
      rw [Set.image_insert_eq, Set.image_image, mapFormToVar_weaken] at h2
      have heq : (fun (x : Formula (withConst L C₁) _) => mapFormToVar θ k.succ x.weaken) =
          (fun x => (mapFormToVar θ k x).weaken) := by
        funext x
        exact mapFormToVar_weaken θ k x
      rw [heq, ← Set.image_image] at h2
      exact h2
  | nonempty_elim _ ih =>
      intro k
      refine ND.nonempty_elim ?_
      have h1 := ih k.succ
      rw [Set.image_image, mapFormToVar_weaken] at h1
      have heq : (fun (x : Formula (withConst L C₁) _) => mapFormToVar θ k.succ x.weaken) =
          (fun x => (mapFormToVar θ k x).weaken) := by
        funext x
        exact mapFormToVar_weaken θ k x
      rw [heq, ← Set.image_image] at h1
      exact h1

/-- Constant avoidance predicate on terms and formulas. -/
private def termAvoids {L : Sig} {n : ℕ} (c : L.Const) : Term L n → Prop
  | .var _ => True
  | .const c' => c' ≠ c

private def formAvoids {L : Sig} (c : L.Const) : ∀ {n : ℕ}, Formula L n → Prop
  | _, .bot => True
  | _, .rel _ ts => ∀ i, termAvoids c (ts i)
  | _, .and φ ψ => formAvoids c φ ∧ formAvoids c ψ
  | _, .or φ ψ => formAvoids c φ ∧ formAvoids c ψ
  | _, .imp φ ψ => formAvoids c φ ∧ formAvoids c ψ
  | _, .ex φ => formAvoids c φ
  | _, .all φ => formAvoids c φ

private noncomputable def abstractθ {C : Type} (c : C) (c' : C) : Option C :=
  by classical exact if c' = c then none else some c'

private lemma mapFormToVar_abstract_avoids {L : Sig} (c : L.Const) :
    ∀ {n : ℕ} (φ : Formula (withConst L L.Const) n) (k : Fin (n + 1)),
      formAvoids c φ →
      mapFormToVar (abstractθ c) k φ = φ.rename (skipFin k)
  | _, .bot, _, _ => rfl
  | _, .rel r ts, k, hav => by
      dsimp [mapFormToVar, Formula.rename]
      congr 1
      funext i
      cases ht : ts i with
      | var j => rfl
      | const c' =>
          have hne : c' ≠ c := by
            have := hav i
            rw [ht] at this
            exact this
          classical
          dsimp [mapTermToVar, Term.rename, abstractθ]
          simp [hne]
  | _, .and φ ψ, k, h => by
      dsimp [mapFormToVar, Formula.rename]
      rw [mapFormToVar_abstract_avoids c φ k h.1, mapFormToVar_abstract_avoids c ψ k h.2]
  | _, .or φ ψ, k, h => by
      dsimp [mapFormToVar, Formula.rename]
      rw [mapFormToVar_abstract_avoids c φ k h.1, mapFormToVar_abstract_avoids c ψ k h.2]
  | _, .imp φ ψ, k, h => by
      dsimp [mapFormToVar, Formula.rename]
      rw [mapFormToVar_abstract_avoids c φ k h.1, mapFormToVar_abstract_avoids c ψ k h.2]
  | _, .ex φ, k, h => by
      dsimp [mapFormToVar, Formula.rename]
      rw [mapFormToVar_abstract_avoids c φ k.succ h, liftRen_skipFin]
  | _, .all φ, k, h => by
      dsimp [mapFormToVar, Formula.rename]
      rw [mapFormToVar_abstract_avoids c φ k.succ h, liftRen_skipFin]

private lemma mapFormToVar_abstract_avoids_zero {L : Sig} (c : L.Const)
    {n : ℕ} (φ : Formula (withConst L L.Const) n) (hav : formAvoids c φ) :
    mapFormToVar (abstractθ c) (0 : Fin (n + 1)) φ = φ.weaken := by
  rw [mapFormToVar_abstract_avoids c φ 0 hav]
  dsimp [Formula.weaken]
  have hsk : skipFin (0 : Fin (n + 1)) = Fin.succ := funext skipFin_zero
  rw [hsk]

private lemma rename_subst_id {L : Sig} :
    ∀ {p q : ℕ} (χ : Formula L p) (f : Fin p → Fin q) (σ : Fin q → Term L p),
      (∀ i, σ (f i) = .var i) → (χ.rename f).subst σ = χ
  | _, _, .bot, _, _, _ => rfl
  | _, _, .rel _ ts, f, σ, h => by
      dsimp [Formula.rename, Formula.subst]
      congr 1
      funext i
      cases ts i with
      | var j => exact h j
      | const _ => rfl
  | _, _, .and a b, f, σ, h => by
      dsimp [Formula.rename, Formula.subst]
      rw [rename_subst_id a f σ h, rename_subst_id b f σ h]
  | _, _, .or a b, f, σ, h => by
      dsimp [Formula.rename, Formula.subst]
      rw [rename_subst_id a f σ h, rename_subst_id b f σ h]
  | _, _, .imp a b, f, σ, h => by
      dsimp [Formula.rename, Formula.subst]
      rw [rename_subst_id a f σ h, rename_subst_id b f σ h]
  | _, _, .ex a, f, σ, h => by
      dsimp [Formula.rename, Formula.subst]
      congr 1
      refine rename_subst_id a (liftRen f) (liftSubst σ) ?_
      intro i
      refine Fin.cases rfl (fun j => ?_) i
      dsimp [liftRen, liftSubst]
      rw [h j]
      rfl
  | _, _, .all a, f, σ, h => by
      dsimp [Formula.rename, Formula.subst]
      congr 1
      refine rename_subst_id a (liftRen f) (liftSubst σ) ?_
      intro i
      refine Fin.cases rfl (fun j => ?_) i
      dsimp [liftRen, liftSubst]
      rw [h j]
      rfl

private lemma mapFormToVar_abstract_inst0 {L : Sig} (c : L.Const)
    {n : ℕ} (φ : Formula (withConst L L.Const) (n + 1)) (hav : formAvoids c φ) :
    mapFormToVar (abstractθ c) (0 : Fin (n + 1)) (φ.inst0 (.const c)) = φ := by
  rw [mapFormToVar_inst0, mapFormToVar_abstract_avoids c φ (0 : Fin (n + 1)).succ hav]
  classical
  have ht : mapTermToVar (abstractθ c) (0 : Fin (n + 1)) (.const c) = .var 0 := by
    dsimp [mapTermToVar, abstractθ]
    simp
  rw [ht]
  refine rename_subst_id φ (skipFin (0 : Fin (n + 1)).succ) (Fin.cases (.var 0) Term.var) ?_
  intro i
  rw [← liftRen_skipFin (0 : Fin (n + 1))]
  refine Fin.cases rfl (fun j => ?_) i
  dsimp [liftRen]
  rw [skipFin_zero]

private lemma nd_all_intro_fresh {L : Sig} {Γ : Set (Formula (withConst L L.Const) 0)}
    {φ : Formula (withConst L L.Const) 1} {c : L.Const}
    (hΓ : ∀ γ ∈ Γ, formAvoids c γ) (hφ : formAvoids c φ)
    (h : ND Γ (φ.inst0 (.const c))) : ND Γ (.all φ) := by
  refine ND.all_intro ?_
  have h1 := nd_mapFormToVar (abstractθ c) h 0
  rw [mapFormToVar_abstract_inst0 c φ hφ] at h1
  refine nd_mono h1 ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨γ, hγ, (mapFormToVar_abstract_avoids_zero c γ (hΓ γ hγ)).symm⟩

private lemma nd_ex_elim_fresh {L : Sig} {Γ : Set (Formula (withConst L L.Const) 0)}
    {φ : Formula (withConst L L.Const) 1} {ψ : Formula (withConst L L.Const) 0} {c : L.Const}
    (hex : ND Γ (.ex φ))
    (hΓ : ∀ γ ∈ Γ, formAvoids c γ) (hφ : formAvoids c φ) (hψ : formAvoids c ψ)
    (h : ND (insert (φ.inst0 (.const c)) Γ) ψ) : ND Γ ψ := by
  refine ND.ex_elim hex ?_
  have h1 := nd_mapFormToVar (abstractθ c) h 0
  rw [Set.image_insert_eq, mapFormToVar_abstract_inst0 c φ hφ,
    mapFormToVar_abstract_avoids_zero c ψ hψ] at h1
  refine nd_mono h1 ?_
  rintro _ (rfl | ⟨γ, hγ, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨γ, hγ, (mapFormToVar_abstract_avoids_zero c γ (hΓ γ hγ)).symm⟩

/-! ### 4c. Extended Henkin pool signature and prefix-free formula encoding -/

private abbrev Atom (L : Sig) : Type :=
  L.Rel ⊕ L.Const ⊕ ℕ

private abbrev Pool (L : Sig) : Type :=
  ℕ × ℕ × List (Atom L)

private abbrev ExtSig (L : Sig) : Sig :=
  withConst L (L.Const ⊕ Pool L)

private def embedTerm {L : Sig} {n : ℕ} : Term L n → Term (ExtSig L) n
  | .var i => .var i
  | .const c => .const (Sum.inl c)

private def embedForm {L : Sig} : ∀ {n : ℕ}, Formula L n → Formula (ExtSig L) n
  | _, .bot => .bot
  | _, .rel r ts => .rel r (fun i => embedTerm (ts i))
  | _, .and φ ψ => .and (embedForm φ) (embedForm ψ)
  | _, .or φ ψ => .or (embedForm φ) (embedForm ψ)
  | _, .imp φ ψ => .imp (embedForm φ) (embedForm ψ)
  | _, .ex φ => .ex (embedForm φ)
  | _, .all φ => .all (embedForm φ)

private def dropPoolθ {L : Sig} : L.Const ⊕ Pool L → Option L.Const
  | Sum.inl c => some c
  | Sum.inr _ => none

private lemma mapFormToVar_dropPool_embed {L : Sig} :
    ∀ {n : ℕ} (φ : Formula L n) (k : Fin (n + 1)),
      mapFormToVar (@dropPoolθ L) k (embedForm φ) = φ.rename (skipFin k)
  | _, .bot, _ => rfl
  | _, .rel r ts, k => by
      dsimp [embedForm, mapFormToVar, Formula.rename]
      congr 1
      funext i
      cases ts i <;> rfl
  | _, .and φ ψ, k => by
      dsimp [embedForm, mapFormToVar, Formula.rename]
      rw [mapFormToVar_dropPool_embed φ k, mapFormToVar_dropPool_embed ψ k]
  | _, .or φ ψ, k => by
      dsimp [embedForm, mapFormToVar, Formula.rename]
      rw [mapFormToVar_dropPool_embed φ k, mapFormToVar_dropPool_embed ψ k]
  | _, .imp φ ψ, k => by
      dsimp [embedForm, mapFormToVar, Formula.rename]
      rw [mapFormToVar_dropPool_embed φ k, mapFormToVar_dropPool_embed ψ k]
  | _, .ex φ, k => by
      dsimp [embedForm, mapFormToVar, Formula.rename]
      rw [mapFormToVar_dropPool_embed φ k.succ, liftRen_skipFin]
  | _, .all φ, k => by
      dsimp [embedForm, mapFormToVar, Formula.rename]
      rw [mapFormToVar_dropPool_embed φ k.succ, liftRen_skipFin]

private lemma nd_conservative_embed {L : Sig} {φ : Formula L 0}
    (h : ND (∅ : Set (Formula (ExtSig L) 0)) (embedForm φ)) : Provable φ := by
  have h1 : ND (Set.image (mapFormToVar (@dropPoolθ L) 0) (∅ : Set (Formula (ExtSig L) 0)))
      (mapFormToVar (@dropPoolθ L) 0 (embedForm φ)) :=
    nd_mapFormToVar (@dropPoolθ L) h 0
  rw [Set.image_empty, mapFormToVar_dropPool_embed] at h1
  have hsk : skipFin (0 : Fin 1) = Fin.succ := by
    funext i
    exact skipFin_zero i
  rw [hsk] at h1
  refine ND.nonempty_elim ?_
  rw [Set.image_empty]
  exact h1

private def encTag {L : Sig} (n : ℕ) : Atom L :=
  Sum.inr (Sum.inr n)

private def encList {L : Sig} (l : List (Atom L)) : List (Atom L) :=
  encTag l.length :: l

private lemma encList_append_inj {L : Sig} {l₁ l₂ r₁ r₂ : List (Atom L)}
    (h : encList l₁ ++ r₁ = encList l₂ ++ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  dsimp [encList, encTag] at h
  injection h with hhead htail
  have hlen : l₁.length = l₂.length := Sum.inr.inj (Sum.inr.inj hhead)
  exact List.append_inj htail hlen

private def encTerm {L : Sig} {n : ℕ} : Term (ExtSig L) n → List (Atom L)
  | .var i => [encTag 0, encTag i.val]
  | .const (Sum.inl c) => [encTag 1, Sum.inr (Sum.inl c)]
  | .const (Sum.inr (j, s, l)) => [encTag 2, encTag j, encTag s] ++ encList l

private lemma encTerm_append_inj {L : Sig} {n : ℕ} :
    ∀ {t₁ t₂ : Term (ExtSig L) n} {r₁ r₂ : List (Atom L)},
      encTerm t₁ ++ r₁ = encTerm t₂ ++ r₂ → t₁ = t₂ ∧ r₁ = r₂
  | .var i, .var j, _, _, h => by
      dsimp [encTerm, encTag] at h
      injection h with _ h1
      injection h1 with h2 h3
      have hij : i.val = j.val := Sum.inr.inj (Sum.inr.inj h2)
      exact ⟨congrArg Term.var (Fin.ext hij), h3⟩
  | .const (Sum.inl c₁), .const (Sum.inl c₂), _, _, h => by
      dsimp [encTerm, encTag] at h
      injection h with _ h1
      injection h1 with h2 h3
      have hc : c₁ = c₂ := Sum.inl.inj (Sum.inr.inj h2)
      subst hc
      exact ⟨rfl, h3⟩
  | .const (Sum.inr (j₁, s₁, l₁)), .const (Sum.inr (j₂, s₂, l₂)), _, _, h => by
      dsimp [encTerm, encTag] at h
      injection h with _ h1
      injection h1 with h2 h3
      injection h3 with h4 h5
      have hj : j₁ = j₂ := Sum.inr.inj (Sum.inr.inj h2)
      have hs : s₁ = s₂ := Sum.inr.inj (Sum.inr.inj h4)
      obtain ⟨hl, hr⟩ := encList_append_inj h5
      subst hj; subst hs; subst hl
      exact ⟨rfl, hr⟩
  | .var _, .const (Sum.inl _), _, _, h => by dsimp [encTerm, encTag] at h; cases h
  | .var _, .const (Sum.inr _), _, _, h => by dsimp [encTerm, encTag] at h; cases h
  | .const (Sum.inl _), .var _, _, _, h => by dsimp [encTerm, encTag] at h; cases h
  | .const (Sum.inl _), .const (Sum.inr _), _, _, h => by dsimp [encTerm, encTag] at h; cases h
  | .const (Sum.inr _), .var _, _, _, h => by dsimp [encTerm, encTag] at h; cases h
  | .const (Sum.inr _), .const (Sum.inl _), _, _, h => by dsimp [encTerm, encTag] at h; cases h

private def encTermVec {L : Sig} {n : ℕ} :
    ∀ {m : ℕ}, (Fin m → Term (ExtSig L) n) → List (Atom L)
  | 0, _ => []
  | _ + 1, ts => encTerm (ts 0) ++ encTermVec (fun i => ts i.succ)

private lemma encTermVec_append_inj {L : Sig} {n : ℕ} :
    ∀ {m : ℕ} {ts₁ ts₂ : Fin m → Term (ExtSig L) n} {r₁ r₂ : List (Atom L)},
      encTermVec ts₁ ++ r₁ = encTermVec ts₂ ++ r₂ → ts₁ = ts₂ ∧ r₁ = r₂
  | 0, ts₁, ts₂, _, _, h =>
      ⟨funext (fun i => Fin.elim0 i), h⟩
  | m + 1, ts₁, ts₂, r₁, r₂, h => by
      dsimp [encTermVec] at h
      rw [List.append_assoc, List.append_assoc] at h
      obtain ⟨h0, htail⟩ := encTerm_append_inj h
      obtain ⟨hsucc, hr⟩ := encTermVec_append_inj htail
      refine ⟨?_, hr⟩
      funext i
      refine Fin.cases h0 (fun j => congrFun hsucc j) i

private def encForm {L : Sig} : ∀ {n : ℕ}, Formula (ExtSig L) n → List (Atom L)
  | _, .bot => [encTag 0]
  | _, .rel r ts => [encTag (L := L) 1, Sum.inl r] ++ encTermVec ts
  | _, .and φ ψ => encTag 2 :: (encForm φ ++ encForm ψ)
  | _, .or φ ψ => encTag 3 :: (encForm φ ++ encForm ψ)
  | _, .imp φ ψ => encTag 4 :: (encForm φ ++ encForm ψ)
  | _, .ex φ => encTag 5 :: encForm φ
  | _, .all φ => encTag 6 :: encForm φ

private lemma encForm_append_inj {L : Sig} :
    ∀ {n : ℕ} {φ₁ φ₂ : Formula (ExtSig L) n} {r₁ r₂ : List (Atom L)},
      encForm φ₁ ++ r₁ = encForm φ₂ ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂
  | _, .bot, .bot, _, _, h => by
      dsimp [encForm] at h
      injection h with _ h1
      exact ⟨rfl, h1⟩
  | _, .rel r₁ ts₁, .rel r₂ ts₂, _, _, h => by
      dsimp [encForm] at h
      injection h with _ h1
      injection h1 with h2 h3
      have hr : r₁ = r₂ := Sum.inl.inj h2
      subst hr
      obtain ⟨hts, hrest⟩ := encTermVec_append_inj h3
      subst hts
      exact ⟨rfl, hrest⟩
  | _, .and φ₁ ψ₁, .and φ₂ ψ₂, _, _, h => by
      dsimp [encForm] at h
      injection h with _ h1
      rw [List.append_assoc, List.append_assoc] at h1
      obtain ⟨hφ, h2⟩ := encForm_append_inj h1
      obtain ⟨hψ, h3⟩ := encForm_append_inj h2
      subst hφ; subst hψ
      exact ⟨rfl, h3⟩
  | _, .or φ₁ ψ₁, .or φ₂ ψ₂, _, _, h => by
      dsimp [encForm] at h
      injection h with _ h1
      rw [List.append_assoc, List.append_assoc] at h1
      obtain ⟨hφ, h2⟩ := encForm_append_inj h1
      obtain ⟨hψ, h3⟩ := encForm_append_inj h2
      subst hφ; subst hψ
      exact ⟨rfl, h3⟩
  | _, .imp φ₁ ψ₁, .imp φ₂ ψ₂, _, _, h => by
      dsimp [encForm] at h
      injection h with _ h1
      rw [List.append_assoc, List.append_assoc] at h1
      obtain ⟨hφ, h2⟩ := encForm_append_inj h1
      obtain ⟨hψ, h3⟩ := encForm_append_inj h2
      subst hφ; subst hψ
      exact ⟨rfl, h3⟩
  | _, .ex φ₁, .ex φ₂, _, _, h => by
      dsimp [encForm] at h
      injection h with _ h1
      obtain ⟨hφ, h2⟩ := encForm_append_inj h1
      subst hφ
      exact ⟨rfl, h2⟩
  | _, .all φ₁, .all φ₂, _, _, h => by
      dsimp [encForm] at h
      injection h with _ h1
      obtain ⟨hφ, h2⟩ := encForm_append_inj h1
      subst hφ
      exact ⟨rfl, h2⟩
  | _, .bot, .rel _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .bot, .and _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .bot, .or _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .bot, .imp _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .bot, .ex _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .bot, .all _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .rel _ _, .bot, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .rel _ _, .and _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .rel _ _, .or _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .rel _ _, .imp _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .rel _ _, .ex _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .rel _ _, .all _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .and _ _, .bot, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .and _ _, .rel _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .and _ _, .or _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .and _ _, .imp _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .and _ _, .ex _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .and _ _, .all _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .or _ _, .bot, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .or _ _, .rel _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .or _ _, .and _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .or _ _, .imp _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .or _ _, .ex _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .or _ _, .all _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .imp _ _, .bot, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .imp _ _, .rel _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .imp _ _, .and _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .imp _ _, .or _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .imp _ _, .ex _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .imp _ _, .all _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .ex _, .bot, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .ex _, .rel _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .ex _, .and _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .ex _, .or _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .ex _, .imp _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .ex _, .all _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .all _, .bot, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .all _, .rel _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .all _, .and _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .all _, .or _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .all _, .imp _ _, _, _, h => by dsimp [encForm, encTag] at h; cases h
  | _, .all _, .ex _, _, _, h => by dsimp [encForm, encTag] at h; cases h

private lemma encForm_inj {L : Sig} {n : ℕ} {φ₁ φ₂ : Formula (ExtSig L) n}
    (h : encForm φ₁ = encForm φ₂) : φ₁ = φ₂ :=
  (encForm_append_inj (r₁ := []) (r₂ := []) (by simpa using h)).1

/-! ### 4d. Level/stage bounds on pool constants -/

private def termUsesBelow {L : Sig} {n : ℕ} (k : ℕ) : Term (ExtSig L) n → Prop
  | .var _ => True
  | .const (Sum.inl _) => True
  | .const (Sum.inr (j, _, _)) => j < k

private def formUsesBelow {L : Sig} (k : ℕ) : ∀ {n : ℕ}, Formula (ExtSig L) n → Prop
  | _, .bot => True
  | _, .rel _ ts => ∀ i, termUsesBelow k (ts i)
  | _, .and φ ψ => formUsesBelow k φ ∧ formUsesBelow k ψ
  | _, .or φ ψ => formUsesBelow k φ ∧ formUsesBelow k ψ
  | _, .imp φ ψ => formUsesBelow k φ ∧ formUsesBelow k ψ
  | _, .ex φ => formUsesBelow k φ
  | _, .all φ => formUsesBelow k φ

private def termUsesBelowStage {L : Sig} {n : ℕ} (k s : ℕ) : Term (ExtSig L) n → Prop
  | .var _ => True
  | .const (Sum.inl _) => True
  | .const (Sum.inr (j, t, _)) => j < k ∨ (j = k ∧ t < s)

private def formUsesBelowStage {L : Sig} (k s : ℕ) : ∀ {n : ℕ}, Formula (ExtSig L) n → Prop
  | _, .bot => True
  | _, .rel _ ts => ∀ i, termUsesBelowStage k s (ts i)
  | _, .and φ ψ => formUsesBelowStage k s φ ∧ formUsesBelowStage k s ψ
  | _, .or φ ψ => formUsesBelowStage k s φ ∧ formUsesBelowStage k s ψ
  | _, .imp φ ψ => formUsesBelowStage k s φ ∧ formUsesBelowStage k s ψ
  | _, .ex φ => formUsesBelowStage k s φ
  | _, .all φ => formUsesBelowStage k s φ

private lemma usesBelow_mono {L : Sig} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {n : ℕ} {φ : Formula (ExtSig L) n} : formUsesBelow k₁ φ → formUsesBelow k₂ φ := by
  induction φ with
  | bot => intro _; trivial
  | rel _ ts =>
      intro h i
      have hi := h i
      cases hts : ts i with
      | var _ => trivial
      | const c =>
          rw [hts] at hi
          cases c with
          | inl _ => trivial
          | inr _ => exact Nat.lt_of_lt_of_le hi hk
  | and _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | or _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | imp _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | ex _ ih => intro h; exact ih h
  | all _ ih => intro h; exact ih h

private lemma usesBelow_to_stage {L : Sig} {k : ℕ}
    {n : ℕ} {φ : Formula (ExtSig L) n} : formUsesBelow k φ → formUsesBelowStage k 0 φ := by
  induction φ with
  | bot => intro _; trivial
  | rel _ ts =>
      intro h i
      have hi := h i
      cases hts : ts i with
      | var _ => trivial
      | const c =>
          rw [hts] at hi
          cases c with
          | inl _ => trivial
          | inr _ => exact Or.inl hi
  | and _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | or _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | imp _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | ex _ ih => intro h; exact ih h
  | all _ ih => intro h; exact ih h

private lemma usesBelowStage_mono {L : Sig} {k s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    {n : ℕ} {φ : Formula (ExtSig L) n} : formUsesBelowStage k s₁ φ → formUsesBelowStage k s₂ φ := by
  induction φ with
  | bot => intro _; trivial
  | rel _ ts =>
      intro h i
      have hi := h i
      cases hts : ts i with
      | var _ => trivial
      | const c =>
          rw [hts] at hi
          cases c with
          | inl _ => trivial
          | inr _ =>
              rcases hi with h1 | ⟨h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h1, Nat.lt_of_lt_of_le h2 hs⟩
  | and _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | or _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | imp _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | ex _ ih => intro h; exact ih h
  | all _ ih => intro h; exact ih h

private lemma usesBelowStage_to_next {L : Sig} {k s : ℕ}
    {n : ℕ} {φ : Formula (ExtSig L) n} : formUsesBelowStage k s φ → formUsesBelow (k + 1) φ := by
  induction φ with
  | bot => intro _; trivial
  | rel _ ts =>
      intro h i
      have hi := h i
      cases hts : ts i with
      | var _ => trivial
      | const c =>
          rw [hts] at hi
          cases c with
          | inl _ => trivial
          | inr p =>
              rcases p with ⟨j, t, l⟩
              rcases hi with h1 | ⟨h1, _⟩
              · exact Nat.lt_succ_of_lt h1
              · dsimp [termUsesBelow]; omega
  | and _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | or _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | imp _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | ex _ ih => intro h; exact ih h
  | all _ ih => intro h; exact ih h

private lemma usesBelow_next_exists_stage_vec {L : Sig} {k n : ℕ} :
    ∀ {m : ℕ} (ts : Fin m → Term (ExtSig L) n),
      (∀ i, termUsesBelow (k + 1) (ts i)) → ∃ s, ∀ i, termUsesBelowStage k s (ts i)
  | 0, _, _ => ⟨0, fun i => Fin.elim0 i⟩
  | m + 1, ts, h => by
      obtain ⟨s', hs'⟩ := usesBelow_next_exists_stage_vec (fun i : Fin m => ts i.succ)
        (fun i => h i.succ)
      have h0 : ∃ s₀, termUsesBelowStage k s₀ (ts 0) := by
        have ht := h 0
        cases hts : ts 0 with
        | var _ => exact ⟨0, trivial⟩
        | const c =>
            cases c with
            | inl _ => exact ⟨0, trivial⟩
            | inr p =>
                rcases p with ⟨j, t, l⟩
                rw [hts] at ht
                dsimp [termUsesBelow] at ht
                by_cases hjk : j < k
                · exact ⟨0, Or.inl hjk⟩
                · have heq : j = k := by omega
                  exact ⟨t + 1, Or.inr ⟨heq, Nat.lt_succ_self t⟩⟩
      obtain ⟨s₀, hs₀⟩ := h0
      refine ⟨max s₀ s', fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · cases hts : ts 0 with
        | var _ => trivial
        | const c =>
            cases c with
            | inl _ => trivial
            | inr p =>
                rw [hts] at hs₀
                rcases hs₀ with h1 | ⟨h1, h2⟩
                · exact Or.inl h1
                · exact Or.inr ⟨h1, Nat.lt_of_lt_of_le h2 (le_max_left s₀ s')⟩
      · have hj := hs' j
        cases hts : ts j.succ with
        | var _ => trivial
        | const c =>
            cases c with
            | inl _ => trivial
            | inr p =>
                rw [hts] at hj
                rcases hj with h1 | ⟨h1, h2⟩
                · exact Or.inl h1
                · exact Or.inr ⟨h1, Nat.lt_of_lt_of_le h2 (le_max_right s₀ s')⟩

private lemma usesBelow_next_exists_stage {L : Sig} {k : ℕ}
    {n : ℕ} (φ : Formula (ExtSig L) n) :
    formUsesBelow (k + 1) φ → ∃ s, formUsesBelowStage k s φ := by
  induction φ with
  | bot => intro _; exact ⟨0, trivial⟩
  | rel _ ts => exact usesBelow_next_exists_stage_vec ts
  | and _ _ ih1 ih2 =>
      intro h
      obtain ⟨s1, hs1⟩ := ih1 h.1
      obtain ⟨s2, hs2⟩ := ih2 h.2
      exact ⟨max s1 s2,
        usesBelowStage_mono (le_max_left s1 s2) hs1,
        usesBelowStage_mono (le_max_right s1 s2) hs2⟩
  | or _ _ ih1 ih2 =>
      intro h
      obtain ⟨s1, hs1⟩ := ih1 h.1
      obtain ⟨s2, hs2⟩ := ih2 h.2
      exact ⟨max s1 s2,
        usesBelowStage_mono (le_max_left s1 s2) hs1,
        usesBelowStage_mono (le_max_right s1 s2) hs2⟩
  | imp _ _ ih1 ih2 =>
      intro h
      obtain ⟨s1, hs1⟩ := ih1 h.1
      obtain ⟨s2, hs2⟩ := ih2 h.2
      exact ⟨max s1 s2,
        usesBelowStage_mono (le_max_left s1 s2) hs1,
        usesBelowStage_mono (le_max_right s1 s2) hs2⟩
  | ex _ ih => exact ih
  | all _ ih => exact ih

private lemma usesBelow_avoids {L : Sig} {k : ℕ} (p : Pool L) (hp : k ≤ p.1)
    {n : ℕ} {φ : Formula (ExtSig L) n} :
    formUsesBelow k φ → formAvoids (Sum.inr p) φ := by
  induction φ with
  | bot => intro _; trivial
  | rel _ ts =>
      intro h i
      have hi := h i
      cases hts : ts i with
      | var _ => trivial
      | const c =>
          rw [hts] at hi
          cases c with
          | inl _ => intro heq; cases heq
          | inr q =>
              intro heq
              have hqp : q = p := Sum.inr.inj heq
              subst hqp
              exact Nat.not_lt_of_ge hp hi
  | and _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | or _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | imp _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | ex _ ih => exact ih
  | all _ ih => exact ih

private lemma usesBelowStage_avoids {L : Sig} {k s : ℕ} (l : List (Atom L))
    {n : ℕ} {φ : Formula (ExtSig L) n} :
    formUsesBelowStage k s φ → formAvoids (Sum.inr (k, s, l)) φ := by
  induction φ with
  | bot => intro _; trivial
  | rel _ ts =>
      intro h i
      have hi := h i
      cases hts : ts i with
      | var _ => trivial
      | const c =>
          rw [hts] at hi
          cases c with
          | inl _ => intro heq; cases heq
          | inr q =>
              intro heq
              have hqp : q = (k, s, l) := Sum.inr.inj heq
              subst hqp
              rcases hi with h1 | ⟨_, h2⟩
              · exact Nat.lt_irrefl k h1
              · exact Nat.lt_irrefl s h2
  | and _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | or _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | imp _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | ex _ ih => exact ih
  | all _ ih => exact ih

private lemma usesBelow_subst {L : Sig} {k : ℕ} :
    ∀ {n m : ℕ} (φ : Formula (ExtSig L) n) (σ : Fin n → Term (ExtSig L) m),
      formUsesBelow k φ → (∀ i, termUsesBelow k (σ i)) → formUsesBelow k (φ.subst σ)
  | _, _, .bot, _, _, _ => trivial
  | _, _, .rel _ ts, σ, hφ, hσ => fun i => by
      dsimp only
      have hi := hφ i
      cases hts : ts i with
      | var j => exact hσ j
      | const c =>
          rw [hts] at hi
          cases c with
          | inl _ => trivial
          | inr _ => exact hi
  | _, _, .and φ ψ, σ, h, hσ =>
      ⟨usesBelow_subst φ σ h.1 hσ, usesBelow_subst ψ σ h.2 hσ⟩
  | _, _, .or φ ψ, σ, h, hσ =>
      ⟨usesBelow_subst φ σ h.1 hσ, usesBelow_subst ψ σ h.2 hσ⟩
  | _, _, .imp φ ψ, σ, h, hσ =>
      ⟨usesBelow_subst φ σ h.1 hσ, usesBelow_subst ψ σ h.2 hσ⟩
  | _, _, .ex φ, σ, hφ, hσ => by
      refine usesBelow_subst φ (liftSubst σ) hφ (fun i => ?_)
      refine Fin.cases trivial (fun j => ?_) i
      dsimp [liftSubst]
      have hj := hσ j
      cases hσj : σ j with
      | var _ => trivial
      | const c =>
          rw [hσj] at hj
          cases c with
          | inl _ => trivial
          | inr _ => exact hj
  | _, _, .all φ, σ, hφ, hσ => by
      refine usesBelow_subst φ (liftSubst σ) hφ (fun i => ?_)
      refine Fin.cases trivial (fun j => ?_) i
      dsimp [liftSubst]
      have hj := hσ j
      cases hσj : σ j with
      | var _ => trivial
      | const c =>
          rw [hσj] at hj
          cases c with
          | inl _ => trivial
          | inr _ => exact hj

private lemma usesBelowStage_subst {L : Sig} {k s : ℕ} :
    ∀ {n m : ℕ} (φ : Formula (ExtSig L) n) (σ : Fin n → Term (ExtSig L) m),
      formUsesBelowStage k s φ → (∀ i, termUsesBelowStage k s (σ i)) →
      formUsesBelowStage k s (φ.subst σ)
  | _, _, .bot, _, _, _ => trivial
  | _, _, .rel _ ts, σ, hφ, hσ => fun i => by
      dsimp only
      have hi := hφ i
      cases hts : ts i with
      | var j => exact hσ j
      | const c =>
          rw [hts] at hi
          cases c with
          | inl _ => trivial
          | inr _ => exact hi
  | _, _, .and φ ψ, σ, h, hσ =>
      ⟨usesBelowStage_subst φ σ h.1 hσ, usesBelowStage_subst ψ σ h.2 hσ⟩
  | _, _, .or φ ψ, σ, h, hσ =>
      ⟨usesBelowStage_subst φ σ h.1 hσ, usesBelowStage_subst ψ σ h.2 hσ⟩
  | _, _, .imp φ ψ, σ, h, hσ =>
      ⟨usesBelowStage_subst φ σ h.1 hσ, usesBelowStage_subst ψ σ h.2 hσ⟩
  | _, _, .ex φ, σ, hφ, hσ => by
      refine usesBelowStage_subst φ (liftSubst σ) hφ (fun i => ?_)
      refine Fin.cases trivial (fun j => ?_) i
      dsimp [liftSubst]
      have hj := hσ j
      cases hσj : σ j with
      | var _ => trivial
      | const c =>
          rw [hσj] at hj
          cases c with
          | inl _ => trivial
          | inr _ => exact hj
  | _, _, .all φ, σ, hφ, hσ => by
      refine usesBelowStage_subst φ (liftSubst σ) hφ (fun i => ?_)
      refine Fin.cases trivial (fun j => ?_) i
      dsimp [liftSubst]
      have hj := hσ j
      cases hσj : σ j with
      | var _ => trivial
      | const c =>
          rw [hσj] at hj
          cases c with
          | inl _ => trivial
          | inr _ => exact hj

private lemma avoids_subst {L : Sig} (c : L.Const) :
    ∀ {n m : ℕ} (φ : Formula L n) (σ : Fin n → Term L m),
      formAvoids c φ → (∀ i, termAvoids c (σ i)) → formAvoids c (φ.subst σ)
  | _, _, .bot, _, _, _ => trivial
  | _, _, .rel _ ts, σ, hφ, hσ => fun i => by
      dsimp only
      have hi := hφ i
      cases hts : ts i with
      | var j => exact hσ j
      | const c' => rw [hts] at hi; exact hi
  | _, _, .and φ ψ, σ, h, hσ =>
      ⟨avoids_subst c φ σ h.1 hσ, avoids_subst c ψ σ h.2 hσ⟩
  | _, _, .or φ ψ, σ, h, hσ =>
      ⟨avoids_subst c φ σ h.1 hσ, avoids_subst c ψ σ h.2 hσ⟩
  | _, _, .imp φ ψ, σ, h, hσ =>
      ⟨avoids_subst c φ σ h.1 hσ, avoids_subst c ψ σ h.2 hσ⟩
  | _, _, .ex φ, σ, hφ, hσ => by
      refine avoids_subst c φ (liftSubst σ) hφ (fun i => ?_)
      refine Fin.cases trivial (fun j => ?_) i
      dsimp [liftSubst]
      have hj := hσ j
      cases hσj : σ j with
      | var _ => trivial
      | const c' => rw [hσj] at hj; exact hj
  | _, _, .all φ, σ, hφ, hσ => by
      refine avoids_subst c φ (liftSubst σ) hφ (fun i => ?_)
      refine Fin.cases trivial (fun j => ?_) i
      dsimp [liftSubst]
      have hj := hσ j
      cases hσj : σ j with
      | var _ => trivial
      | const c' => rw [hσj] at hj; exact hj

private lemma embedForm_usesBelow {L : Sig} (k : ℕ) :
    ∀ {n : ℕ} (φ : Formula L n), formUsesBelow k (embedForm φ)
  | _, .bot => trivial
  | _, .rel _ ts => fun i => by dsimp [embedTerm]; cases ts i <;> trivial
  | _, .and φ ψ => ⟨embedForm_usesBelow k φ, embedForm_usesBelow k ψ⟩
  | _, .or φ ψ => ⟨embedForm_usesBelow k φ, embedForm_usesBelow k ψ⟩
  | _, .imp φ ψ => ⟨embedForm_usesBelow k φ, embedForm_usesBelow k ψ⟩
  | _, .ex φ => embedForm_usesBelow k φ
  | _, .all φ => embedForm_usesBelow k φ

/-! ### 4e. Prime Henkin extension lemma (Steps B, A, C) -/

private lemma chain_list_subset {α : Type} {C : Set (Set α)} (hc : IsChain (· ⊆ ·) C)
    (hne : C.Nonempty) :
    ∀ (l : List α), (∀ x ∈ l, x ∈ ⋃₀ C) → ∃ Δ ∈ C, ∀ x ∈ l, x ∈ Δ
  | [], _ =>
      let ⟨Δ, hΔ⟩ := hne
      ⟨Δ, hΔ, fun _ h => False.elim (List.not_mem_nil h)⟩
  | y :: ys, h => by
      obtain ⟨Δ₁, hΔ₁C, hyΔ₁⟩ := h y (List.mem_cons_self ..)
      obtain ⟨Δ₂, hΔ₂C, hysΔ₂⟩ := chain_list_subset hc hne ys
        (fun z hz => h z (List.mem_cons_of_mem _ hz))
      rcases hc.total hΔ₁C hΔ₂C with h12 | h21
      · refine ⟨Δ₂, hΔ₂C, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h12 hyΔ₁
        · exact hysΔ₂ x hx'
      · refine ⟨Δ₁, hΔ₁C, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hyΔ₁
        · exact h21 (hysΔ₂ x hx')

/-- Step B: Maximal non-proving extension at fixed level/stage `(k, s)`. -/
private lemma stepB_maximal {L : Sig} {k s : ℕ} {Γ : Set (Formula (ExtSig L) 0)}
    {ψ : Formula (ExtSig L) 0}
    (hΓ : ∀ γ ∈ Γ, formUsesBelowStage k s γ) (hnp : ¬ ND Γ ψ) :
    ∃ Δ : Set (Formula (ExtSig L) 0),
      Γ ⊆ Δ ∧ (∀ γ ∈ Δ, formUsesBelowStage k s γ) ∧ ¬ ND Δ ψ ∧
      (∀ φ, formUsesBelowStage k s φ → ND Δ φ → φ ∈ Δ) ∧
      (∀ φ χ, Formula.or φ χ ∈ Δ → φ ∈ Δ ∨ χ ∈ Δ) := by
  let S : Set (Set (Formula (ExtSig L) 0)) :=
    { Δ | Γ ⊆ Δ ∧ (∀ γ ∈ Δ, formUsesBelowStage k s γ) ∧ ¬ ND Δ ψ }
  have hΓS : Γ ∈ S := ⟨Set.Subset.rfl, hΓ, hnp⟩
  have hzorn : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ S, ∀ A ∈ C, A ⊆ ub := by
    intro C hCS hCchain hCne
    refine ⟨⋃₀ C, ?_, fun A hAC => Set.subset_sUnion_of_mem hAC⟩
    obtain ⟨A₀, hA₀C⟩ := hCne
    refine ⟨Set.Subset.trans (hCS hA₀C).1 (Set.subset_sUnion_of_mem hA₀C), ?_, ?_⟩
    · rintro γ ⟨A, hAC, hγA⟩
      exact (hCS hAC).2.1 γ hγA
    · intro hnd
      obtain ⟨l, hl, hdl⟩ := nd_compact hnd
      obtain ⟨A, hAC, hlA⟩ := chain_list_subset hCchain ⟨A₀, hA₀C⟩ l hl
      exact (hCS hAC).2.2 (nd_mono hdl hlA)
  obtain ⟨Δ, hΓΔ, hmax⟩ := zorn_subset_nonempty S hzorn Γ hΓS
  have hΔS : Δ ∈ S := hmax.prop
  refine ⟨Δ, hΔS.1, hΔS.2.1, hΔS.2.2, ?_, ?_⟩
  · intro φ hφs hndφ
    by_contra hnot
    have hndψ : ND (insert φ Δ) ψ := by
      by_contra hnp'
      have hinsS : insert φ Δ ∈ S :=
        ⟨Set.Subset.trans hΔS.1 (Set.subset_insert φ Δ),
         fun γ hγ => by rcases hγ with rfl | hγ'; exact hφs; exact hΔS.2.1 γ hγ',
         hnp'⟩
      have heq : insert φ Δ = Δ := (hmax.eq_of_subset hinsS (Set.subset_insert φ Δ)).symm
      exact hnot (heq ▸ Set.mem_insert φ Δ)
    exact hΔS.2.2 (nd_cut hndφ hndψ)
  · intro φ χ hor
    have hφχs : formUsesBelowStage k s (Formula.or φ χ) := hΔS.2.1 _ hor
    by_contra hneither
    have hnotφ : φ ∉ Δ := fun h => hneither (Or.inl h)
    have hnotχ : χ ∉ Δ := fun h => hneither (Or.inr h)
    have hndφ : ND (insert φ Δ) ψ := by
      by_contra hnp'
      have hinsS : insert φ Δ ∈ S :=
        ⟨Set.Subset.trans hΔS.1 (Set.subset_insert φ Δ),
         fun γ hγ => by rcases hγ with rfl | hγ'; exact hφχs.1; exact hΔS.2.1 γ hγ',
         hnp'⟩
      have heq : insert φ Δ = Δ := (hmax.eq_of_subset hinsS (Set.subset_insert φ Δ)).symm
      exact hnotφ (heq ▸ Set.mem_insert φ Δ)
    have hndχ : ND (insert χ Δ) ψ := by
      by_contra hnp'
      have hinsS : insert χ Δ ∈ S :=
        ⟨Set.Subset.trans hΔS.1 (Set.subset_insert χ Δ),
         fun γ hγ => by rcases hγ with rfl | hγ'; exact hφχs.2; exact hΔS.2.1 γ hγ',
         hnp'⟩
      have heq : insert χ Δ = Δ := (hmax.eq_of_subset hinsS (Set.subset_insert χ Δ)).symm
      exact hnotχ (heq ▸ Set.mem_insert χ Δ)
    exact hΔS.2.2 (ND.or_elim (ND.ax hor) hndφ hndχ)

/-- Dedicated Henkin witness constant at level `k`, stage `s` for `∃ x, φ`. -/
private def henkinWit {L : Sig} (k s : ℕ) (φ : Formula (ExtSig L) 1) : Pool L :=
  (k, s, encForm (Formula.ex φ))

private lemma henkinWit_inj {L : Sig} {k s : ℕ} {φ₁ φ₂ : Formula (ExtSig L) 1}
    (h : henkinWit k s φ₁ = henkinWit k s φ₂) : φ₁ = φ₂ := by
  dsimp [henkinWit] at h
  have henc : encForm (Formula.ex φ₁) = encForm (Formula.ex φ₂) :=
    congrArg (fun p => p.2.2) h
  have hex : Formula.ex φ₁ = Formula.ex φ₂ := encForm_inj henc
  cases hex
  rfl

private def henkinInst {L : Sig} (k s : ℕ) (φ : Formula (ExtSig L) 1) : Formula (ExtSig L) 0 :=
  φ.inst0 (.const (Sum.inr (henkinWit k s φ)))

private lemma henkinInst_usesBelowStage {L : Sig} {k s : ℕ} {φ : Formula (ExtSig L) 1}
    (hφ : formUsesBelowStage k s φ) : formUsesBelowStage k (s + 1) (henkinInst k s φ) := by
  refine usesBelowStage_subst φ (Fin.cases (.const (Sum.inr (henkinWit k s φ))) Term.var)
    (usesBelowStage_mono (Nat.le_succ s) hφ) (fun i => ?_)
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  exact Or.inr ⟨rfl, Nat.lt_succ_self s⟩

private lemma stepA_peel {L : Sig} {k s : ℕ} {Δ : Set (Formula (ExtSig L) 0)}
    {ψ : Formula (ExtSig L) 0}
    (hΔ : ∀ γ ∈ Δ, formUsesBelowStage k s γ) (hψ : formUsesBelowStage k s ψ) :
    ∀ (ws : List (Formula (ExtSig L) 1)),
      ws.Nodup → (∀ φ ∈ ws, Formula.ex φ ∈ Δ) →
      ND (Δ ∪ { χ | ∃ φ ∈ ws, χ = henkinInst k s φ }) ψ → ND Δ ψ
  | [], _, _, hnd => by
      refine nd_mono hnd ?_
      rintro γ (hγ | ⟨φ, hφ, _⟩)
      · exact hγ
      · exact False.elim (List.not_mem_nil hφ)
  | φ :: rest, hnodup, hex, hnd => by
      obtain ⟨hnotmem, hnodup'⟩ := List.nodup_cons.mp hnodup
      have hφex : Formula.ex φ ∈ Δ := hex φ (List.mem_cons_self ..)
      have hφs : formUsesBelowStage k s φ := hΔ _ hφex
      let Γ' : Set (Formula (ExtSig L) 0) :=
        Δ ∪ { χ | ∃ φ' ∈ rest, χ = henkinInst k s φ' }
      have hnd' : ND (insert (henkinInst k s φ) Γ') ψ := by
        refine nd_mono hnd ?_
        rintro γ (hγ | ⟨φ', hφ', rfl⟩)
        · exact Or.inr (Or.inl hγ)
        · rcases List.mem_cons.mp hφ' with rfl | hφ''
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨φ', hφ'', rfl⟩)
      have hc : ∀ γ ∈ Γ', formAvoids (Sum.inr (henkinWit k s φ)) γ := by
        rintro γ (hγ | ⟨φ', hφ', rfl⟩)
        · exact usesBelowStage_avoids (encForm (Formula.ex φ)) (hΔ γ hγ)
        · have hφ's : formUsesBelowStage k s φ' := hΔ _ (hex φ' (List.mem_cons_of_mem _ hφ'))
          refine avoids_subst (Sum.inr (henkinWit k s φ)) φ'
            (Fin.cases (.const (Sum.inr (henkinWit k s φ'))) Term.var)
            (usesBelowStage_avoids (encForm (Formula.ex φ)) hφ's) (fun i => ?_)
          refine Fin.cases ?_ (fun j => Fin.elim0 j) i
          intro heq
          have heq' := henkinWit_inj (Sum.inr.inj heq)
          subst heq'
          exact hnotmem hφ'
      have hndΓ' : ND Γ' ψ :=
        nd_ex_elim_fresh (ND.ax (Or.inl hφex)) hc
          (usesBelowStage_avoids (encForm (Formula.ex φ)) hφs)
          (usesBelowStage_avoids (encForm (Formula.ex φ)) hψ) hnd'
      exact stepA_peel hΔ hψ rest hnodup'
        (fun φ' hφ' => hex φ' (List.mem_cons_of_mem _ hφ')) hndΓ'

/-- Step A: Adding Henkin witnesses for all existential sentences in `Δ` preserves `¬ ND _ ψ`. -/
private lemma stepA_henkin {L : Sig} {k s : ℕ} {Δ : Set (Formula (ExtSig L) 0)}
    {ψ : Formula (ExtSig L) 0}
    (hΔ : ∀ γ ∈ Δ, formUsesBelowStage k s γ) (hψ : formUsesBelowStage k s ψ) (hnp : ¬ ND Δ ψ) :
    let Δ' := Δ ∪ { χ | ∃ φ : Formula (ExtSig L) 1, Formula.ex φ ∈ Δ ∧ χ = henkinInst k s φ }
    Δ ⊆ Δ' ∧ (∀ γ ∈ Δ', formUsesBelowStage k (s + 1) γ) ∧ ¬ ND Δ' ψ := by
  classical
  dsimp only
  refine ⟨Set.subset_union_left, ?_, ?_⟩
  · rintro γ (hγ | ⟨φ, hφ, rfl⟩)
    · exact usesBelowStage_mono (Nat.le_succ s) (hΔ γ hγ)
    · exact henkinInst_usesBelowStage (hΔ _ hφ)
  · intro hnd
    obtain ⟨l, hl, hdl⟩ := nd_compact hnd
    have hextract : ∀ (l : List (Formula (ExtSig L) 0)),
        (∀ γ ∈ l, γ ∈ Δ ∪ { χ | ∃ φ : Formula (ExtSig L) 1,
          Formula.ex φ ∈ Δ ∧ χ = henkinInst k s φ }) →
        ∃ ws : List (Formula (ExtSig L) 1),
          (∀ φ ∈ ws, Formula.ex φ ∈ Δ) ∧
          ∀ γ ∈ l, γ ∈ Δ ∪ { χ | ∃ φ ∈ ws, χ = henkinInst k s φ } := by
      intro l0
      induction l0 with
      | nil =>
          intro _
          exact ⟨[], fun _ h => False.elim (List.not_mem_nil h),
            fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons y ys ih =>
          intro hy
          obtain ⟨ws, hwsΔ, hwssub⟩ := ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
          rcases hy y (List.mem_cons_self ..) with hyΔ | ⟨φ, hφΔ, rfl⟩
          · refine ⟨ws, hwsΔ, ?_⟩
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Or.inl hyΔ
            · exact hwssub z hz'
          · refine ⟨φ :: ws, ?_, ?_⟩
            · intro φ' hφ'
              rcases List.mem_cons.mp hφ' with rfl | hφ''
              · exact hφΔ
              · exact hwsΔ φ' hφ''
            · intro z hz
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact Or.inr ⟨φ, List.mem_cons_self .., rfl⟩
              · rcases hwssub z hz' with hzΔ | ⟨φ', hφ', rfl⟩
                · exact Or.inl hzΔ
                · exact Or.inr ⟨φ', List.mem_cons_of_mem _ hφ', rfl⟩
    have hdedup : ∀ (l0 : List (Formula (ExtSig L) 1)),
        ∃ l1 : List (Formula (ExtSig L) 1), l1.Nodup ∧ ∀ x, x ∈ l1 ↔ x ∈ l0 := by
      intro l0
      induction l0 with
      | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
      | cons a as ih =>
          obtain ⟨l1, hnd1, hiff1⟩ := ih
          by_cases ha : a ∈ l1
          · refine ⟨l1, hnd1, fun x => ?_⟩
            rw [hiff1, List.mem_cons]
            exact ⟨fun hx => Or.inr hx, fun h => h.elim (fun heq => heq ▸ (hiff1 a).mp ha) id⟩
          · refine ⟨a :: l1, List.nodup_cons.mpr ⟨ha, hnd1⟩, fun x => ?_⟩
            rw [List.mem_cons, List.mem_cons, hiff1]
    obtain ⟨ws, hwsΔ, hwssub⟩ := hextract l hl
    obtain ⟨ws', hws'nodup, hws'iff⟩ := hdedup ws
    have hnd_ws : ND (Δ ∪ { χ | ∃ φ ∈ ws', χ = henkinInst k s φ }) ψ := by
      refine nd_mono hdl ?_
      intro γ hγ
      rcases hwssub γ hγ with hγΔ | ⟨φ, hφ, rfl⟩
      · exact Or.inl hγΔ
      · exact Or.inr ⟨φ, (hws'iff φ).mpr hφ, rfl⟩
    exact hnp (stepA_peel hΔ hψ ws' hws'nodup
      (fun φ hφ => hwsΔ φ ((hws'iff φ).mp hφ)) hnd_ws)

/-- Step C: Prime Henkin extension from level `k` to level `k + 1`. -/
private structure StageData (L : Sig) (k : ℕ) (ψ : Formula (ExtSig L) 0) (s : ℕ) where
  Δ : Set (Formula (ExtSig L) 0)
  hbound : ∀ γ ∈ Δ, formUsesBelowStage k s γ
  hnp : ¬ ND Δ ψ
  hclosed : ∀ φ, formUsesBelowStage k s φ → ND Δ φ → φ ∈ Δ
  hdisj : ∀ φ χ, Formula.or φ χ ∈ Δ → φ ∈ Δ ∨ χ ∈ Δ

private noncomputable def buildStageSeq {L : Sig} {k : ℕ}
    {Γ : Set (Formula (ExtSig L) 0)} {ψ : Formula (ExtSig L) 0}
    (hΓ : ∀ γ ∈ Γ, formUsesBelow k γ) (hψ : formUsesBelow k ψ) (hnp : ¬ ND Γ ψ) :
    (s : ℕ) → StageData L k ψ s
  | 0 =>
      let hex := stepB_maximal (fun γ hγ => usesBelow_to_stage (hΓ γ hγ)) hnp
      let Δ := Classical.choose hex
      let hspec := Classical.choose_spec hex
      ⟨Δ, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩
  | s + 1 =>
      let prev := buildStageSeq hΓ hψ hnp s
      let hψs : formUsesBelowStage k s ψ :=
        usesBelowStage_mono (Nat.zero_le s) (usesBelow_to_stage hψ)
      let hA := stepA_henkin prev.hbound hψs prev.hnp
      let hex := stepB_maximal hA.2.1 hA.2.2
      let Δ := Classical.choose hex
      let hspec := Classical.choose_spec hex
      ⟨Δ, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩

private lemma buildStageSeq_mono {L : Sig} {k : ℕ}
    {Γ : Set (Formula (ExtSig L) 0)} {ψ : Formula (ExtSig L) 0}
    (hΓ : ∀ γ ∈ Γ, formUsesBelow k γ) (hψ : formUsesBelow k ψ) (hnp : ¬ ND Γ ψ) :
    ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ →
      (buildStageSeq hΓ hψ hnp s₁).Δ ⊆ (buildStageSeq hΓ hψ hnp s₂).Δ := by
  have hstep : ∀ s, (buildStageSeq hΓ hψ hnp s).Δ ⊆ (buildStageSeq hΓ hψ hnp (s + 1)).Δ := by
    intro s
    dsimp [buildStageSeq]
    let prev := buildStageSeq hΓ hψ hnp s
    let hψs : formUsesBelowStage k s ψ :=
      usesBelowStage_mono (Nat.zero_le s) (usesBelow_to_stage hψ)
    let hA := stepA_henkin prev.hbound hψs prev.hnp
    let hspec := Classical.choose_spec (stepB_maximal hA.2.1 hA.2.2)
    exact Set.Subset.trans hA.1 hspec.1
  intro s₁ s₂ hs
  induction hs with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact Set.Subset.trans ih (hstep _)

private lemma buildStageSeq_witness {L : Sig} {k : ℕ}
    {Γ : Set (Formula (ExtSig L) 0)} {ψ : Formula (ExtSig L) 0}
    (hΓ : ∀ γ ∈ Γ, formUsesBelow k γ) (hψ : formUsesBelow k ψ) (hnp : ¬ ND Γ ψ)
    (s : ℕ) (φ : Formula (ExtSig L) 1)
    (hφ : Formula.ex φ ∈ (buildStageSeq hΓ hψ hnp s).Δ) :
    henkinInst k s φ ∈ (buildStageSeq hΓ hψ hnp (s + 1)).Δ := by
  dsimp [buildStageSeq]
  let prev := buildStageSeq hΓ hψ hnp s
  let hψs : formUsesBelowStage k s ψ :=
    usesBelowStage_mono (Nat.zero_le s) (usesBelow_to_stage hψ)
  let hA := stepA_henkin prev.hbound hψs prev.hnp
  let hspec := Classical.choose_spec (stepB_maximal hA.2.1 hA.2.2)
  exact hspec.1 (Or.inr ⟨φ, hφ, rfl⟩)

private lemma list_in_monotone_union {α : Type} (F : ℕ → Set α)
    (hmono : ∀ {a b}, a ≤ b → F a ⊆ F b) :
    ∀ (l : List α), (∀ x ∈ l, x ∈ ⋃ s, F s) → ∃ s, ∀ x ∈ l, x ∈ F s
  | [], _ => ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
  | y :: ys, h => by
      obtain ⟨s₁, hs₁⟩ := Set.mem_iUnion.mp (h y (List.mem_cons_self ..))
      obtain ⟨s₂, hs₂⟩ := list_in_monotone_union F hmono ys
        (fun z hz => h z (List.mem_cons_of_mem _ hz))
      refine ⟨max s₁ s₂, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hmono (le_max_left s₁ s₂) hs₁
      · exact hmono (le_max_right s₁ s₂) (hs₂ x hx')

/-- Canonical world at outer level `k ≥ 1`. -/
private structure CanWorld (L : Sig) where
  k : ℕ
  hk : 0 < k
  Γ : Set (Formula (ExtSig L) 0)
  hbound : ∀ γ ∈ Γ, formUsesBelow k γ
  hcons : ¬ ND Γ .bot
  hclosed : ∀ φ, formUsesBelow k φ → ND Γ φ → φ ∈ Γ
  hdisj : ∀ φ χ, Formula.or φ χ ∈ Γ → φ ∈ Γ ∨ χ ∈ Γ
  hex : ∀ φ, Formula.ex φ ∈ Γ →
    ∃ c : L.Const ⊕ { p : Pool L // p.1 < k },
      φ.inst0 (.const (Sum.map id Subtype.val c)) ∈ Γ

private lemma prime_extension {L : Sig} {k : ℕ}
    {Γ : Set (Formula (ExtSig L) 0)} {ψ : Formula (ExtSig L) 0}
    (hΓ : ∀ γ ∈ Γ, formUsesBelow k γ) (hψ : formUsesBelow k ψ) (hnp : ¬ ND Γ ψ) :
    ∃ w : CanWorld L, w.k = k + 1 ∧ Γ ⊆ w.Γ ∧ ψ ∉ w.Γ := by
  let seq := buildStageSeq hΓ hψ hnp
  let Δ_inf : Set (Formula (ExtSig L) 0) := ⋃ s, (seq s).Δ
  have hmono : ∀ {a b}, a ≤ b → (seq a).Δ ⊆ (seq b).Δ :=
    buildStageSeq_mono hΓ hψ hnp
  have hΓ0 : Γ ⊆ (seq 0).Δ := by
    dsimp [seq, buildStageSeq]
    exact (Classical.choose_spec (stepB_maximal (fun γ hγ => usesBelow_to_stage (hΓ γ hγ)) hnp)).1
  have hnp_inf : ¬ ND Δ_inf ψ := by
    intro hnd
    obtain ⟨l, hl, hdl⟩ := nd_compact hnd
    obtain ⟨s, hs⟩ := list_in_monotone_union (fun s => (seq s).Δ) hmono l hl
    exact (seq s).hnp (nd_mono hdl hs)
  refine ⟨{
    k := k + 1
    hk := Nat.succ_pos k
    Γ := Δ_inf
    hbound := by
      intro γ hγ
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hγ
      exact usesBelowStage_to_next ((seq s).hbound γ hs)
    hcons := fun hbot => hnp_inf (ND.bot_elim hbot)
    hclosed := by
      intro φ hφb hndφ
      obtain ⟨l, hl, hdl⟩ := nd_compact hndφ
      obtain ⟨s₁, hs₁⟩ := list_in_monotone_union (fun s => (seq s).Δ) hmono l hl
      obtain ⟨s₂, hs₂⟩ := usesBelow_next_exists_stage φ hφb
      let s := max s₁ s₂
      have hnd_s : ND (seq s).Δ φ :=
        nd_mono hdl (fun x hx => hmono (le_max_left s₁ s₂) (hs₁ x hx))
      have hφs : formUsesBelowStage k s φ := usesBelowStage_mono (le_max_right s₁ s₂) hs₂
      exact Set.mem_iUnion.mpr ⟨s, (seq s).hclosed φ hφs hnd_s⟩
    hdisj := by
      intro φ χ hor
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hor
      rcases (seq s).hdisj φ χ hs with h1 | h2
      · exact Or.inl (Set.mem_iUnion.mpr ⟨s, h1⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨s, h2⟩)
    hex := by
      intro φ hexφ
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hexφ
      refine ⟨Sum.inr ⟨henkinWit k s φ, Nat.lt_succ_self k⟩, ?_⟩
      exact Set.mem_iUnion.mpr ⟨s + 1, buildStageSeq_witness hΓ hψ hnp s φ hs⟩
  }, rfl, Set.Subset.trans hΓ0 (Set.subset_iUnion (fun s => (seq s).Δ) 0),
    fun hψmem => hnp_inf (ND.ax hψmem)⟩

/-! ### 4f. Canonical Kripke model and Truth Lemma -/

private def canDom (L : Sig) (k : ℕ) : Type :=
  L.Const ⊕ { p : Pool L // p.1 < k }

private def canToExt {L : Sig} {k : ℕ} : canDom L k → (ExtSig L).Const :=
  Sum.map id Subtype.val

private def canInc {L : Sig} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : canDom L k₁ → canDom L k₂
  | Sum.inl c => Sum.inl c
  | Sum.inr ⟨p, hp⟩ => Sum.inr ⟨p, Nat.lt_of_lt_of_le hp h⟩

private lemma canToExt_inc {L : Sig} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (x : canDom L k₁) :
    canToExt (canInc h x) = canToExt x := by
  cases x <;> rfl

private def canModel (L : Sig) : KripkeModel L where
  W := CanWorld L
  preorder :=
    { le := fun u v => u.k ≤ v.k ∧ u.Γ ⊆ v.Γ
      le_refl := fun _ => ⟨le_rfl, Set.Subset.rfl⟩
      le_trans := fun _ _ _ h1 h2 => ⟨le_trans h1.1 h2.1, Set.Subset.trans h1.2 h2.2⟩ }
  D w := canDom L w.k
  nonempty w := ⟨Sum.inr ⟨(0, 0, []), w.hk⟩⟩
  inc h := canInc h.1
  inc_refl x := by cases x <;> rfl
  inc_trans _ _ x := by cases x <;> rfl
  inc_inj h x y hxy := by
    rcases x with c | ⟨p, hp⟩ <;> rcases y with c' | ⟨q, hq⟩
    · dsimp [canInc] at hxy
      exact congrArg Sum.inl (Sum.inl.inj hxy)
    · dsimp [canInc] at hxy; cases hxy
    · dsimp [canInc] at hxy; cases hxy
    · dsimp [canInc] at hxy
      have hpq : p = q := congrArg Subtype.val (Sum.inr.inj hxy)
      exact congrArg Sum.inr (Subtype.ext hpq)
  const _ c := Sum.inl c
  const_mono _ _ := rfl
  rel w r a :=
    (Formula.rel (L := ExtSig L) r (fun i => Term.const (L := ExtSig L) (n := 0) (canToExt (a i)))) ∈ w.Γ
  rel_mono h r a ha := by
    have heq : (fun i => Term.const (L := ExtSig L) (n := 0) (canToExt (canInc h.1 (a i)))) =
        (fun i => Term.const (L := ExtSig L) (n := 0) (canToExt (a i))) :=
      funext (fun i => congrArg (Term.const (L := ExtSig L) (n := 0)) (canToExt_inc h.1 (a i)))
    exact (congrArg (fun f => Formula.rel (L := ExtSig L) r f ∈ _) heq).mpr (h.2 ha)

private lemma canToExt_usesBelow {L : Sig} {k : ℕ} (x : canDom L k) :
    termUsesBelow k (Term.const (canToExt x) : Term (ExtSig L) 0) := by
  cases x with
  | inl _ => trivial
  | inr p => exact p.2

private lemma canSub_usesBelow {L : Sig} {n : ℕ} (φ : Formula L n)
    (w : CanWorld L) (ρ : Fin n → canDom L w.k) :
    formUsesBelow w.k
      ((embedForm φ).subst (fun i => (Term.const (canToExt (ρ i)) : Term (ExtSig L) 0))) :=
  usesBelow_subst (embedForm φ) (fun i => (Term.const (canToExt (ρ i)) : Term (ExtSig L) 0))
    (embedForm_usesBelow w.k φ) (fun i => canToExt_usesBelow (ρ i))

private lemma canModel_truth {L : Sig} :
    ∀ {n : ℕ} (φ : Formula L n) (w : CanWorld L) (ρ : Fin n → canDom L w.k),
      (canModel L).forces w ρ φ ↔
        (embedForm φ).subst (fun i => Term.const (canToExt (ρ i))) ∈ w.Γ
  | _, .bot, w, _ => by
      dsimp [KripkeModel.forces, embedForm, Formula.subst]
      constructor
      · exact False.elim
      · intro h; exact w.hcons (ND.ax h)
  | _, .rel r ts, w, ρ => by
      have heq : (fun i => Term.const (L := ExtSig L) (n := 0)
            (canToExt ((canModel L).eval w ρ (ts i)))) =
          (fun i => (embedTerm (ts i)).subst
            (fun j => Term.const (L := ExtSig L) (n := 0) (canToExt (ρ j)))) := by
        funext i
        cases ts i <;> rfl
      exact (congrArg (fun f => Formula.rel (L := ExtSig L) r f ∈ w.Γ) heq).to_iff
  | _, .and φ ψ, w, ρ => by
      dsimp [KripkeModel.forces, embedForm, Formula.subst]
      rw [canModel_truth φ w ρ, canModel_truth ψ w ρ]
      constructor
      · rintro ⟨h1, h2⟩
        exact w.hclosed _ ⟨canSub_usesBelow φ w ρ, canSub_usesBelow ψ w ρ⟩
          (ND.and_intro (ND.ax h1) (ND.ax h2))
      · intro h
        exact ⟨w.hclosed _ (canSub_usesBelow φ w ρ) (ND.and_left (ND.ax h)),
          w.hclosed _ (canSub_usesBelow ψ w ρ) (ND.and_right (ND.ax h))⟩
  | _, .or φ ψ, w, ρ => by
      dsimp [KripkeModel.forces, embedForm, Formula.subst]
      rw [canModel_truth φ w ρ, canModel_truth ψ w ρ]
      constructor
      · rintro (h1 | h2)
        · exact w.hclosed _ ⟨canSub_usesBelow φ w ρ, canSub_usesBelow ψ w ρ⟩
            (ND.or_left (ND.ax h1))
        · exact w.hclosed _ ⟨canSub_usesBelow φ w ρ, canSub_usesBelow ψ w ρ⟩
            (ND.or_right (ND.ax h2))
      · exact w.hdisj _ _
  | _, .imp φ ψ, w, ρ => by
      dsimp [KripkeModel.forces, embedForm, Formula.subst]
      let σ : Fin _ → Term (ExtSig L) 0 := fun i => Term.const (canToExt (ρ i))
      constructor
      · intro h
        by_contra hnot
        have hnp : ¬ ND (insert ((embedForm φ).subst σ) w.Γ) ((embedForm ψ).subst σ) :=
          fun hnd => hnot (w.hclosed _ ⟨canSub_usesBelow φ w ρ, canSub_usesBelow ψ w ρ⟩
            (ND.imp_intro hnd))
        have hinsb : ∀ γ ∈ insert ((embedForm φ).subst σ) w.Γ, formUsesBelow w.k γ := by
          rintro γ (rfl | hγ)
          · exact canSub_usesBelow φ w ρ
          · exact w.hbound γ hγ
        obtain ⟨v, hvk, hsub, hψnot⟩ := prime_extension hinsb (canSub_usesBelow ψ w ρ) hnp
        have hwv : (canModel L).preorder.le w v :=
          ⟨by rw [hvk]; exact Nat.le_succ w.k,
           Set.Subset.trans (Set.subset_insert _ w.Γ) hsub⟩
        have hinc : (fun i => Term.const (canToExt ((canModel L).inc hwv (ρ i)))) = σ := by
          funext i
          dsimp [canModel, σ]
          rw [canToExt_inc]
        have hφv : (canModel L).forces v (fun i => (canModel L).inc hwv (ρ i)) φ :=
          (canModel_truth φ v _).mpr (by rw [hinc]; exact hsub (Set.mem_insert _ w.Γ))
        have hψv : (canModel L).forces v (fun i => (canModel L).inc hwv (ρ i)) ψ :=
          h v hwv hφv
        have hψmem := (canModel_truth ψ v _).mp hψv
        rw [hinc] at hψmem
        exact hψnot hψmem
      · intro himp v hwv hφv
        have hinc : (fun i => Term.const (canToExt ((canModel L).inc hwv (ρ i)))) = σ := by
          funext i
          dsimp [canModel, σ]
          rw [canToExt_inc]
        have hφmem := (canModel_truth φ v _).mp hφv
        rw [hinc] at hφmem
        refine (canModel_truth ψ v _).mpr ?_
        rw [hinc]
        exact v.hclosed _ (usesBelow_mono hwv.1 (canSub_usesBelow ψ w ρ))
          (ND.imp_elim (ND.ax (hwv.2 himp)) (ND.ax hφmem))
  | _, .ex φ, w, ρ => by
      dsimp [KripkeModel.forces, embedForm, Formula.subst]
      let σ : Fin _ → Term (ExtSig L) 0 := fun i => Term.const (canToExt (ρ i))
      constructor
      · rintro ⟨d, hd⟩
        have hdmem := (canModel_truth φ w (Fin.cases d ρ)).mp hd
        have heq : ((embedForm φ).subst (liftSubst σ)).inst0 (Term.const (canToExt d)) =
            (embedForm φ).subst (fun i => Term.const (canToExt (Fin.cases d ρ i))) := by
          rw [inst0_subst_lift]
          congr 1
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        rw [← heq] at hdmem
        exact w.hclosed _ (canSub_usesBelow (.ex φ) w ρ)
          (ND.ex_intro (Term.const (canToExt d)) (ND.ax hdmem))
      · intro hex
        obtain ⟨d, hd⟩ := w.hex _ hex
        refine ⟨d, (canModel_truth φ w (Fin.cases d ρ)).mpr ?_⟩
        have heq : ((embedForm φ).subst (liftSubst σ)).inst0 (Term.const (canToExt d)) =
            (embedForm φ).subst (fun i => Term.const (canToExt (Fin.cases d ρ i))) := by
          rw [inst0_subst_lift]
          congr 1
          funext i
          refine Fin.cases rfl (fun _ => rfl) i
        rw [← heq]
        exact hd
  | _, .all φ, w, ρ => by
      dsimp [KripkeModel.forces, embedForm, Formula.subst]
      let σ : Fin _ → Term (ExtSig L) 0 := fun i => Term.const (canToExt (ρ i))
      constructor
      · intro h
        by_contra hnot
        let cstar : Pool L := (w.k, 0, [])
        let body : Formula (ExtSig L) 1 := (embedForm φ).subst (liftSubst σ)
        have hbody_b : formUsesBelow w.k body := canSub_usesBelow (.all φ) w ρ
        have hnp : ¬ ND w.Γ (body.inst0 (.const (Sum.inr cstar))) := by
          intro hnd
          have hall : ND w.Γ (.all body) :=
            nd_all_intro_fresh
              (fun γ hγ => usesBelow_avoids cstar le_rfl (w.hbound γ hγ))
              (usesBelow_avoids cstar le_rfl hbody_b) hnd
          exact hnot (w.hclosed _ hbody_b hall)
        have hinst_b : formUsesBelow (w.k + 1) (body.inst0 (.const (Sum.inr cstar))) := by
          refine usesBelow_subst body (Fin.cases (.const (Sum.inr cstar)) Term.var)
            (usesBelow_mono (Nat.le_succ w.k) hbody_b) (fun i => ?_)
          refine Fin.cases ?_ (fun j => Fin.elim0 j) i
          exact Nat.lt_succ_self w.k
        obtain ⟨v, hvk, hsub, hinst_not⟩ := prime_extension
          (fun γ hγ => usesBelow_mono (Nat.le_succ w.k) (w.hbound γ hγ)) hinst_b hnp
        have hwv : (canModel L).preorder.le w v :=
          ⟨by rw [hvk]; omega, hsub⟩
        let dstar : canDom L v.k := Sum.inr ⟨cstar, by rw [hvk]; dsimp [cstar]; omega⟩
        have hv := (canModel_truth φ v _).mp (h v hwv dstar)
        have heq : body.inst0 (.const (Sum.inr cstar)) =
            (embedForm φ).subst (fun i => Term.const
              (canToExt (Fin.cases dstar (fun j => (canModel L).inc hwv (ρ j)) i))) := by
          dsimp [body]
          rw [inst0_subst_lift]
          congr 1
          funext i
          refine Fin.cases rfl (fun j => ?_) i
          exact congrArg Term.const (canToExt_inc hwv.1 (ρ j)).symm
        exact hinst_not (heq.symm ▸ hv)
      · intro hall v hwv d
        refine (canModel_truth φ v _).mpr ?_
        have heq : ((embedForm φ).subst (liftSubst σ)).inst0 (Term.const (canToExt d)) =
            (embedForm φ).subst (fun i => Term.const
              (canToExt (Fin.cases d (fun j => (canModel L).inc hwv (ρ j)) i))) := by
          rw [inst0_subst_lift]
          congr 1
          funext i
          refine Fin.cases rfl (fun j => ?_) i
          exact congrArg Term.const (canToExt_inc hwv.1 (ρ j)).symm
        have hmem : ((embedForm φ).subst (liftSubst σ)).inst0 (Term.const (canToExt d)) ∈ v.Γ := by
          refine v.hclosed _ ?_ (ND.all_elim (Term.const (canToExt d)) (ND.ax (hwv.2 hall)))
          exact heq.symm ▸ canSub_usesBelow φ v _
        exact heq ▸ hmem

private lemma kripke_completeness {L : Sig} (φ : Formula L 0) :
    (∀ (M : KripkeModel L) (w : M.W), M.forces w Fin.elim0 φ) → Provable φ := by
  intro hval
  by_contra hnp
  have hnp_ext : ¬ ND (∅ : Set (Formula (ExtSig L) 0)) (embedForm φ) :=
    fun h => hnp (nd_conservative_embed h)
  obtain ⟨w, _, _, hnot⟩ := prime_extension (k := 0) (Γ := ∅)
    (fun _ h => False.elim h) (embedForm_usesBelow 0 φ) hnp_ext
  have hfw := (canModel_truth φ w Fin.elim0).mp (hval (canModel L) w)
  have hid : (embedForm φ).subst (fun i => Term.const (canToExt (Fin.elim0 i : canDom L w.k))) =
      embedForm φ := by
    have : ∀ {m : ℕ} (ψ : Formula (ExtSig L) m) (σ : Fin m → Term (ExtSig L) m),
        (∀ i, σ i = .var i) → ψ.subst σ = ψ := by
      intro m ψ
      induction ψ with
      | bot => intro _ _; rfl
      | rel r ts =>
          intro σ h
          dsimp [Formula.subst]
          congr 1
          funext i
          cases ts i with
          | var j => exact h j
          | const _ => rfl
      | and a b iha ihb =>
          intro σ h; dsimp [Formula.subst]; rw [iha σ h, ihb σ h]
      | or a b iha ihb =>
          intro σ h; dsimp [Formula.subst]; rw [iha σ h, ihb σ h]
      | imp a b iha ihb =>
          intro σ h; dsimp [Formula.subst]; rw [iha σ h, ihb σ h]
      | ex a iha =>
          intro σ h; dsimp [Formula.subst]; congr 1
          refine iha (liftSubst σ) (fun i => Fin.cases rfl (fun j => ?_) i)
          dsimp [liftSubst]; rw [h j]; rfl
      | all a iha =>
          intro σ h; dsimp [Formula.subst]; congr 1
          refine iha (liftSubst σ) (fun i => Fin.cases rfl (fun j => ?_) i)
          dsimp [liftSubst]; rw [h j]; rfl
    exact this (embedForm φ) _ (fun i => Fin.elim0 i)
  rw [hid] at hfw
  exact hnot hfw

private lemma part4_completeness_and_fitting :
    (∀ (L : Sig) (φ : Formula L 0),
      Provable φ ↔ ∀ (M : KripkeModel L) (w : M.W), M.forces w Fin.elim0 φ) ∧
    (∀ (L : Sig) (φ : Formula L 0), φ.ForallFree →
      ¬ Provable φ →
        ∃ (M : ConstDomainModel L) (w : M.W),
          ¬ M.toKripkeModel.forces w Fin.elim0 φ) ∧
    (∀ (L : Sig) (φ : Formula L 0), φ.ForallFree →
      (Provable φ ↔
        ∀ (M : ConstDomainModel L) (w : M.W),
          M.toKripkeModel.forces w Fin.elim0 φ)) := by
  have hsc : ∀ (L : Sig) (φ : Formula L 0),
      Provable φ ↔ ∀ (M : KripkeModel L) (w : M.W), M.forces w Fin.elim0 φ :=
    fun L φ => ⟨fun h M w => provable_sound h M w, kripke_completeness φ⟩
  have hfit : ∀ (L : Sig) (φ : Formula L 0), φ.ForallFree →
      ¬ Provable φ →
        ∃ (M : ConstDomainModel L) (w : M.W),
          ¬ M.toKripkeModel.forces w Fin.elim0 φ := by
    intro L φ hff hnp
    have hnotval : ¬ ∀ (M : KripkeModel L) (w : M.W), M.forces w Fin.elim0 φ :=
      fun h => hnp ((hsc L φ).mpr h)
    classical
    push Not at hnotval
    obtain ⟨M, w₀, hnf⟩ := hnotval
    obtain ⟨M', w₀', ρ₀', hiff⟩ := part3_transfer L M w₀ 0 Fin.elim0
    have hρ : ρ₀' = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [hρ] at hiff
    exact ⟨M', w₀', fun h => hnf ((hiff φ hff).mp h)⟩
  refine ⟨hsc, hfit, ?_⟩
  intro L φ hff
  constructor
  · intro h M w
    exact provable_sound h M.toKripkeModel w
  · intro hcd
    by_contra hnp
    obtain ⟨M, w, hnf⟩ := hfit L φ hff hnp
    exact hnf (hcd M w)

end Completeness

/-!
## Part 5. Sharpness of the ∀-free hypothesis via the constant-domain schema
-/

private lemma part5_sharpness :
    (∀ (M : ConstDomainModel sigCD) (w : M.W),
      M.toKripkeModel.forces w Fin.elim0 sentCD) ∧
    ¬ Provable sentCD := by
  constructor
  · intro M w v _ hall
    classical
    by_cases hq : M.rel v false Fin.elim0
    · exact Or.inr ((congrArg (M.rel v false) (funext (fun i => Fin.elim0 i))).mpr hq)
    · refine Or.inl ?_
      intro u hvu d
      have hv_d := hall v (M.preorder.le_refl v) d
      rcases hv_d with hp | hqv
      · exact M.rel_mono hvu true (fun _ => d) hp
      · exact False.elim (hq ((congrArg (M.rel v false) (funext (fun i => Fin.elim0 i))).mp hqv))
  · intro hprov
    let cdInc : ∀ {u v : Bool}, u ≤ v → (if u then Bool else Unit) → (if v then Bool else Unit) :=
      fun {u v} h x => by
        cases u <;> cases v
        · exact x
        · exact false
        · exact False.elim (Bool.noConfusion (h rfl))
        · exact x
    let M : KripkeModel sigCD :=
      { W := Bool
        preorder := inferInstance
        D := fun w => if w then Bool else Unit
        nonempty := fun w => by cases w; exact ⟨()⟩; exact ⟨false⟩
        inc := fun h => cdInc h
        inc_refl := fun {w} x => by cases w <;> rfl
        inc_trans := fun {u v w} huv hvw x => by
          cases u <;> cases v <;> cases w
          · rfl
          · rfl
          · exact False.elim (Bool.noConfusion (hvw rfl))
          · rfl
          · exact False.elim (Bool.noConfusion (huv rfl))
          · exact False.elim (Bool.noConfusion (huv rfl))
          · exact False.elim (Bool.noConfusion (hvw rfl))
          · rfl
        inc_inj := fun {u v} h x y hxy => by
          cases u <;> cases v
          · exact hxy
          · cases x; cases y; rfl
          · exact False.elim (Bool.noConfusion (h rfl))
          · exact hxy
        const := fun _ => Empty.elim
        const_mono := fun _ c => Empty.elim c
        rel := fun w r => match r with
          | true => fun a => match w with
              | false => True
              | true => a ⟨0, Nat.zero_lt_one⟩ = false
          | false => fun _ => w = true
        rel_mono := fun {u v} h r a ha => by
          cases r
          · exact h ha
          · cases u <;> cases v
            · exact trivial
            · rfl
            · exact False.elim (Bool.noConfusion (h rfl))
            · exact ha }
    have hf := provable_sound hprov M false
    have hall : M.forces false Fin.elim0
        (Formula.all ((Formula.rel true (fun _ => Term.var 0)).or (Formula.rel false Fin.elim0))) := by
      intro v _ d
      cases v
      · exact Or.inl trivial
      · exact Or.inr rfl
    have hcon := hf false (le_refl false) hall
    rcases hcon with hp | hq
    · have hfalse : (true : Bool) = false := hp true (fun _ => rfl) true
      exact Bool.noConfusion hfalse
    · exact Bool.noConfusion hq

end OMA.S_mo_479648_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_479648_c2.main :=
  ⟨OMA.S_mo_479648_c2_Proof.part1_parent,
   ⟨OMA.S_mo_479648_c2_Proof.part2_substructure_iff,
    OMA.S_mo_479648_c2_Proof.part2_lem_pc,
    OMA.S_mo_479648_c2_Proof.part2_lem_ex⟩,
   OMA.S_mo_479648_c2_Proof.part3_transfer,
   OMA.S_mo_479648_c2_Proof.part4_completeness_and_fitting,
   OMA.S_mo_479648_c2_Proof.part5_sharpness⟩

import OMAStatements.S_mo_313305_c2
import Mathlib

namespace Y3_313305
open OMA.S_mo_313305_c2

variable {X M N K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup K] [NormedSpace ℝ K] {n k : ℕ}

lemma sdiff {f : M → N} (h : Smooth f) : Differentiable ℝ f := ContDiff.differentiable h (by simp)

lemma scomp {f : M → N} {g : N → K} (hg : Smooth g) (hf : Smooth f) : Smooth (g ∘ f) := ContDiff.comp hg hf

lemma sid : Smooth (id : M → M) := contDiff_id

lemma pull_id (ω : Form M k) : pull id ω = ω := by
  funext x; ext v
  simp [pull]

lemma pull_comp {f : M → N} {g : N → K} (hg : Smooth g) (hf : Smooth f) (ω : Form K k) :
    pull (g ∘ f) ω = pull f (pull g ω) := by
  funext x; ext v
  simp only [pull, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [fderiv_comp x (sdiff hg _) (sdiff hf _)]
  rfl

lemma pull_sub (f : M → N) (ω η : Form N k) : pull f (ω - η) = pull f ω - pull f η := by
  funext x; ext v; simp [pull]

lemma pull_zero (f : M → N) : pull f (0 : Form N k) = 0 := by
  funext x; ext v; simp [pull]

lemma ss_id : SurjSubm (id : M → M) :=
  ⟨sid, Function.surjective_id, fun x => by rw [fderiv_id]; exact Function.surjective_id⟩

lemma ss_comp {f : M → N} {g : N → K} (hg : SurjSubm g) (hf : SurjSubm f) : SurjSubm (g ∘ f) := by
  refine ⟨scomp hg.1 hf.1, hg.2.1.comp hf.2.1, fun x => ?_⟩
  rw [fderiv_comp x (sdiff hg.1 _) (sdiff hf.1 _)]
  exact (hg.2.2 _).comp (hf.2.2 x)

lemma arr_id (P : Problem X M n) : IsArrow P P id := by
  refine ⟨sid, fun _ => rfl, fun k ω h => by rwa [pull_id], ?_⟩
  rw [pull_id, sub_self]; exact zero_mem _

lemma arr_comp {P : Problem X M n} {Q : Problem X N n} {R : Problem X K n} {f g} (hf : IsArrow P Q f)
    (hg : IsArrow Q R g) : IsArrow P R (g ∘ f) := by
  refine ⟨scomp hg.1 hf.1, fun x => (hg.2.1 _).trans (hf.2.1 x), fun k ω h => ?_, ?_⟩
  · rw [pull_comp hg.1 hf.1]; exact hf.2.2.1 k _ (hg.2.2.1 k ω h)
  · rw [pull_comp hg.1 hf.1]
    have := add_mem (hf.2.2.1 n _ hg.2.2.2) hf.2.2.2
    rwa [pull_sub, sub_add_sub_cancel] at this

lemma arr_sec {P : Problem X M n} {Q : Problem X N n} {f γ} (hf : IsArrow P Q f) (h : IsIntegral P γ) :
    IsIntegral Q (f ∘ γ) ∧ pull (f ∘ γ) Q.L = pull γ P.L := by
  refine ⟨⟨⟨scomp hf.1 h.1.1, fun x => (hf.2.1 _).trans (h.1.2 x)⟩, fun k ω hω => ?_⟩, ?_⟩
  · rw [pull_comp hf.1 h.1.1]; exact h.2 k _ (hf.2.2.1 k ω hω)
  · rw [pull_comp hf.1 h.1.1]
    have := h.2 n _ hf.2.2.2
    rwa [pull_sub, sub_eq_zero] at this

lemma lep_id (P : Problem X M n) : IsLepagean P P.free id :=
  ⟨fun _ => rfl, ss_id, fun _ => rfl, fun _ _ _ => rfl⟩

lemma lep_comp {P : Problem X M n} {Q : Problem X N n} {R : Problem X K n} {ν μ} (h1 : IsLepagean P Q ν)
    (h2 : IsLepagean Q R μ) : IsLepagean P R (ν ∘ μ) := by
  refine ⟨h2.1, ss_comp h1.2.1 h2.2.1, fun x => (h2.2.2.1 x).trans (h1.2.2.1 _), fun γ hγ hi => ?_⟩
  have hs : IsSection Q (μ ∘ γ) := ⟨scomp h2.2.1.1 hγ.1, fun x => (h2.2.2.1 _).symm.trans (hγ.2 x)⟩
  rw [h2.2.2.2 γ hγ ⟨hs, fun k ω hω => ?_⟩]
  · exact h1.2.2.2 (μ ∘ γ) hs hi
  · rw [h1.1, Submodule.mem_bot] at hω
    rw [hω, pull_zero]

lemma lep_iso {P : Problem X M n} {Q : Problem X N n} {R : Problem X K n} {f g ν} (h : IsIso P Q f g)
    (h1 : IsLepagean P R ν) : IsLepagean Q R (f ∘ ν) := by
  obtain ⟨hf, hg, gf, fg⟩ := h
  have hfs : SurjSubm f := by
    refine ⟨hf.1, fun y => ⟨g y, fg y⟩, fun x v => ?_⟩
    have e : f ∘ g = id := funext fg
    have := fderiv_comp (𝕜 := ℝ) (f x) (g := f) (f := g) (sdiff hf.1 _) (sdiff hg.1 _)
    rw [e, fderiv_id, gf] at this
    exact ⟨fderiv ℝ g (f x) v, (DFunLike.congr_fun this v).symm⟩
  refine ⟨h1.1, ss_comp hfs h1.2.1, fun x => (h1.2.2.1 x).trans (hf.2.1 _).symm, fun γ hγ hi => ?_⟩
  have e : g ∘ (f ∘ ν) ∘ γ = ν ∘ γ := funext fun x => gf _
  have a := arr_sec hg hi
  rw [e] at a
  rw [h1.2.2.2 γ hγ a.1, a.2]

/-! ### the example `dy` on the plane -/

def horiz (k : ℕ) : Submodule ℝ (Form (ℝ × ℝ) k) where
  carrier := {ω | ∀ m (u : Fin k → ℝ), ω m (fun i => (u i, 0)) = 0}
  zero_mem' := by intro m u; simp
  add_mem' := by intro a b ha hb m u; simp [ha m u, hb m u]
  smul_mem' := by intro c a ha m u; simp [ha m u]

noncomputable def dy : Form (ℝ × ℝ) 1 := fun _ =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma dy_mem : dy ∈ horiz 1 := by intro m u; simp [dy]

lemma dy_ne : dy ≠ 0 := by
  intro h
  have := congrArg (fun ω : Form (ℝ × ℝ) 1 => ω 0 (fun _ => (0, 1))) h
  simp [dy] at this

lemma fst_ss : SurjSubm (Prod.fst : ℝ × ℝ → ℝ) :=
  ⟨contDiff_fst, Prod.fst_surjective, fun x => by rw [fderiv_fst]; exact Prod.fst_surjective⟩

noncomputable def prob (L : Form (ℝ × ℝ) 1) : Problem ℝ (ℝ × ℝ) 1 := ⟨Prod.fst, fst_ss, horiz, L⟩

theorem final : type_of% @OMA.S_mo_313305_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X M N K _ _ _ _ _ _ _ _ n P Q R
    exact ⟨arr_id P, fun f g => arr_comp, fun f γ => arr_sec, lep_id P, fun ν μ => lep_comp, fun f g ν => lep_iso⟩
  · refine ⟨prob 0, (prob 0).free, (prob 0).free, lep_id _, lep_id _, ?_⟩
    rintro ⟨f, g, hf, hg, gf, fg⟩
    have h1 : pull g dy = 0 := (Submodule.mem_bot ℝ).1 (hg.2.2.1 1 dy dy_mem)
    have h2 : pull (g ∘ f) dy = 0 := by rw [pull_comp hg.1 hf.1, h1, pull_zero]
    have e : g ∘ f = id := funext gf
    rw [e, pull_id] at h2
    exact dy_ne h2
  · refine ⟨prob 0, prob dy, id, ⟨sid, fun _ => rfl, fun k ω h => by rw [pull_id]; exact h, ?_⟩, fun h => ?_⟩
    · rw [pull_id]
      change dy - 0 ∈ horiz 1
      rw [sub_zero]; exact dy_mem
    · have h3 : pull id dy - 0 = 0 := (Submodule.mem_bot ℝ).1 h.2.2.2
      rw [pull_id, sub_zero] at h3
      exact dy_ne h3

end Y3_313305

theorem OMA.solution : type_of% @OMA.S_mo_313305_c2.main := Y3_313305.final

import OMAStatements.S_mo_199897_c2
import Mathlib

namespace OMA.S_mo_199897_c2

variable {X : Type} [TopologicalSpace X]

noncomputable def pt (x : X) : Sing X 0 := ContinuousMap.const _ x

lemma atVertex_pt (x : X) : atVertex (pt x) 0 = x := rfl

lemma eq_pt (s : Sing X 0) : s = pt (atVertex s 0) := by
  ext t
  have : t = stdSimplex.vertex 0 := by
    ext i
    have h := stdSimplex.sum_eq_one t
    fin_cases i
    simpa using h
  rw [this]; rfl

lemma atVertex_face {m n : ℕ} (g : Fin (m + 1) → Fin (n + 1)) (s : Sing X n) (i : Fin (m + 1)) :
    atVertex (face g s) i = atVertex s (g i) := by
  simp [atVertex, face]

lemma cobd0 (f : Cochain X 0) (s : Sing X 1) :
    cobd f s = f (pt (atVertex s 1)) - f (pt (atVertex s 0)) := by
  have h0 : face (Fin.succAbove 0) s = pt (atVertex s 1) := by
    rw [eq_pt (face (Fin.succAbove 0) s), atVertex_face]; rfl
  have h1 : face (Fin.succAbove 1) s = pt (atVertex s 0) := by
    rw [eq_pt (face (Fin.succAbove 1) s), atVertex_face]; rfl
  unfold cobd
  rw [Fin.sum_univ_two, h0, h1]
  simp; ring

lemma cobd1 (b : Cochain X 1) (s : Sing X 2) :
    cobd b s = b (face (Fin.succAbove 0) s) - b (face (Fin.succAbove 1) s) + b (face (Fin.succAbove 2) s) := by
  unfold cobd
  rw [Fin.sum_univ_three]
  simp; ring

lemma cobd_cobd (f : Cochain X 0) : cobd (cobd f) = 0 := by
  ext s
  rw [cobd1, cobd0, cobd0, cobd0]
  simp only [atVertex_face]
  have h1 : (Fin.succAbove (0 : Fin 3) 1) = 2 := by decide
  have h2 : (Fin.succAbove (0 : Fin 3) 0) = 1 := by decide
  have h3 : (Fin.succAbove (1 : Fin 3) 1) = 2 := by decide
  have h4 : (Fin.succAbove (1 : Fin 3) 0) = 0 := by decide
  have h5 : (Fin.succAbove (2 : Fin 3) 1) = 1 := by decide
  have h6 : (Fin.succAbove (2 : Fin 3) 0) = 0 := by decide
  rw [h1, h2, h3, h4, h5, h6]
  simp

/-- The point with parameter `t` on the standard edge. -/
noncomputable def edgePt (t : unitInterval) : stdSimplex ℝ (Fin 2) :=
  ⟨![1 - t, t], by
    constructor
    · intro i; fin_cases i
      · simpa using t.2.2
      · simpa using t.2.1
    · simp [Fin.sum_univ_two]⟩

lemma edgePt_cont : Continuous edgePt := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · simp; fun_prop
  · simp; fun_prop

lemma exists_tri [PathConnectedSpace X] (g : Sing X 1) (z : X) :
    ∃ s : Sing X 2, face (fun j : Fin 2 => (Fin.castLE (by omega) j : Fin 3)) s = g ∧ atVertex s 2 = z := by
  let P0 : Path (g (edgePt 0)) (g (edgePt 1)) :=
    { toFun := fun t => g (edgePt t)
      continuous_toFun := g.continuous.comp edgePt_cont
      source' := rfl
      target' := rfl }
  let q : Path (g (edgePt 1)) z := PathConnectedSpace.somePath _ _
  have hu : ∀ s : stdSimplex ℝ (Fin 3), (s 1 + 2 * s 2) / 2 ∈ unitInterval := by
    intro s
    have h := stdSimplex.sum_eq_one s
    rw [Fin.sum_univ_three] at h
    have h0 := s.2.1 0
    have h1 := s.2.1 1
    have h2 := s.2.1 2
    change 0 ≤ s 0 at h0
    change 0 ≤ s 1 at h1
    change 0 ≤ s 2 at h2
    constructor <;> linarith
  let u : stdSimplex ℝ (Fin 3) → unitInterval := fun s => ⟨(s 1 + 2 * s 2) / 2, hu s⟩
  have hc : Continuous u := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun s : stdSimplex ℝ (Fin 3) => s 1 := (continuous_apply 1).comp continuous_subtype_val
    have h2 : Continuous fun s : stdSimplex ℝ (Fin 3) => s 2 := (continuous_apply 2).comp continuous_subtype_val
    exact (h1.add (continuous_const.mul h2)).div_const 2
  refine ⟨⟨fun s => (P0.trans q) (u s), (P0.trans q).continuous.comp hc⟩, ?_, ?_⟩
  · ext t
    have ht := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_two] at ht
    have h1 : (stdSimplex.map (fun j : Fin 2 => (Fin.castLE (by omega) j : Fin 3)) t) 1 = t 1 := by
      simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      rw [show (Finset.univ.filter fun j : Fin 2 => (Fin.castLE (by omega) j : Fin 3) = 1) = {1} by decide]
      simp
    have h2 : (stdSimplex.map (fun j : Fin 2 => (Fin.castLE (by omega) j : Fin 3)) t) 2 = 0 := by
      simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      rw [show (Finset.univ.filter fun j : Fin 2 => (Fin.castLE (by omega) j : Fin 3) = 2) = ∅ by decide]
      simp
    have h0 := t.2.1 0
    have h0' := t.2.1 1
    change 0 ≤ t 0 at h0
    change 0 ≤ t 1 at h0'
    have hu2 : ((u (stdSimplex.map (fun j : Fin 2 => (Fin.castLE (by omega) j : Fin 3)) t)) : ℝ) = t 1 / 2 := by
      change (_ + 2 * _) / 2 = _
      rw [h1, h2]; ring
    change (P0.trans q) (u (stdSimplex.map _ t)) = g t
    rw [Path.trans_apply, dif_pos (by rw [hu2]; linarith)]
    change g (edgePt _) = g t
    congr 1
    ext i
    fin_cases i
    · change 1 - 2 * _ = t 0
      rw [hu2]; linarith
    · change 2 * _ = t 1
      rw [hu2]; ring
  · change (P0.trans q) (u (stdSimplex.vertex 2)) = z
    have : u (stdSimplex.vertex 2) = 1 := by
      ext
      change ((stdSimplex.vertex (S := ℝ) (2 : Fin 3)) 1 + 2 * (stdSimplex.vertex (S := ℝ) (2 : Fin 3)) 2) / 2 = 1
      simp
    rw [this]; exact (P0.trans q).target

lemma exists_edge [PathConnectedSpace X] (x y : X) : ∃ s : Sing X 1, atVertex s 0 = x ∧ atVertex s 1 = y := by
  obtain ⟨s, h1, h2⟩ := exists_tri (ContinuousMap.const _ x : Sing X 1) y
  refine ⟨face ![0, 2] s, ?_, ?_⟩
  · rw [atVertex_face]
    have := congrArg (fun t => atVertex t 0) h1
    simp only [atVertex_face] at this
    exact this
  · rw [atVertex_face]; exact h2

lemma ker0 [PathConnectedSpace X] (a : Cochain X 1) (ha : a ≠ 0) (f : Cochain X 0) :
    phi a f = 0 ↔ ∃ c : ℂ, ∀ s, f s = c := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Function.ne_iff.1 ha
    refine ⟨f (pt (atVertex g 1)), fun s => ?_⟩
    obtain ⟨t, h1, h2⟩ := exists_tri g (atVertex s 0)
    have h3 := congrFun h t
    change a (face _ t) * cobd f (face Fin.succ t) = 0 at h3
    rw [h1, cobd0, atVertex_face, atVertex_face] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left hg
    have h5 : atVertex t 1 = atVertex g 1 := by rw [← h1, atVertex_face]; rfl
    have h6 : (Fin.succ (1 : Fin 2)) = 2 := rfl
    have h7 : (Fin.succ (0 : Fin 2)) = 1 := rfl
    rw [h6, h7, h2, h5, ← eq_pt s] at h4
    exact sub_eq_zero.1 h4
  · rintro ⟨c, hc⟩
    ext t
    change a (face _ t) * cobd f (face Fin.succ t) = 0
    rw [cobd0, hc, hc, sub_self, mul_zero]

/-- The coboundary on 0-cochains as a linear map. -/
noncomputable def D : Cochain X 0 →ₗ[ℂ] Cochain X 1 where
  toFun f := cobd f
  map_add' f g := by ext s; simp only [cobd0, Pi.add_apply]; ring
  map_smul' c f := by ext s; simp only [cobd0, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma not_fg [PathConnectedSpace X] [Infinite X] (a : Cochain X 1) (ha : a ≠ 0) :
    ¬ ∃ S : Finset (Cochain X 1), (∀ b ∈ S, phi a b = 0) ∧
        ∀ b : Cochain X 1, phi a b = 0 →
          ∃ f : Cochain X 1 → Cochain X 0, (∀ c, phi a (f c) = 0) ∧ b = ∑ c ∈ S, act (f c) c := by
  rintro ⟨S, -, h⟩
  let V := Submodule.span ℂ (S : Set (Cochain X 1))
  have hV : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ S.finite_toSet
  have hD : ∀ f : Cochain X 0, D f ∈ V := by
    intro f
    have h1 : phi a (D f) = 0 := by
      change cup a (cobd (cobd f)) = 0
      rw [cobd_cobd]; ext s; simp [cup]
    obtain ⟨k, hk, he⟩ := h _ h1
    rw [he]
    refine Submodule.sum_mem _ fun c hc => ?_
    obtain ⟨r, hr⟩ := (ker0 a ha _).1 (hk c)
    have : act (k c) c = r • c := by
      ext s; simp [act, hr]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hc)
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  let L : Cochain X 0 →ₗ[ℂ] V × ℂ := (D.codRestrict V hD).prod (LinearMap.proj (pt x0))
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h1 : cobd f = 0 := congrArg Subtype.val (congrArg Prod.fst hf)
    have h2 : f (pt x0) = 0 := congrArg Prod.snd hf
    ext s
    obtain ⟨t, h3, h4⟩ := exists_edge x0 (atVertex s 0)
    have h5 := congrFun h1 t
    rw [cobd0, h3, h4, h2, sub_zero, ← eq_pt s] at h5
    exact h5
  have hF : Module.Finite ℂ (Cochain X 0) := Module.Finite.of_injective L hL
  classical
  have hfin : Finite (Sing X 0) :=
    (Pi.linearIndependent_single_one (Sing X 0) ℂ).finite
  have hinj : Function.Injective (pt : X → Sing X 0) := fun x y hxy => by
    have := congrArg (fun s => atVertex s 0) hxy
    exact this
  exact not_finite_iff_infinite.2 ‹Infinite X› (Finite.of_injective _ hinj)

lemma intDx_ne : intDx ≠ 0 := by
  intro h
  obtain ⟨s, h0, h1⟩ := exists_edge ((0, 0) : ℝ × ℝ) (1, 0)
  have := congrFun h s
  simp [intDx, h0, h1] at this

theorem mainP : type_of% @main := by
  refine ⟨fun X _ _ _ a ha => ⟨ker0 a ha, not_fg a ha⟩, ?_, intDx_ne, ?_⟩
  · ext s
    rw [cobd1]
    simp only [intDx, atVertex_face]
    have h1 : (Fin.succAbove (0 : Fin 3) 1) = 2 := by decide
    have h2 : (Fin.succAbove (0 : Fin 3) 0) = 1 := by decide
    have h3 : (Fin.succAbove (1 : Fin 3) 1) = 2 := by decide
    have h4 : (Fin.succAbove (1 : Fin 3) 0) = 0 := by decide
    have h5 : (Fin.succAbove (2 : Fin 3) 1) = 1 := by decide
    have h6 : (Fin.succAbove (2 : Fin 3) 0) = 0 := by decide
    rw [h1, h2, h3, h4, h5, h6]
    simp
  · intro h
    obtain ⟨c, hc⟩ := (ker0 _ intDx_ne _).1 h
    have h0 := hc (pt (0, 0))
    have h1 := hc (pt (1, 0))
    simp only [ofFun, atVertex_pt] at h0 h1
    rw [← h0] at h1
    norm_num at h1

end OMA.S_mo_199897_c2

theorem OMA.solution : type_of% @OMA.S_mo_199897_c2.main := @OMA.S_mo_199897_c2.mainP

import OMAStatements.S_mo_361513
import Mathlib

open OMA.S_mo_361513
open scoped Classical

theorem W43_plug_eq {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (k : Fin m) :
    plug e t s (e k) = s k := by
  have h : ∃ k', e k' = e k := ⟨k, rfl⟩
  simp only [plug, dif_pos h]
  congr 1
  exact e.injective h.choose_spec

theorem W43_plug_ne {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (j : Fin n)
    (hj : ¬ ∃ k, e k = j) : plug e t s j = t j := by
  simp only [plug, dif_neg hj]

theorem W43_plug_refl {n : ℕ} (t s : Box n) :
    plug (Function.Embedding.refl (Fin n)) t s = s := by
  funext j
  simpa using W43_plug_eq (Function.Embedding.refl (Fin n)) t s j

theorem W43_plug_self {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) :
    plug e t (fun i => t (e i)) = t := by
  funext j
  by_cases hj : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := hj
    exact W43_plug_eq e t _ k
  · exact W43_plug_ne e t _ j hj

theorem W43_plug_comp {l m n : ℕ} (e : Fin l ↪ Fin m) (a : Fin m ↪ Fin n) (t : Box n)
    (s : Box l) : plug a t (plug e (fun i => t (a i)) s) = plug (e.trans a) t s := by
  funext j
  by_cases hj : ∃ k, a k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [W43_plug_eq]
    by_cases hk : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := hk
      rw [W43_plug_eq]
      exact (W43_plug_eq (e.trans a) t s i).symm
    · have hnr : ¬ ∃ i, (e.trans a) i = a k := by
        rintro ⟨i, hi⟩
        exact hk ⟨i, a.injective hi⟩
      rw [W43_plug_ne e _ s k hk, W43_plug_ne (e.trans a) t s (a k) hnr]
  · have hnr : ¬ ∃ i, (e.trans a) i = j := by
      rintro ⟨i, hi⟩
      exact hj ⟨e i, hi⟩
    rw [W43_plug_ne a t _ j hj, W43_plug_ne (e.trans a) t s j hnr]

theorem W43_edge_plug {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (hs : edge s) :
    edge (plug e t s) := by
  obtain ⟨i, hi⟩ := hs
  exact ⟨e i, by rw [W43_plug_eq]; exact hi⟩

theorem W43_plug_cont₂ {m n : ℕ} (e : Fin m ↪ Fin n) :
    Continuous (fun p : Box n × Box m => plug e p.1 p.2) := by
  refine continuous_pi fun j => ?_
  by_cases hj : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := hj
    simp only [W43_plug_eq]
    exact (continuous_apply k).comp continuous_snd
  · simp only [show ∀ (t : Box n) (s : Box m), plug e t s j = t j from
      fun t s => W43_plug_ne e t s j hj]
    exact (continuous_apply j).comp continuous_fst

theorem W43_plug_cont {m n : ℕ} (e : Fin m ↪ Fin n) (t : Box n) : Continuous (plug e t) :=
  (W43_plug_cont₂ e).comp (continuous_const.prodMk continuous_id)

noncomputable def W43loop {Y : Type} [TopologicalSpace Y] (y : Y) {m n : ℕ}
    (e : Fin m ↪ Fin n) (x : Pair y n) : Loops y m :=
  ⟨⟨fun s => x.2.val (plug e x.1 s), x.2.val.continuous.comp (W43_plug_cont e x.1)⟩,
    fun t ht => x.2.2 _ (W43_edge_plug e x.1 t ht)⟩

noncomputable def W43pair {Y : Type} [TopologicalSpace Y] (y : Y) {m n : ℕ}
    (e : Fin m ↪ Fin n) (x : Pair y n) : Pair y m := (fun i => x.1 (e i), W43loop y e x)

theorem W43_wedge {Y : Type} [TopologicalSpace Y] (y : Y) {m n : ℕ} (e : Fin m ↪ Fin n)
    (x : Pair y n) (hx : wedge y x) : wedge y (W43pair y e x) := by
  rcases hx with hx | hx
  · obtain ⟨j, hj⟩ := hx
    by_cases hjr : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hjr
      exact Or.inl ⟨k, hj⟩
    · refine Or.inr fun s => ?_
      show x.2.val (plug e x.1 s) = y
      exact x.2.2 _ ⟨j, by rw [W43_plug_ne e x.1 s j hjr]; exact hj⟩
  · refine Or.inr fun s => ?_
    show x.2.val (plug e x.1 s) = y
    exact hx _

theorem W43_pair_cont {Y : Type} [TopologicalSpace Y] (y : Y) {m n : ℕ} (e : Fin m ↪ Fin n) :
    Continuous (W43pair y e) := by
  have h1 : Continuous (fun x : Pair y n => fun i => x.1 (e i)) :=
    continuous_pi fun i => (continuous_apply (e i)).comp continuous_fst
  have hF : Continuous (fun p : Pair y n × Box m => p.1.2.val (plug e p.1.1 p.2)) :=
    continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        ((W43_plug_cont₂ e).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  have h2 : Continuous (fun x : Pair y n => W43loop y e x) :=
    Continuous.subtype_mk (ContinuousMap.curry ⟨_, hF⟩).continuous
      (fun x t ht => x.2.2 _ (W43_edge_plug e x.1 t ht))
  exact h1.prodMk h2

noncomputable def W43map {Y : Type} [TopologicalSpace Y] (y : Y) {m n : ℕ}
    (e : Fin m ↪ Fin n) : C(Level y n, Level y m) :=
  ⟨Quot.lift (fun x => point y (W43pair y e x))
      (fun a b hab => Quot.sound ⟨W43_wedge y e a hab.1, W43_wedge y e b hab.2⟩),
    continuous_quot_lift _ (continuous_quot_mk.comp (W43_pair_cont y e))⟩

noncomputable def W43eval {Y : Type} [TopologicalSpace Y] (y : Y) {n : ℕ} : Level y n → Y :=
  Quot.lift (fun x : Pair y n => x.2.val x.1)
    (by
      rintro a b ⟨ha, hb⟩
      have h : ∀ c : Pair y n, wedge y c → c.2.val c.1 = y := by
        rintro c (hc | hc)
        · exact c.2.2 _ hc
        · exact hc _
      rw [h a ha, h b hb])

theorem W43_eval_cont {Y : Type} [TopologicalSpace Y] (y : Y) {n : ℕ} :
    Continuous (W43eval y (n := n)) :=
  continuous_quot_lift _
    (continuous_eval.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))

theorem OMA.solution : type_of% @OMA.S_mo_361513.main := by
  intro Y _ y
  refine ⟨fun m n e => W43map y e, ?_, ?_, ?_, ?_⟩
  · intro m n e x
    exact ⟨W43loop y e x, fun s => rfl, rfl⟩
  · intro n x
    induction x using Quot.ind with
    | _ z =>
      have hz : W43pair y (Function.Embedding.refl (Fin n)) z = z := by
        refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
        refine Subtype.ext (ContinuousMap.ext fun s => ?_)
        show z.2.val (plug (Function.Embedding.refl (Fin n)) z.1 s) = z.2.val s
        rw [W43_plug_refl]
      show point y (W43pair y (Function.Embedding.refl (Fin n)) z) = point y z
      rw [hz]
  · intro l m n e a x
    induction x using Quot.ind with
    | _ z =>
      have hz : W43pair y e (W43pair y a z) = W43pair y (e.trans a) z := by
        refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
        refine Subtype.ext (ContinuousMap.ext fun s => ?_)
        show z.2.val (plug a z.1 (plug e (fun i => z.1 (a i)) s))
          = z.2.val (plug (e.trans a) z.1 s)
        rw [W43_plug_comp]
      show point y (W43pair y e (W43pair y a z)) = point y (W43pair y (e.trans a) z)
      rw [hz]
  · refine ⟨⟨Quot.lift (fun pc => W43eval y pc.2.2) ?_, ?_⟩, fun p u x => rfl⟩
    · rintro A B hAB
      cases hAB with
      | face e he u v h₁ h₂ x =>
        induction x using Quot.ind with
        | _ z =>
          show z.2.val z.1 = z.2.val (plug e z.1 (fun i => z.1 (e i)))
          rw [W43_plug_self]
    · exact continuous_quot_lift _ (continuous_sigma fun p => (W43_eval_cont y).comp continuous_snd)

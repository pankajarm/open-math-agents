import OMAStatements.S_mo_514360
import Mathlib

namespace OMA_H_O
open OMA.S_mo_514360 Topology

variable {I G : Type} [Group G] {edge : I → I → G → Prop}

lemma walk_trans {i j k : I} {g h : G} (w : Walk edge i j g) (v : Walk edge j k h) :
    Walk edge i k (h * g) := by
  induction v with
  | empty => simpa using w
  | push p m ih => rw [mul_assoc]; exact Walk.push ih m

lemma walk_symm (hs : ∀ i j g, edge i j g → edge j i g⁻¹) {i j : I} {g : G}
    (w : Walk edge i j g) : Walk edge j i g⁻¹ := by
  induction w with
  | empty => simpa using Walk.empty (edge := edge) i
  | push p m ih =>
    have h1 := walk_trans (Walk.push (Walk.empty _) (hs _ _ _ m)) ih
    simpa using h1

lemma fits_walk {a : I → G} (ha : fits edge a) {i j : I} {g : G}
    (w : Walk edge i j g) : a j * g = a i := by
  induction w with
  | empty => simp
  | push p m ih => rw [← mul_assoc, ha _ _ _ m, ih]

lemma exists_frame (hs : ∀ i j g, edge i j g → edge j i g⁻¹) {base : I}
    (hc : ∀ i, ∃ g, Walk edge base i g) (h1 : ∀ g, Walk edge base base g → g = 1) :
    ∃ a : I → G, fits edge a := by
  choose w hw using hc
  refine ⟨fun i => (w i)⁻¹, fun i j g m => ?_⟩
  have h := h1 _ (walk_trans (Walk.push (hw i) m) (walk_symm hs (hw j)))
  show (w j)⁻¹ * g = (w i)⁻¹
  rw [← mul_assoc] at h
  exact eq_inv_of_mul_eq_one_left h

lemma const_base {f : I → G} {base : I} (hc : ∀ i, ∃ g, Walk edge base i g)
    (hf : ∀ i j g, edge i j g → f j = f i) (i : I) : f i = f base := by
  obtain ⟨g, w⟩ := hc i
  induction w with
  | empty => rfl
  | push p m ih => rw [hf _ _ _ m, ih]

lemma walk_ex (hs : ∀ i j g, edge i j g → edge j i g⁻¹) {base : I}
    (hc : ∀ i, ∃ g, Walk edge base i g) (i j : I) : ∃ g, Walk edge i j g := by
  obtain ⟨g, w⟩ := hc i
  obtain ⟨h, v⟩ := hc j
  exact ⟨_, walk_trans (walk_symm hs w) v⟩

end OMA_H_O

open OMA.S_mo_514360 OMA_H_O Topology in
theorem OMA.solution : type_of% @OMA.S_mo_514360.main := by
  intro I G P U Z X _ _ _ _ _ _ _ _ _ _ q label chart edge base b hq hl hch hs hc hglue hqp hlp hcp
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨a, ha⟩ := exists_frame hs hc h1
    have key : ∀ (p : P) i, a (p • i) * b p i * (a i)⁻¹
        = a (p • base) * b p base * (a base)⁻¹ := by
      intro p i
      refine const_base (f := fun i => a (p • i) * b p i * (a i)⁻¹) hc ?_ i
      intro i j g m
      obtain ⟨h, w⟩ := walk_ex hs hc (p • i) (p • j)
      have e1 := h3 p i j g m h w
      have e2 := fits_walk ha w
      have e3 := ha i j g m
      show a (p • j) * b p j * (a j)⁻¹ = a (p • i) * b p i * (a i)⁻¹
      rw [← e2, ← e3, mul_assoc (a (p • j)) h, e1]
      group
    have key' : ∀ (p : P) i, a (p • i) * b p i
        = (a (p • base) * b p base * (a base)⁻¹) * a i := by
      intro p i
      rw [← key p i]; group
    let ρ : P →* G := MonoidHom.mk' (fun p => a (p • base) * b p base * (a base)⁻¹) (by
      intro p r
      show a ((p * r) • base) * b (p * r) base * (a base)⁻¹ = _
      rw [h2, mul_smul, ← mul_assoc, key' p (r • base)]
      group)
    have hρ : ∀ (p : P) i, a (p • i) * b p i = ρ p * a i := key'
    let D : Z → X := fun z => a (label (hq.surjective z).choose) • chart (hq.surjective z).choose
    have hD : ∀ u, D (q u) = a (label u) • chart u := by
      intro u
      obtain ⟨g, w, e⟩ := hglue u _ (hq.surjective (q u)).choose_spec.symm
      show a (label (hq.surjective (q u)).choose) • chart (hq.surjective (q u)).choose = _
      rw [e, smul_smul, fits_walk ha w]
    refine ⟨a, ρ, D, ha, hρ, ?_, hD, ?_, ?_, ?_⟩
    · rw [hq.continuous_iff, continuous_iff_continuousAt]
      intro u
      have h : Continuous fun v => a (label u) • chart v :=
        (isometry_smul X (a (label u))).continuous.comp hch
      refine h.continuousAt.congr ?_
      filter_upwards [(IsLocallyConstant.iff_eventually_eq label).1 hl u] with v hv
      show _ = D (q v)
      rw [hD, hv]
    · intro p z
      obtain ⟨u, rfl⟩ := hq.surjective z
      rw [← hqp, hD, hD, hlp, hcp, smul_smul, smul_smul, hρ]
    · intro u v e
      rw [hD, hD, e, dist_smul]
    · intro a' ha'
      refine ⟨a' base * (a base)⁻¹, ?_, ?_⟩
      · intro i
        obtain ⟨g, w⟩ := hc i
        rw [← fits_walk ha w, ← fits_walk ha' w]
        group
      · intro c hcc
        rw [hcc base]; group
  · rintro ⟨a, ρ, D, ha, hρ, -⟩
    refine ⟨?_, ?_, ?_⟩
    · intro g w
      exact mul_eq_left.1 (fits_walk ha w)
    · intro p r i
      apply mul_left_cancel (a := a ((p * r) • i))
      rw [hρ, mul_smul, ← mul_assoc, hρ p (r • i), mul_assoc, hρ r i, map_mul, mul_assoc]
    · intro p i j g m h w
      apply mul_left_cancel (a := a (p • j))
      rw [← mul_assoc, fits_walk ha w, hρ, ← mul_assoc, hρ, mul_assoc, ha i j g m]

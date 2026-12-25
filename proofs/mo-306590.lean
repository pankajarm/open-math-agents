import OMAStatements.S_mo_306590
import Mathlib
namespace OMA_H_S
open OMA.S_mo_306590

theorem rs {P : Type} [PartialOrder P] (Dn : Set (Set P)) (hc : Dn.Countable) (r : P) :
    ∃ G, IsGeneric Dn G ∧ r ∈ G := by
  classical
  obtain ⟨f, hf⟩ := (hc.insert Set.univ).exists_eq_range (Set.insert_nonempty _ _)
  let step : ℕ → P → P := fun n a => if h : ∃ q ≤ a, q ∈ f n then h.choose else a
  let s : ℕ → P := fun n => Nat.rec r step n
  have hstep : ∀ n a, step n a ≤ a := by
    intro n a
    by_cases h : ∃ q ≤ a, q ∈ f n
    · simp only [step, dif_pos h]
      exact h.choose_spec.1
    · simp only [step, dif_neg h]
      exact le_rfl
  have hanti : Antitone s := antitone_nat_of_succ_le (fun n => hstep n (s n))
  refine ⟨{q | ∃ n, s n ≤ q}, ⟨⟨r, 0, le_rfl⟩, ?_, ?_, ?_⟩, 0, le_rfl⟩
  · rintro p ⟨n, hn⟩ q hq
    exact ⟨n, hn.trans hq⟩
  · rintro p ⟨n, hn⟩ q ⟨m, hm⟩
    exact ⟨s (max n m), ⟨max n m, le_rfl⟩, (hanti (le_max_left _ _)).trans hn,
      (hanti (le_max_right _ _)).trans hm⟩
  · intro D hD hd
    have : D ∈ Set.range f := hf ▸ Set.mem_insert_of_mem _ hD
    obtain ⟨n, rfl⟩ := this
    have h : ∃ q ≤ s n, q ∈ f n := hd (s n)
    refine ⟨s (n+1), ⟨n+1, le_rfl⟩, ?_⟩
    change step n (s n) ∈ f n
    simp only [step, dif_pos h]
    exact h.choose_spec.2

theorem same {P : Type} [PartialOrder P] (Dn : Set (Set P)) (Au : Set (P ≃o P)) (Sn : Set (Set P → Prop))
    (hc : Dn.Countable) (S : Semantics Dn Au Sn) (hh : Homogeneous Au)
    (G H : Set P) (hG : IsGeneric Dn G) (hH : IsGeneric Dn H) (φ) (hφ : φ ∈ Sn) : φ G ↔ φ H := by
  have key : ∀ φ ∈ Sn, ∀ G H, IsGeneric Dn G → IsGeneric Dn H → φ G → φ H := by
    intro φ hφ G H hG hH h
    by_contra hn
    obtain ⟨p, hp, hpf⟩ := S.truth φ hφ G hG h
    obtain ⟨q, hq, hqf⟩ := S.truth _ (S.neg φ hφ) H hH hn
    obtain ⟨e, he, r, h1, h2⟩ := hh p q
    obtain ⟨L, hL, hrL⟩ := rs Dn hc (e.symm r)
    have hpL : p ∈ L := hL.up _ hrL p (by
      have := e.symm.monotone h1
      simpa using this)
    have himg : IsGeneric Dn (e '' L) := by
      refine ⟨hL.nonempty.image _, ?_, ?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩ b hb
        refine ⟨e.symm b, hL.up a ha _ ?_, by simp⟩
        have := e.symm.monotone hb
        simpa using this
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        obtain ⟨c, hc', h1, h2⟩ := hL.dir a ha b hb
        exact ⟨e c, ⟨c, hc', rfl⟩, e.monotone h1, e.monotone h2⟩
      · intro D hD hd
        obtain ⟨a, ha, haD⟩ := hL.meets _ (S.pres e he D hD) (fun a => by
          obtain ⟨b, hb, hbD⟩ := hd (e a)
          refine ⟨e.symm b, ?_, by simpa using hbD⟩
          have := e.symm.monotone hb
          simpa using this)
        exact ⟨e a, ⟨a, ha, rfl⟩, haD⟩
    have hr : r ∈ e '' L := ⟨_, hrL, by simp⟩
    exact hqf _ himg (himg.up r hr q h2) ((S.inv φ hφ e he L hL).2 (hpf L hL hpL))
  exact ⟨key φ hφ G H hG hH, key φ hφ H G hH hG⟩

def fl (z : ℕ → Bool) (l : List Bool) : List Bool := l.mapIdx fun i b => b ^^ z i

theorem fl_fl (z) (l : List Bool) : fl z (fl z l) = l := by
  apply List.ext_getElem
  · simp [fl]
  · intro i h1 h2
    simp [fl]

theorem fl_pre (z) {a b : List Bool} (h : a <+: b) : fl z a <+: fl z b := by
  obtain ⟨c, rfl⟩ := h
  unfold fl
  rw [List.mapIdx_append]
  exact List.prefix_append _ _

theorem fl_map (z x : ℕ → Bool) (n : ℕ) :
    fl z ((List.range n).map x) = (List.range n).map fun i => x i ^^ z i := by
  apply List.ext_getElem
  · simp [fl]
  · intro i h1 h2
    simp [fl]

def auto (z : ℕ → Bool) : Coh ≃o Coh where
  toFun := fl z
  invFun := fl z
  left_inv := fl_fl z
  right_inv := fl_fl z
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      have key : ∀ u v : List Bool, fl z u <+: fl z v → u <+: v := by
        intro u v h
        have := fl_pre z h
        rwa [fl_fl, fl_fl] at this
      exact key b a h
    · intro h
      exact fl_pre z (a := b) (b := a) h

theorem hom : Homogeneous Flips := by
  classical
  intro p q
  let P : List Bool := p
  let Q : List Bool := q
  let s : Finset ℕ := (Finset.range P.length).filter fun i => i < Q.length ∧ P[i]? ≠ Q[i]?
  let z : ℕ → Bool := fun i => decide (i ∈ s)
  have he : auto z ∈ Flips := by
    refine ⟨s, fun x n => ?_⟩
    change fl z _ = _
    rw [fl_map]
    apply List.map_congr_left
    intro i _
    by_cases h : i ∈ s <;> simp [z, h]
  refine ⟨auto z, he, ?_⟩
  have hlen : (fl z P).length = P.length := by simp [fl]
  have ag : ∀ i (h1 : i < (fl z P).length) (h2 : i < Q.length), (fl z P)[i] = Q[i] := by
    intro i h1 h2
    have h3 : i < P.length := hlen ▸ h1
    have : z i = (P[i] ^^ Q[i]) := by
      have hm : i ∈ s ↔ P[i] ≠ Q[i] := by
        simp [s, h2, h3]
      simp only [z, hm]
      cases P[i] <;> cases Q[i] <;> rfl
    simp only [fl, List.getElem_mapIdx, this]
    cases P[i] <;> cases Q[i] <;> rfl
  have cmp : ∀ a b : List Bool, a.length ≤ b.length →
      (∀ i (h1 : i < a.length) (h2 : i < b.length), a[i] = b[i]) → a <+: b := by
    intro a b hl h
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      rw [List.getElem_take]
      exact h i h1 (by omega)
  rcases le_total (fl z P).length Q.length with h | h
  · exact ⟨q, cmp _ _ h ag, le_rfl⟩
  · refine ⟨auto z p, le_rfl, ?_⟩
    exact cmp Q (fl z P) h (fun i h1 h2 => (ag i h2 h1).symm)

theorem pre_map (x : ℕ → Bool) (p : List Bool) (n : ℕ) (h : p <+: (List.range n).map x) :
    p = (List.range p.length).map x := by
  have hl := h.length_le
  simp at hl
  conv_lhs => rw [List.prefix_iff_eq_take.1 h]
  rw [← List.map_take, List.take_range, min_eq_left hl]

theorem gen (Dn : Set (Set Coh)) (x : ℕ → Bool)
    (h : ∀ D ∈ Dn, (∀ p, ∃ q ≤ p, q ∈ D) → ∃ p ∈ initial x, p ∈ D) : IsGeneric Dn (initial x) := by
  refine ⟨⟨(List.range 0).map x, 0, rfl⟩, ?_, ?_, h⟩
  · rintro p ⟨n, rfl⟩ q hq
    exact ⟨_, pre_map x q n hq⟩
  · rintro p ⟨n, rfl⟩ q ⟨m, rfl⟩
    have mono : ∀ a b, a ≤ b → (List.range a).map x <+: (List.range b).map x := by
      intro a b hab
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [List.range_add, List.map_append]
      exact List.prefix_append _ _
    refine ⟨(List.range (max n m)).map x, ⟨_, rfl⟩, mono _ _ (le_max_left _ _), mono _ _ (le_max_right _ _)⟩

theorem two (Dn : Set (Set Coh)) (hc : Dn.Countable) (z : ℕ → Bool) : ∃ x : ℕ → Bool,
    IsGeneric Dn (initial x) ∧ IsGeneric Dn (initial fun n => x n ^^ z n) := by
  classical
  obtain ⟨f, hf⟩ := (hc.insert Set.univ).exists_eq_range (Set.insert_nonempty _ _)
  let ext : ℕ → List Bool → List Bool := fun n a =>
    if h : ∃ q : List Bool, a <+: q ∧ (show Coh from q) ∈ f n then h.choose else a
  have hext : ∀ n a, a <+: ext n a := by
    intro n a
    by_cases h : ∃ q : List Bool, a <+: q ∧ (show Coh from q) ∈ f n
    · simp only [ext, dif_pos h]
      exact h.choose_spec.1
    · simp only [ext, dif_neg h]
      exact List.prefix_refl _
  let step : ℕ → List Bool → List Bool := fun n a => fl z (ext n (fl z (ext n a))) ++ [false]
  let s : ℕ → List Bool := fun n => Nat.rec [] step n
  have h1 : ∀ n a, ext n a <+: fl z (ext n (fl z (ext n a))) := by
    intro n a
    have := fl_pre z (hext n (fl z (ext n a)))
    rwa [fl_fl] at this
  have hs : ∀ n, s n <+: s (n+1) := fun n =>
    ((hext n (s n)).trans (h1 n (s n))).trans (List.prefix_append _ _)
  have hmono : ∀ a b, a ≤ b → s a <+: s b := by
    intro a b hab
    induction hab with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (hs _)
  have hlen : ∀ n, n ≤ (s n).length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := ((hext n (s n)).trans (h1 n (s n))).length_le
      change n + 1 ≤ (fl z (ext n (fl z (ext n (s n)))) ++ [false]).length
      rw [List.length_append, List.length_singleton]
      omega
  let x : ℕ → Bool := fun n => (s (n+1)).getD n false
  have hx : ∀ k, s k = (List.range (s k).length).map x := by
    intro k
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      rw [List.getElem_map, List.getElem_range]
      have hi1 : i < (s (i+1)).length := hlen (i+1)
      change _ = (s (i+1)).getD i false
      rw [List.getD_eq_getElem _ _ hi1]
      rcases le_total k (i+1) with h | h
      · exact (hmono _ _ h).getElem hi
      · exact ((hmono _ _ h).getElem hi1).symm
  have dense : ∀ D ∈ Dn, (∀ p, ∃ q ≤ p, q ∈ D) → ∃ n, f n = D ∧
      ∀ a : List Bool, (show Coh from ext n a) ∈ f n := by
    intro D hD hd
    have : D ∈ Set.range f := hf ▸ Set.mem_insert_of_mem _ hD
    obtain ⟨n, rfl⟩ := this
    refine ⟨n, rfl, fun a => ?_⟩
    have h : ∃ q : List Bool, a <+: q ∧ (show Coh from q) ∈ f n := hd a
    simp only [ext, dif_pos h]
    exact h.choose_spec.2
  refine ⟨x, gen _ _ ?_, gen _ _ ?_⟩
  · intro D hD hd
    obtain ⟨n, rfl, hn⟩ := dense D hD hd
    have h : ext n (s n) <+: s (n+1) := (h1 n (s n)).trans (List.prefix_append _ _)
    rw [hx (n+1)] at h
    exact ⟨ext n (s n), ⟨_, pre_map x _ _ h⟩, hn _⟩
  · intro D hD hd
    obtain ⟨n, rfl, hn⟩ := dense D hD hd
    have h : ext n (fl z (ext n (s n))) <+: fl z (s (n+1)) := by
      have := fl_pre z (List.prefix_append (fl z (ext n (fl z (ext n (s n))))) [false])
      rwa [fl_fl] at this
    rw [hx (n+1), fl_map] at h
    exact ⟨ext n (fl z (ext n (s n))), ⟨_, pre_map _ _ _ h⟩, hn _⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_306590.main := by
  classical
  refine ⟨fun P _ Dn Au Sn hc S hh G H hG hH φ hφ => OMA_H_S.same Dn Au Sn hc S hh G H hG hH φ hφ,
    ?_, ⟨OMA_H_S.hom, ?_⟩, ?_⟩
  · intro W _ Th h M N
    obtain ⟨P, i, Dn, Au, Sn, w, G, H, hc, S, hh, hT, hG, hH, hM, hN⟩ := h M N
    exact ⟨w G, hM, w H, hN, fun φ hφ => OMA_H_S.same Dn Au Sn hc S hh G H hG hH _ (hT φ hφ)⟩
  · intro Dn Sn hc S z
    obtain ⟨x, hx, hy⟩ := OMA_H_S.two Dn hc z
    refine ⟨x, fun n => x n ^^ z n, hx, hy, fun n => ?_, fun φ hφ =>
      OMA_H_S.same Dn _ Sn hc S OMA_H_S.hom _ _ hx hy φ hφ⟩
    change (x n ^^ (x n ^^ z n)) = z n
    cases x n <;> cases z n <;> rfl
  · intro W _ Th ht hneg hand M N
    constructor
    · rintro h ⟨φ, hφ, h1, h2⟩
      obtain ⟨M', hM, N', hN, hag⟩ := h {φ} (Set.finite_singleton _) (by simpa using hφ)
      exact h2 N' hN ((hag φ rfl).1 (h1 M' hM))
    · intro h F hF hsub
      by_contra hcon
      apply h
      have conj : ∀ F : Set (W → Prop), F.Finite → ∀ g : (W → Prop) → (W → Prop),
          (∀ ψ ∈ F, g ψ ∈ Th) → (fun v => ∀ ψ ∈ F, g ψ v) ∈ Th := by
        intro F hF g
        induction F, hF using Set.Finite.induction_on with
        | empty =>
          intro _
          simpa using ht
        | @insert a s _ _ ih =>
          intro hg
          have := hand _ (hg a (Set.mem_insert _ _)) _
            (ih (fun ψ hψ => hg ψ (Set.mem_insert_of_mem _ hψ)))
          simpa only [Set.forall_mem_insert] using this
      let χ : W → (W → Prop) := fun w v => ∀ ψ ∈ F, (ψ v ↔ ψ w)
      have hχ : ∀ w, χ w ∈ Th := by
        intro w
        refine conj F hF (fun ψ v => ψ v ↔ ψ w) (fun ψ hψ => ?_)
        by_cases hw : ψ w
        · simpa [hw] using hsub hψ
        · simpa [hw] using hneg _ (hsub hψ)
      let C : Set (W → Prop) := χ '' {w | M ≤ w}
      have hC : C.Finite := by
        have : C ⊆ (fun (T : Set (W → Prop)) (v : W) => ∀ ψ ∈ F, (ψ v ↔ ψ ∈ T)) '' F.powerset := by
          rintro _ ⟨w, _, rfl⟩
          refine ⟨{ψ | ψ ∈ F ∧ ψ w}, fun ψ h => h.1, ?_⟩
          funext v
          exact propext (forall₂_congr fun ψ hψ => by simp [hψ])
        exact (hF.powerset.image _).subset this
      have hn := conj C hC (fun c v => ¬ c v) (by
        rintro _ ⟨w, _, rfl⟩
        exact hneg _ (hχ w))
      refine ⟨_, hneg _ hn, fun M' hM h' => ?_, fun N' hN h' => ?_⟩
      · exact h' (χ M') ⟨M', hM, rfl⟩ (fun ψ _ => Iff.rfl)
      · apply h'
        rintro _ ⟨M', hM, rfl⟩ hc
        exact hcon ⟨M', hM, N', hN, fun ψ hψ => (hc ψ hψ).symm⟩

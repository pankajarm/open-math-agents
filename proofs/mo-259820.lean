import OMAStatements.S_mo_259820
import Mathlib

namespace OMA_H_S
open OMA.S_mo_259820

abbrev N := List Bool × (List Bool → Prop)

def JD (T : Set (List Bool)) (L : ℕ → ℕ) (E : Set N) : Prop :=
  ∀ U : Finset N, (∀ u ∈ U, u.1 ∈ T ∧ ∃ e ∈ E, e.1 <+: u.1 ∧ e.2 = u.2) →
    ∀ M : ℕ, ∃ k, M ≤ k ∧ ∀ u ∈ U, ∃ x ∈ T, u.1 <+: x ∧ x.length = L k ∧ u.2 x

lemma JD_mono {T L} {E E' : Set N} (h : JD T L E)
    (h' : ∀ e' ∈ E', ∃ e ∈ E, e.1 <+: e'.1 ∧ e.2 = e'.2) : JD T L E' := by
  intro U hU M
  apply h U _ M
  intro u hu
  obtain ⟨h1, e', he', h2, h3⟩ := hU u hu
  obtain ⟨e, he, h4, h5⟩ := h' e' he'
  exact ⟨h1, e, he, h4.trans h2, h5.trans h3⟩

lemma long {T : Set (List Bool)} (hT : IsPerfect T) {t : List Bool} (ht : t ∈ T) (n : ℕ)
    (hn : t.length ≤ n) : ∃ x ∈ T, t <+: x ∧ x.length = n := by
  have key : ∀ m : ℕ, ∃ x ∈ T, t <+: x ∧ m ≤ x.length := by
    intro m
    induction m with
    | zero => exact ⟨t, ht, List.prefix_refl _, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨x, hx, h1, h2⟩ := ih
      obtain ⟨s, -, h3, h4, -⟩ := hT.2.2 x hx
      refine ⟨s ++ [false], h4, h1.trans (h3.trans (List.prefix_append _ _)), ?_⟩
      have := h3.length_le
      simp only [List.length_append, List.length_singleton]
      omega
  obtain ⟨x, hx, h1, h2⟩ := key n
  refine ⟨x.take n, hT.1 (List.take_prefix _ _) hx, ?_, List.length_take_of_le h2⟩
  exact List.prefix_of_prefix_length_le h1 (List.take_prefix _ _)
    (by rw [List.length_take_of_le h2]; exact hn)

lemma refine1 {T : Set (List Bool)} {L : ℕ → ℕ} (h : List Bool → Bool) (w : List Bool)
    (P : List Bool → Prop) (E : Set N) (hw : w ∈ T) (hJ : JD T L (insert (w, P) E)) :
    ∃ (d : Bool) (s : List Bool), s ∈ T ∧ w <+: s ∧
      JD T L (insert (s, fun x => P x ∧ h x = d) E) := by
  classical
  by_contra hc
  have bad : ∀ (d : Bool) (s : List Bool), s ∈ T → w <+: s →
      ∃ U : Finset N, (∀ u ∈ U, u.1 ∈ T ∧
          ∃ e ∈ insert ((s, fun x => P x ∧ h x = d) : N) E, e.1 <+: u.1 ∧ e.2 = u.2) ∧
        ∃ M : ℕ, ∀ k, M ≤ k → ∃ u ∈ U, ¬ ∃ x ∈ T, u.1 <+: x ∧ x.length = L k ∧ u.2 x := by
    intro d s hs hws
    by_contra hb
    apply hc
    refine ⟨d, s, hs, hws, ?_⟩
    intro U hU M
    by_contra hk
    apply hb
    refine ⟨U, hU, M, fun k hMk => ?_⟩
    by_contra hu
    apply hk
    refine ⟨k, hMk, fun u huU => ?_⟩
    by_contra hx
    exact hu ⟨u, huU, hx⟩
  obtain ⟨U1, hU1, M1, hM1⟩ := bad true w hw (List.prefix_refl _)
  let InE : N → Prop := fun u => ∃ e ∈ E, e.1 <+: u.1 ∧ e.2 = u.2
  have sec : ∀ v : N, ∃ (U : Finset N) (M : ℕ), v ∈ U1 → ¬ InE v →
      (∀ u ∈ U, u.1 ∈ T ∧
          ∃ e ∈ insert ((v.1, fun x => P x ∧ h x = false) : N) E, e.1 <+: u.1 ∧ e.2 = u.2) ∧
        (∀ k, M ≤ k → ∃ u ∈ U, ¬ ∃ x ∈ T, u.1 <+: x ∧ x.length = L k ∧ u.2 x) := by
    intro v
    by_cases hv : v ∈ U1 ∧ ¬ InE v
    · obtain ⟨h1, e, he, h2, h3⟩ := hU1 v hv.1
      rcases Set.mem_insert_iff.1 he with rfl | he
      · obtain ⟨U, hU, M, hM⟩ := bad false v.1 h1 h2
        exact ⟨U, M, fun _ _ => ⟨hU, hM⟩⟩
      · exact absurd ⟨e, he, h2, h3⟩ hv.2
    · exact ⟨∅, 0, fun a b => absurd ⟨a, b⟩ hv⟩
  choose V MV hV using sec
  let fix : N → N := fun u => if InE u then u else (u.1, P)
  let A := U1.filter (fun v => ¬ InE v)
  let W : Finset N := U1.filter InE ∪ A.biUnion (fun v => (V v).image fix)
  have hW : ∀ u ∈ W, u.1 ∈ T ∧ ∃ e ∈ insert ((w, P) : N) E, e.1 <+: u.1 ∧ e.2 = u.2 := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · obtain ⟨hu1, e, he, h2⟩ := Finset.mem_filter.1 hu
      exact ⟨(hU1 u hu1).1, e, Set.mem_insert_of_mem _ he, h2⟩
    · obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.1 hu
      obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
      have hz' := (hV v hv1 hv2).1 z hz
      by_cases hi : InE z
      · obtain ⟨e, he, h2⟩ := hi
        have : fix z = z := if_pos ⟨e, he, h2⟩
        rw [this]
        exact ⟨hz'.1, e, Set.mem_insert_of_mem _ he, h2⟩
      · have : fix z = (z.1, P) := if_neg hi
        rw [this]
        refine ⟨hz'.1, (w, P), Set.mem_insert _ _, ?_, rfl⟩
        obtain ⟨-, e, he, h2, h3⟩ := hz'
        rcases Set.mem_insert_iff.1 he with rfl | he
        · obtain ⟨-, e, he, h4, h5⟩ := hU1 v hv1
          rcases Set.mem_insert_iff.1 he with rfl | he
          · exact h4.trans h2
          · exact absurd ⟨e, he, h4, h5⟩ hv2
        · exact absurd ⟨e, he, h2, h3⟩ hi
  obtain ⟨k, hk, hx⟩ := hJ W hW (M1 + A.sup MV)
  obtain ⟨v, hv, hnv⟩ := hM1 k (by omega)
  have hvE : ¬ InE v := fun hi => hnv (hx v (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv, hi⟩)))
  have hvA : v ∈ A := Finset.mem_filter.2 ⟨hv, hvE⟩
  have hle : MV v ≤ A.sup MV := Finset.le_sup hvA
  obtain ⟨z, hz, hnz⟩ := (hV v hv hvE).2 k (by omega)
  have hzW : fix z ∈ W := Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨v, hvA, Finset.mem_image_of_mem _ hz⟩)
  by_cases hi : InE z
  · have : fix z = z := if_pos hi
    rw [this] at hzW
    exact hnz (hx z hzW)
  · have : fix z = (z.1, P) := if_neg hi
    rw [this] at hzW
    obtain ⟨x, hxT, h1, h2, h3⟩ := hx _ hzW
    obtain ⟨-, e, he, h4, h5⟩ := (hV v hv hvE).1 z hz
    rcases Set.mem_insert_iff.1 he with rfl | he
    swap
    · exact hi ⟨e, he, h4, h5⟩
    obtain ⟨-, e', he', h6, h7⟩ := hU1 v hv
    rcases Set.mem_insert_iff.1 he' with rfl | he'
    swap
    · exact hvE ⟨e', he', h6, h7⟩
    cases hh : h x
    · apply hnz
      refine ⟨x, hxT, h1, h2, ?_⟩
      rw [← h5]
      exact ⟨h3, hh⟩
    · apply hnv
      refine ⟨x, hxT, (show v.1 <+: z.1 from h4).trans h1, h2, ?_⟩
      rw [← h7]
      exact ⟨h3, hh⟩

lemma refineAll {T : Set (List Bool)} {L : ℕ → ℕ} (h : List Bool → Bool) [DecidableEq N]
    (G : Finset N) : (∀ g ∈ G, g.1 ∈ T) → ∀ R : Set N, JD T L (↑G ∪ R) →
    ∃ φ : N → N, (∀ g ∈ G, ∃ d : Bool, (φ g).2 = (fun x => g.2 x ∧ h x = d) ∧
      g.1 <+: (φ g).1 ∧ (φ g).1 ∈ T) ∧ JD T L (φ '' ↑G ∪ R) := by
  induction G using Finset.induction with
  | empty =>
    intro _ R hJ
    exact ⟨id, by simp, by simpa using hJ⟩
  | insert g G hg ih =>
    intro hT R hJ
    rw [Finset.coe_insert, Set.insert_union] at hJ
    obtain ⟨d, s, hs, hgs, hJ'⟩ := refine1 h g.1 g.2 (↑G ∪ R)
      (hT g (Finset.mem_insert_self _ _)) hJ
    rw [← Set.union_insert] at hJ'
    obtain ⟨φ, h1, h2⟩ := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx)) _ hJ'
    refine ⟨Function.update φ g (s, fun x => g.2 x ∧ h x = d), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [Function.update_self]
        exact ⟨d, rfl, hgs, hs⟩
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hx hg)]
        exact h1 x hx
    · have : Function.update φ g (s, fun x => g.2 x ∧ h x = d) '' ↑(insert g G)
          = insert (s, fun x => g.2 x ∧ h x = d) (φ '' ↑G) := by
        rw [Finset.coe_insert, Set.image_insert_eq, Function.update_self]
        congr 1
        apply Set.image_congr
        intro x hx
        exact Function.update_of_ne (ne_of_mem_of_not_mem (Finset.mem_coe.1 hx) hg) _ _
      rw [this, Set.insert_union, ← Set.union_insert]
      exact h2

structure St (T : Set (List Bool)) (L : ℕ → ℕ) where
  F : Finset N
  k : ℕ
  ne : F.Nonempty
  ok : ∀ g ∈ F, g.1 ∈ T ∧ g.1.length = L k ∧ g.2 g.1
  jd : JD T L ↑F

def Step {T L} (h : List Bool → Bool) (S S' : St T L) : Prop :=
  S.k < S'.k ∧
  (∀ g' ∈ S'.F, ∃ g ∈ S.F, g.1 <+: g'.1 ∧ (∀ x, g'.2 x → g.2 x) ∧
    ∃ d : Bool, ∀ x, g'.2 x → h x = d) ∧
  (∀ g ∈ S.F, ∃ s, g.1 <+: s ∧ ∀ b : Bool, ∃ g' ∈ S'.F, s ++ [b] <+: g'.1)

lemma level {T L} (G : Finset N) (hG : ∀ g ∈ G, g.1 ∈ T) (hne : G.Nonempty)
    (hJ : JD T L ↑G) (M : ℕ) :
    ∃ S : St T L, M ≤ S.k ∧ (∀ g' ∈ S.F, ∃ g ∈ G, g.1 <+: g'.1 ∧ g.2 = g'.2) ∧
      (∀ g ∈ G, ∃ g' ∈ S.F, g.1 <+: g'.1) := by
  classical
  obtain ⟨k, hk, hx⟩ := hJ G (fun u hu => ⟨hG u hu, u, hu, List.prefix_refl _, rfl⟩) M
  have : ∀ g : N, ∃ x : List Bool, g ∈ G → x ∈ T ∧ g.1 <+: x ∧ x.length = L k ∧ g.2 x := by
    intro g
    by_cases hg : g ∈ G
    · obtain ⟨x, h⟩ := hx g hg
      exact ⟨x, fun _ => h⟩
    · exact ⟨[], fun h => absurd h hg⟩
  choose X hX using this
  have back : ∀ g' ∈ G.image (fun g => ((X g, g.2) : N)), ∃ g ∈ G, g.1 <+: g'.1 ∧ g.2 = g'.2 := by
    intro g' hg'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    exact ⟨g, hg, (hX g hg).2.1, rfl⟩
  refine ⟨⟨G.image (fun g => (X g, g.2)), k, hne.image _, ?_, ?_⟩, hk, back, ?_⟩
  · intro g' hg'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    exact ⟨(hX g hg).1, (hX g hg).2.2.1, (hX g hg).2.2.2⟩
  · exact JD_mono hJ back
  · intro g hg
    exact ⟨_, Finset.mem_image_of_mem _ hg, (hX g hg).2.1⟩

lemma step {T L} (hT : IsPerfect T) (h : List Bool → Bool) (S : St T L) :
    ∃ S' : St T L, Step h S S' := by
  classical
  have sp : ∀ g : N, ∃ s : List Bool, g ∈ S.F → g.1 <+: s ∧ ∀ b : Bool, s ++ [b] ∈ T := by
    intro g
    by_cases hg : g ∈ S.F
    · obtain ⟨s, -, h1, h2, h3⟩ := hT.2.2 g.1 (S.ok g hg).1
      exact ⟨s, fun _ => ⟨h1, fun b => by cases b <;> assumption⟩⟩
    · exact ⟨[], fun h => absurd h hg⟩
  choose sp hsp using sp
  let G : Finset N := S.F.biUnion (fun g => Finset.univ.image (fun b : Bool => (sp g ++ [b], g.2)))
  have mem : ∀ e ∈ G, ∃ g ∈ S.F, ∃ b : Bool, e = (sp g ++ [b], g.2) := by
    intro e he
    obtain ⟨g, hg, he⟩ := Finset.mem_biUnion.1 he
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 he
    exact ⟨g, hg, b, rfl⟩
  have mem' : ∀ g ∈ S.F, ∀ b : Bool, ((sp g ++ [b], g.2) : N) ∈ G := fun g hg b =>
    Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
  have hGT : ∀ e ∈ G, e.1 ∈ T := by
    intro e he
    obtain ⟨g, hg, b, rfl⟩ := mem e he
    exact (hsp g hg).2 b
  have hJG : JD T L (↑G ∪ ∅) := by
    rw [Set.union_empty]
    apply JD_mono S.jd
    intro e he
    obtain ⟨g, hg, b, rfl⟩ := mem e he
    exact ⟨g, hg, (hsp g hg).1.trans (List.prefix_append _ _), rfl⟩
  obtain ⟨φ, h1, h2⟩ := refineAll h G hGT ∅ hJG
  rw [Set.union_empty, ← Finset.coe_image] at h2
  have hne : (G.image φ).Nonempty := by
    obtain ⟨g, hg⟩ := S.ne
    exact Finset.Nonempty.image ⟨_, mem' g hg false⟩ _
  obtain ⟨S', hk, back, fwd⟩ := level (G.image φ) (fun x hx => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨_, _, _, h⟩ := h1 e he
    exact h) hne h2 (S.k + 1)
  refine ⟨S', hk, ?_, ?_⟩
  · intro g' hg'
    obtain ⟨p, hp, q1, q2⟩ := back g' hg'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨d, r1, r2, -⟩ := h1 e he
    obtain ⟨g, hg, b, rfl⟩ := mem e he
    rw [r1] at q2
    refine ⟨g, hg, (hsp g hg).1.trans ((List.prefix_append _ _).trans (r2.trans q1)), ?_, d, ?_⟩
    · intro x hx
      rw [← q2] at hx
      exact hx.1
    · intro x hx
      rw [← q2] at hx
      exact hx.2
  · intro g hg
    refine ⟨sp g, (hsp g hg).1, fun b => ?_⟩
    have he := mem' g hg b
    obtain ⟨_, _, r2, -⟩ := h1 _ he
    obtain ⟨g', hg', q⟩ := fwd _ (Finset.mem_image_of_mem φ he)
    exact ⟨g', hg', r2.trans q⟩

lemma fusion {T L} (hT : IsPerfect T) (hL : StrictMono L) (f : ℕ → List Bool → Bool)
    (s0 : List Bool) (P0 : List Bool → Prop) (hs0 : s0 ∈ T) (hJ : JD T L {(s0, P0)}) :
    ∃ (T' : Set (List Bool)) (σ : ℕ → ℕ), T' ⊆ T ∧ IsPerfect T' ∧ StrictMono σ ∧
      (∀ t ∈ T', t.length ∈ Set.range (L ∘ σ) → P0 t) ∧
      ∀ i : ℕ, ∃ n_i ∈ Set.range (L ∘ σ),
        ∀ t ∈ T', t.length ∈ Set.range (L ∘ σ) → n_i < t.length → f i t = f i (t.take n_i) := by
  classical
  obtain ⟨S0, -, back0, -⟩ := level (T := T) (L := L) {(s0, P0)} (by simpa using hs0)
    (Finset.singleton_nonempty _) (by simpa using hJ) 0
  choose nx hnx using fun (n : ℕ) (S : St T L) => step hT (f n) S
  let S : ℕ → St T L := fun n => Nat.rec S0 (fun n s => nx n s) n
  have hS : ∀ n, Step (f n) (S n) (S (n+1)) := fun n => hnx n (S n)
  have hk : StrictMono (fun n => (S n).k) := strictMono_nat_of_lt_succ (fun n => (hS n).1)
  have anc : ∀ n m, n ≤ m → ∀ g ∈ (S m).F, ∃ g0 ∈ (S n).F, g0.1 <+: g.1 ∧ ∀ x, g.2 x → g0.2 x := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun g hg => ⟨g, hg, List.prefix_refl _, fun _ h => h⟩
    | succ m _ ih =>
      intro g hg
      obtain ⟨g1, hg1, q1, q2, -⟩ := (hS m).2.1 g hg
      obtain ⟨g0, hg0, r1, r2⟩ := ih g1 hg1
      exact ⟨g0, hg0, r1.trans q1, fun x hx => r2 x (q2 x hx)⟩
  let T' : Set (List Bool) := {t | ∃ n, ∃ g ∈ (S n).F, t <+: g.1}
  have atlev : ∀ t ∈ T', ∀ n, t.length = L (S n).k → ∃ g ∈ (S n).F, g.1 = t ∧
      ∀ m, n ≤ m → True := by
    intro t ht n hlen
    obtain ⟨m, g, hg, htg⟩ := ht
    have : ∃ m', n ≤ m' ∧ ∃ g' ∈ (S m').F, t <+: g'.1 := by
      rcases le_or_gt n m with h | h
      · exact ⟨m, h, g, hg, htg⟩
      · have h1 := htg.length_le
        rw [((S m).ok g hg).2.1, hlen] at h1
        exact absurd (hL (hk h)) (not_lt.2 h1)
    obtain ⟨m', hm', g', hg', htg'⟩ := this
    obtain ⟨g0, hg0, r1, -⟩ := anc n m' hm' g' hg'
    have hl : g0.1.length = t.length := by rw [((S n).ok g0 hg0).2.1, hlen]
    have : g0.1 <+: t := List.prefix_of_prefix_length_le r1 htg' hl.le
    exact ⟨g0, hg0, this.eq_of_length hl, fun _ _ => trivial⟩
  have full : ∀ t ∈ T', ∀ n, t.length = L (S n).k → ∃ g ∈ (S n).F, g.1 = t ∧ g.2 t := by
    intro t ht n hlen
    obtain ⟨g, hg, h, -⟩ := atlev t ht n hlen
    exact ⟨g, hg, h, h ▸ ((S n).ok g hg).2.2⟩
  refine ⟨T', fun n => (S n).k, ?_, ⟨?_, ?_, ?_⟩, hk, ?_, ?_⟩
  · rintro t ⟨n, g, hg, h⟩
    exact hT.1 h ((S n).ok g hg).1
  · rintro s t hst ⟨n, g, hg, h⟩
    exact ⟨n, g, hg, hst.trans h⟩
  · obtain ⟨g, hg⟩ := (S 0).ne
    exact ⟨0, g, hg, List.nil_prefix⟩
  · rintro t ⟨n, g, hg, h⟩
    obtain ⟨s, hs, hb⟩ := (hS n).2.2 g hg
    have mk : ∀ b : Bool, s ++ [b] ∈ T' := by
      intro b
      obtain ⟨g', hg', q⟩ := hb b
      exact ⟨n+1, g', hg', q⟩
    obtain ⟨g', hg', q⟩ := hb false
    exact ⟨s, ⟨n+1, g', hg', (List.prefix_append _ _).trans q⟩, h.trans hs, mk false, mk true⟩
  · rintro t ht ⟨n, hn⟩
    obtain ⟨g, hg, h1, h2⟩ := full t ht n hn.symm
    obtain ⟨g0, hg0, -, r⟩ := anc 0 n (Nat.zero_le _) g hg
    obtain ⟨p, hp, -, q⟩ := back0 g0 hg0
    rw [Finset.mem_singleton] at hp
    subst hp
    change P0 = g0.2 at q
    rw [q]
    exact r t h2
  · intro i
    refine ⟨L (S (i+1)).k, ⟨i+1, rfl⟩, ?_⟩
    rintro t ht ⟨n, hn⟩ hlt
    have hin : i + 1 ≤ n := by
      by_contra h
      have := hL (hk (not_le.1 h))
      change L (S n).k = t.length at hn
      change L (S n).k < L (S (i+1)).k at this
      change L (S (i+1)).k < t.length at hlt
      omega
    obtain ⟨g, hg, h1, h2⟩ := full t ht n hn.symm
    obtain ⟨g1, hg1, r1, r2⟩ := anc (i+1) n hin g hg
    obtain ⟨g0, -, -, -, d, hd⟩ := (hS i).2.1 g1 hg1
    have e : t.take (L (S (i+1)).k) = g1.1 := by
      rw [← ((S (i+1)).ok g1 hg1).2.1, ← h1]
      exact (List.prefix_iff_eq_take.1 r1).symm
    rw [e, hd t (r2 t h2), hd g1.1 ((S (i+1)).ok g1 hg1).2.2]

lemma start {T L} (hT : IsPerfect T) (hL : StrictMono L) :
    JD T L {(([] : List Bool), fun _ => True)} := by
  intro U hU M
  refine ⟨M + U.sup (fun u => u.1.length), by omega, fun u hu => ?_⟩
  have h1 : u.1.length ≤ U.sup (fun u => u.1.length) := Finset.le_sup (f := fun u : N => u.1.length) hu
  have h2 := hL.le_apply (x := M + U.sup (fun u => u.1.length))
  obtain ⟨x, hx, p, l⟩ := long hT (hU u hu).1 (L (M + U.sup (fun u => u.1.length))) (by omega)
  obtain ⟨-, e, he, -, h⟩ := hU u hu
  rw [Set.mem_singleton_iff] at he
  subst he
  exact ⟨x, hx, p, l, h ▸ trivial⟩

end OMA_H_S

open OMA.S_mo_259820 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_259820.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro T L f hT hL
    obtain ⟨d, s, hs, -, hJ⟩ := refine1 (T := T) (L := L) f [] (fun _ => True) ∅ hT.2.1
      (by simpa using start hT hL)
    rw [insert_empty_eq] at hJ
    obtain ⟨T', σ, h1, h2, h3, h4, -⟩ := fusion hT hL (fun _ => f) s _ hs hJ
    exact ⟨d, T', σ, h1, h2, h3, fun t ht hl => (h4 t ht hl).2⟩
  · intro T m f hT
    have key : ∀ n, n ≤ m → ∃ (c : Fin m → Bool) (s : List Bool) (P : List Bool → Prop), s ∈ T ∧
        JD T id {(s, P)} ∧ ∀ x, P x → ∀ j : Fin m, j.val < n → f j x = c j := by
      intro n
      induction n with
      | zero =>
        intro _
        exact ⟨fun _ => false, [], fun _ => True, hT.2.1, start hT strictMono_id,
          fun _ _ j hj => absurd hj (Nat.not_lt_zero _)⟩
      | succ n ih =>
        intro hn
        obtain ⟨c, s, P, hs, hJ, hP⟩ := ih (by omega)
        obtain ⟨d, s', hs', -, hJ'⟩ := refine1 (T := T) (L := id) (f ⟨n, hn⟩) s P ∅ hs
          (by simpa using hJ)
        rw [insert_empty_eq] at hJ'
        refine ⟨Function.update c ⟨n, hn⟩ d, s', _, hs', hJ', fun x hx j hj => ?_⟩
        by_cases h : j = ⟨n, hn⟩
        · subst h
          rw [Function.update_self]
          exact hx.2
        · rw [Function.update_of_ne h]
          have : j.val ≠ n := fun e => h (Fin.ext e)
          exact hP x hx.1 j (by omega)
    obtain ⟨c, s, P, hs, hJ, hP⟩ := key m le_rfl
    obtain ⟨T', σ, h1, h2, h3, h4, -⟩ := fusion hT strictMono_id (fun _ _ => false) s P hs hJ
    exact ⟨c, T', σ, h1, h2, h3, fun j t ht hl => hP t (h4 t ht hl) j j.isLt⟩
  · intro T f hT
    obtain ⟨T', σ, h1, h2, h3, -, h5⟩ := fusion hT strictMono_id f [] _ hT.2.1
      (start hT strictMono_id)
    exact ⟨T', σ, h1, h2, h3, h5⟩

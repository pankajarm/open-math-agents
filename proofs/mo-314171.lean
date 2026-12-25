import OMAStatements.S_mo_314171
import Mathlib

namespace OMA_H_O
open OMA.S_mo_314171

def imp (a b : Fm) : Fm := .neg (.and a (.neg b))

theorem sat_imp {M : Type} (E : M → M → Prop) (v : ℕ → M) (a b : Fm) :
    Sat E v (imp a b) ↔ (Sat E v a → Sat E v b) := by
  simp only [imp, Sat]; tauto

def ordF : Fm := .and
  (.all (imp (.mem 0 1) (.all (imp (.mem 0 1) (.mem 0 2)))))
  (.all (imp (.mem 0 1) (.all (imp (.mem 0 1) (.all (imp (.mem 0 1) (.mem 0 2)))))))

theorem sat_ord {M : Type} (E : M → M → Prop) (v : ℕ → M) (x : M) :
    Sat E (cons x v) ordF ↔ Ord E x := by
  simp only [ordF, Sat, sat_imp, cons, OMA.S_mo_314171.Ord]

theorem ord_mem {M : Type} {E : M → M → Prop} {x y : M} (h : Ord E x) (hy : E y x) : Ord E y :=
  ⟨fun z hz w hw => h.2 y hy z hz w hw, fun z hz => h.2 z (h.1 y hy z hz)⟩

theorem nat_mem {M : Type} {E : M → M → Prop} (hZ : IsZF E) : ∃ x, ∀ t, Nat' E t → E t x := by
  obtain ⟨x, ⟨e, hex, he⟩, hs⟩ := hZ.infinity
  refine ⟨x, fun t ht => ?_⟩
  by_contra hn
  obtain ⟨s1, h1⟩ := hZ.pair t t
  obtain ⟨s2, h2⟩ := hZ.pair t s1
  obtain ⟨s, h3⟩ := hZ.union s2
  have hS : ∀ w, E w s ↔ w = t ∨ E w t := by
    intro w
    rw [h3]
    constructor
    · rintro ⟨y, hy, hw⟩
      rcases (h2 y).1 hy with rfl | rfl
      · exact Or.inr hw
      · left; simpa using (h1 w).1 hw
    · rintro (rfl | h)
      · exact ⟨s1, (h2 _).2 (Or.inr rfl), (h1 _).2 (Or.inl rfl)⟩
      · exact ⟨t, (h2 _).2 (Or.inl rfl), h⟩
  obtain ⟨b, hb⟩ := hZ.separation (.neg (.mem 0 1)) (fun _ => x) s
  simp only [Sat, cons] at hb
  obtain ⟨y, hy, hmin⟩ := hZ.foundation b ⟨t, (hb t).2 ⟨(hS t).2 (Or.inl rfl), hn⟩⟩
  obtain ⟨hys, hyx⟩ := (hb y).1 hy
  have hyt := (hS y).1 hys
  rcases ht.2 y hyt with h | ⟨k, hk⟩
  · apply hyx
    have : y = e := hZ.ext _ _ (fun z => ⟨fun q => (h z q).elim, fun q => (he z q).elim⟩)
    rwa [this]
  · have hky : E k y := (hk k).2 (Or.inr rfl)
    have hkt : E k t := by
      rcases hyt with rfl | h
      · exact hky
      · exact ht.1.1 y h k hky
    have hkx : E k x := by
      by_contra hc
      exact hmin k hky ((hb k).2 ⟨(hS k).2 (Or.inr hkt), hc⟩)
    obtain ⟨s', hs', hs''⟩ := hs k hkx
    have : y = s' := hZ.ext _ _ (fun z => (hk z).trans (hs'' z).symm)
    exact hyx (this ▸ hs')

theorem not_named {M : Type} {E : M → M → Prop} (hM : Nonempty M) (hZ : IsZF E) (phi : Fm)
    (hf : Functional E phi) : ¬ AllNamed E phi := by
  intro hA
  obtain ⟨m⟩ := hM
  let v : ℕ → M := fun _ => m
  obtain ⟨x, hx⟩ := nat_mem hZ
  obtain ⟨c, hc⟩ := hZ.separation (.neg (.all (.neg (.and ordF phi)))) v x
  have hc' : ∀ t, E t c ↔ E t x ∧ ∃ y, Ord E y ∧ Sat E (cons y (cons t v)) phi := by
    intro t
    rw [hc]
    simp only [Sat, sat_ord, not_forall, not_not]
  obtain ⟨b, hb⟩ := hZ.replacement (.and ordF phi) v c (by
    intro t ht
    obtain ⟨y, h1, h2⟩ := ((hc' t).1 ht).2
    exact ⟨y, (sat_ord E _ y).2 h1, h2⟩)
  obtain ⟨O, hO⟩ := hZ.separation ordF v b
  simp only [sat_ord] at hO
  have hall : ∀ a, Ord E a → E a O := by
    intro a ha
    obtain ⟨t, ht, hp⟩ := hA v a ha
    obtain ⟨y, hyb, hy1, hy2⟩ := hb t ((hc' t).2 ⟨hx t ht, a, ha, hp⟩)
    have hyo := (sat_ord E _ y).1 hy1
    have : a = y := hf v t a y ht ha hyo hp hy2
    subst this
    exact (hO a).2 ⟨hyb, ha⟩
  have hOO : E O O := hall O ⟨fun y hy z hz => hall z (ord_mem ((hO y).1 hy).2 hz),
    fun y hy => ((hO y).1 hy).2.1⟩
  obtain ⟨q, hq⟩ := hZ.pair O O
  obtain ⟨y, hy, hm⟩ := hZ.foundation q ⟨O, (hq O).2 (Or.inl rfl)⟩
  have : y = O := by simpa using (hq y).1 hy
  subst this
  exact hm y hOO hy

theorem rec_le {A : Type} (s : A → A → Prop) (D : ℕ → Prop) (r : ℕ → ℕ → Prop)
    (hD : ComputablePred D) (hr : ComputablePred (fun p : ℕ × ℕ => r p.1 p.2))
    (hw : IsWellOrder {n // D n} (fun a b => r a.1 b.1)) [hs : IsWellOrder A s]
    (f : s ↪r (fun a b : {n // D n} => r a.1 b.1)) : Recursive (Ordinal.type s) := by
  rcases lt_or_eq_of_le (Ordinal.type_le_iff'.2 ⟨f⟩) with h | h
  · obtain ⟨g⟩ := Ordinal.type_lt_iff.1 h
    obtain ⟨d, hd⟩ : ∃ d, d = g.top := ⟨_, rfl⟩
    have hg : ∀ b, r b.1 d.1 ↔ ∃ a, g a = b := by
      intro b; rw [hd]; exact (g.mem_range_iff_rel' b).symm
    let F : A → {n // D n ∧ r n d.1} := fun a => ⟨(g a).1, (g a).2, (hg _).2 ⟨a, rfl⟩⟩
    have hF : Function.Bijective F := by
      constructor
      · intro a b hab
        have := congrArg Subtype.val hab
        exact g.injective (Subtype.ext this)
      · rintro ⟨n, h1, h2⟩
        obtain ⟨a, ha⟩ := (hg ⟨n, h1⟩).1 h2
        exact ⟨a, Subtype.ext (congrArg (fun z : {n // D n} => z.1) ha)⟩
    let I : s ≃r (fun a b : {n // D n ∧ r n d.1} => r a.1 b.1) :=
      ⟨Equiv.ofBijective F hF, fun {a b} => g.map_rel_iff⟩
    have hw' : IsWellOrder {n // D n ∧ r n d.1} (fun a b => r a.1 b.1) :=
      I.symm.toRelEmbedding.isWellOrder
    refine ⟨fun n => D n ∧ r n d.1, r, ?_, hr, hw', (Ordinal.type_eq.2 ⟨I⟩).symm⟩
    obtain ⟨p, hp, hp'⟩ := ComputablePred.computable_iff.1 hD
    obtain ⟨q, hq, hq'⟩ := ComputablePred.computable_iff.1 hr
    refine ComputablePred.computable_iff.2 ⟨fun n => p n && q (n, d.1),
      Primrec.and.to_comp.comp hp (hq.comp (Computable.id.pair (Computable.const d.1))), ?_⟩
    funext n
    have e1 := congrFun hp' n
    have e2 := congrFun hq' (n, d.1)
    simp only at e1 e2
    simp only [e1, e2, Bool.and_eq_true]
  · exact ⟨D, r, hD, hr, hw, h.symm⟩

end OMA_H_O

open OMA.S_mo_314171 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_314171.main := by
  refine ⟨fun T phi h => ?_, ?_⟩
  · have key : ∀ (M : Type) (E : M → M → Prop), Nonempty M → Models E T → ¬ AllNamed E phi :=
      fun M E hM hT => not_named hM (h M E hM hT).1 phi (h M E hM hT).2
    exact ⟨key, fun C hC p hp => hC p hp (fun M E hM hT hA => (key M E hM hT hA).elim)⟩
  · intro M E has phi hf hA num hnum D r hD hr hw hdom hord a ha
    let v : ℕ → M := fun _ => a
    have hN : ∀ n, Nat' E (num n) := fun n => (hnum _).2 ⟨n, rfl⟩
    have ex : ∀ b : {b // E b a}, ∃ n : {n // D n}, Sat E (cons b.1 (cons (num n.1) v)) phi := by
      intro b
      have hb := ord_mem ha b.2
      obtain ⟨t, ht, hp⟩ := hA v b.1 hb
      obtain ⟨n, rfl⟩ := (hnum t).1 ht
      exact ⟨⟨n, hdom v n b.1 hb hp⟩, hp⟩
    choose f hfs using ex
    have hE : ∀ b c, r (f b).1 (f c).1 → E b.1 c.1 := fun b c h =>
      hord v _ _ _ _ (f b).2 (f c).2 h (ord_mem ha b.2) (ord_mem ha c.2) (hfs b) (hfs c)
    have hinj : Function.Injective f := by
      intro b c h
      have h2 := hfs c
      rw [← h] at h2
      exact Subtype.ext (hf v _ _ _ (hN _) (ord_mem ha b.2) (ord_mem ha c.2) (hfs b) h2)
    let F : (fun b c : {b // E b a} => E b.1 c.1) ↪r (fun a b : {n // D n} => r a.1 b.1) :=
      ⟨⟨f, hinj⟩, fun {b c} => ⟨hE b c, fun h => by
        by_contra hn
        by_cases h' : r (f c).1 (f b).1
        · exact has _ _ h (hE c b h')
        · have := hinj (show f b = f c by
            first
              | exact ((trichotomous_of (fun a b : {n // D n} => r a.1 b.1) (f b) (f c)).resolve_left hn).resolve_right h'
              | exact Std.Trichotomous.trichotomous (r := fun a b : {n // D n} => r a.1 b.1) (f b) (f c) hn h')
          subst this
          exact has _ _ h h⟩⟩
    have hwo : IsWellOrder {b // E b a} (fun b c => E b.1 c.1) := F.isWellOrder
    exact ⟨hwo, rec_le _ D r hD hr hw F⟩

import OMAStatements.S_mo_467416
import Mathlib

namespace OMA_H_O
open ZFSet OMA.S_mo_467416
universe u

lemma od_empty : OD (∅ : ZFSet.{u}) := by
  have := OD.level (0 : Ordinal.{u})
  rwa [vonNeumann_zero] at this

lemma od_single {x : ZFSet.{u}} (h : OD x) : OD ({x} : ZFSet.{u}) := by
  have := OD.pair h h
  have e : ({x, x} : ZFSet.{u}) = {x} := by ext; simp
  rwa [e] at this

lemma od_fin (s : Set ZFSet.{u}) (hs : s.Finite) :
    (∀ x ∈ s, OD x) → ∃ z, OD z ∧ ∀ w, w ∈ z ↔ w ∈ s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨∅, od_empty, by simp⟩
  | @insert a s _ _ ih =>
    intro h
    obtain ⟨z, hz, hw⟩ := ih (fun x hx => h x (Set.mem_insert_of_mem _ hx))
    refine ⟨_, OD.union (OD.pair (od_single (h a (Set.mem_insert _ _))) hz), ?_⟩
    intro w
    simp [ZFSet.mem_sUnion, hw]

lemma fin_V (n : ℕ) : {a : ZFSet.{u} | a ∈ vonNeumann (n : Ordinal.{u})}.Finite := by
  induction n with
  | zero => simp [vonNeumann_zero]
  | succ n ih =>
    have h2 := ih.finite_subsets
    refine Set.Finite.of_finite_image (f := fun a : ZFSet.{u} => {b | b ∈ a}) (h2.subset ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩
      intro b hb
      have ha' : a ∈ vonNeumann ((n + 1 : ℕ) : Ordinal.{u}) := ha
      rw [mem_vonNeumann] at ha'
      have h3 := rank_lt_of_mem (show b ∈ a from hb)
      show b ∈ vonNeumann (n : Ordinal.{u})
      rw [mem_vonNeumann]
      push_cast at ha'
      exact lt_of_lt_of_le h3 (Order.lt_succ_iff.1 (by simpa using ha'))
    · intro a _ b _ hab
      ext z
      exact Set.ext_iff.1 hab z

lemma od_hf (a : ZFSet.{u}) : a ∈ vonNeumann Ordinal.omega0.{u} → OD a := by
  induction a using ZFSet.inductionOn with
  | _ a ih =>
    intro ha
    rw [mem_vonNeumann] at ha
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 ha
    obtain ⟨z, hz, hw⟩ := od_fin {b | b ∈ a} ((fin_V n).subset (fun b hb => by
      show b ∈ vonNeumann (n : Ordinal.{u})
      rw [mem_vonNeumann, ← hn]
      exact rank_lt_of_mem hb)) (fun b hb => ih b hb (by
        rw [mem_vonNeumann]
        exact (rank_lt_of_mem hb).trans ha))
    have : z = a := by ext w; exact hw w
    exact this ▸ hz

lemma mem_dom {x w : ZFSet.{u}} : w ∈ dom x ↔ ∃ v, ZFSet.pair w v ∈ x := by
  unfold dom
  rw [ZFSet.mem_sep]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨v, hv⟩ := h
  refine ZFSet.mem_sUnion.2 ⟨{w}, ZFSet.mem_sUnion.2 ⟨_, hv, ?_⟩, by simp⟩
  simp [ZFSet.pair]

lemma od_dom {x : ZFSet.{u}} (h : OD x) : OD (dom x) := OD.dom h (fun _ => mem_dom)

lemma od_ext {a X : ZFSet.{u}} (ha : OD a) (hX : OD X) : OD (X.sep fun y => a ∈ y) := by
  let E := (ZFSet.prod {a} X).sep fun w => ∃ v, w = ZFSet.pair a v ∧ a ∈ v
  have hE : OD E := by
    refine OD.eps (od_single ha) hX ?_
    intro w
    simp only [E, ZFSet.mem_sep, ZFSet.mem_prod, ZFSet.mem_singleton]
    constructor
    · rintro ⟨⟨a', rfl, b, hb, rfl⟩, v, hv, hav⟩
      obtain ⟨_, rfl⟩ := ZFSet.pair_inj.1 hv
      exact ⟨_, rfl, _, hb, rfl, hav⟩
    · rintro ⟨u, rfl, v, hv, rfl, huv⟩
      exact ⟨⟨_, rfl, _, hv, rfl⟩, _, rfl, huv⟩
  let S := (ZFSet.prod X {a}).sep fun w => ∃ v, w = ZFSet.pair v a ∧ a ∈ v
  have hS : OD S := by
    refine OD.swap hE ?_
    intro w
    simp only [E, S, ZFSet.mem_sep, ZFSet.mem_prod, ZFSet.mem_singleton]
    constructor
    · rintro ⟨⟨b, hb, a', rfl, rfl⟩, v, hv, hav⟩
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.1 hv
      exact ⟨_, _, rfl, ⟨_, rfl, _, hb, rfl⟩, _, rfl, hav⟩
    · rintro ⟨u, v, rfl, ⟨a', rfl, b, hb, h1⟩, c, h2, hc⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h1
      obtain ⟨_, rfl⟩ := ZFSet.pair_inj.1 h2
      exact ⟨⟨_, hb, _, rfl, rfl⟩, _, rfl, hc⟩
  refine OD.dom hS ?_
  intro w
  simp only [S, ZFSet.mem_sep, ZFSet.mem_prod, ZFSet.mem_singleton]
  constructor
  · rintro ⟨hw, haw⟩
    exact ⟨a, ⟨_, hw, _, rfl, rfl⟩, _, rfl, haw⟩
  · rintro ⟨v, ⟨b, hb, a', rfl, h1⟩, c, h2, hc⟩
    obtain ⟨rfl, _⟩ := ZFSet.pair_inj.1 h1
    obtain ⟨rfl, _⟩ := ZFSet.pair_inj.1 h2
    exact ⟨hb, hc⟩

lemma gen {X x : ZFSet.{u}} (hX : OD X) (hx : x ∈ X) : IsGeneric X (G X x) := by
  refine ⟨fun A h => h.1, ⟨⟨hX, fun _ h => h, ⟨x, hx⟩⟩, hx⟩, fun A hA B hB hAB => ⟨hB, hAB hA.2⟩,
    ?_, ?_, ?_⟩
  · intro A hA B hB
    have hm : x ∈ A ∩ B := ZFSet.mem_inter.2 ⟨hA.2, hB.2⟩
    exact ⟨⟨OD.inter hA.1.1 hB.1.1, fun z hz => hA.1.2.1 (ZFSet.mem_inter.1 hz).1, ⟨x, hm⟩⟩, hm⟩
  · intro A hA
    by_cases h : x ∈ A
    · exact Or.inl ⟨hA, h⟩
    · have hm : x ∈ X \ A := ZFSet.mem_sdiff.2 ⟨hx, h⟩
      exact Or.inr ⟨⟨OD.diff hX hA.1, fun z hz => (ZFSet.mem_sdiff.1 hz).1, ⟨x, hm⟩⟩, hm⟩
  · rintro D ⟨hD, hc, hd⟩
    by_cases h : x ∈ (⋃₀ D : ZFSet)
    · obtain ⟨A, hA, hxA⟩ := ZFSet.mem_sUnion.1 h
      exact ⟨A, hA, hc A hA, hxA⟩
    · have hm : x ∈ X \ (⋃₀ D : ZFSet) := ZFSet.mem_sdiff.2 ⟨hx, h⟩
      obtain ⟨B, hB, hs⟩ := hd _ ⟨OD.diff hX (OD.union hD),
        fun z hz => (ZFSet.mem_sdiff.1 hz).1, ⟨x, hm⟩⟩
      obtain ⟨z, hz⟩ := (hc B hB).2.2
      exact absurd (ZFSet.mem_sUnion.2 ⟨B, hB, hz⟩) (ZFSet.mem_sdiff.1 (hs hz)).2

lemma cdom {X Y P : ZFSet.{u}} (h : Cond (ZFSet.prod X Y) P) : Cond X (dom P) := by
  obtain ⟨h1, h2, ⟨p, hp⟩⟩ := h
  refine ⟨od_dom h1, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv⟩ := mem_dom.1 hw
    exact (ZFSet.pair_mem_prod.1 (h2 hv)).1
  · obtain ⟨a, _, b, _, rfl⟩ := ZFSet.mem_prod.1 (h2 hp)
    exact ⟨a, mem_dom.2 ⟨b, hp⟩⟩

lemma im {X Y x y : ZFSet.{u}} (hY : OD Y) (hy : y ∈ Y) :
    dom '' G (ZFSet.prod X Y) (ZFSet.pair x y) = G X x := by
  ext A
  constructor
  · rintro ⟨P, ⟨hP, hm⟩, rfl⟩
    exact ⟨cdom hP, mem_dom.2 ⟨y, hm⟩⟩
  · rintro ⟨hA, hm⟩
    have hp : ZFSet.pair x y ∈ ZFSet.prod A Y := ZFSet.pair_mem_prod.2 ⟨hm, hy⟩
    refine ⟨ZFSet.prod A Y, ⟨⟨OD.prod hA.1 hY, ?_, ⟨_, hp⟩⟩, hp⟩, ?_⟩
    · intro w hw
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.1 hw
      exact ZFSet.pair_mem_prod.2 ⟨hA.2.1 ha, hb⟩
    · ext w
      rw [mem_dom]
      exact ⟨fun ⟨v, hv⟩ => (ZFSet.pair_mem_prod.1 hv).1,
        fun h => ⟨y, ZFSet.pair_mem_prod.2 ⟨h, hy⟩⟩⟩

lemma od_Rl : OD Rl.{u} := by
  have := OD.level (Order.succ Ordinal.omega0.{u})
  rwa [vonNeumann_succ] at this

lemma od_pow : ∀ n, OD (RlPow.{u} n)
  | 0 => od_single od_empty
  | n + 1 => OD.prod (od_pow n) od_Rl

lemma tup_mem (s : ℕ → ZFSet.{u}) (h : ∀ n, s n ∈ Rl) : ∀ n, tup s n ∈ RlPow n
  | 0 => ZFSet.mem_singleton.2 rfl
  | n + 1 => ZFSet.pair_mem_prod.2 ⟨tup_mem s h n, h n⟩

end OMA_H_O

open ZFSet OMA.S_mo_467416 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_467416.main := by
  refine ⟨?_, ?_, ?_, od_pow, ?_, ?_⟩
  · intro X hX
    refine ⟨fun x hx => gen hX hx, ?_⟩
    intro A hA
    obtain ⟨x, hx⟩ := hA.2.2
    exact ⟨x, hA.2.1 hx, hA, hx⟩
  · intro X hX hR x hx a
    constructor
    · intro ha
      have h1 : a ∈ vonNeumann Ordinal.omega0 := (ZFSet.mem_powerset.1 (hR hx)) ha
      have hm : x ∈ X.sep fun y => a ∈ y := ZFSet.mem_sep.2 ⟨hx, ha⟩
      exact ⟨h1, _, ⟨⟨od_ext (od_hf a h1) hX, fun z hz => (ZFSet.mem_sep.1 hz).1, ⟨x, hm⟩⟩, hm⟩,
        fun y hy => (ZFSet.mem_sep.1 hy).2⟩
    · rintro ⟨_, A, hA, h⟩
      exact h x hA.2
  · intro X Y hX hY
    refine ⟨fun P hP => ⟨cdom hP, ?_⟩, fun x hx y hy => im hY hy⟩
    intro q hq hqP
    have hd : dom (P ∩ ZFSet.prod q Y) = q := by
      ext w
      rw [mem_dom]
      constructor
      · rintro ⟨v, hv⟩
        exact (ZFSet.pair_mem_prod.1 (ZFSet.mem_inter.1 hv).2).1
      · intro hw
        obtain ⟨v, hv⟩ := mem_dom.1 (hqP hw)
        exact ⟨v, ZFSet.mem_inter.2 ⟨hv, ZFSet.pair_mem_prod.2
          ⟨hw, (ZFSet.pair_mem_prod.1 (hP.2.1 hv)).2⟩⟩⟩
    refine ⟨P ∩ ZFSet.prod q Y, ⟨OD.inter hP.1 (OD.prod hq.1 hY),
      fun z hz => hP.2.1 (ZFSet.mem_inter.1 hz).1, ?_⟩, fun z hz => (ZFSet.mem_inter.1 hz).1, hd⟩
    obtain ⟨w, hw⟩ := hq.2.2
    rw [← hd] at hw
    obtain ⟨v, hv⟩ := mem_dom.1 hw
    exact ⟨_, hv⟩
  · intro s hs n
    exact ⟨gen (od_pow n) (tup_mem s hs n), im od_Rl (hs n)⟩
  · intro n P t hP ht
    obtain ⟨y, hy⟩ := mem_dom.1 ht
    exact ⟨y, (ZFSet.pair_mem_prod.1 (hP.2.1 hy)).2, hP, hy⟩

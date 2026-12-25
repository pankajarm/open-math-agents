import OMAStatements.S_mo_438865
import Mathlib

open FirstOrder FirstOrder.Language

namespace OMA_H_S
open OMA.S_mo_438865
variable {M : Type} {E : M → M → Prop} {Emb : Set (M → M)}

lemma inj (U : Universe E Emb) {j} (hj : j ∈ Emb) : Function.Injective j := by
  intro x y h
  apply U.ext
  intro z
  rw [← U.mem_iff j hj z x, ← U.mem_iff j hj z y, h]

lemma opair (U : Universe E Emb) (x y : M) : ∃ q, IsOPair E q x y := by
  obtain ⟨s, hs⟩ := U.pair x x
  obtain ⟨t, ht⟩ := U.pair x y
  obtain ⟨q, hq⟩ := U.pair s t
  exact ⟨q, s, t, hs, ht, hq⟩

lemma opair_inj (U : Universe E Emb) {z u v u' v' : M} (h : IsOPair E z u v) (h' : IsOPair E z u' v') : u = u' ∧ v = v' := by
  obtain ⟨s, t, hs, ht, hz⟩ := h
  obtain ⟨s', t', hs', ht', hz'⟩ := h'
  have hu : u = u' := by
    have : E s z := (hz s).2 (Or.inl rfl)
    rcases (hz' s).1 this with h | h
    · subst h
      have := (hs' u).1 ((hs u).2 (Or.inl rfl))
      simpa using this
    · subst h
      have := (hs u').1 ((ht' u').2 (Or.inl rfl))
      simp at this
      exact this.symm
  subst hu
  refine ⟨rfl, ?_⟩
  have es : s' = s := U.ext _ _ (fun a => by rw [hs' a, hs a])
  subst es
  have key : ∀ (t t' w w' : M), IsPair E t u w → IsPair E z s' t → IsPair E t' u w' → IsPair E z s' t' → w = w' ∨ w = u := by
    intro t t' w w' ht hz ht' hz'
    have : E t z := (hz t).2 (Or.inr rfl)
    rcases (hz' t).1 this with h | h
    · subst h
      have := (hs w).1 ((ht w).2 (Or.inr rfl))
      simp at this
      exact Or.inr this
    · subst h
      exact ((ht' w).1 ((ht w).2 (Or.inr rfl))).symm
  rcases key t t' v v' ht hz ht' hz' with a | a
  · exact a
  rcases key t' t v' v ht' hz' ht hz with b | b
  · exact b.symm
  rw [a, b]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_438865.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M E Emb U
    have gsingle : ∀ (k : M → M) (z : M), z ∈ OMA.S_mo_438865.Graph E k →
        ∃ s, (∀ w, E w s → w ∈ OMA.S_mo_438865.Graph E k) ∧ E z s := by
      intro k z hz
      obtain ⟨s, hs⟩ := U.pair z z
      refine ⟨s, fun w hw => ?_, (hs z).2 (Or.inl rfl)⟩
      have : w = z := by simpa using (hs w).1 hw
      rw [this]; exact hz
    have plusid : ∀ k : M → M, OMA.S_mo_438865.Plus E id (OMA.S_mo_438865.Graph E k) = OMA.S_mo_438865.Graph E k := by
      intro k
      ext z
      constructor
      · rintro ⟨s, h, hz⟩
        exact h z hz
      · intro hz
        exact gsingle k z hz
    have ginj : ∀ k k' : M → M, OMA.S_mo_438865.Graph E k = OMA.S_mo_438865.Graph E k' → k = k' := by
      intro k k' h
      funext u
      obtain ⟨q, hq⟩ := OMA_H_S.opair U u (k u)
      have : q ∈ OMA.S_mo_438865.Graph E k := ⟨u, hq⟩
      rw [h] at this
      obtain ⟨u', hu'⟩ := this
      obtain ⟨a, b⟩ := OMA_H_S.opair_inj U hq hu'
      rw [b, ← a]
    constructor
    · rintro ⟨J, hJ, hc, ha, hs⟩
      by_cases hg : J .gen = id
      · have all : ∀ x, J x = id := by
          intro x
          induction x with
          | gen => exact hg
          | comp a b iha ihb => rw [hc, iha, ihb]; rfl
          | app a b iha ihb =>
            apply ginj
            rw [ha, iha, plusid, ihb]
        intro j hj
        obtain ⟨x, rfl⟩ := hs j hj
        exact all x
      · exfalso
        have none : ∀ x, J x ≠ id := by
          intro x
          induction x with
          | gen => exact hg
          | comp a b iha _ =>
            intro h
            rw [hc] at h
            apply iha
            have surj : ∀ z, ∃ w, J a w = z := fun z => ⟨J b z, congrFun h z⟩
            funext x
            refine U.induction _ (hJ a) (fun x hx => ?_) x
            apply U.ext
            intro z
            obtain ⟨w, rfl⟩ := surj z
            rw [U.mem_iff _ (hJ a)]
            constructor
            · intro hw; rw [hx w hw]; exact hw
            · intro hw
              have := OMA_H_S.inj U (hJ a) (hx _ hw)
              rwa [this] at hw
          | app a b _ ihb =>
            intro h
            apply ihb
            funext u
            obtain ⟨q, s, t, h1, h2, h3⟩ := OMA_H_S.opair U u (J b u)
            obtain ⟨S, hS⟩ := U.pair q q
            have m : J a q ∈ OMA.S_mo_438865.Plus E (J a) (OMA.S_mo_438865.Graph E (J b)) := by
              refine ⟨S, fun w hw => ?_, ?_⟩
              · have : w = q := by simpa using (hS w).1 hw
                rw [this]; exact ⟨u, s, t, h1, h2, h3⟩
              · rw [U.mem_iff _ (hJ a)]; exact (hS q).2 (Or.inl rfl)
            rw [← ha, h] at m
            obtain ⟨v, hv⟩ := m
            have hq' : OMA.S_mo_438865.IsOPair E (J a q) (J a u) (J a (J b u)) :=
              ⟨J a s, J a t, U.map_pair _ (hJ a) _ _ _ h1, U.map_pair _ (hJ a) _ _ _ h2,
                U.map_pair _ (hJ a) _ _ _ h3⟩
            obtain ⟨e1, e2⟩ := OMA_H_S.opair_inj U hq' hv
            have : J a (J b u) = J a u := by rw [e2, e1]; rfl
            exact OMA_H_S.inj U (hJ a) this
        obtain ⟨x, hx⟩ := hs id U.id_mem
        exact none x hx.symm
    · intro h
      refine ⟨fun _ => id, fun _ => U.id_mem, fun _ _ => rfl, fun _ _ => (plusid id).symm, fun j hj => ⟨.gen, h j hj⟩⟩
  · intro M _ E Emb U h
    obtain ⟨a⟩ := ‹Nonempty M›
    refine ⟨{p | p.2 ∈ OMA.S_mo_438865.Graph E id}, fun j hj => ⟨a, ?_⟩⟩
    rw [h j hj]
    rfl
  · intro L M _ On lt tri least J code H q0 hq0
    let θ : L.Formula (Fin 1) := On ⊓ FirstOrder.Language.Formula.iExs (Fin 1)
      ((code.relabel ![Sum.inr 0]) ⊓ ∼(J.relabel ![Sum.inr 0, Sum.inl 0, Sum.inl 0]))
    have hθ : ∀ x : M, θ.Realize ![x] ↔ On.Realize ![x] ∧ ∃ q, code.Realize ![q] ∧ ¬ J.Realize ![q, x, x] := by
      intro x
      have e1 : ∀ i : Fin 1 → M, (Sum.elim ![x] i ∘ ![Sum.inr 0]) = ![i 0] := by
        intro i; funext k; fin_cases k; rfl
      have e2 : ∀ i : Fin 1 → M, (Sum.elim ![x] i ∘ ![Sum.inr 0, Sum.inl 0, Sum.inl 0]) = ![i 0, x, x] := by
        intro i; funext k; fin_cases k <;> rfl
      simp only [θ, FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_iExs,
        FirstOrder.Language.Formula.realize_not, FirstOrder.Language.Formula.realize_relabel, e1, e2]
      constructor
      · rintro ⟨h, i, hi⟩; exact ⟨h, i 0, hi⟩
      · rintro ⟨h, q, hq⟩; exact ⟨h, fun _ => q, hq⟩
    let μ : L.Formula (Fin 1) := θ ⊓ FirstOrder.Language.Formula.iAlls (Fin 1)
      ((θ.relabel ![Sum.inr 0]).imp (∼(lt.relabel ![Sum.inr 0, Sum.inl 0])))
    have hμ : ∀ x : M, μ.Realize ![x] ↔ θ.Realize ![x] ∧ ∀ b : M, θ.Realize ![b] → ¬ lt.Realize ![b, x] := by
      intro x
      have e1 : ∀ i : Fin 1 → M, (Sum.elim ![x] i ∘ ![Sum.inr 0]) = ![i 0] := by
        intro i; funext k; fin_cases k; rfl
      have e2 : ∀ i : Fin 1 → M, (Sum.elim ![x] i ∘ ![Sum.inr 0, Sum.inl 0]) = ![i 0, x] := by
        intro i; funext k; fin_cases k <;> rfl
      simp only [μ, FirstOrder.Language.Formula.realize_inf, FirstOrder.Language.Formula.realize_iAlls,
        FirstOrder.Language.Formula.realize_imp,
        FirstOrder.Language.Formula.realize_not, FirstOrder.Language.Formula.realize_relabel, e1, e2]
      constructor
      · rintro ⟨h, k⟩; exact ⟨h, fun b hb => k (fun _ => b) hb⟩
      · rintro ⟨h, k⟩; exact ⟨h, fun i hi => k (i 0) hi⟩
    have ne : ∃ a : M, On.Realize ![a] ∧ θ.Realize ![a] := by
      obtain ⟨j, hj, a, ha, hm⟩ := H q0 hq0
      exact ⟨a, ha, (hθ a).2 ⟨ha, q0, hq0, fun h => hm ((hj _ _).1 h)⟩⟩
    obtain ⟨α, hα, hαθ, hmin⟩ := least θ ne
    have hαμ : μ.Realize ![α] := (hμ α).2 ⟨hαθ, fun b hb => hmin b ((hθ b).1 hb).1 hb⟩
    obtain ⟨_, q, hq, hmv⟩ := (hθ α).1 hαθ
    obtain ⟨j, hj, _⟩ := H q hq
    have hjμ : μ.Realize ![j α] := by
      have := (j.map_formula μ ![α]).2 hαμ
      have e : (j ∘ ![α]) = ![j α] := by funext k; fin_cases k; rfl
      rwa [e] at this
    obtain ⟨hjθ, hjmin⟩ := (hμ _).1 hjμ
    have : j α = α := by
      rcases tri α (j α) hα ((hθ _).1 hjθ).1 with h | h | h
      · exact absurd h (hjmin α hαθ)
      · exact h.symm
      · exact absurd h (hmin _ ((hθ _).1 hjθ).1 hjθ)
    exact hmv ((hj _ _).2 this)

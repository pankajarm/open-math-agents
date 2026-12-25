import OMAStatements.S_mo_380789
import Mathlib

open FirstOrder

theorem OMA.solution : type_of% @OMA.S_mo_380789.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L P Q N N' M M' _ _ F F' G H val val' j jN hG hH hF
    have first : (∀ p ∈ G, j p ∈ H) → ∃! e : M ↪ₑ[L] M', ∀ t, e (val t) = val' (jN t) := by
      intro hj
      have up : ∀ (n : ℕ) (f : L.Formula (Fin n)) (t : Fin n → N),
          f.Realize (val ∘ t) → f.Realize (val' ∘ (jN ∘ t)) := by
        intro n f t h
        obtain ⟨p, hp, hf⟩ := (hG.2 n f t).1 h
        exact (hH.2 n f (jN ∘ t)).2 ⟨j p, hj p hp, hF p n f t hf⟩
      have iff : ∀ (n : ℕ) (f : L.Formula (Fin n)) (t : Fin n → N),
          f.Realize (val' ∘ (jN ∘ t)) ↔ f.Realize (val ∘ t) := by
        intro n f t
        refine ⟨fun h => ?_, up n f t⟩
        by_contra hn
        have := up n f.not t (FirstOrder.Language.Formula.realize_not.2 hn)
        exact FirstOrder.Language.Formula.realize_not.1 this h
      have wd : ∀ t t' : N, val t = val t' → val' (jN t) = val' (jN t') := by
        intro t t' h
        have := up 2 ((Language.Term.var 0).equal (Language.Term.var 1)) ![t, t']
          (by simpa [Language.Formula.realize_equal] using h)
        simpa [Language.Formula.realize_equal] using this
      let s := Function.surjInv hG.1
      have hs : ∀ x, val (s x) = x := Function.surjInv_eq hG.1
      let e : M ↪ₑ[L] M' :=
        { toFun := fun x => val' (jN (s x))
          map_formula' := by
            intro n f x
            have h1 := iff n f (s ∘ x)
            have h2 : val ∘ (s ∘ x) = x := funext fun i => hs (x i)
            rw [h2] at h1
            exact h1 }
      have he : ∀ t, e (val t) = val' (jN t) := fun t => wd _ _ (hs (val t))
      refine ⟨e, he, ?_⟩
      intro e' he'
      apply DFunLike.ext
      intro x
      obtain ⟨t, rfl⟩ := hG.1 x
      rw [he', he]
    refine ⟨first, ?_⟩
    intro g c c' hc hg hg'
    refine ⟨fun h => (first h).exists, ?_⟩
    rintro ⟨e, he⟩ p hp
    have h1 := (hg p).2 hp
    have h2 := (e.map_formula g (fun _ => val (c p))).2 h1
    have h3 : (e ∘ fun _ : Fin 1 => val (c p)) = fun _ => val' (c' (j p)) := by
      funext _
      show e (val (c p)) = _
      rw [he, hc]
    rw [h3] at h2
    exact (hg' (j p)).1 h2
  · intro P Q _ _ j hsplit hsep hinc
    constructor
    · rintro ⟨a, b⟩
      obtain ⟨x, y, hx, hy, hxy⟩ := hsplit a
      have : ¬ b ≤ j x ∨ ¬ b ≤ j y := by
        by_contra h
        rw [not_or, not_not, not_not] at h
        exact hinc x y hxy ⟨b, h.1, h.2⟩
      rcases this with h | h
      · obtain ⟨c, hc, hi⟩ := hsep _ _ h
        exact ⟨(x, c), ⟨hx, hc⟩, hi⟩
      · obtain ⟨c, hc, hi⟩ := hsep _ _ h
        exact ⟨(y, c), ⟨hy, hc⟩, hi⟩
    · rintro K hK ⟨⟨p, q⟩, hd, hi⟩
      refine ⟨p, ⟨q, hd⟩, ?_⟩
      rintro ⟨r, hr⟩
      obtain ⟨e, _, h1, h2⟩ := hK.2 _ hd _ hr
      exact hi ⟨e.2, h1.2, h2.2⟩
  · intro P I X _ Small j hmono hsub hsmall
    constructor
    · intro p
      refine ⟨⟨{z | j p z.2.1 = some z.2.2}, fun _ _ _ _ h _ => h, ?_, ⟨_, hsmall, fun _ i x h => ⟨p, x, h⟩⟩⟩,
        fun _ _ _ => Iff.rfl⟩
      intro _ i x y h1 h2
      exact Option.some.inj (h1.symm.trans h2)
    · let m : OMA.S_mo_380789.PName P I X Small :=
        { rel := {z | ∃ p, z.1 ≤ p ∧ j p z.2.1 = some z.2.2}
          mono := fun p q i x ⟨p', h1, h2⟩ h => ⟨p', le_trans h h1, h2⟩
          coherent := by
            rintro r i x y ⟨p, h1, h2⟩ ⟨p', h3, h4⟩
            exact Option.some.inj ((hmono _ _ h1 i x h2).symm.trans (hmono _ _ h3 i y h4))
          small := ⟨_, hsmall, fun _ i x ⟨p, _, h⟩ => ⟨p, x, h⟩⟩ }
      refine ⟨m, ?_⟩
      rintro K hK ⟨p0, h0⟩ p ⟨q0, hq0⟩ q hq
      obtain ⟨c, hc, h1, h2⟩ := hK.2 _ h0 _ hq0
      refine hK.1 c hc (p, q) ⟨h2.1, ?_⟩
      intro r hr i x h
      exact h1.2 r hr i x ⟨p, le_trans hr h2.1, (hq r i x).1 h⟩

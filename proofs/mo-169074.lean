import OMAStatements.S_mo_169074
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_169074

theorem tow_uniq {Obj : Type} {Hom : Obj → Obj → Type}
    (ccomp : ∀ X Y Z : Obj, Hom Y Z → Hom X Y → Hom X Z)
    (IsExc : Nat → Obj → Prop) {F : Obj} {P : Nat → Obj}
    {p : ∀ n : Nat, Hom F (P n)} {q : ∀ n : Nat, Hom (P (n + 1)) (P n)}
    (hT : IsGoodwillieTower ccomp IsExc F P p q) (n : Nat) (E : Obj) (hE : IsExc n E)
    (a b : Hom (P n) E) (h : ccomp F (P n) E a (p n) = ccomp F (P n) E b (p n)) : a = b := by
  obtain ⟨h0, h1, -⟩ := hT
  obtain ⟨c, hc, hu⟩ := h1 n E hE (ccomp F (P n) E b (p n))
  rw [hu a h, hu b rfl]

theorem helper_all :
    ∀ {Obj : Type} (Hom : Obj → Obj → Type)
      (cid : ∀ X : Obj, Hom X X)
      (ccomp : ∀ X Y Z : Obj, Hom Y Z → Hom X Y → Hom X Z)
      (IsExc : Nat → Obj → Prop),
      IsCategory Hom cid ccomp →
      IsMonotoneExcisive IsExc →
      (∀ (F G : Obj) (PF PG : Nat → Obj)
          (pF : ∀ n : Nat, Hom F (PF n)) (qF : ∀ n : Nat, Hom (PF (n + 1)) (PF n))
          (pG : ∀ n : Nat, Hom G (PG n)) (qG : ∀ n : Nat, Hom (PG (n + 1)) (PG n)),
          IsGoodwillieTower ccomp IsExc F PF pF qF →
          IsGoodwillieTower ccomp IsExc G PG pG qG →
          ∀ s : Hom F G,
            ∃ τ : ∀ n : Nat, Hom (PF n) (PG n),
              IsTowerMor ccomp PF PG qF qG τ ∧
              (∀ n : Nat, ccomp F (PF n) (PG n) (τ n) (pF n) = ccomp F G (PG n) (pG n) s) ∧
              (∀ τ' : ∀ n : Nat, Hom (PF n) (PG n),
                (∀ n : Nat, ccomp F (PF n) (PG n) (τ' n) (pF n) = ccomp F G (PG n) (pG n) s) →
                ∀ n : Nat, τ' n = τ n)) ∧
      (∀ (F G : Obj) (PF PG : Nat → Obj)
          (pF : ∀ n : Nat, Hom F (PF n)) (qF : ∀ n : Nat, Hom (PF (n + 1)) (PF n))
          (pG : ∀ n : Nat, Hom G (PG n)) (qG : ∀ n : Nat, Hom (PG (n + 1)) (PG n)),
          IsGoodwillieTower ccomp IsExc F PF pF qF →
          IsGoodwillieTower ccomp IsExc G PG pG qG →
          IsConvergentTower ccomp G PG pG qG →
          ∀ τ : ∀ n : Nat, Hom (PF n) (PG n),
            IsTowerMor ccomp PF PG qF qG τ →
            ∃ s : Hom F G,
              (∀ n : Nat, ccomp F (PF n) (PG n) (τ n) (pF n) = ccomp F G (PG n) (pG n) s) ∧
              (∀ s' : Hom F G,
                (∀ n : Nat, ccomp F (PF n) (PG n) (τ n) (pF n) = ccomp F G (PG n) (pG n) s') →
                s' = s)) ∧
      (∀ (F G H : Obj) (PF PG PH : Nat → Obj)
          (pF : ∀ n : Nat, Hom F (PF n)) (qF : ∀ n : Nat, Hom (PF (n + 1)) (PF n))
          (pG : ∀ n : Nat, Hom G (PG n)) (qG : ∀ n : Nat, Hom (PG (n + 1)) (PG n))
          (pH : ∀ n : Nat, Hom H (PH n)) (qH : ∀ n : Nat, Hom (PH (n + 1)) (PH n))
          (s : Hom F G) (t : Hom G H)
          (τ : ∀ n : Nat, Hom (PF n) (PG n)) (σ : ∀ n : Nat, Hom (PG n) (PH n))
          (ρ : ∀ n : Nat, Hom (PF n) (PH n)),
          IsGoodwillieTower ccomp IsExc F PF pF qF →
          IsGoodwillieTower ccomp IsExc G PG pG qG →
          IsGoodwillieTower ccomp IsExc H PH pH qH →
          (∀ n : Nat, ccomp F (PF n) (PG n) (τ n) (pF n) = ccomp F G (PG n) (pG n) s) →
          (∀ n : Nat, ccomp G (PG n) (PH n) (σ n) (pG n) = ccomp G H (PH n) (pH n) t) →
          (∀ n : Nat,
            ccomp F (PF n) (PH n) (ρ n) (pF n) =
              ccomp F H (PH n) (pH n) (ccomp F G H t s)) →
          ∀ n : Nat, ρ n = ccomp (PF n) (PG n) (PH n) (σ n) (τ n)) ∧
      (∀ (F G : Obj) (PF PG : Nat → Obj)
          (pF : ∀ n : Nat, Hom F (PF n)) (qF : ∀ n : Nat, Hom (PF (n + 1)) (PF n))
          (pG : ∀ n : Nat, Hom G (PG n)) (qG : ∀ n : Nat, Hom (PG (n + 1)) (PG n))
          (s : Hom F G) (τ : ∀ n : Nat, Hom (PF n) (PG n)),
          IsGoodwillieTower ccomp IsExc F PF pF qF →
          IsGoodwillieTower ccomp IsExc G PG pG qG →
          IsConvergentTower ccomp F PF pF qF →
          IsConvergentTower ccomp G PG pG qG →
          (∀ n : Nat, ccomp F (PF n) (PG n) (τ n) (pF n) = ccomp F G (PG n) (pG n) s) →
          (IsIso cid ccomp s ↔ ∀ n : Nat, IsIso cid ccomp (τ n))) ∧
      (∀ (z : ∀ X Y : Obj, Hom X Y),
          (∀ X Y Z : Obj, ∀ f : Hom Y Z, ccomp X Y Z f (z X Y) = z X Z) →
          ∀ (PF PG DF DG : Nat → Obj)
            (qF : ∀ n : Nat, Hom (PF (n + 1)) (PF n))
            (qG : ∀ n : Nat, Hom (PG (n + 1)) (PG n))
            (iF : ∀ n : Nat, Hom (DF n) (PF (n + 1)))
            (iG : ∀ n : Nat, Hom (DG n) (PG (n + 1)))
            (τ : ∀ n : Nat, Hom (PF n) (PG n)),
            (∀ n : Nat, IsFiber ccomp z (qF n) (iF n)) →
            (∀ n : Nat, IsFiber ccomp z (qG n) (iG n)) →
            IsTowerMor ccomp PF PG qF qG τ →
            ∀ n : Nat,
              ∃ δ : Hom (DF n) (DG n),
                ccomp (DF n) (DG n) (PG (n + 1)) (iG n) δ =
                  ccomp (DF n) (PF (n + 1)) (PG (n + 1)) (τ (n + 1)) (iF n) ∧
                ∀ δ' : Hom (DF n) (DG n),
                  ccomp (DF n) (DG n) (PG (n + 1)) (iG n) δ' =
                    ccomp (DF n) (PF (n + 1)) (PG (n + 1)) (τ (n + 1)) (iF n) →
                  δ' = δ) := by
  intro Obj Hom cid ccomp IsExc hC hM
  obtain ⟨hL, hR, hA⟩ := hC
  -- tower compatibility from the defining equation
  have towc : ∀ (F G : Obj) (PF PG : Nat → Obj)
      (pF : ∀ n : Nat, Hom F (PF n)) (qF : ∀ n : Nat, Hom (PF (n + 1)) (PF n))
      (pG : ∀ n : Nat, Hom G (PG n)) (qG : ∀ n : Nat, Hom (PG (n + 1)) (PG n)),
      IsGoodwillieTower ccomp IsExc F PF pF qF →
      IsGoodwillieTower ccomp IsExc G PG pG qG →
      ∀ (s : Hom F G) (τ : ∀ n : Nat, Hom (PF n) (PG n)),
      (∀ n : Nat, ccomp F (PF n) (PG n) (τ n) (pF n) = ccomp F G (PG n) (pG n) s) →
      IsTowerMor ccomp PF PG qF qG τ := by
    intro F G PF PG pF qF pG qG hF hG s τ hτ n
    apply tow_uniq ccomp IsExc hF (n + 1) (PG n) (hM n _ (hG.1 n))
    rw [← hA, hτ, hA, hG.2.2, ← hA, hF.2.2, hτ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F G PF PG pF qF pG qG hF hG s
    choose τ hτ _ using fun n => hF.2.1 n (PG n) (hG.1 n) (ccomp F G (PG n) (pG n) s)
    refine ⟨τ, towc F G PF PG pF qF pG qG hF hG s τ hτ, hτ, ?_⟩
    intro τ' h' n
    exact tow_uniq ccomp IsExc hF n (PG n) (hG.1 n) _ _ (by rw [h', hτ])
  · intro F G PF PG pF qF pG qG hF hG hGc τ hτ
    obtain ⟨s, hs, hu⟩ := hGc F (fun n => ccomp F (PF n) (PG n) (τ n) (pF n)) (by
      intro n
      rw [hA, hτ n, ← hA, hF.2.2])
    exact ⟨s, fun n => (hs n).symm, fun s' h' => hu s' fun n => (h' n).symm⟩
  · intro F G H PF PG PH pF qF pG qG pH qH s t τ σ ρ hF hG hH hτ hσ hρ n
    apply tow_uniq ccomp IsExc hF n (PH n) (hH.1 n)
    rw [hρ, ← hA, hτ, hA _ _ _ _ (σ n), hσ, hA]
  · intro F G PF PG pF qF pG qG s τ hF hG hFc hGc hτ
    have htow := towc F G PF PG pF qF pG qG hF hG s τ hτ
    constructor
    · rintro ⟨g, hg1, hg2⟩ n
      choose σ hσ _ using fun n => hG.2.1 n (PF n) (hF.1 n) (ccomp G F (PF n) (pF n) g)
      refine ⟨σ n, ?_, ?_⟩
      · apply tow_uniq ccomp IsExc hF n (PF n) (hF.1 n)
        rw [← hA, hτ, hA, hσ, ← hA, hg1, hR, hL]
      · apply tow_uniq ccomp IsExc hG n (PG n) (hG.1 n)
        rw [← hA, hσ, hA, hτ, ← hA, hg2, hR, hL]
    · intro hiso
      choose σ hσ1 hσ2 using hiso
      -- σ is a tower morphism
      have hσt : ∀ n, ccomp (PG (n + 1)) (PF (n + 1)) (PF n) (qF n) (σ (n + 1)) =
          ccomp (PG (n + 1)) (PG n) (PF n) (σ n) (qG n) := by
        intro n
        have e1 : ccomp (PG (n + 1)) (PF (n + 1)) (PF n) (qF n) (σ (n + 1)) =
            ccomp (PG (n + 1)) (PF n) (PF n)
              (ccomp (PF n) (PG n) (PF n) (σ n) (τ n))
              (ccomp (PG (n + 1)) (PF (n + 1)) (PF n) (qF n) (σ (n + 1))) := by
          rw [hσ1, hL]
        rw [e1, ← hA, hA (PG (n+1)) (PF (n+1)) (PF n) (PG n) (τ n) (qF n), ← htow n,
          ← hA _ _ _ _ (qG n) (τ (n+1)) (σ (n+1)), hσ2, hR]
      obtain ⟨g, hg, -⟩ := hFc G (fun n => ccomp G (PG n) (PF n) (σ n) (pG n)) (by
        intro n
        rw [hA, hσt n, ← hA, hG.2.2])
      refine ⟨g, ?_, ?_⟩
      · obtain ⟨e, -, he⟩ := hFc F pF hF.2.2
        rw [he (ccomp F G F g s), he (cid F) (fun n => hR _ _ _)]
        intro n
        rw [hA, hg n, ← hA, ← hτ, hA, hσ1, hL]
      · obtain ⟨e, -, he⟩ := hGc G pG hG.2.2
        rw [he (ccomp G F G s g), he (cid G) (fun n => hR _ _ _)]
        intro n
        rw [hA, ← hτ, ← hA, hg n, hA, hσ2, hL]
  · intro z hz PF PG DF DG qF qG iF iG τ hF hG htow n
    obtain ⟨d, hd, hu⟩ := (hG n).2 (DF n) (ccomp (DF n) (PF (n + 1)) (PG (n + 1)) (τ (n + 1)) (iF n))
      (by rw [hA, htow n, ← hA, (hF n).1, hz])
    exact ⟨d, hd, hu⟩


end OMA.S_mo_169074

theorem OMA.solution : type_of% @OMA.S_mo_169074.main := OMA.S_mo_169074.helper_all

import OMAStatements.S_mo_234144
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_234144

def x240_hornMap {X Y : SSet} (g : SMap X Y) {n : Nat} {k : Fin (n + 1)} (a : Horn X n k) :
    Horn Y n k where
  face f h := g.fn _ (a.face f h)
  nat f g' h hg := by rw [a.nat f g' h hg, g.nat]

def x240_lim (T : Tower) : SSet where
  obj n := {x : ∀ r, (T.stage r).obj n // ∀ r, (T.down r).fn n (x (r + 1)) = x r}
  res f x := ⟨fun r => (T.stage r).res f (x.1 r), fun r => by rw [(T.down r).nat, x.2 r]⟩
  rid n x := by
    apply Subtype.ext; funext r; exact (T.stage r).rid n (x.1 r)
  comp g f x := by
    apply Subtype.ext; funext r; exact (T.stage r).comp g f (x.1 r)

def x240_proj (T : Tower) (r : Nat) : SMap (x240_lim T) (T.stage r) where
  fn _ x := x.1 r
  nat _ _ := rfl

theorem x240_exists (T : Tower) : ∃ (L : SSet) (π : ∀ r, SMap L (T.stage r)), LimitCone T L π := by
  refine ⟨x240_lim T, x240_proj T, ?_, ?_, ?_⟩
  · intro n x r; exact x.2 r
  · intro n x hx; exact ⟨⟨x, hx⟩, fun r => rfl⟩
  · intro n x y h; apply Subtype.ext; funext r; exact h r

theorem x240_kan (T : Tower) (h0 : Kan (T.stage 0)) (hF : ∀ r, KanFibration (T.down r))
    (L : SSet) (π : ∀ r, SMap L (T.stage r)) (hL : LimitCone T L π) : Kan L := by
  intro n hn k a
  let A : ∀ r, Horn (T.stage r) n k := fun r => x240_hornMap (π r) a
  have base : Nonempty {x // Fills (A 0) x} := by
    obtain ⟨x, hx⟩ := h0 n hn k (A 0)
    exact ⟨⟨x, hx⟩⟩
  have step : ∀ r (y : {x // Fills (A r) x}),
      ∃ x' : {x // Fills (A (r + 1)) x}, (T.down r).fn n x'.1 = y.1 := by
    intro r y
    have hc : ∀ m (f : SimplexMap m n) (h : InHorn k f),
        (T.stage r).res f y.1 = (T.down r).fn m ((A (r + 1)).face f h) := by
      intro m f h
      rw [y.2 m f h]
      show (π r).fn m (a.face f h) = (T.down r).fn m ((π (r + 1)).fn m (a.face f h))
      rw [hL.1]
    obtain ⟨x, hx1, hx2⟩ := hF r n hn k (A (r + 1)) y.1 hc
    exact ⟨⟨x, hx1⟩, hx2⟩
  let seq : ∀ r, {x // Fills (A r) x} := fun r =>
    Nat.rec (motive := fun r => {x // Fills (A r) x}) (Classical.choice base)
      (fun r y => Classical.choose (step r y)) r
  have hseq : ∀ r, (T.down r).fn n (seq (r + 1)).1 = (seq r).1 := by
    intro r
    exact Classical.choose_spec (step r (seq r))
  obtain ⟨y, hy⟩ := hL.2.1 n (fun r => (seq r).1) hseq
  refine ⟨y, fun m f h => ?_⟩
  apply hL.2.2
  intro r
  rw [(π r).nat, hy r]
  exact (seq r).2 m f h

theorem x240_sol : ∀ T : Tower,
    (∃ (L : SSet) (π : ∀ r, SMap L (T.stage r)), LimitCone T L π) ∧
    (Kan (T.stage 0) → (∀ r, KanFibration (T.down r)) →
     ∀ (L : SSet) (π : ∀ r, SMap L (T.stage r)), LimitCone T L π → Kan L) :=
  fun T => ⟨x240_exists T, x240_kan T⟩

end OMA.S_mo_234144

theorem OMA.solution : type_of% @OMA.S_mo_234144.main := OMA.S_mo_234144.x240_sol

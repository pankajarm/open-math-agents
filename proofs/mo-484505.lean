import OMAStatements.S_mo_484505
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_484505

theorem lob_rule_aux {Atom I : Type*} (φ : IForm Atom I)
    (h : IPrv (.imp (.box φ) φ)) : IPrv φ :=
  IPrv.mp h (IPrv.mp (IPrv.ax_lob φ) (IPrv.nec h))

theorem box_conj_aux {Atom I : Type*} (φ : I → IForm Atom I) :
    IPrv (.imp (.box (.conj φ)) (.conj (fun i => .box (φ i)))) :=
  IPrv.r_conj_intro _ _ (fun i => IPrv.mp (IPrv.ax_K _ _) (IPrv.nec (IPrv.ax_conj_elim φ i)))

theorem sound_aux {Atom I W : Type*} (R : W → W → Prop)
    (htr : ∀ x y z, R x y → R y z → R x z)
    (hwf : WellFounded (fun y x => R x y))
    (V : Atom → W → Prop) (φ : IForm Atom I) (hp : IPrv φ) : ∀ w, eval V R φ w := by
  induction hp with
  | ax_k φ ψ => intro w; simp only [eval]; intro a _; exact a
  | ax_s φ ψ χ => intro w; simp only [eval]; intro a b c; exact a c (b c)
  | ax_dne φ => intro w; simp only [eval]; intro a; by_contra hc; exact a hc
  | ax_conj_elim φ i => intro w; simp only [eval]; intro a; exact a i
  | r_conj_intro ψ φ _ ih => intro w; simp only [eval]; intro a i; exact ih i w a
  | ax_K φ ψ => intro w; simp only [eval]; intro a b v hv; exact a v hv (b v hv)
  | ax_4 φ => intro w; simp only [eval]; intro a v hv u hu; exact a u (htr _ _ _ hv hu)
  | ax_lob φ =>
    intro w; simp only [eval]; intro a v hv
    induction v using hwf.induction with
    | h x ih =>
      exact a x hv (fun u hu => ih u hu (htr _ _ _ hv hu))
  | mp _ _ ih1 ih2 => intro w; exact ih1 w (ih2 w)
  | nec _ ih => intro w; simp only [eval]; intro v _; exact ih v

theorem frame_aux {Atom I W : Type*} (a : Atom) (R : W → W → Prop)
    (h : ∀ (V : Atom → W → Prop) (w : W),
      eval V R (.imp (.box (.imp (.box (.var a)) (.var a))) (.box (.var a)) : IForm Atom I) w) :
    (∀ x y z, R x y → R y z → R x z) ∧ (¬ ∃ f : Nat → W, ∀ n, R (f n) (f (n + 1))) := by
  constructor
  · intro x y z hxy hyz
    by_contra hxz
    have := h (fun _ u => u ≠ y ∧ u ≠ z) x
    simp only [eval] at this
    have key := this (by
      intro u hu hb
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact (hb z hyz).2 rfl
      · rintro rfl
        exact hxz hu) y hxy
    exact key.1 rfl
  · rintro ⟨f, hf⟩
    have := h (fun _ u => ¬ ∃ n, u = f n) (f 0)
    simp only [eval] at this
    have key := this (by
      rintro u hu hb ⟨n, rfl⟩
      exact hb (f (n + 1)) (hf n) ⟨n + 1, rfl⟩) (f 1) (hf 0)
    exact key ⟨1, rfl⟩

theorem abstract_lob_aux {L : Type*} (imp : L → L → L) (Pr : L → L) (Thm : L → Prop)
    (hmp : ∀ p q, Thm (imp p q) → Thm p → Thm q)
    (hnec : ∀ p, Thm p → Thm (Pr p))
    (hK : ∀ p q, Thm (imp (Pr (imp p q)) (imp (Pr p) (Pr q))))
    (h4 : ∀ p, Thm (imp (Pr p) (Pr (Pr p))))
    (hS : ∀ p q r, Thm (imp p (imp q r)) → Thm (imp (imp p q) (imp p r)))
    (hk : ∀ p q, Thm (imp p (imp q p)))
    (hdiag : ∀ φ, ∃ ψ, Thm (imp ψ (imp (Pr ψ) φ)) ∧ Thm (imp (imp (Pr ψ) φ) ψ))
    (φ : L) (hφ : Thm (imp (Pr φ) φ)) : Thm φ := by
  have syl : ∀ a b c, Thm (imp a b) → Thm (imp b c) → Thm (imp a c) := by
    intro a b c hab hbc
    exact hmp _ _ (hS _ _ _ (hmp _ _ (hk _ _) hbc)) hab
  obtain ⟨ψ, h1, h2⟩ := hdiag φ
  have s2 : Thm (imp (Pr ψ) (Pr (imp (Pr ψ) φ))) := hmp _ _ (hK _ _) (hnec _ h1)
  have s3 : Thm (imp (Pr ψ) (imp (Pr (Pr ψ)) (Pr φ))) := syl _ _ _ s2 (hK _ _)
  have s4 : Thm (imp (Pr ψ) (Pr φ)) := hmp _ _ (hS _ _ _ s3) (h4 _)
  have s5 : Thm (imp (Pr ψ) φ) := syl _ _ _ s4 hφ
  have s6 : Thm ψ := hmp _ _ h2 s5
  exact hmp _ _ s5 (hnec _ s6)

theorem all_aux :
    (∀ {Atom I : Type*} (φ : IForm Atom I),
        (IPrv (.imp (.box φ) φ) → IPrv φ) ∧
        (IPrv (.imp (.box (.bot : IForm Atom I)) .bot) → IPrv (.bot : IForm Atom I))) ∧
    (∀ {Atom I : Type*} (φ : I → IForm Atom I),
        IPrv (.imp (.box (.conj φ)) (.conj (fun i => .box (φ i))))) ∧
    (∀ {Atom I W : Type*} (R : W → W → Prop)
        (_ : ∀ x y z, R x y → R y z → R x z)
        (_ : WellFounded (fun y x => R x y))
        (V : Atom → W → Prop) (φ : IForm Atom I) (w : W),
        (IPrv φ → eval V R φ w) ∧
        ∀ (ψ : I → IForm Atom I),
          eval V R (.box (.conj ψ)) w ↔ eval V R (.conj (fun i => .box (ψ i))) w) ∧
    (∀ {Atom I W : Type*} (a : Atom) (R : W → W → Prop),
        (∀ (V : Atom → W → Prop) (w : W),
          eval V R (.imp (.box (.imp (.box (.var a)) (.var a))) (.box (.var a)) : IForm Atom I) w) →
        (∀ x y z, R x y → R y z → R x z) ∧
        (¬ ∃ f : Nat → W, ∀ n, R (f n) (f (n + 1)))) ∧
    (∀ {L : Type*} (imp : L → L → L) (Pr : L → L) (Thm : L → Prop),
        (∀ p q, Thm (imp p q) → Thm p → Thm q) →
        (∀ p, Thm p → Thm (Pr p)) →
        (∀ p q, Thm (imp (Pr (imp p q)) (imp (Pr p) (Pr q)))) →
        (∀ p, Thm (imp (Pr p) (Pr (Pr p)))) →
        (∀ p q r, Thm (imp p (imp q r)) → Thm (imp (imp p q) (imp p r))) →
        (∀ p q, Thm (imp p (imp q p))) →
        (∀ φ, ∃ ψ, Thm (imp ψ (imp (Pr ψ) φ)) ∧ Thm (imp (imp (Pr ψ) φ) ψ)) →
        ∀ φ, Thm (imp (Pr φ) φ) → Thm φ) := by
  refine ⟨fun φ => ⟨lob_rule_aux φ, lob_rule_aux _⟩, fun φ => box_conj_aux φ, ?_,
    fun a R h => frame_aux a R h, fun imp Pr Thm => abstract_lob_aux imp Pr Thm⟩
  intro Atom I W R htr hwf V φ w
  refine ⟨fun hp => sound_aux R htr hwf V φ hp w, fun ψ => ?_⟩
  simp only [eval]
  exact ⟨fun h i v hv => h v hv i, fun h v hv i => h i v hv⟩

end OMA.S_mo_484505

theorem OMA.solution : type_of% @OMA.S_mo_484505.main := OMA.S_mo_484505.all_aux

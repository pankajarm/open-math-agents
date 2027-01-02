import OMAStatements.S_mo_426736_c2
open OMA.S_mo_426736_c2

namespace Rapid426736

private theorem evalPlot {I H : Type} {B : Region (Region I)} {q : ℚ → H}
    {near : ℕ → H → H → Prop}
    (connected : ∀ U C, B U → Covers B C U → ∀ x y, U x → U y → Chain C x y)
    (sep : ∀ a b, (∀ n, ∃ z, near n a z ∧ near n b z) → a = b)
    {U : Region I} {f : I → H} (p : Plot B q near U f) :
    ∀ x, U x → Point q near (f x) ∧ ∀ y, U y → f x = f y := by
  induction p with
  | rat r _ =>
    intro x _
    exact ⟨Point.rat r, fun _ _ => rfl⟩
  | restrict _ _ sub same ih =>
    intro x hx
    obtain ⟨px, e⟩ := ih x (sub x hx)
    rw [← same x hx]
    exact ⟨px, fun y hy => (e y (sub y hy)).trans (same y hy)⟩
  | @glue U C f basic cover _ ih =>
    intro x hx
    obtain ⟨V, hV, xv⟩ := cover.2 x hx
    refine ⟨(ih V hV x xv).1, ?_⟩
    intro y hy
    have chain := connected U C basic cover x y hx hy
    clear hy
    induction chain with
    | start => rfl
    | step _ hW u v e => exact e.trans ((ih _ hW _ u).2 _ v)
  | @lim U f s _ limit ih =>
    intro x hx
    refine ⟨Point.lim (s := fun n => s n x) (fun n => (ih n x hx).1) (limit x hx), ?_⟩
    intro y hy
    apply sep
    intro n
    refine ⟨s n x, (limit x hx).2 n, ?_⟩
    rw [(ih n x hx).2 y hy]
    exact (limit y hy).2 n

private theorem constantPlot {I H : Type} {B : Region (Region I)} {q : ℚ → H}
    {near : ℕ → H → H → Prop} {U : Region I} (hU : B U)
    {a : H} (p : Point q near a) : Plot B q near U (fun _ => a) := by
  induction p with
  | rat r => exact Plot.rat r hU
  | @lim s _ _ h ih => exact Plot.lim (s := fun n _ => s n) ih (fun _ _ => h)

end Rapid426736

theorem OMA.solution : type_of% @OMA.S_mo_426736_c2.main := by
  intro I H B q near connected sep U hU x hx f
  constructor
  · intro p
    exact Rapid426736.evalPlot connected sep p x hx
  · intro h
    exact Plot.restrict (Rapid426736.constantPlot hU h.1) hU (fun _ u => u) h.2

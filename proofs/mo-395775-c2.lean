import OMAStatements.S_mo_395775_c2
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.CharP.Basic

open OMA.S_mo_395775_c2

private theorem powerRule {B : Type} [Ring B] (D : ParityData B)
    (x : B) (hx : D.E x) (n : ℕ) :
    D.d (x ^ (n+1)) = (n+1) • (D.d x * x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' x (n+1), D.rule x hx, ih, mul_smul_comm,
        ← mul_assoc x (D.d x), D.central x hx (D.d x),
        mul_assoc (D.d x) x, ← pow_succ', add_comm,
        add_nsmul _ (n+1) 1, one_nsmul]

theorem OMA.solution : type_of% @OMA.S_mo_395775_c2.main := by
  intro p hp A B P _ _ _ _ hinj D i hi
  have rigid : ∀ f g : B →+* P, Kills D f → Kills D g →
      (∀ a, f (i a) = g (i a)) → f = g := by
    intro f g hf hg hagree
    apply RingHom.ext
    intro b
    obtain ⟨x, y, hx, hy, rfl⟩ := D.split b
    rw [map_add, map_add, hf.1 y hy, hg.1 y hy, add_zero, add_zero]
    apply hinj
    change f x ^ p = g x ^ p
    have hc : D.d (x ^ p) = 0 := by
      cases p with
      | zero => exact (Nat.lt_irrefl _ hp).elim
      | succ n =>
        rw [powerRule D x hx, nsmul_eq_mul, CharP.cast_eq_zero B (n+1), zero_mul]
    obtain ⟨a, z, hz⟩ := hi _ hc
    rw [← map_pow, ← map_pow, hz, map_add, map_add, hf.2, hg.2, hagree]
  refine ⟨rigid, ?_⟩
  intro X _ f g u v hf hg hsq
  have eq : f.comp v = g.comp v := by
    apply rigid _ _ hf hg
    intro a
    change f (v (i a)) = g (v (i a))
    rw [hsq]
    exact (u a).property
  have mem : ∀ b, v b ∈ f.eqLocus g := fun b =>
    DFunLike.congr_fun eq b
  refine ⟨v.codRestrict _ mem, ⟨?_, fun _ => rfl⟩, ?_⟩
  · intro a
    exact Subtype.ext (hsq a)
  · intro w hw
    apply RingHom.ext
    intro b
    exact Subtype.ext (hw.2 b)

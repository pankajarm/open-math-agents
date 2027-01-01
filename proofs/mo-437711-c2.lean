import OMAStatements.S_mo_437711_c2
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Action.Defs

open OMA.S_mo_437711_c2

theorem OMA.solution : type_of% @OMA.S_mo_437711_c2.main := by
  intro n X E A R _ _ _ _ _ _ _ _ q hq surj fib
  classical
  let z : E := Classical.choice (inferInstance : Nonempty E)
  choose r hr using surj
  let lift (f : Labels n A → R) (p : (Fin n → X) × E) :=
    f (Quot.mk reorder (q ∘ p.1))
  have resp (f : Labels n A → R) : ∀ p p', orbit p p' → lift f p = lift f p' := by
    rintro p _ ⟨σ, rfl⟩
    exact congrArg f (Quot.sound ⟨σ, rfl⟩)
  have cc (f : Labels n A → R) : Continuous (lift f) :=
    (continuous_of_discreteTopology (f := fun a : Fin n → A => f (Quot.mk reorder a))).comp
      (continuous_pi fun i => hq.comp ((continuous_apply i).comp continuous_fst))
  let F : (Labels n A → R) → C(Borel n X E, R) := fun f =>
    ⟨Quot.lift (lift f) (resp f), continuous_quot_lift _ (cc f)⟩
  have inj : Function.Injective F := by
    intro f g he
    funext a
    induction a using Quot.inductionOn with
    | _ a =>
      have h := DFunLike.congr_fun he (Quot.mk orbit (r ∘ a, z))
      change f (Quot.mk reorder (q ∘ (r ∘ a))) = g (Quot.mk reorder (q ∘ (r ∘ a))) at h
      have eq : q ∘ (r ∘ a) = a := funext fun i => hr _
      rwa [eq] at h
  have onto : Function.Surjective F := by
    intro g
    let H (x : Fin n → X) (e : E) := g (Quot.mk orbit (x, e))
    have same (x y : Fin n → X) (u v : E) (he : ∀ i, q (x i) = q (y i)) :
        H x u = H y v := by
      have h1 : Joined x y := Joined.pi fun i => fib _ _ (he i)
      have h2 : Joined u v := PathConnectedSpace.joined _ _
      obtain ⟨γ⟩ := h1.prod h2
      have hh : Continuous (fun t => g (Quot.mk orbit (γ t))) :=
        g.continuous.comp (continuous_quot_mk.comp γ.continuous)
      have ht := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
        hh (x := 0) (y := 1)
      simpa [H] using ht
    let h (a : Fin n → A) := H (r ∘ a) z
    have respH : ∀ a b, reorder a b → h a = h b := by
      rintro a _ ⟨σ, rfl⟩
      exact (congrArg g (Quot.sound (show orbit (r ∘ a, z)
        ((r ∘ a) ∘ σ.symm, σ • z) from ⟨σ, rfl⟩))).trans
          (same ((r ∘ a) ∘ σ.symm) (r ∘ (a ∘ σ.symm)) (σ • z) z (fun _ => rfl))
    refine ⟨Quot.lift h respH, ?_⟩
    apply ContinuousMap.ext
    intro p
    induction p using Quot.inductionOn with
    | _ p => exact same (r ∘ (q ∘ p.1)) p.1 z p.2 (fun _ => hr _)
  exact ⟨Equiv.ofBijective F ⟨inj, onto⟩, fun _ _ _ => rfl⟩

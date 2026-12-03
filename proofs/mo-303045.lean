import OMAStatements.S_mo_303045
import Mathlib

namespace OMA.W251

open OMA.S_mo_303045

def ar : Fin 4 → ℕ
  | 0 => 1
  | 1 => 1
  | _ => 0

instance ie2 : IsEmpty (Fin (ar 2)) := ⟨fun i => Fin.elim0 (i : Fin 0)⟩
instance ie3 : IsEmpty (Fin (ar 3)) := ⟨fun i => Fin.elim0 (i : Fin 0)⟩
@[simp] lemma ar0 : ar 0 = 1 := rfl
@[simp] lemma ar1 : ar 1 = 1 := rfl

def B : Term ar := Term.agent 2 (fun i => isEmptyElim i)
def X : Term ar := Term.agent 3 (fun i => isEmptyElim i)

def R : (a b : Fin 4) → Option (Pattern a b ar)
  | 0, 2 => some ⟨fun _ => X, fun i => isEmptyElim i⟩
  | 1, 2 => some ⟨fun _ => X, fun i => isEmptyElim i⟩
  | _, _ => none

def cnt (L : Fin 4) : Term ar → ℕ
  | .var _ => 0
  | .agent a args => (if a = L then 1 else 0) + ∑ i, cnt L (args i)

lemma cnt_rename (L : Fin 4) (ρ : ℕ → ℕ) : ∀ t : Term ar, cnt L (t.rename ρ) = cnt L t
  | .var _ => by simp [Term.rename, cnt]
  | .agent a args => by
      simp only [Term.rename, cnt]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => cnt_rename L ρ (args i))

lemma names_X (x : ℕ) : X.names x = 0 := by simp [X, Term.names]

lemma R_spec : ∀ a b p, R a b = some p →
    (a = 0 ∨ a = 1) ∧ b = 2 ∧
    (∀ L, (∑ i, cnt L (p.left i)) + (∑ i, cnt L (p.right i)) = if L = 3 then 1 else 0) ∧
    ∀ x, p.names x = 0 := by
  intro a b p h
  fin_cases a <;> fin_cases b <;> simp [R] at h ⊢ <;> subst h <;>
    simp [cnt, X, Pattern.names, Term.names] <;>
    intro L <;> fin_cases L <;> rfl

def S : System ar where
  rule := R
  uniqueOrientation := by
    intro a b hab h
    fin_cases a <;> fin_cases b <;> simp_all [R]
  linear := by
    intro a b p h x
    left; exact (R_spec a b p h).2.2.2 x

def ccnt (L : Fin 4) (c : Config ar) : ℕ :=
  (c.interface.map (cnt L)).sum + (c.equations.map (fun e => cnt L e.1 + cnt L e.2)).sum

lemma ccnt_rename (L : Fin 4) (c : Config ar) (ρ : ℕ → ℕ) : ccnt L (c.rename ρ) = ccnt L c := by
  simp [ccnt, Config.rename, Function.comp_def, cnt_rename]

lemma cnt_subst (L : Fin 4) {x : ℕ} {u t t' : Term ar} (h : Term.SubstOnce x u t t') :
    cnt L t' = cnt L t + cnt L u := by
  induction h with
  | here => simp [cnt]
  | @down a args i t h ih =>
    simp only [cnt]
    have e1 : (fun j => cnt L (Function.update args i t j)) =
        Function.update (fun j => cnt L (args j)) i (cnt L t) := by
      funext j; by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [e1, Finset.sum_update_of_mem (Finset.mem_univ i), ih,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [Finset.sdiff_singleton_eq_erase]
    ring

lemma move_cnt {s t : Config ar} (h : Move S s t) :
    ccnt 0 t ≤ ccnt 0 s ∧ ccnt 0 s + ccnt 3 s ≤ ccnt 0 t + ccnt 3 t := by
  have key : (∀ L, ccnt L t = ccnt L s) ∨
      (ccnt 0 t ≤ ccnt 0 s ∧ ccnt 0 s + ccnt 3 s ≤ ccnt 0 t + ccnt 3 t) := by
    cases h with
    | permute hp =>
      left; intro L
      simp only [ccnt]
      rw [(hp.map _).sum_eq]
    | flipEq =>
      left; intro L
      simp [ccnt]; ring
    | rename hx hy =>
      left; intro L; exact ccnt_rename L _ _
    | collect hs =>
      left; intro L
      simp [ccnt, cnt_subst L hs, cnt]; ring
    | indirect hs =>
      left; intro L
      simp [ccnt, cnt_subst L hs, cnt]; ring
    | @interact I E a b args args' p hr ρ fresh =>
      right
      obtain ⟨ha, hb, hout, -⟩ := R_spec a b p hr
      have hL : ∀ L, ccnt L ⟨I, List.ofFn (fun i => (args i, (p.left i).rename ρ)) ++
          List.ofFn (fun i => (args' i, (p.right i).rename ρ)) ++ E⟩ + ((if a = L then 1 else 0)
          + (if b = L then 1 else 0)) =
          ccnt L ⟨I, (.agent a args, .agent b args') :: E⟩ + (if L = 3 then 1 else 0) := by
        intro L
        have := hout L
        simp only [ccnt, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_ofFn, List.sum_ofFn, Function.comp_def, cnt_rename, cnt,
          Finset.sum_add_distrib]
        omega
      have h0 := hL 0
      have h3 := hL 3
      subst hb
      rcases ha with rfl | rfl
      · have e0 : ((if (0:Fin 4) = 0 then 1 else 0) + (if (2:Fin 4) = 0 then 1 else 0) : ℕ) = 1 := by decide
        have e3 : ((if (0:Fin 4) = 3 then 1 else 0) + (if (2:Fin 4) = 3 then 1 else 0) : ℕ) = 0 := by decide
        have f0 : (if (0:Fin 4) = 3 then 1 else 0 : ℕ) = 0 := by decide
        have f3 : (if (3:Fin 4) = 3 then 1 else 0 : ℕ) = 1 := by decide
        rw [e0, f0] at h0; rw [e3, f3] at h3; omega
      · have e0 : ((if (1:Fin 4) = 0 then 1 else 0) + (if (2:Fin 4) = 0 then 1 else 0) : ℕ) = 0 := by decide
        have e3 : ((if (1:Fin 4) = 3 then 1 else 0) + (if (2:Fin 4) = 3 then 1 else 0) : ℕ) = 0 := by decide
        have f0 : (if (0:Fin 4) = 3 then 1 else 0 : ℕ) = 0 := by decide
        have f3 : (if (3:Fin 4) = 3 then 1 else 0 : ℕ) = 1 := by decide
        rw [e0, f0] at h0; rw [e3, f3] at h3; omega
  rcases key with k | k
  · rw [k 0, k 3]; exact ⟨le_rfl, le_rfl⟩
  · exact k

lemma reaches_cnt {s t : Config ar} (h : Reaches S s t) :
    ccnt 0 t ≤ ccnt 0 s ∧ ccnt 0 s + ccnt 3 s ≤ ccnt 0 t + ccnt 3 t := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | tail _ hst ih =>
    have := move_cnt hst.1
    omega

def c1 : Config ar := ⟨[], [(Term.agent 0 (fun _ => B), B)]⟩
def c2 : Config ar := ⟨[], [(Term.agent 1 (fun _ => B), B)]⟩
def c0 : Config ar := ⟨[], List.ofFn (fun _ : Fin (ar 0) => (B, X.rename (Equiv.refl ℕ))) ++
  List.ofFn (fun i : Fin (ar 2) => ((isEmptyElim i : Term ar), (isEmptyElim i : Term ar).rename (Equiv.refl ℕ))) ++ []⟩

lemma lin1 : c1.Linear := by intro x; simp [c1, Config.names, Term.names, B]
lemma lin2 : c2.Linear := by intro x; simp [c2, Config.names, Term.names, B]

lemma X_rename (ρ : ℕ → ℕ) : X.rename ρ = X := by
  simp only [X, Term.rename]; congr 1; funext i; exact i.elim0

lemma lin0 : c0.Linear := by intro x; simp [c0, Config.names, Term.names, B, X_rename, names_X, List.sum_ofFn]

lemma step1 : Reaches S c1 c0 := by
  refine Relation.ReflTransGen.single ⟨?_, lin1, lin0⟩
  have hr : S.rule 0 2 = some ⟨fun _ => X, fun i => isEmptyElim i⟩ := rfl
  have := Move.interact (S := S) (I := []) (E := []) (args := fun _ => B)
    (args' := fun i => isEmptyElim i) hr (Equiv.refl ℕ) (by intro x hx; simp [Pattern.names, names_X] at hx)
  exact this

lemma step2 : Reaches S c2 c0 := by
  refine Relation.ReflTransGen.single ⟨?_, lin2, lin0⟩
  have hr : S.rule 1 2 = some ⟨fun _ => X, fun i => isEmptyElim i⟩ := rfl
  have := Move.interact (S := S) (I := []) (E := []) (args := fun _ => B)
    (args' := fun i => isEmptyElim i) hr (Equiv.refl ℕ) (by intro x hx; simp [Pattern.names, names_X] at hx)
  exact this

end OMA.W251

theorem OMA.solution : type_of% @OMA.S_mo_303045.main := by
  refine ⟨4, OMA.W251.ar, OMA.W251.S, OMA.W251.c1, OMA.W251.c2, OMA.W251.c0,
    OMA.W251.lin1, OMA.W251.lin2, OMA.W251.lin0, OMA.W251.step1, OMA.W251.step2, ?_⟩
  rintro ⟨d, -, h1, h2⟩
  have a1 := OMA.W251.reaches_cnt h1
  have a2 := OMA.W251.reaches_cnt h2
  have e1 : OMA.W251.ccnt 0 OMA.W251.c1 = 1 := by decide
  have e2 : OMA.W251.ccnt 0 OMA.W251.c2 = 0 := by decide
  have e3 : OMA.W251.ccnt 3 OMA.W251.c2 = 0 := by decide
  omega


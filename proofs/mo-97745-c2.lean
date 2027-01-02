import OMAStatements.S_mo_97745_c2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_97745_c2 MeasureTheory Metric
noncomputable section
namespace FlatHarmonic

variable {n : ℕ} {G I : Type}

lemma weakConstant {f : Pt n → ℂ} (h : harmonic f) (x : Pt n) : f x = f 0 := by
  have hc := h.1.continuous_fderiv (by simp)
  have hd := h.1.differentiable (by simp)
  apply is_const_of_fderiv_eq_zero hd _ x 0
  intro a
  let F := fun y => ∑ i, Complex.normSq (grad f y i)
  have c : Continuous F := continuous_finsetSum _ fun i _ =>
    Complex.continuous_normSq.comp (hc.clm_apply continuous_const)
  have nn : 0 ≤ F := fun y => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have int : IntegrableOn F (ball a (1/2:ℝ)) :=
    (c.continuousOn.integrableOn_compact (isCompact_closedBall a (1/2:ℝ))).mono_set
      ball_subset_closedBall
  have zero : (∫ y in ball a (1/2:ℝ), F y) = 0 := by
    simpa [F,Complex.mul_conj] using h.2.2 a f h.1 h.2.1
  have ae := (integral_eq_zero_iff_of_nonneg nn int).mp zero
  have point : F a = 0 := Measure.eqOn_open_of_ae_eq ae isOpen_ball c.continuousOn
    continuous_zero.continuousOn (mem_ball_self (by norm_num))
  have gi (i : Fin n × Bool) : grad f a i = 0 := Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (grad f a k))).mp
      point i (Finset.mem_univ _))
  apply ContinuousLinearMap.ext
  intro u
  rw [← Finset.univ_sum_single u, map_sum, ContinuousLinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  have ee : Pi.single i (u i) = u i • (Pi.single i 1 : Pt n) := by
    funext j
    by_cases he : j = i <;> simp [Pi.single_apply,he]
  rw [ee, map_smul]
  exact (congrArg (fun v : ℂ => u i • v) (gi i)).trans (smul_zero _)

lemma fixed [Group G] (D : Deck G n) (w : G → I → ℂ) (u : I × I → Pt n → ℂ) :
    u ∈ forms D w ↔ (∀ j x, u j x = u j 0) ∧
      (∀ j, u j 0 ≠ 0 → ∀ g, w g j.1 = w g j.2) := by
  constructor
  · rintro ⟨hh,he⟩
    have c (j x) := weakConstant (hh j) x
    refine ⟨c,fun j hj g => mul_right_cancel₀ hj ?_⟩
    have := he g j 0
    rwa [c j (affine _ _ _)] at this
  · rintro ⟨c,e⟩
    constructor
    · intro j
      rw [show u j = fun _ => u j 0 from funext (c j)]
      refine ⟨contDiff_const, fun _ _ _ => rfl, ?_⟩
      intro a v _ _
      simp [grad]
    · intro g j x
      rw [c j x,c j (affine _ _ _)]
      by_cases hz : u j 0 = 0
      · simp [hz]
      · rw [e j hz g]

open scoped Classical

def agree (w : G → I → ℂ) (j : I × I) : Prop := ∀ g, w g j.1 = w g j.2

abbrev Match (w : G → I → ℂ) := {j // agree w j}

def extend (n : ℕ) (w : G → I → ℂ) : (Match w → ℂ) →ₗ[ℂ] (I × I → Pt n → ℂ) where
  toFun f j _ := if h : agree w j then f ⟨j,h⟩ else 0
  map_add' := by
    intro f g; funext j _
    by_cases h : agree w j <;> simp [h]
  map_smul' := by
    intro c f; funext j _
    by_cases h : agree w j <;> simp [h]

lemma fromMatch (n : ℕ) (w : G → I → ℂ) : Function.Injective (extend n w) := by
  intro f g e
  funext j
  have he := congrFun (congrFun e j.val) 0
  simpa [extend, j.property] using he

lemma dim [Group G] [Fintype I] (D : Deck G n) (w : G → I → ℂ) :
    flatHodge D w = Fintype.card (Match w) := by
  have e : Submodule.span ℂ (forms D w) = LinearMap.range (extend n w) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro u hu
      obtain ⟨c,h⟩ := (fixed D w u).mp hu
      refine ⟨fun j => u j.val 0, ?_⟩
      funext j x
      by_cases e : agree w j
      · simp [extend,e,c j x]
      · have z : u j 0 = 0 := by
          by_contra hz
          exact e (h j hz)
        simp [extend,e,c j x,z]
    · rintro _ ⟨f,rfl⟩
      apply Submodule.subset_span
      rw [fixed]
      refine ⟨fun _ _ => rfl, ?_⟩
      intro j nz
      by_cases h : agree w j
      · exact h
      · simp [extend,h] at nz
  rw [flatHodge, e, LinearMap.finrank_range_of_inj (fromMatch _ _),
    Module.finrank_fintype_fun_eq_card]

def edge (i j : Fin n) (h : i ≠ j) : Two n :=
  ⟨(min i j,max i j),by
    change min i j < max i j
    rcases lt_or_gt_of_ne h with h|h
    · rw [min_eq_left h.le,max_eq_right h.le]; exact h
    · rw [min_eq_right h.le,max_eq_left h.le]; exact h⟩

lemma edge_eq {i j a b : Fin n} {h : i ≠ j} {h' : a ≠ b}
    (e : edge i j h = edge a b h') : i = a ∧ j = b ∨ i = b ∧ j = a := by
  have h1 : min i j = min a b := congrArg (fun p : Two n => p.val.1) e
  have h2 : max i j = max a b := congrArg (fun p : Two n => p.val.2) e
  have e1 : (min i j = i ∧ max i j = j) ∨ (min i j = j ∧ max i j = i) := by
    rcases le_total i j with e|e
    · exact .inl ⟨min_eq_left e,max_eq_right e⟩
    · exact .inr ⟨min_eq_right e,max_eq_left e⟩
  have e2 : (min a b = a ∧ max a b = b) ∨ (min a b = b ∧ max a b = a) := by
    rcases le_total a b with e|e
    · exact .inl ⟨min_eq_left e,max_eq_right e⟩
    · exact .inr ⟨min_eq_right e,max_eq_left e⟩
  grind

lemma wedge_edge [Group G] (D : Deck G n) (g : G) (i j : Fin n) (h : i ≠ j) :
    wedge D g (edge i j h) = D.phase g i * D.phase g j := by
  rcases le_total i j with h'|h'
  · simp [edge,wedge,min_eq_left h', max_eq_right h']
  · simp [edge,wedge,min_eq_right h', max_eq_left h',mul_comm]



def spokes (hn : 4 ≤ n) (i : Fin n) : Two n :=
  if hi : i.val = 0 then ⟨(⟨1,by omega⟩,⟨2,by omega⟩), by exact Nat.lt_succ_self _⟩
  else ⟨(⟨0,by omega⟩,i), show 0 < i.val by omega⟩

lemma spokesInject (hn : 4 ≤ n) : Function.Injective (spokes hn) := by
  intro i j he
  have e := congrArg (fun p : Two n => p.val) he
  unfold spokes at e
  split at e <;> split at e <;> simp at e <;> omega

def extra (hn : 4 ≤ n) : Two n :=
  ⟨(⟨1,by omega⟩,⟨3,by omega⟩), show 1 < (3:ℕ) by decide⟩

lemma missed (hn : 4 ≤ n) (i : Fin n) : spokes hn i ≠ extra hn := by
  intro he
  have e := congrArg (fun p : Two n => p.val) he
  unfold spokes extra at e
  split at e <;> simp at e

def fresh (hn : 4 ≤ n) (i j : Fin n) : {k : Fin n // i ≠ k ∧ j ≠ k} := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  by_cases ha : i ≠ a ∧ j ≠ a
  · exact ⟨a,ha⟩
  by_cases hb : i ≠ b ∧ j ≠ b
  · exact ⟨b,hb⟩
  have ab : a ≠ b := by intro e; cases congrArg Fin.val e
  have ac : a ≠ c := by intro e; cases congrArg Fin.val e
  have bc : b ≠ c := by intro e; cases congrArg Fin.val e
  exact ⟨c,by grind⟩

def label (hn : 4 ≤ n) (i j : Fin n) : Two n × Two n :=
  if i = j then (spokes hn i,spokes hn i)
  else
    let k := fresh hn i j
    (edge i k.val k.property.1,edge j k.val k.property.2)

lemma labelEq (hn : 4 ≤ n) (i j : Fin n) : (label hn i j).1 = (label hn i j).2 → i = j := by
  by_cases hij : i = j
  · exact fun _ => hij
  · simp only [label,if_neg hij]
    intro e
    rcases edge_eq e with h|h
    · exact h.1
    · exact h.1.trans h.2

lemma labelInject (hn : 4 ≤ n) {i j a b : Fin n} (e : label hn i j = label hn a b) : i = a ∧ j = b := by
  by_cases h : i = j
  · subst j
    have hab : a = b := labelEq hn a b (by rw [← e];simp [label])
    subst b
    simp [label] at e
    exact ⟨spokesInject hn e,spokesInject hn e⟩
  · have h' : a ≠ b := by
      intro he
      exact h (labelEq hn i j (by rw [e,he]; simp [label]))
    simp only [label, if_neg h, if_neg h', Prod.mk.injEq] at e
    have e1 := edge_eq e.1
    have e2 := edge_eq e.2
    rcases e1 with e1|e1 <;> rcases e2 with e2|e2 <;> grind

lemma growth [Group G] (hn : 4 ≤ n) (D : Deck G n) :
    Fintype.card (Match D.phase) < Fintype.card (Match (wedge D)) := by
  have matchLab (i j : Fin n) (h : ∀ g, D.phase g i = D.phase g j) :
      agree (wedge D) (label hn i j) := by
    intro g
    by_cases hij : i = j
    · simp [label,hij]
    · simp only [label,if_neg hij,wedge_edge,h g]
  let f : Match D.phase → Match (wedge D) := fun u =>
    ⟨label hn u.val.1 u.val.2,matchLab _ _ u.property⟩
  refine Fintype.card_lt_of_injective_not_surjective f ?_ ?_
  · intro u v e
    have eq := labelInject hn (i := u.val.1) (j := u.val.2)
      (a := v.val.1) (b := v.val.2) (congrArg Subtype.val e)
    exact Subtype.ext (Prod.ext eq.1 eq.2)
  · intro sur
    obtain ⟨⟨⟨i,j⟩,_⟩,he⟩ := sur ⟨(extra hn,extra hn),fun _ => rfl⟩
    have e : label hn i j = (extra hn,extra hn) := congrArg Subtype.val he
    have ij := labelEq hn i j (by rw [e])
    subst j
    exact missed hn i (by simpa [label] using e)

end FlatHarmonic

open FlatHarmonic

theorem OMA.solution : type_of% @OMA.S_mo_97745_c2.main := by
  intro n hn G gr fin D
  refine ⟨fun _ w u => fixed D w u,?_⟩
  rw [dim,dim]
  exact growth hn D

end

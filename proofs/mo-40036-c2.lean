import OMAStatements.S_mo_40036_c2
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Abel

open OMA.S_mo_40036_c2 DirectSum TensorProduct
variable {K : Type} [Field K]

private lemma totalLaws (X : DG K) (x : Total X) :
    D X (D X x) = 0 ∧ parity X (parity X x) = x ∧
      parity X (D X x) = -D X (parity X x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    change D X (D X (lof K ℤ X.V i x)) = 0 ∧
      parity X (parity X (lof K ℤ X.V i x)) = lof K ℤ X.V i x ∧
      parity X (D X (lof K ℤ X.V i x)) = -D X (parity X (lof K ℤ X.V i x))
    simp only [D, parity, toModule_lof, LinearMap.comp_apply, LinearMap.smul_apply,
      X.sq, map_zero, map_smul, zpow_add₀ (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) i 1,
      zpow_one, mul_neg, mul_one, neg_smul]
    rw [neg_one_zpow_eq_ite]
    split <;> simp
  | add x y hx hy =>
    simp only [map_add, hx.1, hy.1, hx.2.1, hy.2.1, hx.2.2, hy.2.2, zero_add, neg_add,
      and_self]

private lemma contraction {V : Type} [AddCommGroup V] [Module K V]
    (d : V →ₗ[K] V) (he : ExactOn d) :
    ∃ h : V →ₗ[K] V, ∀ x, d (h x) + h (d x) = x := by
  obtain ⟨g,hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨h,hh⟩ := g.exists_extend
  have hj (x : V) (hx : x ∈ d.range) : d (h x) = x := by
    let y : d.range := ⟨x,hx⟩
    have ht : h x = g y := LinearMap.congr_fun hh y
    rw [ht]
    exact congrArg Subtype.val (LinearMap.congr_fun hg y)
  let h' := h - h.comp (h.comp d)
  refine ⟨h', fun x => ?_⟩
  have hz : x - h (d x) ∈ d.range := by
    rw [show d.range = d.ker from he, LinearMap.mem_ker, map_sub, hj _ ⟨x,rfl⟩, sub_self]
  have hd : d (d x) = 0 := LinearMap.mem_ker.mp (he ▸ (show d x ∈ d.range from ⟨x,rfl⟩))
  change d (h x - h (h (d x))) + (h (d x) - h (h (d (d x)))) = x
  rw [← map_sub, hj _ hz, hd, map_zero, map_zero, sub_zero, sub_add_cancel]

private lemma td (X Y : DG K) (x : Total X) (y : Total Y) :
    tensorD X Y (x ⊗ₜ[K] y) = D X x ⊗ₜ[K] y + parity X x ⊗ₜ[K] D Y y := by
  simp [tensorD]

private lemma flatField (X : DG K) : HFlat X := by
  intro Y hy
  obtain ⟨h,hh⟩ := contraction (D Y) hy
  let H := TensorProduct.map (parity X) h
  have hs (z : Total X ⊗[K] Total Y) :
      tensorD X Y (tensorD X Y z) = 0 ∧
      tensorD X Y (H z) + H (tensorD X Y z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      obtain ⟨hd,hp,ha⟩ := totalLaws X x
      have he := (totalLaws Y y).1
      simp only [H, td, map_add, TensorProduct.map_tmul, hd, he, hp, ha,
        TensorProduct.neg_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
      constructor
      · abel
      · calc
          _ = x ⊗ₜ[K] D Y (h y) + x ⊗ₜ[K] h (D Y y) := by abel
          _ = _ := by rw [← TensorProduct.tmul_add, hh]
    | add a b ha hb =>
      simp only [map_add, ha.1, hb.1, zero_add, true_and]
      rw [add_add_add_comm, ha.2, hb.2]
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    exact LinearMap.mem_ker.mpr (hs z).1
  · intro z hz
    refine ⟨H z, ?_⟩
    simpa only [LinearMap.mem_ker.mp hz, map_zero, add_zero] using (hs z).2

private lemma enlarge (X : DG K) (P : Pieces X) (n : ℕ) (hp : Cells X n P)
    (hs : Stable X P) (i : ℤ) (x : X.V i) (hd : X.d i x ∈ P (i+1)) :
    ∃ Q : Pieces X, P ≤ Q ∧ x ∈ Q i ∧ Stable X Q ∧
      (∀ R : Pieces X, P ≤ R → x ∈ R i → Q ≤ R) ∧
      ∃ m ≤ n+1, Cells X m Q := by
  by_cases hx : x ∈ P i
  · exact ⟨P, le_rfl, hx, hs, fun _ h _ => h, n, Nat.le_succ _, hp⟩
  let Q := Function.update P i (P i ⊔ K ∙ x)
  have eq : Q i = P i ⊔ K ∙ x := Function.update_self _ _ _
  have ne (j) (h : j ≠ i) : Q j = P j := Function.update_of_ne h _ _
  have inc : P ≤ Q := by
    intro j
    by_cases h : j = i
    · subst j
      rw [eq]
      exact le_sup_left
    · rw [ne j h]
  refine ⟨Q, inc, ?_, ?_, ?_, n+1, le_rfl, Cells.attach hp i x hx hd⟩
  · rw [eq]
    exact (Submodule.span_singleton_le_iff_mem x _).mp le_sup_right
  · intro j y hy
    apply inc (j+1)
    by_cases h : j = i
    · subst j
      rw [eq] at hy
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [map_add, map_smul]
      exact (P _).add_mem (hs _ _ hu) ((P _).smul_mem _ hd)
    · rw [ne j h] at hy
      exact hs _ _ hy
  · intro R hR hRx j
    by_cases h : j = i
    · subst j
      rw [eq]
      exact sup_le (hR _) ((Submodule.span_singleton_le_iff_mem x _).mpr hRx)
    · rw [ne j h]
      exact hR _

private lemma stage (X : DG K) (s : Finset (Σ i, X.V i)) :
    ∃ Q : Pieces X, Stable X Q ∧ Covers X Q s ∧
      (∀ P, Stable X P → Covers X P s → Q ≤ P) ∧
      ∃ m ≤ 2 * s.card, Cells X m Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ⊥, ?_, ?_, fun _ _ _ _ => bot_le, 0, Nat.zero_le _, Cells.start⟩
    · intro i x hx
      rw [show x = 0 from hx, map_zero]
      exact Submodule.zero_mem _
    · intro a ha
      exact False.elim (Finset.notMem_empty a ha)
  | @insert a s ha ih =>
    obtain ⟨P,hP,hcover,hmin,n,hn,hp⟩ := ih
    obtain ⟨i,x⟩ := a
    have hdd : X.d (i+1) (X.d i x) ∈ P (i+1+1) := by
      rw [X.sq]
      exact Submodule.zero_mem _
    obtain ⟨R,hR,hRx,hr,hminR,m,hm,hm'⟩ := enlarge X P n hp hP _ _ hdd
    obtain ⟨Q,hQ,hQx,hq,hminQ,k,hk,hk'⟩ := enlarge X R m hm' hr i x hRx
    refine ⟨Q,hq,?_,?_,k,?_,hk'⟩
    · intro a ha'
      rcases Finset.mem_insert.mp ha' with rfl | ha'
      · exact hQx
      · exact hQ _ (hR _ (hcover _ ha'))
    · intro B hB hBs
      have bx : x ∈ B i := hBs ⟨i,x⟩ (Finset.mem_insert_self _ _)
      have bp : P ≤ B := hmin _ hB fun y hy => hBs y (Finset.mem_insert_of_mem hy)
      exact hminQ _ (hminR _ bp (hB i x bx)) bx
    · rw [Finset.card_insert_of_notMem ha]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_40036_c2.main := by
  intro K _ X
  choose L hl using stage X
  refine ⟨flatField X,L,?_,?_,hl⟩
  · intro s t hst
    exact (hl s).2.2.1 _ (hl t).1 (fun a ha => (hl t).2.1 a (hst ha))
  · intro i x
    let a : Σ i, X.V i := ⟨i,x⟩
    exact ⟨{a}, (hl {a}).2.1 a (Finset.mem_singleton_self a)⟩

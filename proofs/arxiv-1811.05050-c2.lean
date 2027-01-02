import OMAStatements.S_arxiv_1811_05050_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Iterate

open OMA.S_arxiv_1811_05050_c2

private theorem criterion {I : Type} [Fintype I] (a : I → ℂ)
    (ha : Function.Injective a) (s : I → I) : irred a s ↔ transitive s := by
  classical
  constructor
  · intro h i j
    by_contra hb
    let W := fun v : I → ℂ => ∀ k : ℕ, v (s^[k] i) = 0
    have hs : stable a s W := by
      refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
      · intro v w hv hw k
        simp only [hv k, hw k, add_zero]
      · intro c v hv k
        simp only [hv k, mul_zero]
      · intro v hv k
        simp only [inertia,hv k,mul_zero]
      · intro v hv k
        simpa only [Function.comp_apply,Function.iterate_succ_apply'] using hv (k+1)
    have hw : W (fun t => if t = j then 1 else 0) :=
      fun k => if_neg (fun e => hb ⟨k,e⟩)
    have e := h W hs ⟨fun t => if t = j then 1 else 0,j,hw,by simp⟩ (fun _ => 1) 0
    exact one_ne_zero e
  · intro ht W h ne v
    obtain ⟨v₀,t,h₀,ht₀⟩ := ne
    obtain ⟨hz,add,sc,act,rot⟩ := h
    have coord : ∀ i, ∃ w, W w ∧ w i ≠ 0 := by
      intro i
      obtain ⟨k,hk⟩ := ht i t
      have aux : ∀ m : ℕ, W (v₀ ∘ s^[m]) := by
        intro m
        induction m with
        | zero => exact h₀
        | succ l ih => exact rot _ ih
      exact ⟨_,aux k, by simpa only [Function.comp_apply,hk] using ht₀⟩
    have unit : ∀ i, W (fun j => if j = i then v j else 0) := by
      intro i
      have elim : ∀ S : Finset I, ∃ w, W w ∧ w i ≠ 0 ∧ ∀ j ∈ S, j ≠ i → w j = 0 := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          obtain ⟨w,hw,nz⟩ := coord i
          exact ⟨w,hw,nz,by simp⟩
        | @insert k S hk ih =>
          obtain ⟨w,hw,nz,zero⟩ := ih
          by_cases hki : k = i
          · subst k
            refine ⟨w,hw,nz,?_⟩
            intro j hj ji
            exact zero j ((Finset.mem_insert.mp hj).resolve_left ji) ji
          · refine ⟨_,add _ _ (act w hw) (sc (-a k) _ hw), ?_, ?_⟩
            · change a i * w i + -a k * w i ≠ 0
              rw [← add_mul, ← sub_eq_add_neg]
              exact mul_ne_zero (sub_ne_zero.mpr (fun e => hki (ha e.symm))) nz
            · intro j hj ji
              rcases Finset.mem_insert.mp hj with e | e
              · subst j; simp [inertia]
              · simp [inertia,zero j e ji]
      obtain ⟨w,hw,nz,zero⟩ := elim Finset.univ
      have e : (fun j => (v i / w i) * w j) = (fun j => if j = i then v j else 0) := by
        funext j
        by_cases ji : j = i
        · subst j; simp [nz]
        · simp [ji,zero j (Finset.mem_univ j) ji]
      rw [← e]
      exact sc _ _ hw
    have span : ∀ S : Finset I, W (fun j => if j ∈ S then v j else 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using hz
      | @insert i S hi ih =>
        have e : (fun j => (if j = i then v j else 0) + (if j ∈ S then v j else 0)) =
            (fun j => if j ∈ insert i S then v j else 0) := by
          funext j
          by_cases ji : j = i
          · subst j; simp [hi]
          · simp [ji]
        rw [← e]
        exact add _ _ (unit i) ih
    simpa using span Finset.univ

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05050_c2.main := by
  intro I _ _ q n _ _ a s ha _ hq ht hn
  refine ⟨?_,fun m => criterion a ha _,(criterion a ha _).mpr ht,?_⟩
  · intro v; funext i; simp [inertia,hq]
  intro h
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  obtain ⟨m,e⟩ := (criterion a ha _).mp h i j
  have f : (s^[n]) = id := funext hn
  rw [f] at e
  exact ne (by simpa using e)

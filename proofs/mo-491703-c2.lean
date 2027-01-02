import OMAStatements.S_mo_491703_c2
open OMA.S_mo_491703_c2

namespace Hist491703
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

private theorem origin (l : List E) : Combo l 0 (0 : K) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih =>
    exact ⟨0, 0, 0, ih, by rw [zero_smul, add_zero], add_zero _⟩

private theorem plus {l : List E} {y z : E} {a b : K} :
    Combo l y a → Combo l z b → Combo l (y+z) (a+b) := by
  induction l generalizing y z a b with
  | nil =>
    simp only [Combo]
    rintro ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨add_zero _, add_zero _⟩
  | cons x l ih =>
    simp only [Combo]
    rintro ⟨u,d,e,h,rfl,rfl⟩ ⟨v,r,s,g,rfl,rfl⟩
    refine ⟨u+v,d+r,e+s,ih h g,?_,add_add_add_comm _ _ _ _⟩
    rw [add_smul, add_add_add_comm]

private theorem scale {l : List E} {y : E} {a : K} (t : K) :
    Combo l y a → Combo l (t • y) (t * a) := by
  induction l generalizing y a with
  | nil =>
    simp only [Combo]
    rintro ⟨rfl,rfl⟩
    exact ⟨smul_zero _, mul_zero _⟩
  | cons x l ih =>
    simp only [Combo]
    rintro ⟨u,d,e,h,rfl,rfl⟩
    exact ⟨t • u,t*d,t*e,ih h, by rw [mul_smul, smul_add], (mul_add _ _ _).symm⟩

end Hist491703
open Hist491703

theorem OMA.solution : type_of% @OMA.S_mo_491703_c2.main := by
  intro K E _ _ _ _ _ _ dc sep B base fresh
  obtain ⟨L, nil, step⟩ := dc (fun n l x => x ∈ B n ∧
    ∀ (z : E) (b c : K), Combo l z b → z + c • x = 0 → c = 0) fresh
  have incl {n m : ℕ} {y : E} {a : K} (h : n ≤ m) (hy : Combo (L n) y a) :
      Combo (L m) y a := by
    induction h with
    | refl => exact hy
    | @step k _ ih =>
      obtain ⟨x,_,e⟩ := step k
      rw [e]
      exact ⟨y,a,0,ih,by rw [zero_smul,add_zero], add_zero _⟩
  have avoid (n : ℕ) (a : K) : Combo (L n) 0 a → a = 0 := by
    induction n generalizing a with
    | zero =>
      rw [nil, Combo]
      exact fun h => h.2
    | succ n ih =>
      obtain ⟨x,⟨_,hx⟩,e⟩ := step n
      rw [e, Combo]
      rintro ⟨z,b,c,h,g,rfl⟩
      have hc := hx z b c h g
      rw [hc,zero_smul,add_zero] at g
      rw [hc,add_zero]
      exact ih b (g ▸ h)
  let S : Submodule K (E × K) :=
    { carrier := {y | ∃ n, Combo (L n) y.1 y.2}
      zero_mem' := ⟨0,origin _⟩
      add_mem' := by
        rintro x y ⟨n,u⟩ ⟨m,v⟩
        rcases Nat.le_total n m with h|h
        · exact ⟨m, plus (incl h u) v⟩
        · exact ⟨n, plus u (incl h v)⟩
      smul_mem' := by
        rintro t x ⟨n,u⟩
        exact ⟨n,scale t u⟩ }
  obtain ⟨F,hn,hF⟩ := sep S (0,1) (by
    rintro ⟨n,h⟩
    exact one_ne_zero (avoid n 1 h))
  let f := F.comp (LinearMap.inl K E K)
  let t := -F (0,1)
  have ht : t ≠ 0 := neg_ne_zero.mpr hn
  have hits (n : ℕ) : ∃ x ∈ B n, f x = t := by
    obtain ⟨x,⟨hx,_⟩,e⟩ := step n
    have mem : (x,(1:K)) ∈ S := by
      refine ⟨n+1, ?_⟩
      rw [e]
      exact ⟨0,0,1,origin _,by rw [one_smul,zero_add],zero_add _⟩
    refine ⟨x,hx,eq_neg_of_add_eq_zero_left ?_⟩
    change F (x,0) + F (0,1) = 0
    rw [← map_add, show ((x,0) : E × K) + (0,1) = (x,1) from
      Prod.ext (add_zero _) (zero_add _)]
    exact hF _ mem
  refine ⟨f,?_,t,ht,hits⟩
  intro cont
  have he : 0 ∈ f ⁻¹' ({t}ᶜ : Set K) := by
    change f 0 ≠ t
    rw [map_zero]
    exact Ne.symm ht
  obtain ⟨n,sub⟩ := base _ (cont.isOpen_preimage _ isClosed_singleton.isOpen_compl) he
  obtain ⟨x,hx,eq⟩ := hits n
  exact sub hx eq

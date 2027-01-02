import OMAStatements.S_arxiv_2005_08253_c2
open OMA.S_arxiv_2005_08253_c2
namespace SteinerMinor
variable {K : Type} [Field K]

/-- Eliminate a pivot without denominators. At the test point each
remaining matrix is again the identity on its active indices. -/
theorem certificate {L : Type} [DecidableEq L] (s : Finset L)
    (A : L → L → Triple K → K)
    (reg : ∀ r j, Regular (A r j))
    (unit : ∀ r ∈ s, ∀ j ∈ s, A r j testPoint = if r = j then 1 else 0) :
    ∃ P : Triple K → K, Regular P ∧ P testPoint = 1 ∧
    ∀ M, P M ≠ 0 → ∀ v : L → K,
      (∀ r ∈ s, ∑ j ∈ s, A r j M * v j = 0) → ∀ j ∈ s, v j = 0 := by
  induction s using Finset.induction_on generalizing A with
  | empty => exact ⟨_, Regular.const 1, rfl, by simp⟩
  | @insert i s hi ih =>
    let B := fun r j M => A i i M * A r j M - A r i M * A i j M
    have hb : ∀ r j, Regular (B r j) := fun r j =>
      .sub (.mul (reg i i) (reg r j)) (.mul (reg r i) (reg i j))
    have h1 : A i i testPoint = 1 := by
      simpa using unit i (by simp) i (by simp)
    have hB : ∀ r ∈ s, ∀ j ∈ s, B r j testPoint = if r = j then 1 else 0 := by
      intro r hr j hj
      have ne : r ≠ i := fun h => hi (h ▸ hr)
      simp [B, h1, unit r (by simp [hr]) j (by simp [hj]),
        unit r (by simp [hr]) i (by simp), ne]
    obtain ⟨P,hP,eP,hkernel⟩ := ih B hb hB
    refine ⟨_, Regular.mul (reg i i) hP, by simp [h1,eP], ?_⟩
    intro M hn v hv
    have hii : A i i M ≠ 0 := fun h => hn (by simp [h])
    have hp : P M ≠ 0 := fun h => hn (by simp [h])
    have expand (r) (hr : r ∈ insert i s) :
        ∑ j ∈ s, A r j M * v j = -(A r i M * v i) := by
      have eq := hv r hr
      rw [Finset.sum_insert hi] at eq
      exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq)
    have hsmall : ∀ j ∈ s, v j = 0 := by
      apply hkernel M hp v
      intro r hr
      simp only [B, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [expand r (by simp [hr]), expand i (by simp)]
      ring
    intro j hj
    rcases Finset.mem_insert.mp hj with e|h
    · subst j
      have hirow := hv i (by simp)
      rw [Finset.sum_insert hi, Finset.sum_eq_zero (fun k hk => by rw [hsmall k hk, mul_zero]),
        add_zero] at hirow
      exact (mul_eq_zero.mp hirow).resolve_left hii
    · exact hsmall j h

abbrev L := T × I

/-- Select five rows of each of Yv₀−Xv₁ and Zv₀−Xv₂, and ten rows
of each equation with the sign reversed. -/
def block (r c : L) (M : Triple K) : K :=
  let i := r.2
  let t := r.1.getD i.1
  let j : J := if r.1.isSome then .inl i else .inr (.inl i.2)
  let d := if c.1 = none then M (some t) j c.2 else 0
  let e := if c.1 = some t then M none j c.2 else 0
  if r.1.isSome then e-d else d-e

theorem regularBlock (r c : L) : Regular (block (K:=K) r c) := by
  unfold block
  by_cases h : c.1 = none <;> by_cases g : c.1 = some (r.1.getD r.2.1) <;>
    by_cases e : r.1.isSome = true <;> simp only [h,g,e,↓reduceIte] <;>
    apply Regular.sub <;> first | apply Regular.entry | apply Regular.const

theorem atPoint (r c : L) :
    block (K:=K) r c testPoint = if r = c then 1 else 0 := by
  obtain ⟨_|a,⟨d,i⟩⟩ := r <;> obtain ⟨_|b,j⟩ := c <;>
    simp [block, testPoint]
  split_ifs <;> simp_all

theorem blockKernel (M : Triple K) (v : T → I → K) (b : T → T → J → K)
    (h : symMap M v b) (r : L) :
    ∑ j : L, block r j M * v j.1 j.2 = 0 := by
  have hx (a : Bool) (j : J) :
      applyM M (some a) (v none) j = applyM M none (v (some a)) j := by
    rw [h.2, h.2, h.1]
  unfold applyM at hx
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool]
  rcases r with ⟨_|(_|_),⟨(_|_),i⟩⟩ <;>
    simp [block, neg_mul, Finset.sum_neg_distrib, hx]

end SteinerMinor

open SteinerMinor in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_08253_c2.main := by
  intro K _
  obtain ⟨P,hp,h1,hker⟩ := certificate (K:=K) Finset.univ block regularBlock
    (fun r _ c _ => atPoint r c)
  have result (M : Triple K) (hn : P M ≠ 0) : obstruction M := by
    intro v b h
    have hv (t : T) (i : I) : v t i = 0 :=
      hker M hn (fun j => v j.1 j.2) (fun r _ => blockKernel M v b h r)
        (t,i) (Finset.mem_univ _)
    refine ⟨hv, ?_⟩
    intro t u j
    rw [← h.2]
    simp [applyM, hv]
  refine ⟨⟨P,hp,h1,result⟩, ?_⟩
  intro hd
  obtain ⟨M,hm,hn⟩ := hd P hp ⟨testPoint, h1 ▸ one_ne_zero⟩
  exact ⟨M,hm,result M hn⟩

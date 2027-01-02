import OMAStatements.S_oeis_a194688_c2

-- Problem A194688, completing edition (self-generation rule and fixed point of 2 -> 4, 4 -> 422)
-- Credit. Part (i) is the proof on main by @ivillar (PR 48554), namespaces renamed; part (ii) is new here.

namespace A194688c2Aux

open OMA.S_oeis_a194688_c2

/-- Positive integers with odd 2-adic valuation. -/
def S (m : ℕ) : Prop := 0 < m ∧ Odd (padicValNat 2 m)

instance : DecidablePred S := fun m => inferInstanceAs (Decidable (0 < m ∧ Odd (padicValNat 2 m)))

theorem S_odd {m : ℕ} (h : m % 2 = 1) : ¬ S m := by
  rintro ⟨_, hv⟩
  have h0 : padicValNat 2 m = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  rw [h0] at hv
  exact absurd hv (by decide)

theorem S_two_mul (k : ℕ) : S (2 * k) ↔ (0 < k ∧ ¬ S k) := by
  by_cases h : k=0
  · simp [h,S]
  simp only [S,padicValNat.mul (by decide : 2≠0) h,padicValNat_self,Nat.odd_iff]
  omega

theorem S_even {m : ℕ} (h : S m) : m % 2 = 0 := by
  by_contra h'
  exact S_odd (by omega) h

theorem S_pos {m : ℕ} (h : S m) : 0 < m := by
  obtain ⟨h0, -⟩ := h
  exact h0

theorem S_inf : (Set.ofPred S).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  have hmem : 2 * (2 * M + 1) ∈ Set.ofPred S :=
    (S_two_mul (2 * M + 1)).mpr ⟨by omega, S_odd (by omega)⟩
  have := hM hmem
  omega

theorem nextOf (i x y : ℕ) (hx : Nat.nth S i = x) (hy : S y) (hxy : x < y)
    (hb : ∀ j, x < j → j < y → ¬ S j) : Nat.nth S (i + 1) = y := by
  rw [← Nat.count_nth_succ_of_infinite S_inf i,hx,Nat.nth_count_eq_sInf]
  exact IsLeast.csInf_eq ⟨⟨hy,hxy⟩,fun j hj => le_of_not_gt fun h => hb j hj.2 h hj.1⟩

theorem b0 : Nat.nth S 0 = 2 := by
  rw [Nat.nth_zero]
  refine IsLeast.csInf_eq ⟨(S_two_mul 1).mpr ⟨by decide,S_odd (by decide)⟩,fun j hj => ?_⟩
  have := S_even hj
  have := S_pos hj
  omega

theorem b1 : Nat.nth S 1 = 6 := by
  apply nextOf 0 2 6 b0 ((S_two_mul 3).mpr ⟨by decide,S_odd (by decide)⟩) (by decide)
  intro j h1 h2 hj
  have := S_even hj
  rw [show j=2*2 by omega,S_two_mul] at hj
  exact hj.2 (b0 ▸ Nat.nth_mem_of_infinite S_inf 0)

theorem block (i x β : ℕ) (hx : Nat.nth S i = x) (hβ : Nat.nth S β = 2 * x - 2) :
    (S (x + 2) ∧ Nat.nth S (i + 1) = x + 2 ∧ Nat.nth S (β + 1) = 2 * x + 2) ∨
    (¬ S (x + 2) ∧ Nat.nth S (i + 1) = x + 4 ∧ Nat.nth S (β + 1) = 2 * x + 2 ∧
      Nat.nth S (β + 1 + 1) = 2 * x + 4 ∧ Nat.nth S (β + 1 + 1 + 1) = 2 * x + 6) := by
  have px : S x := by
    rw [← hx]
    exact Nat.nth_mem_of_infinite S_inf i
  have hxe : x % 2 = 0 := S_even px
  have hx0 : 0 < x := S_pos px
  have hβ1 : Nat.nth S (β + 1) = 2 * x + 2 := by
    apply nextOf β (2 * x - 2) (2 * x + 2) hβ
    · have := (S_two_mul (x + 1)).mpr ⟨by omega, S_odd (by omega)⟩
      rwa [show 2 * (x + 1) = 2 * x + 2 by ring] at this
    · omega
    · intro j h1 h2 hj
      have := S_even hj
      rw [show j=2*x by omega,S_two_mul] at hj
      exact hj.2 px
  by_cases h2 : S (x + 2)
  · left
    refine ⟨h2, ?_, hβ1⟩
    apply nextOf i x (x + 2) hx h2 (by omega)
    intro j h1 h3 hj; have := S_even hj; omega
  · right
    have h4 : S (x + 4) := by
      obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
      have ht1 : S (t + 1) := by
        by_contra hc
        apply h2
        have := (S_two_mul (t + 1)).mpr ⟨by omega, hc⟩
        rwa [show 2 * (t + 1) = 2 * t + 2 by ring] at this
      have hte := S_even ht1
      have := (S_two_mul (t + 2)).mpr ⟨by omega, S_odd (by omega)⟩
      rwa [show 2 * (t + 2) = 2 * t + 4 by ring] at this
    have hβ2 : Nat.nth S (β + 1 + 1) = 2 * x + 4 := by
      apply nextOf (β + 1) (2 * x + 2) (2 * x + 4) hβ1
      · have := (S_two_mul (x + 2)).mpr ⟨by omega, h2⟩
        rwa [show 2 * (x + 2) = 2 * x + 4 by ring] at this
      · omega
      · intro j h1 h3 hj; have := S_even hj; omega
    have hβ3 : Nat.nth S (β + 1 + 1 + 1) = 2 * x + 6 := by
      apply nextOf (β + 1 + 1) (2 * x + 4) (2 * x + 6) hβ2
      · have := (S_two_mul (x + 3)).mpr ⟨by omega, S_odd (by omega)⟩
        rwa [show 2 * (x + 3) = 2 * x + 6 by ring] at this
      · omega
      · intro j h1 h3 hj; have := S_even hj; omega
    refine ⟨h2, ?_, hβ1, hβ2, hβ3⟩
    apply nextOf i x (x + 4) hx h4 (by omega)
    intro j h1 h3 hj
    have := S_even hj
    exact h2 (by rwa [show x+2=j by omega])

/-- The gaps of S. -/
noncomputable def G (i : ℕ) : ℕ := Nat.nth S (i + 1) - Nat.nth S i

/-- The list of the first N gaps. -/
noncomputable def Gl (N : ℕ) : List ℕ := (List.range N).map G

theorem Gl_succ (N : ℕ) : Gl (N + 1) = Gl N ++ [G N] := by
  simp [Gl, List.range_succ]

theorem mu_append (l1 l2 : List ℕ) : mu (l1 ++ l2) = mu l1 ++ mu l2 := by
  simp [mu, List.flatMap_append]

theorem Gl_getD (i L : ℕ) (h : i < L) : (Gl L).getD i 0 = G i := by
  unfold Gl
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  simp

theorem mainInd (N : ℕ) : ∃ β, mu (Gl N) = Gl β ∧ Nat.nth S β = 2 * Nat.nth S N - 2 := by
  induction N with
  | zero => exact ⟨0, rfl, by simp [b0]⟩
  | succ N ih =>
    obtain ⟨β, hmu, hβ⟩ := ih
    have hx2 : 2 ≤ Nat.nth S N := by
      rw [← b0]
      exact Nat.nth_monotone S_inf (Nat.zero_le N)
    rcases block N (Nat.nth S N) β rfl hβ with ⟨h2, hN1, hβ1⟩ | ⟨h2, hN1, hβ1, hβ2, hβ3⟩
    · refine ⟨β + 1, ?_, ?_⟩
      · rw [Gl_succ N,mu_append,hmu,Gl_succ β]
        rw [show G N=2 by unfold G;omega,show G β=4 by unfold G;omega]
        simp [mu]
      · omega
    · refine ⟨β+1+1+1,?_,by omega⟩
      rw [Gl_succ N,mu_append,hmu,Gl_succ (β+1+1),Gl_succ (β+1),Gl_succ β]
      rw [show G N=4 by unfold G;omega,show G β=4 by unfold G;omega,
        show G (β+1)=2 by unfold G;omega,show G (β+1+1)=2 by unfold G;omega]
      simp [mu]

theorem iterInd (k : ℕ) : ∃ L, mu^[k] [4] = Gl L ∧ k + 1 ≤ L := by
  induction k with
  | zero =>
    refine ⟨1, ?_, le_refl _⟩
    have hG0 : G 0 = 4 := by
      show Nat.nth S 1 - Nat.nth S 0 = 4
      rw [b1, b0]
    simp [Gl, hG0]
  | succ k ih =>
    obtain ⟨L, hL, hk⟩ := ih
    obtain ⟨β, hmu, hβ⟩ := mainInd L
    refine ⟨β, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hL, hmu]
    · have h6 : 6 ≤ Nat.nth S L := by
        rw [← b1]
        exact Nat.nth_monotone S_inf (by omega)
      have hlt : Nat.nth S L < Nat.nth S β := by
        rw [hβ]
        omega
      have := (Nat.nth_lt_nth S_inf).mp hlt
      omega

end A194688c2Aux

namespace A194688c2Aux

open OMA.S_oeis_a194688_c2

theorem mu_snoc (w : List ℕ) :
    mu w ++ [4] = 4 :: w.flatMap (fun x => if x = 2 then [4] else [2, 2, 4]) := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    have h : mu (x :: t) = (if x = 2 then [4] else [4, 2, 2]) ++ mu t := by
      simp [mu, List.flatMap_cons]
    rw [h, List.append_assoc, ih, List.flatMap_cons]
    by_cases hx : x = 2 <;> simp [hx]

theorem G_mem (N : ℕ) : G N = 2 ∨ G N = 4 := by
  obtain ⟨β, -, hβ⟩ := mainInd N
  rcases block N (Nat.nth S N) β rfl hβ with ⟨-, hN1, -⟩ | ⟨-, hN1, -⟩
  · left; unfold G; omega
  · right; unfold G; omega

theorem flat_eq (n : ℕ) : (Gl n).flatMap piece =
    (Gl n).flatMap (fun x => if x = 2 then [4] else [2, 2, 4]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Gl_succ, List.flatMap_append, List.flatMap_append, ih]
    congr 1
    rcases G_mem n with h | h <;> simp [h, piece]

theorem len_mu (w : List ℕ) : w.length ≤ (mu w).length := by
  induction w with
  | nil => simp [mu]
  | cons x t ih =>
    have h : mu (x :: t) = (if x = 2 then [4] else [4, 2, 2]) ++ mu t := by
      simp [mu, List.flatMap_cons]
    rw [h, List.length_append, List.length_cons]
    by_cases hx : x = 2 <;> simp [hx] <;> omega

theorem Gl_take (k β : ℕ) : (Gl β).take k = Gl (min k β) := by
  unfold Gl
  rw [← List.map_take, List.take_range]

theorem Gl_length (m : ℕ) : (Gl m).length = m := by simp [Gl]

theorem key (n : ℕ) : ∃ m, n < m ∧ 4 :: (Gl n).flatMap piece = Gl m := by
  obtain ⟨β, hβ, -⟩ := mainInd (n + 1)
  rw [Gl_succ, mu_append] at hβ
  have hG : mu [G n] = 4 :: (if G n = 2 then [] else [2, 2]) := by
    by_cases h : G n = 2 <;> simp [mu, h]
  rw [hG] at hβ
  have hpre : mu (Gl n) ++ [4] = (Gl β).take ((mu (Gl n)).length + 1) := by
    rw [← hβ, show mu (Gl n) ++ 4 :: (if G n = 2 then [] else [2, 2]) =
      (mu (Gl n) ++ [4]) ++ (if G n = 2 then [] else [2, 2]) by simp]
    rw [List.take_append_of_le_length (by simp)]
    simp
  rw [Gl_take] at hpre
  have hl := len_mu (Gl n)
  rw [Gl_length] at hl
  refine ⟨min ((mu (Gl n)).length + 1) β, ?_, ?_⟩
  · have := congrArg List.length hpre
    rw [Gl_length, List.length_append] at this
    simp at this
    omega
  · rw [flat_eq, ← mu_snoc, hpre]

theorem gen_eq (n : ℕ) : gen n = 4 :: (Gl n).flatMap piece := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨m, hm, hgm⟩ := key n
    rw [gen, ih, hgm, Gl_getD n m hm, ← hgm, Gl_succ, List.flatMap_append]
    simp

end A194688c2Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a194688_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨L, hL, hk⟩ := A194688c2Aux.iterInd n
    show Nat.nth A194688c2Aux.S n - Nat.nth A194688c2Aux.S (n - 1) = _
    rw [hL, A194688c2Aux.Gl_getD (n - 1) L (by omega)]
    unfold A194688c2Aux.G
    rw [show n - 1 + 1 = n by omega]
  · intro n
    obtain ⟨m, hm, hgm⟩ := A194688c2Aux.key n
    refine ⟨m, hm, ?_⟩
    rw [A194688c2Aux.gen_eq, hgm]
    rfl

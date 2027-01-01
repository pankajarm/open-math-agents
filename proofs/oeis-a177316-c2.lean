import OMAStatements.S_oeis_a177316_c2
import Mathlib

/-
Route. First conjunct (sum form): the proof of the earlier edition oeis-a177316 as on main, reused word
for word with credit (FrancoisCharroin, pull request 50205; shortened by absimsekk, pull request 54173, and
hafidh561, pull request 169300): split the words into runs on {0,1} and {2,3} and count by the crossings
from 2 to 1. Second conjunct (Apéry form), new here: with t_k = C(n,k)^2 C(n+k-1,k)^2 and n >= 1,
(k+1)^4 t_(k+1) = (n^2 - k^2)^2 t_k, so k^4 t_k telescopes and Sum_k (2k^2 - n^2) t_k = 0 (Gosper).
Since n C(n+k,k) = (n+k) C(n+k-1,k) and n C(n-1,k) = (n-k) C(n,k),
n^2 (A005259(n) + A005259(n-1)) = Sum_k ((n+k)^2 + (n-k)^2) t_k = 3 n^2 Sum_k t_k.
-/

open Finset OMA.S_oeis_a177316_c2
open Nat (multichoose)
open scoped Classical
noncomputable section

-- Split into runs on {0,1} and {2,3}. The index counts crossings from 2 to 1.
private def cut : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _+1 | _+1, 0 => 0
  | b+1, j+1 => b.choose j

private lemma pas (b j : ℕ) : b.choose j = cut b j + cut b (j+1) := by
  cases b <;> cases j <;> simp [cut,Nat.choose_succ_succ']

private def boxN (a b c d j : ℕ) :=
  multichoose (c-j) d * (cut c j * multichoose (b+1-j) a +
    cut c (j+1) * multichoose (b-j) a)

-- Continuations from 1 and from 0, with a,b,c,d remaining copies of the four letters.
private def B (N a b c d : ℕ) := ∑ j ∈ range (N+1), b.choose j * boxN a b c d j
private def A (N a b c d : ℕ) :=
  if b=0 ∧ c=0 ∧ d=0 then 1 else ∑ j ∈ range (N+1), cut b (j+1) * boxN a b c d j

private lemma baseA (N a c d : ℕ) : A N a 0 c d = if c=0 ∧ d=0 then 1 else 0 := by
  simp [A,cut]

private lemma liftA (N a b c d : ℕ) :
    A N a (b+1) c d = (if a=0 then 0 else A N (a-1) (b+1) c d) + B N a b c d := by
  cases a with
  | zero => simp [A,cut,boxN,B]
  | succ a =>
    simp only [A,Nat.succ_ne_zero,false_and,if_false,cut,B,Nat.add_sub_cancel,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases t : b < j
    · simp [Nat.choose_eq_zero_of_lt t]
    have e (u : ℕ) (h : j ≤ u) : multichoose (u+1-j) (a+1) =
        multichoose (u-j) (a+1)+multichoose (u+1-j) a := by
      rw [show u+1-j=u-j+1 by omega,Nat.multichoose_succ_succ]
    unfold boxN
    rw [e (b+1) (by omega),e b (by omega)]
    ring

private lemma flatB (N a b d : ℕ) : B N a b 0 d = A N a b 0 d := by
  cases b with
  | zero =>
    rw [baseA,B,sum_range_succ']
    cases d <;> simp [boxN,cut]
  | succ b =>
    simp only [B,A,Nat.succ_ne_zero,false_and,if_false]
    rw [sum_range_succ',sum_range_succ']
    simp [boxN,cut]

private lemma cross (N a b c d : ℕ) (h : c < N) :
    B N a b (c+1) d = A N a b (c+1) d + B N d c b a := by
  have f (j : ℕ) : b.choose j * boxN a b (c+1) d j =
      cut b (j+1) * boxN a b (c+1) d j +
      c.choose j * multichoose (b-j) a * (cut b j * multichoose (c+1-j) d) +
      cut (c+1) j * multichoose (b+1-j) a * (cut b j * multichoose (c+1-j) d) := by
    rw [pas b j,boxN,show cut (c+1) (j+1)=c.choose j by rfl]
    ring
  simp only [A,B,Nat.succ_ne_zero,false_and,and_false,if_false,f,sum_add_distrib]
  simp only [boxN,mul_add,← mul_assoc,sum_add_distrib]
  rw [add_assoc]
  congr 2
  rw [sum_range_succ',sum_range_succ]
  simp [cut,Nat.choose_eq_zero_of_lt h]

private abbrev I := Fin 4
private def occ {m : ℕ} (s : Fin m → I) (v : I) :=
  (univ.filter fun i => s i = v).card
private def hist {m : ℕ} (s : Fin m → I) (a b c d : ℕ) :=
  occ s 0=a ∧ occ s 1=b ∧ occ s 2=c ∧ occ s 3=d
private def W (m : ℕ) (p : I) (a b c d : ℕ) := ∑ s : Fin m → I,
  if hist s a b c d ∧ adjOk (p :: List.ofFn s) then 1 else 0


private lemma peel (m : ℕ) (p : I) (a b c d : ℕ) :
    W (m+1) p a b c d =
    (if Nat.dist p.val 0 ≤ 1 ∧ a ≠ 0 then W m 0 (a-1) b c d else 0) +
    (if Nat.dist p.val 1 ≤ 1 ∧ b ≠ 0 then W m 1 a (b-1) c d else 0) +
    (if Nat.dist p.val 2 ≤ 1 ∧ c ≠ 0 then W m 2 a b (c-1) d else 0) +
    (if Nat.dist p.val 3 ≤ 1 ∧ d ≠ 0 then W m 3 a b c (d-1) else 0) := by
  have e (x v : I) (s : Fin m → I) : occ (Fin.cons x s) v =
      (if x=v then 1 else 0) + occ s v := by
    simp only [occ,card_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  have f (x : I) (s : Fin m → I) : List.ofFn (Fin.cons x s) = x :: List.ofFn s := by
    simp [List.ofFn_succ]
  unfold W
  rw [← (Fin.consEquiv (fun _ => I)).sum_comp,Fintype.sum_prod_type,Fin.sum_univ_four]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,hist,e,f,adjOk,Fin.reduceEq,if_true,if_false,
    Fin.val_zero,Fin.val_one,Fin.val_two,zero_add,ite_sum_zero]
  congr 1
  congr 1
  congr 1
  all_goals
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> grind

private lemma stepA (N a b c d : ℕ) (h : 0 < a+b+c+d) :
    (if a=0 then 0 else A N (a-1) b c d) +
    (if b=0 then 0 else B N a (b-1) c d) = A N a b c d := by
  cases b with
  | zero =>
    simp [baseA]
    omega
  | succ b => rw [liftA N a b c d];simp

private lemma stepB (N a b c d : ℕ) (h : c ≤ N) :
    A N a b c d + (if c=0 then 0 else B N d (c-1) b a) = B N a b c d := by
  cases c with
  | zero => simp [flatB]
  | succ c => simp [cross N a b c d (by omega)]


private lemma walks (N m a b c d : ℕ) (hb : b ≤ N) (hc : c ≤ N) (e : a+b+c+d=m) :
    W m 0 a b c d = A N a b c d ∧ W m 1 a b c d = B N a b c d ∧
    W m 2 a b c d = B N d c b a ∧ W m 3 a b c d = A N d c b a := by
  induction m generalizing a b c d with
  | zero =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by omega
    simp [W,hist,occ,adjOk,flatB,baseA]
  | succ m ih =>
    have u : (if a=0 then 0 else W m 0 (a-1) b c d) =
        (if a=0 then 0 else A N (a-1) b c d) := by
      split
      · rfl
      exact (ih _ _ _ _ hb hc (by omega)).1
    have v : (if b=0 then 0 else W m 1 a (b-1) c d) =
        (if b=0 then 0 else B N a (b-1) c d) := by
      split
      · rfl
      exact (ih _ _ _ _ (by omega) hc (by omega)).2.1
    have w : (if c=0 then 0 else W m 2 a b (c-1) d) =
        (if c=0 then 0 else B N d (c-1) b a) := by
      split
      · rfl
      exact (ih _ _ _ _ hb (by omega) (by omega)).2.2.1
    have x : (if d=0 then 0 else W m 3 a b c (d-1)) =
        (if d=0 then 0 else A N (d-1) c b a) := by
      split
      · rfl
      exact (ih _ _ _ _ hb hc (by omega)).2.2.2
    have l := stepA N a b c d (by omega)
    have r := stepA N d c b a (by omega)
    have s := stepB N a b c d hc
    have t := stepB N d c b a hb
    simp [peel,Nat.dist,u,v,w,x]
    omega

private lemma letters (n : ℕ) (s : Fin (4*n) → I) :
    countsOk n (List.ofFn s) ↔ hist s n n n n := by
  have r : ((do let i ← (univ : Finset (Fin (4*n))); pure (i:ℕ)) : Finset ℕ) =
      range (4*n) := by ext;simp [mem_range]
  have e (i : Fin (4*n)) : (List.ofFn s).getD i.val 0 = s i := by
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  have key (v : I) : ((range (4*n)).filter fun i => (List.ofFn s).getD i 0=v).card = occ s v := by
    rw [occ,card_filter,card_filter,
      ← Fin.sum_univ_eq_sum_range (fun i => if (List.ofFn s).getD i 0=v then 1 else 0)]
    simp only [e]
  simp only [countsOk,List.length_ofFn,true_and,r,key,hist]
  exact ⟨fun h => ⟨h _,h _,h _,h _⟩,by rintro ⟨u,v,w,x⟩ i;fin_cases i <;> assumption⟩

private lemma total (n : ℕ) (h : 0 < n) :
    a177316 n = A n n n n n + A n n n n n := by
  have t := walks n (4*n) n n n n le_rfl le_rfl (by omega)
  rw [← t.1]
  nth_rw 2 [t.1]
  rw [← t.2.2.2,a177316,card_filter]
  unfold W
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← List.ofFn_eq_map,letters]
  have e : (List.ofFn s).length=4*n := List.length_ofFn
  cases he : List.ofFn s with
  | nil => rw [he] at e;simp at e;omega
  | cons v l =>
    fin_cases v <;> simp [adjOk,Nat.dist]

private def U (n j : ℕ) := n.choose j * multichoose (n+1-j) (n+1)
private def V (n j : ℕ) := cut (n+1) j * multichoose (n+1+1-j) (n+1)

private lemma combine (n j : ℕ) (h : j ≤ n+1) :
    U n j + V n j = (n+1).choose (n+1-j) * (n+1+(n+1-j)-1).choose (n+1-j) := by
  let l := n+1-j
  have key : (n+1).choose j * multichoose l (n+1) =
      n.choose j * multichoose (l+1) n := by
    rw [Nat.multichoose_eq,Nat.multichoose_eq,show l+(n+1)-1=l+n by omega,
      show l+1+n-1=l+n by omega]
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n)
    rw [mul_assoc,Nat.choose_succ_right_eq,show l+n-n=l by omega,mul_right_comm _ _ (n+1),
      Nat.choose_mul_succ_eq]
    unfold l
    ring
  rw [Nat.choose_symm h,show n+1+(n+1-j)-1=l+n by omega,Nat.choose_symm_add,
    show (l+n).choose n = multichoose (l+1) n by rw [Nat.multichoose_eq,show l+1+n-1=l+n by omega]]
  have e := pas (n+1) j
  rw [show cut (n+1) (j+1) = n.choose j by rfl] at e
  unfold U V
  rw [show n+1+1-j=l+1 by omega,Nat.multichoose_succ_succ]
  change n.choose j * multichoose l (n+1) + _ = _
  rw [e] at key ⊢
  linear_combination key

private theorem sumForm (n : ℕ) :
    a177316 n = ∑ k ∈ Finset.range (n + 1),
      (Nat.choose n k) ^ 2 * (Nat.choose (n + k - 1) k) ^ 2 := by
  cases n with
  | zero => simp [a177316,countsOk,adjOk]
  | succ n =>
    let S := range (n+1+1)
    have e : ∑ j ∈ S, V n j ^ 2 = ∑ j ∈ S, U n j ^ 2 := by
      unfold S
      rw [sum_range_succ']
      conv_rhs => rw [sum_range_succ]
      simp [U,V,cut]
    have t : A (n+1) (n+1) (n+1) (n+1) (n+1) =
        ∑ j ∈ S, U n j * (U n j + V n j) := by
      simp only [A,Nat.succ_ne_zero,false_and,if_false]
      refine sum_congr rfl fun j _ => ?_
      simp only [U,V,cut,boxN]
      ring
    rw [total _ (by omega),t]
    conv_rhs => rw [← sum_range_reflect]
    have r : (∑ j ∈ S, U n j * (U n j + V n j)) + (∑ j ∈ S, U n j * (U n j + V n j)) =
        ∑ j ∈ S, (U n j + V n j)^2 := by
      apply Nat.add_right_cancel (m := ∑ j ∈ S, U n j ^ 2)
      conv_lhs => rw [← e]
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [r]
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.add_sub_cancel,combine _ _ (Nat.le_of_lt_succ (mem_range.mp hj)),mul_pow]
end

namespace OMA.P_oeis_a177316_c2

open Finset

/-- `u m k = C(m+1, k) * C(m+k, k)`, the square root of the k-th term of the sum form at n = m + 1. -/
private def u (m k : ℕ) : ℚ := ((m + 1).choose k : ℚ) * ((m + k).choose k : ℚ)

private lemma u_succ (m k : ℕ) (hk : k ≤ m + 1) :
    ((k : ℚ) + 1) ^ 2 * u m (k + 1) = ((m + 1 : ℚ) - k) * ((m + 1 : ℚ) + k) * u m k := by
  have h1 := Nat.choose_succ_right_eq (m + 1) k
  have h2 := Nat.add_one_mul_choose_eq (m + k) k
  rw [show m + k + 1 = m + (k + 1) by omega] at h2
  have h1' : ((m + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) = ((m + 1).choose k : ℚ) * ((m + 1 : ℚ) - k) := by
    have := congrArg (fun x : ℕ => (x : ℚ)) h1
    push_cast [Nat.cast_sub hk] at this
    linarith
  have h2' : ((m + k : ℚ) + 1) * ((m + k).choose k : ℚ) = ((m + (k + 1)).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
    have := congrArg (fun x : ℕ => (x : ℚ)) h2
    push_cast at this
    linarith
  unfold u
  linear_combination (((m + (k + 1)).choose (k + 1) : ℚ) * ((k : ℚ) + 1)) * h1' +
    (-(((m + 1).choose k : ℚ) * ((m + 1 : ℚ) - k))) * h2'

/-- `Σ_k (2k² - n²) t_k = 0` at n = m + 1, by telescoping `k⁴ t_k`. -/
private lemma weighted (m : ℕ) :
    ∑ k ∈ range (m + 2), (2 * (k : ℚ) ^ 2 - ((m : ℚ) + 1) ^ 2) * u m k ^ 2 = 0 := by
  have tel := Finset.sum_range_sub (fun k => (k : ℚ) ^ 4 * u m k ^ 2) (m + 2)
  have hz : u m (m + 2) = 0 := by simp [u]
  simp only [hz] at tel
  have hterm : ∀ k ∈ range (m + 2),
      (((k + 1 : ℕ) : ℚ) ^ 4 * u m (k + 1) ^ 2 - (k : ℚ) ^ 4 * u m k ^ 2) =
        -((m : ℚ) + 1) ^ 2 * ((2 * (k : ℚ) ^ 2 - ((m : ℚ) + 1) ^ 2) * u m k ^ 2) := by
    intro k hk
    have e := u_succ m k (by simpa [Nat.lt_succ_iff] using mem_range.mp hk)
    push_cast
    have e2 : ((k : ℚ) + 1) ^ 4 * u m (k + 1) ^ 2 =
        (((m + 1 : ℚ) - k) * ((m + 1 : ℚ) + k)) ^ 2 * u m k ^ 2 := by
      rw [show ((k : ℚ) + 1) ^ 4 * u m (k + 1) ^ 2 = (((k : ℚ) + 1) ^ 2 * u m (k + 1)) ^ 2 by ring, e]
      ring
    rw [e2]; ring
  rw [sum_congr rfl hterm, ← mul_sum] at tel
  have hm : ((m : ℚ) + 1) ^ 2 ≠ 0 := by positivity
  simp at tel
  rcases tel with h | h
  · exact absurd h (by positivity)
  · exact h

private lemma apery_form (m : ℕ) :
    ((OMA.S_oeis_a177316_c2.apery (m + 1) : ℚ) + (OMA.S_oeis_a177316_c2.apery m : ℚ)) =
      3 * ∑ k ∈ range (m + 2), u m k ^ 2 := by
  have hm : ((m : ℚ) + 1) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hm
  have hA : ((m : ℚ) + 1) ^ 2 * (OMA.S_oeis_a177316_c2.apery (m + 1) : ℚ) =
      ∑ k ∈ range (m + 2), ((m : ℚ) + 1 + k) ^ 2 * u m k ^ 2 := by
    unfold OMA.S_oeis_a177316_c2.apery
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have h := Nat.choose_mul_succ_eq (m + k) k
    rw [show m + k + 1 - k = m + 1 by omega, show m + k + 1 = m + 1 + k by omega] at h
    have h' := congrArg (fun x : ℕ => (x : ℚ)) h
    push_cast at h'
    unfold u
    linear_combination (-((m + 1).choose k : ℚ) ^ 2 * (((m + 1 + k).choose k : ℚ) * ((m : ℚ) + 1) +
      ((m + k).choose k : ℚ) * ((m : ℚ) + 1 + k))) * h'
  have hB : ((m : ℚ) + 1) ^ 2 * (OMA.S_oeis_a177316_c2.apery m : ℚ) =
      ∑ k ∈ range (m + 2), ((m : ℚ) + 1 - k) ^ 2 * u m k ^ 2 := by
    unfold OMA.S_oeis_a177316_c2.apery
    push_cast
    rw [mul_sum, sum_range_succ _ (m + 1)]
    simp only [u, Nat.choose_self]
    have hz : ((m : ℚ) + 1 - ((m + 1 : ℕ) : ℚ)) = 0 := by push_cast; ring
    rw [hz]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h := Nat.choose_mul_succ_eq m k
    have h' := congrArg (fun x : ℕ => (x : ℚ)) h
    push_cast [Nat.cast_sub (show k ≤ m + 1 by omega)] at h'
    linear_combination (((m + k).choose k : ℚ) ^ 2 * ((m.choose k : ℚ) * ((m : ℚ) + 1) +
      ((m + 1).choose k : ℚ) * ((m : ℚ) + 1 - k))) * h'
  rw [mul_add, hA, hB, ← sum_add_distrib]
  have hs : ∑ k ∈ range (m + 2), (((m : ℚ) + 1 + k) ^ 2 * u m k ^ 2 + ((m : ℚ) + 1 - k) ^ 2 * u m k ^ 2) =
      ∑ k ∈ range (m + 2), (3 * ((m : ℚ) + 1) ^ 2 * u m k ^ 2 +
        (2 * (k : ℚ) ^ 2 - ((m : ℚ) + 1) ^ 2) * u m k ^ 2) :=
    sum_congr rfl fun k _ => by ring
  rw [hs, sum_add_distrib, weighted, add_zero, ← mul_sum]
  ring

end OMA.P_oeis_a177316_c2

open OMA.P_oeis_a177316_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a177316_c2.main := by
  refine ⟨sumForm, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [sumForm, Nat.add_sub_cancel, apery_form]
  push_cast
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold u
  rw [show m + 1 + k - 1 = m + k by omega]
  ring

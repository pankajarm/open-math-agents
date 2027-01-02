import OMAStatements.S_arxiv_2203_02843_c2
import Mathlib.Init

open OMA.S_arxiv_2203_02843_c2

private lemma build (W H r a b u v h k : Nat) (rhk : h+k = r) (e : a+h < b)
    (ew : b ≤ W) (ek : u+k ≤ H) (el : k ≤ v) (ev : v ≤ H) :
    witness W H r a b u v := by
  refine ⟨h,k,rhk,by omega,el,?_⟩
  intro i j hi hj
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega⟩

private lemma bound (W H r a b u v : Nat) (h : witness W H r a b u v) :
    upper W H r a b u v := by
  obtain ⟨c,d,e,f,g,m⟩ := h
  obtain ⟨_,le,_,ve,_,_,_,uk,lt,_⟩ := m 0 0 (Nat.zero_le _) (Nat.zero_le _)
  unfold upper
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_02843_c2.main := by
  intro W H r a b u v pos strict
  constructor
  · rintro ⟨ab,bw,uh,vh,ub,vb⟩ m
    let k := r+a-b
    let h := r-k
    let t := r+1-W
    let s := r-t
    have hk : h+k = r := by unfold h k; omega
    have st : s+t = r := by unfold s t; omega
    have boundx : a+h ≤ b := by unfold h k; omega
    have boundy : u+k ≤ H := by unfold k; omega
    have kv : k ≤ v := by unfold k; omega
    have sw : s < W := by unfold s t; omega
    have th : t ≤ H := by unfold t; omega
    apply build _ _ _ _ _ _ _ (m*h+s) (m*k+t)
    · rw [Nat.succ_mul]
      have e := congrArg (fun x => m*x) hk
      simp only [Nat.mul_add] at e
      omega
    · have e := Nat.mul_le_mul_left m boundx
      rw [Nat.mul_add] at e
      omega
    · rw [Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left m bw) W
    · rw [Nat.succ_mul]
      have e := Nat.mul_le_mul_left m boundy
      rw [Nat.mul_add] at e
      omega
    · exact Nat.add_le_add (Nat.mul_le_mul_left m kv) th
    · rw [Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left m vh) H
  · intro realize
    let q := W+H+1
    have trim : ∀ x y, q*x ≤ q*y + (W+H) → x ≤ y := by
      intro x y h
      by_cases e : x ≤ y
      · exact e
      · have k := Nat.mul_le_mul_left q (show y+1 ≤ x by omega)
        rw [Nat.mul_succ] at k
        omega
    have d := bound _ _ _ _ _ _ _ (realize q)
    unfold upper at d
    rw [Nat.succ_mul q W,Nat.succ_mul q H,Nat.succ_mul q r] at d
    unfold upper
    refine ⟨trim _ _ ?_,trim _ _ ?_,trim _ _ ?_,trim _ _ ?_,trim _ _ ?_,trim _ _ ?_⟩
    all_goals try simp only [Nat.mul_add]
    all_goals omega

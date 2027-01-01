import OMAStatements.S_arxiv_2202_05706_c2
import Mathlib.Init

open OMA.S_arxiv_2202_05706_c2
open Color

private theorem forms : ∀ xs, legal 1 1 xs → ∃ n h, xs = chain n h
  | [], _ => ⟨0,false,rfl⟩
  | [c], h => by
    have hc : c = p := by
      cases c <;> simp [legal,edge,lv,lab] at h ⊢
    subst c
    exact ⟨0,true,rfl⟩
  | c :: z :: xs, h => by
    have hc : c = p := by
      cases c <;> simp [legal,edge,lv,lab] at h ⊢
    subst c
    have hz : z = b := by
      cases z <;> simp [legal,edge,lv,lab] at h ⊢
    subst z
    obtain ⟨n,k,hx⟩ := forms xs h.2.2
    rw [hx]
    exact ⟨n+1,k,rfl⟩

private theorem good (n : Nat) (h : Bool) : legal 1 1 (chain n h) := by
  induction n with
  | zero => cases h <;> simp [chain,legal,edge,lv,lab]
  | succ n ih => simp [chain,legal,edge,lv,lab,ih]

private theorem unique (n : Nat) (h : Bool) (m : Nat) (k : Bool) :
    chain n h = chain m k → n = m ∧ h = k := by
  induction n generalizing m with
  | zero => cases m <;> cases h <;> cases k <;> simp [chain]
  | succ n ih =>
    cases m with
    | zero => cases k <;> simp [chain]
    | succ m => simpa [chain] using ih m

private theorem clearBranch (n : Nat) (h : Bool) (l : Nat) : ¬ inversion l 1 (chain n h) := by
  have pclear (l : Nat) (z : Color) : ¬ (edge l 1 z ∧
      (lab z < lab p ∨ (lab z = lab p ∧ lv p < lv z))) := by
    cases z <;> simp [edge,lv,lab]
  have bclear (z : Color) : ¬ (edge (lv p) (lab p) z ∧
      (lab z < lab b ∨ (lab z = lab b ∧ lv b < lv z))) := by
    cases z <;> simp [edge,lv,lab]
  induction n generalizing l with
  | zero => cases h <;> simp [chain,inversion]
  | succ n ih =>
    rw [chain,inversion,inversion]
    rintro (⟨z,_,hz⟩ | ⟨z,_,hz⟩ | hv)
    · exact pclear l z hz
    · exact bclear z hz
    · exact ih 1 hv

private theorem counts (g : Color → Nat) (i n : Nat) (h : Bool) :
    ((chain n h).filter (fun c => g c = i)).length =
    n * ((if g p = i then 1 else 0) + (if g b = i then 1 else 0)) +
      (if h then (if g p = i then 1 else 0) else 0) := by
  induction n with
  | zero =>
    cases h <;> by_cases hp : g p = i <;> simp [chain,hp]
  | succ n ih =>
    rw [chain,Nat.succ_mul]
    by_cases hp : g p = i <;> by_cases hb : g b = i <;>
      simp [hp,hb,ih] <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_05706_c2.main := by
  have characterization (xs : List Color) : rightBranch xs ↔ legal 1 1 xs := by
    cases xs with
    | nil => simp [rightBranch,legal]
    | cons x xs => cases x <;> simp [rightBranch,legal,edge,lv,lab]
  have classify (xs : List Color) : rightBranch xs ↔ ∃ n h, xs = chain n h := by
    rw [characterization]
    refine ⟨forms xs,?_⟩
    rintro ⟨n,h,rfl⟩
    exact good n h
  refine ⟨?_,?_,classify,unique,?_,?_⟩
  · intro c
    cases c <;> simp [edge,lv,lab]
  · intro c z
    cases c <;> cases z <;> simp [edge,lv,lab]
  · intro xs h
    obtain ⟨n,k,rfl⟩ := (classify xs).mp h
    exact clearBranch n k 0
  · rintro ⟨n,t,l⟩
    refine ⟨rfl,?_,?_,?_⟩
    · simp only [swap,count,vertices,List.filter_append,List.length_append,counts]
      cases t <;> cases l <;> simp [lv] <;> omega
    · simp only [swap,count,vertices,List.filter_append,List.length_append,counts]
      cases t <;> cases l <;> simp [lv] <;> omega
    · intro i
      simp only [swap,count,vertices,List.filter_append,List.length_append,counts]
      cases t <;> cases l <;> by_cases hi : 2 = i <;>
        simp [lab,hi] <;> omega

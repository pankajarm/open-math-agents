import OMAStatements.S_mo_222958_c2
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

open OMA.S_mo_222958_c2

theorem OMA.solution : type_of% @OMA.S_mo_222958_c2.main := by
  classical
  intro A P _ _ wf regular lower D dense compatible unbounded p
  constructor
  · have many : ∃ n, ∀ b : A, ∃ q ≤ p, ∃ a, D q n a ∧ b ≤ a := by
      by_contra! h
      choose lim bad using h
      obtain ⟨b,hb⟩ := regular lim
      obtain ⟨q,hq,n,a,ha,hba⟩ := unbounded p b
      have ht := bad n q hq a ha
      exact (not_lt_of_ge hba) (ht.trans (hb n))
    obtain ⟨n,hn⟩ := many
    have select (b : A) : ∃ a, b ≤ a ∧ ∃ q ≤ p, D q n a := by
      obtain ⟨q,hq,a,ha,hba⟩ := hn b
      exact ⟨a,hba,q,hq,ha⟩
    choose val hv using select
    choose bd hbd using lower
    let step (i : A) (s : (x : A) → x < i → A) := val (bd i s)
    let v : A → A := wf.fix step
    have rule (i : A) : v i = val (bd i (fun j _ => v j)) := by
      exact wf.fix_eq step i
    have mono : StrictMono v := by
      intro i j hij
      rw [rule j]
      exact lt_of_lt_of_le (hbd j (fun x _ => v x) i hij) (hv _).1
    have existsC (i : A) : ∃ q ≤ p, D q n (v i) := by
      rw [rule]
      exact (hv _).2
    choose c hc using existsC
    refine ⟨n,c,v,mono,hc,?_⟩
    rintro i j hne ⟨r,hi,hj⟩
    exact hne (mono.injective (compatible _ _ r n _ _ hi hj (hc i).2 (hc j).2))
  · choose stepD hn using dense
    let s : ℕ → P := Nat.rec p (fun n q => stepD q n)
    have desc (n : ℕ) : s (n+1) ≤ s n := (hn (s n) n).1
    have decide (n : ℕ) : ∃ a, D (s (n+1)) n a := (hn (s n) n).2
    choose value hd using decide
    refine ⟨s,rfl,desc,?_⟩
    rintro ⟨r,hr⟩
    obtain ⟨b,hb⟩ := regular value
    obtain ⟨q,hq,n,a,ha,hba⟩ := unbounded r b
    have he := compatible _ _ q n _ _ le_rfl (hq.trans (hr (n+1))) ha (hd n)
    exact (not_lt_of_ge hba) (he.symm ▸ hb n)

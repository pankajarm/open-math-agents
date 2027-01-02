import OMAStatements.S_mo_128756_c2
import Mathlib.Order.Filter.Ultrafilter.Defs

open OMA.S_mo_128756_c2

namespace Residues

private def res (d r : Nat) : Set Nat := {n | n%d = r}

private lemma pick (p : U) (d : Nat) (hd : 0 < d) :
    ∃ r, r < d ∧ res d r ∈ p := by
  have sel (b : Nat) : {n : Nat | n%d < b} ∈ p → ∃ r, r < b ∧ res d r ∈ p := by
    induction b with
    | zero =>
      intro h
      obtain ⟨n,hn⟩ := Ultrafilter.nonempty_of_mem h
      exact False.elim (Nat.not_lt_zero _ hn)
    | succ b ih =>
      intro h
      have e : {n : Nat | n%d < b+1} = {n : Nat | n%d < b} ∪ res d b := by
        apply Set.ext
        intro n
        change n%d < b+1 ↔ n%d < b ∨ n%d = b
        omega
      rw [e,Ultrafilter.union_mem_iff] at h
      rcases h with h|h
      · obtain ⟨r,hr,hm⟩ := ih h
        exact ⟨r,by omega,hm⟩
      · exact ⟨b,by omega,h⟩
  exact sel d (Filter.mem_of_superset (Filter.univ_mem (f := p.toFilter))
    (fun n _ => Nat.mod_lt n hd))

private lemma uniq {d a b : Nat} {p : U} (ha : res d a ∈ p) (hb : res d b ∈ p) : a = b := by
  have h : res d a ∩ res d b ∈ p.toFilter := Filter.inter_mem ha hb
  obtain ⟨n,hna,hnb⟩ := Filter.nonempty_of_mem h
  exact Eq.trans (Eq.symm hna) hnb

private lemma addRes {p q : U} {d a b : Nat}
    (hp : res d a ∈ p) (hq : res d b ∈ q) :
    res d ((a+b)%d) ∈ plus p q := by
  change {n | {m | (n+m)%d = (a+b)%d} ∈ q} ∈ p.toFilter
  apply Filter.mem_of_superset hp
  intro n hn
  change {m | (n+m)%d = (a+b)%d} ∈ q.toFilter
  apply Filter.mem_of_superset hq
  intro m hm
  change n%d = a at hn
  change m%d = b at hm
  change (n+m)%d = (a+b)%d
  rw [Nat.add_mod,hn,hm]

end Residues

open Residues

theorem OMA.solution : type_of% @OMA.S_mo_128756_c2.main := by
  have kernel (p : U) (hp : generated p) (d : Nat) (hd : 0 < d) : res d 0 ∈ p := by
    apply hp (fun q => res d 0 ∈ q)
    · intro q hq
      obtain ⟨r,hr,hm⟩ := pick q d hd
      have h := addRes hm hm
      rw [hq] at h
      have he := uniq h hm
      have hz : r = 0 := by
        by_cases lt : r+r < d
        · rw [Nat.mod_eq_of_lt lt] at he
          omega
        · rw [Nat.mod_eq_sub_mod (by omega : d ≤ r+r), Nat.mod_eq_of_lt (by omega : r+r-d < d)] at he
          omega
      rwa [hz] at hm
    · intro r s hr hs
      simpa using addRes hr hs
    · intro r h
      apply Classical.byContradiction
      intro hn
      obtain ⟨s,hs,hs'⟩ := h _ (Ultrafilter.compl_mem_iff_notMem.mpr hn)
      exact (Ultrafilter.compl_mem_iff_notMem.mp hs') hs
  refine ⟨kernel,?_⟩
  intro n m p q hp hq he
  let d := n+m+1
  have hn : res d n ∈ (pure n : U) :=
    Ultrafilter.mem_pure.mpr (Nat.mod_eq_of_lt (by unfold d;omega))
  have hm : res d m ∈ (pure m : U) :=
    Ultrafilter.mem_pure.mpr (Nat.mod_eq_of_lt (by unfold d;omega))
  have h := addRes hn (kernel p hp d (by unfold d; omega))
  rw [he] at h
  have e := uniq h (addRes hm (kernel q hq d (by unfold d;omega)))
  rwa [Nat.add_zero,Nat.add_zero,Nat.mod_eq_of_lt (by unfold d;omega : n<d),
    Nat.mod_eq_of_lt (by unfold d;omega : m<d)] at e

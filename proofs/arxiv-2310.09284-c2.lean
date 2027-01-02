import OMAStatements.S_arxiv_2310_09284_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2310_09284_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09284_c2.main := by
  intro I M SH adm T step compact stationary close continuous unique
  intro j ε he
  by_contra! bad
  let s (n : ℕ) := Classical.choose (bad n)
  have hs (n : ℕ) : n ≤ s n ∧ ε ≤ |M (s n) j - SH j| := Classical.choose_spec (bad n)
  obtain ⟨r,u,hr,hu,conv⟩ := compact s (fun n => (hs n).1)
  have later (n : ℕ) : n ≤ s (r n) := le_trans (hr n) (hs (r n)).1
  have moved := continuous _ _ hu conv
  have fixed : T u = u := by
    funext i
    by_contra hne
    let d := |T u i - u i| / 4
    have dp : 0 < d := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    obtain ⟨A,hA⟩ := conv i d dp
    obtain ⟨B,hB⟩ := moved i d dp
    obtain ⟨C,hC⟩ := close i d dp
    let n := A+B+C
    obtain ⟨la,ra⟩ := abs_lt.mp (hA n (by unfold n; omega))
    obtain ⟨lb,rb⟩ := abs_lt.mp (hB n (by unfold n; omega))
    have hc := hC (s (r n)) (le_trans (by unfold n; omega) (later n))
    rw [stationary] at hc
    obtain ⟨lc,rc⟩ := abs_lt.mp hc
    have hlt : |T u i - u i| < 4*d := by
      apply abs_lt.mpr
      constructor <;> linarith
    unfold d at hlt
    linarith
  have eq := unique u hu fixed
  subst u
  obtain ⟨N,hn⟩ := conv j ε he
  exact (hs (r N)).2.not_gt (hn N le_rfl)

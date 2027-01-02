import OMAStatements.S_arxiv_2105_08580_c2
import Mathlib.Init

open OMA.S_arxiv_2105_08580_c2

private theorem emptySum {I : Type} (f : I → Int) (L : List I)
    (h : ∀ x ∈ L, f x = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp), Int.zero_add]
    exact ih fun x hx => h x (by simp [hx])

private theorem oneTerm {I : Type} (f : I → Int) (u : I) (L : List I)
    (hd : L.Nodup) (hu : u ∈ L) (h : ∀ v, f v ≠ 0 → v = u) : (L.map f).sum = f u := by
  induction L with
  | nil => simp at hu
  | cons a L ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hu with rfl | hm
    · rw [emptySum f L, Int.add_zero]
      intro x hx
      apply Classical.byContradiction; intro hn
      exact ha ((h x hn) ▸ hx)
    · have hz : f a = 0 := by
        apply Classical.byContradiction; intro hn
        exact ha ((h a hn).symm ▸ hm)
      rw [hz, Int.zero_add, ih hl hm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_08580_c2.main := by
  intro I J P A _ _ rows D factors Φ coeff nodup all sep tail lead cancel
  have bound (x y : I) (h : SameBlock D x y) : (factors x).count Φ ≤ (factors y).count Φ := by
    apply Classical.byContradiction; intro high
    let k := (factors x).count Φ
    have hy : (factors y).count Φ < k := by unfold k; omega
    have hk : 0 < k := by omega
    obtain ⟨a, hx⟩ := lead x hk
    let S (v : I) := SameBlock D x v ∧ coeff v k a ≠ 0
    have sx : S x := ⟨SameBlock.self x, hx⟩
    have ny : ¬ S y := fun sy => sy.2 (tail y k hy a)
    obtain ⟨i, j, si, ij, uniq⟩ := sep x S sx (fun _ hs => hs.1) ⟨y, h, ny⟩
    let f (v : I) := (D v j : Int) * coeff v k a
    have only (v : I) (hv : f v ≠ 0) : v = i := by
      obtain ⟨hvj, hc⟩ := Int.mul_ne_zero_iff.mp hv
      have vj := Int.ofNat_ne_zero.mp hvj
      have conn := si.1.chain (SameBlock.link ij vj)
      exact uniq v ⟨conn, hc⟩ vj
    have nz : f i ≠ 0 := Int.mul_ne_zero (Int.ofNat_ne_zero.mpr ij) si.2
    exact nz ((oneTerm f i rows nodup (all i) only).symm.trans (cancel j k hk a))
  exact fun x y h => Nat.le_antisymm (bound x y h) (bound y x h.rev)

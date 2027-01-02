import OMAStatements.S_arxiv_1806_00267_c2
import Mathlib.Tactic.Ring
open OMA.S_arxiv_1806_00267_c2

variable {K E B I : Type} [Field K] {u : E → Bool → K} {v : B → I → K}

private theorem equations (hu : CoversLine u) (hv : Free v) (z : Bool → I → K) :
    ProductImage u v z ↔
      (∃ r i, z r i ≠ 0) ∧ Minors z ∧
      (∀ r, (∃ i, z r i ≠ 0) → Image v (z r)) := by
  constructor
  · rintro ⟨e,b,c,hc,h⟩
    obtain ⟨r,hr⟩ := hu.1 e
    obtain ⟨i,hi⟩ := hv b
    refine ⟨⟨r,i,?_⟩,?_,?_⟩
    · rw [h]
      exact mul_ne_zero hc (mul_ne_zero hr hi)
    · intro r s i j
      simp only [h]
      ring
    · rintro s ⟨j,hj⟩
      refine ⟨b,c * u e s,?_,fun k => ?_⟩
      · intro he
        apply hj
        rw [h, ← mul_assoc, he, zero_mul]
      · rw [h, mul_assoc]
  · rintro ⟨⟨r,i,hi⟩,hm,rows⟩
    obtain ⟨b,c,hc,hb⟩ := rows r ⟨i,hi⟩
    obtain ⟨e,d,hd,he⟩ := hu.2 (fun s => z s i) ⟨r,hi⟩
    have hn := mul_ne_zero hd hi
    refine ⟨e,b,c / (d * z r i),div_ne_zero hc hn,fun s j => ?_⟩
    rw [he, div_mul_eq_mul_div, eq_div_iff hn]
    calc
      _ = d * (z s j * z r i) := by ring
      _ = d * (z s i * (c * v b j)) := by rw [hm r s i j, hb j]
      _ = _ := by ring

private theorem duplicate (hu : CoversLine u) (hv : Free v) (x : I → K) :
    ProductImage u v (fun _ => x) ↔ Image v x := by
  rw [equations hu hv]
  constructor
  · rintro ⟨⟨r,i,hi⟩,_,rows⟩
    exact rows r ⟨i,hi⟩
  · intro h
    refine ⟨?_, fun _ _ _ _ => mul_comm _ _, fun _ _ => h⟩
    obtain ⟨b,c,hc,hb⟩ := h
    obtain ⟨i,hi⟩ := hv b
    exact ⟨false,i,by rw [hb]; exact mul_ne_zero hc hi⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_00267_c2.main := by
  intro K E B I _ u v hu hv
  refine ⟨equations hu hv,?_⟩
  intro E' B' u' v' hu' hv'
  constructor
  · intro h x
    exact (duplicate hu hv x).symm.trans ((h _).trans (duplicate hu' hv' x))
  · intro h z
    rw [equations hu hv, equations hu' hv']
    simp only [h]

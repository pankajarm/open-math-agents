import OMAStatements.S_arxiv_2503_18827_c2
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2503_18827_c2

private theorem clearCoeff {E : Type} [Field E] {F : Subfield E} {z r s : E}
    (hz : z ∉ F) (hr : r ∈ F) (hs : s ∈ F) (he : r + s*z ∈ F) : s = 0 := by
  by_contra hn
  apply hz
  have h := F.div_mem (F.sub_mem he hr) hs
  rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ hn] at h

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_18827_c2.main := by
  intro E _ K L x y a b c h2 hKL hx nx ny ha hb hc hax hay formL formE
  have dbl (w : E) : w + w = 0 := by rw [← two_mul, h2, zero_mul]
  have expand (u v z : E) :
      AS (u+v*z) = AS u + v^2 * AS z + AS v * z := by
    unfold AS
    calc
      _ = u^2 - u + v^2 * (z^2 - z) + (v^2 - v) * z + 2*u*v*z := by ring
      _ = _ := by simp [h2]
  have good (d : E) (hd : d ∈ K) (ed : AS d = c) :
      y + d*x ∉ L ∧ AS (y + d*x) = b + d^2*a := by
    constructor
    · intro hz
      apply ny
      simpa using L.sub_mem hz (L.mul_mem (hKL hd) hx)
    · rw [expand, hay, ed, hax]
      calc
        _ = b + d^2*a + (c*x + c*x) := by ring
        _ = _ := by rw [dbl, add_zero]
  constructor
  · constructor
    · rintro ⟨t, nt, ht⟩
      obtain ⟨u,v,hu,hv,rfl⟩ := formE t
      have nv : v ≠ 0 := by
        intro he
        apply nt
        simpa [he] using hu
      rw [expand, hay] at ht
      have hcoeff := clearCoeff ny
        (L.add_mem (L.sub_mem (L.pow_mem hu 2) hu)
          (L.mul_mem (L.pow_mem hv 2) (L.add_mem (hKL hb) (L.mul_mem (hKL hc) hx))))
        (L.sub_mem (L.pow_mem hv 2) hv) (hKL ht)
      have hv1 : v = 1 := by
        have h : v * (v - 1) = 0 := by rw [mul_sub, mul_one, ← sq]; exact hcoeff
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nv)
      obtain ⟨r,s,hr,hs,rfl⟩ := formL u hu
      have e : (AS r + s^2*a + b) + (AS s + c)*x ∈ K := by
        rw [hv1, expand, hax] at ht
        have h1 : AS (1 : E) = 0 := by simp [AS]
        rw [h1, zero_mul, add_zero, one_pow, one_mul] at ht
        convert ht using 1
        ring
      have z := clearCoeff nx
        (K.add_mem (K.add_mem (K.sub_mem (K.pow_mem hr 2) hr)
          (K.mul_mem (K.pow_mem hs 2) ha)) hb)
        (K.add_mem (K.sub_mem (K.pow_mem hs 2) hs) hc) e
      exact ⟨s,hs,add_right_cancel (show AS s + c = c + c by rw [dbl]; exact z)⟩
    · rintro ⟨d,hd,ed⟩
      obtain ⟨hn,he⟩ := good d hd ed
      exact ⟨y+d*x, hn, he.symm ▸ K.add_mem hb (K.mul_mem (K.pow_mem hd 2) ha)⟩
  · intro d hd ed
    refine ⟨(good d hd ed).1, (good d hd ed).2, ?_⟩
    intro F hKF hFx hFz t
    have hFy : y ∈ F := by simpa using F.sub_mem hFz (F.mul_mem (hKF hd) hFx)
    have hLF : L ≤ F := by
      intro u hu
      obtain ⟨r,s,hr,hs,rfl⟩ := formL u hu
      exact F.add_mem (hKF hr) (F.mul_mem (hKF hs) hFx)
    obtain ⟨u,v,hu,hv,rfl⟩ := formE t
    exact F.add_mem (hLF hu) (F.mul_mem (hLF hv) hFy)

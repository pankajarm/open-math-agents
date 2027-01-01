import OMAStatements.S_mo_256521_c2
import Mathlib.Tactic.Linarith

open OMA.S_mo_256521_c2

theorem OMA.solution : type_of% @OMA.S_mo_256521_c2.main := by
  intro G X _ _ _ _ δ K hd hk four acyl
  let C := 2*K + 2*δ + 1
  have hC : 0 ≤ C := by unfold C; linarith
  obtain ⟨D,hD⟩ := acyl (2*C+δ) (by linarith)
  refine ⟨max D (2*C+δ+1),?_⟩
  intro A B hA hB a ha b hb hdist hmin H hH
  obtain ⟨hD',hfar⟩ := max_le_iff.mp hdist
  have proj (S : Set X) (hS : Subdivides K S) (x y u : X) (hx : x ∈ S) (hu : u ∈ S)
      (near : ∀ z ∈ S, dist x y ≤ dist z y) :
      dist x y + dist x u - C ≤ dist y u := by
    by_cases h : K+δ+1 ≤ dist x u
    · obtain ⟨z,hz,h1,h2⟩ := hS x hx u hu (K+δ+1) (by linarith) h
      have step := four z y x u
      rw [dist_comm z x, dist_comm y x] at step
      rcases le_total (dist x z + dist y u) (dist z u + dist x y) with hle|hle
      · rw [max_eq_right hle] at step
        linarith [near z hz]
      · rw [max_eq_left hle] at step
        unfold C
        linarith [near z hz]
    · have := near u hu
      rw [dist_comm u y] at this
      unfold C
      linarith
  have fin : (H : Set G).Finite := by
    apply (hD a b hD').subset
    intro g hg
    obtain ⟨ga,gb⟩ := hH g hg
    have p := proj A hA a b (g • a) ha (ga ha) (fun z hz => hmin z hz b hb)
    have q := proj B hB b a (g • b) hb (gb hb) (fun z hz => by
      rw [dist_comm b a,dist_comm z a]; exact hmin a ha z hz)
    rw [dist_comm b a] at q
    have step := four b (g • a) a (g • b)
    rw [dist_smul,dist_comm b a,dist_comm (g • a) a] at step
    have total : dist a (g • a) + dist b (g • b) ≤ 2*C+δ := by
      rcases le_total (dist a b + dist a b) (dist b (g • b) + dist a (g • a)) with e|e
      · rw [max_eq_right e] at step
        linarith
      · rw [max_eq_left e] at step
        linarith
    exact ⟨by linarith [show 0 ≤ dist b (g • b) from dist_nonneg],
      by linarith [show 0 ≤ dist a (g • a) from dist_nonneg]⟩
  exact ⟨fin,H.fg_iff.mpr ⟨H,Subgroup.closure_eq H,fin⟩⟩

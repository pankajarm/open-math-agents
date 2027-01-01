import OMAStatements.S_arxiv_2305_07301_c2
import Mathlib

namespace Z6CommGraph

open OMA.S_arxiv_2305_07301_c2

theorem general (G : Type) [Group G]
    (ht : ∀ x y z : G, x ∉ Subgroup.center G → y ∉ Subgroup.center G → z ∉ Subgroup.center G →
        Commute x y → Commute y z → Commute x z) :
    ¬ HasInducedP4 (commutingGraph G) := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, had, hac', hbd', had'⟩
  have nac : ¬ Commute a c := fun h => hac ⟨hac', h⟩
  have nbd : ¬ Commute b d := fun h => hbd ⟨hbd', h⟩
  have na : a ∉ Subgroup.center G := fun h =>
    nac ((Subgroup.mem_center_iff.mp h c).symm)
  have nb : b ∉ Subgroup.center G := fun h =>
    nbd ((Subgroup.mem_center_iff.mp h d).symm)
  have nc : c ∉ Subgroup.center G := fun h =>
    nac (Subgroup.mem_center_iff.mp h a)
  exact nac (ht a b c na nb nc hab.2 hbc.2)

open DihedralGroup

theorem central_of (n : ℕ) (i : ZMod n) (hi : i + i = 0) :
    (r i : DihedralGroup n) ∈ Subgroup.center (DihedralGroup n) := by
  rw [Subgroup.mem_center_iff]
  intro g
  cases g with
  | r k => simp only [r_mul_r]; rw [add_comm]
  | sr k =>
    simp only [r_mul_sr, sr_mul_r]
    congr 1
    linear_combination hi

theorem comm_r_sr (n : ℕ) (i j : ZMod n) (h : Commute (r i : DihedralGroup n) (sr j)) :
    i + i = 0 := by
  have h' : r i * sr j = sr j * r i := h
  simp only [r_mul_sr, sr_mul_r, sr.injEq] at h'
  linear_combination -h'

theorem comm_sr_sr (n : ℕ) (i j : ZMod n) (h : Commute (sr i : DihedralGroup n) (sr j)) :
    j - i = i - j := by
  have h' : sr i * sr j = sr j * sr i := h
  simp only [sr_mul_sr, r.injEq] at h'
  exact h'

theorem dihedral_trans (n : ℕ) : ∀ x y z : DihedralGroup n, x ∉ Subgroup.center _ →
    y ∉ Subgroup.center _ → z ∉ Subgroup.center _ →
    Commute x y → Commute y z → Commute x z := by
  intro x y z hx hy hz hxy hyz
  cases y with
  | r j =>
    cases x with
    | sr i => exact absurd (central_of n j (comm_r_sr n j i hxy.symm)) hy
    | r i =>
      cases z with
      | sr k => exact absurd (central_of n j (comm_r_sr n j k hyz)) hy
      | r k =>
        show r i * r k = r k * r i
        simp only [r_mul_r]; rw [add_comm]
  | sr j =>
    cases x with
    | r i => exact absurd (central_of n i (comm_r_sr n i j hxy)) hx
    | sr i =>
      cases z with
      | r k => exact absurd (central_of n k (comm_r_sr n k j hyz.symm)) hz
      | sr k =>
        have h1 := comm_sr_sr n i j hxy
        have h2 := comm_sr_sr n j k hyz
        show sr i * sr k = sr k * sr i
        simp only [sr_mul_sr, r.injEq]
        linear_combination h1 + h2

theorem product (H K : Type) [Group H] [Group K] (hH : ∃ a b : H, ¬ Commute a b)
    (hK : ∃ u v : K, ¬ Commute u v) : HasInducedP4 (commutingGraph (H × K)) := by
  obtain ⟨a, b, hab⟩ := hH
  obtain ⟨u, v, huv⟩ := hK
  have ha : a ≠ 1 := by rintro rfl; exact hab (Commute.one_left b)
  have hu : u ≠ 1 := by rintro rfl; exact huv (Commute.one_left v)
  have pc : ∀ (p q : H × K), Commute p q ↔ Commute p.1 q.1 ∧ Commute p.2 q.2 := by
    intro p q
    simp only [Commute, SemiconjBy, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul]
  refine ⟨(a, u), (1, u), (b, 1), (1, v), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun h => ha (congrArg Prod.fst h), (pc _ _).2 ⟨Commute.one_right a, Commute.refl u⟩⟩
  · refine ⟨fun h => hu (congrArg Prod.snd h), (pc _ _).2 ⟨Commute.one_left b, Commute.one_right u⟩⟩
  · refine ⟨fun h => ?_, (pc _ _).2 ⟨Commute.one_right b, Commute.one_left v⟩⟩
    have h1 : b = 1 := congrArg Prod.fst h
    subst h1; exact hab (Commute.one_right a)
  · exact fun h => hab ((pc _ _).1 h.2).1
  · exact fun h => huv ((pc _ _).1 h.2).2
  · exact fun h => huv ((pc _ _).1 h.2).2
  · intro h; obtain ⟨h1, -⟩ := Prod.mk.inj h; exact hab (h1 ▸ Commute.refl a)
  · intro h; obtain ⟨-, h1⟩ := Prod.mk.inj h; exact huv (h1 ▸ Commute.refl u)
  · intro h; obtain ⟨-, h1⟩ := Prod.mk.inj h; exact huv (h1 ▸ Commute.refl u)

end Z6CommGraph

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_07301_c2.main :=
  ⟨Z6CommGraph.general, fun n => Z6CommGraph.general _ (Z6CommGraph.dihedral_trans n),
    Z6CommGraph.product⟩

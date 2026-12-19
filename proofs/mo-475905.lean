import OMAStatements.S_mo_475905
import Mathlib
-- Credit: @pankajarm

namespace OMA.X241w1b
open OMA.S_mo_475905

def W (T : Opens) (u0 : T.U) (x : ℕ → T.X) : ℕ → T.U
  | 0 => u0
  | k + 1 => T.meet (W T u0 x k) (T.withoutPoint (x k))

theorem mem_W (T : Opens) (u0 : T.U) (x : ℕ → T.X) (n : ℕ) (y : T.X) :
    T.mem (W T u0 x n) y ↔ T.mem u0 y ∧ ∀ i, i < n → y ≠ x i := by
  induction n with
  | zero => simp [W]
  | succ k ih =>
    simp only [W, T.mem_meet, T.mem_withoutPoint, ih]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h2 i h
      · subst h; exact h3
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun i hi => h2 i (Nat.lt_succ_of_lt hi)⟩, h2 k (Nat.lt_succ_self k)⟩

theorem zg_mono {T : Opens} (A : Sections T) {u v : T.U} (h : Sub T v u) (s : A.M u)
    (y : T.X) (hy : T.mem v y) (hz : ZeroGerm A u s y) : ZeroGerm A v (A.res h s) y := by
  obtain ⟨w, hw, hyw, hs⟩ := hz
  have hm : Sub T (T.meet w v) v := fun z hz => ((T.mem_meet w v z).mp hz).2
  have hm2 : Sub T (T.meet w v) w := fun z hz => ((T.mem_meet w v z).mp hz).1
  have hm3 : Sub T (T.meet w v) u := fun z hz => hw z (hm2 z hz)
  refine ⟨T.meet w v, hm, (T.mem_meet w v y).mpr ⟨hyw, hy⟩, ?_⟩
  rw [A.trans h hm hm3, ← A.trans hw hm2 hm3, hs, A.res_zero]

theorem zg_of_res {T : Opens} (A : Sections T) {u v : T.U} (h : Sub T v u) (s : A.M u)
    (y : T.X) (hz : ZeroGerm A v (A.res h s) y) : ZeroGerm A u s y := by
  obtain ⟨w, hw, hyw, hs⟩ := hz
  have hwu : Sub T w u := fun z hz => h z (hw z hz)
  refine ⟨w, hwu, hyw, ?_⟩
  rw [← A.trans h hw hwu, hs]

theorem zg_zero {T : Opens} (A : Sections T) (u : T.U) (y : T.X) (hy : T.mem u y) :
    ZeroGerm A u (A.zero u) y :=
  ⟨u, fun _ h => h, hy, A.res_zero _⟩

theorem zg_sub {T : Opens} (A : Sections T) (u : T.U) (s t : A.M u) (y : T.X)
    (hs : ZeroGerm A u s y) (ht : ZeroGerm A u t y) : ZeroGerm A u (A.sub u s t) y := by
  obtain ⟨v, hv, hyv, hsv⟩ := hs
  have ht' := zg_mono A hv t y hyv ht
  obtain ⟨w, hw, hyw, htw⟩ := ht'
  have hwu : Sub T w u := fun z hz => hv z (hw z hz)
  refine ⟨w, hwu, hyw, ?_⟩
  rw [A.res_sub, ← A.trans hv hw hwu, ← A.trans hv hw hwu, hsv, A.res_zero]
  rw [htw, A.sub_zero]

theorem zg_act {T : Opens} (A : Sections T) (u : T.U) (d : A.D u) (s : A.M u) (y : T.X)
    (hs : ZeroGerm A u s y) : ZeroGerm A u (A.act u d s) y := by
  obtain ⟨v, hv, hyv, hsv⟩ := hs
  exact ⟨v, hv, hyv, by rw [A.res_act, hsv, A.act_zero]⟩

def FF {T : Opens} (A : Sections T) (x : ℕ → T.X) (n : ℕ) : Subsheaf A where
  has u s := ∀ i, i < n → T.mem u (x i) → ZeroGerm A u s (x i)
  zero u i _ hm := zg_zero A u _ hm
  sub u s t hs ht i hi hm := zg_sub A u s t _ (hs i hi hm) (ht i hi hm)
  act u d s hs i hi hm := zg_act A u d s _ (hs i hi hm)
  restrict u v h s hs i hi hm := zg_mono A h s _ hm (hs i hi (h _ hm))
  glue u s hg i hi hm := by
    obtain ⟨v, h, hv, hh⟩ := hg (x i) hm
    exact zg_of_res A h s _ (hh i hi hv)

end OMA.X241w1b

open OMA.S_mo_475905 OMA.X241w1b in
theorem OMA.solution : type_of% @OMA.S_mo_475905.main := by
  intro T A x hx hne
  refine ⟨FF A x, fun n u s => Iff.rfl, fun n => ⟨?_, ?_⟩⟩
  · intro u s hs i hi hm
    exact hs i (Nat.lt_succ_of_lt hi) hm
  · obtain ⟨u0, hu0, s0, hs0⟩ := hne n
    have hsub : Sub T (W T u0 x n) u0 := fun y hy => ((mem_W T u0 x n y).mp hy).1
    refine ⟨W T u0 x n, A.res hsub s0, ?_, ?_⟩
    · intro i hi hm
      exact absurd rfl (((mem_W T u0 x n (x i)).mp hm).2 i hi)
    · intro h
      have hmem : T.mem (W T u0 x n) (x n) := by
        refine (mem_W T u0 x n (x n)).mpr ⟨hu0, fun i hi heq => ?_⟩
        have := hx n i heq
        omega
      exact hs0 (zg_of_res A hsub s0 _ (h n (Nat.lt_succ_self n) hmem))

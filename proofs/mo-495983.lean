import OMAStatements.S_mo_495983
import Mathlib

namespace OMA_H_S
open OMA.S_mo_495983 D0 ZFSet Ordinal

def ren (f : ℕ → ℕ) : D0 → D0
  | .mem i j => .mem (f i) (f j)
  | .eq i j => .eq (f i) (f j)
  | .neg φ => .neg (ren f φ)
  | .and φ ψ => .and (ren f φ) (ren f ψ)
  | .all i j φ => .all (f i) (f j) (ren f φ)

theorem sat_ren {M : Type*} (E : M → M → Prop) (f : ℕ → ℕ) (hf : Function.Injective f) (φ : D0) :
    ∀ v, (ren f φ).sat E v ↔ φ.sat E (v ∘ f) := by
  induction φ with
  | mem i j => intro v; rfl
  | eq i j => intro v; rfl
  | neg φ ih => intro v; simp only [ren, D0.sat, ih]
  | and φ ψ ih1 ih2 => intro v; simp only [ren, D0.sat, ih1, ih2]
  | all i j φ ih =>
    intro v
    simp only [ren, D0.sat, ih, Function.update_comp_eq_of_injective _ hf]
    rfl

def ex (i j : ℕ) (φ : D0) : D0 := .neg (.all i j (.neg φ))
def imp (φ ψ : D0) : D0 := .neg (.and φ (.neg ψ))

theorem sat_ex {M : Type*} (E : M → M → Prop) (i j φ v) :
    (ex i j φ).sat E v ↔ ∃ x, E x (v j) ∧ φ.sat E (Function.update v i x) := by
  simp [ex, D0.sat]

theorem sat_imp {M : Type*} (E : M → M → Prop) (φ ψ v) :
    (imp φ ψ).sat E v ↔ (φ.sat E v → ψ.sat E v) := by
  simp [imp, D0.sat]

theorem equiv {M : Type*} (E : M → M → Prop) (hp : Pairing E) (hu : Union E) :
    D0Collection E ↔ S1Collection E := by
  constructor
  · intro h φ v a ha
    let f : ℕ → ℕ := fun n => match n with
      | 0 => 0
      | 1 => 3
      | 2 => 4
      | k+3 => k+5
    have hf : Function.Injective f := by
      intro p q hpq
      rcases p with _|_|_|p <;> rcases q with _|_|_|q <;> simp [f] at hpq <;> omega
    let v' : ℕ → M := fun n => v (n-2)
    have key : ∀ x w, (ex 3 1 (ex 4 1 (ren f φ))).sat E (Function.update (Function.update v' 0 x) 1 w) ↔
        ∃ y, E y w ∧ ∃ z, E z w ∧ φ.sat E (Function.update (Function.update (Function.update v 0 x) 1 y) 2 z) := by
      intro x w
      simp only [sat_ex, sat_ren E f hf]
      have : ∀ y z, (Function.update (Function.update (Function.update (Function.update v' 0 x) 1 w) 3 y) 4 z) ∘ f
          = Function.update (Function.update (Function.update v 0 x) 1 y) 2 z := by
        intro y z
        funext n
        rcases n with _|_|_|n <;> simp [f, v', Function.update_apply]
      simp only [this]
      simp [Function.update_apply]
    obtain ⟨b, hb⟩ := h (ex 3 1 (ex 4 1 (ren f φ))) v' a (by
      intro x hx
      obtain ⟨y, z, h1⟩ := ha x hx
      obtain ⟨w, hw⟩ := hp y z
      exact ⟨w, (key x w).2 ⟨y, (hw y).2 (Or.inl rfl), z, (hw z).2 (Or.inr rfl), h1⟩⟩)
    obtain ⟨B, hB⟩ := hu b
    refine ⟨B, fun x hx => ?_⟩
    obtain ⟨w, hw, h1⟩ := hb x hx
    obtain ⟨y, hy, z, _, h2⟩ := (key x w).1 h1
    exact ⟨y, (hB y).2 ⟨w, hw, hy⟩, z, h2⟩
  · intro h φ v a ha
    let f : ℕ → ℕ := fun n => match n with
      | 0 => 0
      | 1 => 1
      | k+2 => k+3
    have hf : Function.Injective f := by
      intro p q hpq
      rcases p with _|_|p <;> rcases q with _|_|q <;> simp [f] at hpq <;> omega
    let v' : ℕ → M := fun n => v (n-1)
    have key : ∀ x y z, (ren f φ).sat E (Function.update (Function.update (Function.update v' 0 x) 1 y) 2 z) ↔
        φ.sat E (Function.update (Function.update v 0 x) 1 y) := by
      intro x y z
      rw [sat_ren E f hf]
      have : (Function.update (Function.update (Function.update v' 0 x) 1 y) 2 z) ∘ f
          = Function.update (Function.update v 0 x) 1 y := by
        funext n
        rcases n with _|_|n <;> simp [f, v', Function.update_apply]
      rw [this]
    obtain ⟨b, hb⟩ := h (ren f φ) v' a (by
      intro x hx
      obtain ⟨y, h1⟩ := ha x hx
      exact ⟨y, y, (key x y y).2 h1⟩)
    refine ⟨b, fun x hx => ?_⟩
    obtain ⟨y, hy, z, h1⟩ := hb x hx
    exact ⟨y, hy, (key x y z).1 h1⟩

theorem lim : Order.IsSuccLimit (ω + ω : Ordinal.{0}) :=
  Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0

theorem sl {a : Ordinal.{0}} (h : a < ω + ω) : Order.succ a < ω + ω := lim.succ_lt h

theorem om_lt : (ω : Ordinal.{0}) < ω + ω := lt_add_of_pos_right _ omega0_pos

theorem mem_H {x : ZFSet.{0}} (y : H) (h : x ∈ y.1) : x.rank < ω + ω :=
  (rank_lt_of_mem h).trans y.2

theorem pairH {x y : ZFSet.{0}} (hx : x.rank < ω+ω) (hy : y.rank < ω+ω) :
    ({x, y} : ZFSet).rank < ω+ω := by
  rw [rank_pair]; exact max_lt (sl hx) (sl hy)

theorem pairing : Pairing H.E := by
  intro a b
  refine ⟨⟨{a.1, b.1}, pairH a.2 b.2⟩, fun x => ?_⟩
  show x.1 ∈ ({a.1, b.1} : ZFSet) ↔ _
  rw [mem_pair]
  exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm

theorem union : Union H.E := by
  intro a
  refine ⟨⟨⋃₀ a.1, (rank_sUnion_le _).trans_lt a.2⟩, fun x => ?_⟩
  show x.1 ∈ (⋃₀ a.1 : ZFSet) ↔ _
  rw [mem_sUnion]
  constructor
  · rintro ⟨y, hy, hx⟩; exact ⟨⟨y, mem_H a hy⟩, hy, hx⟩
  · rintro ⟨y, hy, hx⟩; exact ⟨y.1, hy, hx⟩

theorem nat_rank (n : ℕ) : (mk (PSet.ofNat n)).rank < ω := by
  induction n with
  | zero =>
    have : mk (PSet.ofNat 0) = ∅ := rfl
    rw [this, rank_empty]; exact omega0_pos
  | succ n ih =>
    have : mk (PSet.ofNat (n+1)) = insert (mk (PSet.ofNat n)) (mk (PSet.ofNat n)) := rfl
    rw [this, rank_insert]
    exact max_lt (isSuccLimit_omega0.succ_lt ih) ih

theorem om_rank : (ZFSet.omega.{0}).rank ≤ ω := by
  rw [rank_le_iff]
  intro y hy
  induction y using Quotient.inductionOn with
  | h y =>
    obtain ⟨⟨n⟩, hn⟩ := hy
    have : mk y = mk (PSet.ofNat n) := ZFSet.sound hn
    change (mk y).rank < ω
    rw [this]; exact nat_rank n

theorem rest : Extensionality H.E ∧ Pairing H.E ∧ Union H.E ∧ Infinity H.E ∧ PowerSet H.E ∧
      FullSeparation H.E ∧ FullFoundation H.E := by
  refine ⟨?_, pairing, union, ?_, ?_, ?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    apply ZFSet.ext
    intro x
    exact ⟨fun hx => (h ⟨x, mem_H a hx⟩).1 hx, fun hx => (h ⟨x, mem_H b hx⟩).2 hx⟩
  · let w : H := ⟨ZFSet.omega, om_rank.trans_lt om_lt⟩
    refine ⟨w, ⟨⟨∅, by rw [rank_empty]; exact omega0_pos.trans om_lt⟩, ZFSet.omega_zero, fun x => ZFSet.notMem_empty _⟩, ?_⟩
    intro x hx
    have hs : insert x.1 x.1 ∈ ZFSet.omega := ZFSet.omega_succ hx
    refine ⟨⟨_, mem_H w hs⟩, hs, fun z => ?_⟩
    show z.1 ∈ insert x.1 x.1 ↔ z.1 ∈ x.1 ∨ z = x
    rw [mem_insert_iff, or_comm]
    exact or_congr Iff.rfl Subtype.ext_iff.symm
  · intro a
    refine ⟨⟨powerset a.1, by rw [rank_powerset]; exact sl a.2⟩, fun x => ?_⟩
    show x.1 ∈ powerset a.1 ↔ _
    rw [mem_powerset]
    constructor
    · intro h z hz; exact h hz
    · intro h z hz; exact h ⟨z, mem_H x hz⟩ hz
  · intro P a
    let s := ZFSet.sep (fun z => ∃ h : z.rank < ω+ω, P ⟨z, h⟩) a.1
    have hs : s.rank < ω+ω := (rank_mono (fun z hz => (mem_sep.1 hz).1)).trans_lt a.2
    refine ⟨⟨s, hs⟩, fun x => ?_⟩
    show x.1 ∈ s ↔ x.1 ∈ a.1 ∧ P x
    rw [mem_sep]
    exact and_congr_right fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩
  · intro P h x
    have : ∀ z : ZFSet.{0}, ∀ hz : z.rank < ω+ω, P ⟨z, hz⟩ := by
      intro z
      induction z using ZFSet.inductionOn with
      | h z ih => exact fun hz => h _ (fun y hy => ih y.1 hy y.2)
    exact this x.1 x.2

def sc : D0 := .and (.mem 3 7) (.and (.all 9 3 (.mem 9 7))
  (.all 9 7 (.neg (.and (.neg (.mem 9 3)) (.neg (.eq 9 3))))))

def phi : D0 := .and
  (ex 4 1 (.and (.mem 2 4) (ex 5 4 (.all 9 5 (.neg (.eq 9 9))))))
  (.all 3 0 (.all 4 1 (imp (.mem 3 4) (.all 5 4 (imp (.neg (.mem 5 2))
    (ex 6 1 (ex 7 6 (.and sc (ex 8 6 (.and (.mem 5 8) (.neg (.mem 8 2))))))))))))

def s : ℕ → ZFSet.{0}
  | 0 => ZFSet.omega
  | n+1 => insert (s n) (s n)

def nt (n : ℕ) : ZFSet.{0} := mk (PSet.ofNat n)

theorem s_rank (n : ℕ) : (s n).rank < ω+ω := by
  induction n with
  | zero => exact om_rank.trans_lt om_lt
  | succ n ih => simp only [s, rank_insert]; exact max_lt (sl ih) ih

theorem om_ge : ω ≤ (ZFSet.omega.{0}).rank := by
  have h : ∀ n : ℕ, nt n ∈ ZFSet.omega ∧ (n : Ordinal) ≤ (nt n).rank := by
    intro n
    induction n with
    | zero => exact ⟨ZFSet.omega_zero, by simp⟩
    | succ n ih =>
      have e : nt (n+1) = insert (nt n) (nt n) := rfl
      refine ⟨e ▸ ZFSet.omega_succ ih.1, ?_⟩
      rw [e, rank_insert, Nat.cast_succ, ← Order.succ_eq_add_one]
      exact le_max_of_le_left (Order.succ_le_succ ih.2)
  rw [omega0_le]
  intro n
  exact (h n).2.trans (rank_lt_of_mem (h n).1).le

theorem s_ge (n : ℕ) : ω + (n:Ordinal) ≤ (s n).rank := by
  induction n with
  | zero => simpa [s] using om_ge
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
    exact (Order.succ_le_succ ih).trans (by simp only [s, rank_insert]; exact le_max_left _ _)

theorem s_not (n : ℕ) : s n ∉ ZFSet.omega := by
  intro h
  have := (rank_lt_of_mem h).trans_le om_rank
  exact absurd this (not_lt.2 (le_trans le_self_add (s_ge n)))

theorem nt_mem (n : ℕ) : nt n ∈ ZFSet.omega := by
  induction n with
  | zero => exact ZFSet.omega_zero
  | succ n ih => exact ZFSet.omega_succ ih

theorem nt_lt {a b : ℕ} (h : nt a = nt b) : a = b := by
  have h' := Quotient.exact h
  have key : ∀ n, (nt n).rank = n := by
    intro n
    induction n with
    | zero => exact (rank_empty).trans (by simp)
    | succ n ih =>
      have e : nt (n+1) = insert (nt n) (nt n) := rfl
      rw [e, rank_insert, ih, max_eq_left (Order.le_succ _), Nat.cast_succ, Order.succ_eq_add_one]
  have := congrArg ZFSet.rank h
  rw [key, key] at this
  exact_mod_cast this

def Y (n : ℕ) : ℕ → ZFSet.{0}
  | 0 => {({nt 0, s 0} : ZFSet)}
  | k+1 => insert ({nt (k+1), s (k+1)} : ZFSet) (Y n k)

theorem mem_Y (n m : ℕ) (u) : u ∈ Y n m ↔ ∃ k ≤ m, u = ({nt k, s k} : ZFSet) := by
  induction m with
  | zero => simp [Y]
  | succ m ih =>
    simp only [Y, mem_insert_iff, ih]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨m+1, le_rfl, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_or_ge k (m+1) with h' | h'
      · exact Or.inr ⟨k, by omega, h⟩
      · have : k = m+1 := by omega
        subst this; exact Or.inl h

theorem nt_rank (n : ℕ) : (nt n).rank < ω+ω := (nat_rank n).trans om_lt

theorem Y_rank (n m : ℕ) : (Y n m).rank < ω+ω := by
  induction m with
  | zero =>
    have := pairH (nt_rank 0) (s_rank 0)
    simp only [Y, rank_singleton]; exact sl this
  | succ m ih =>
    simp only [Y]
    rw [rank_insert]
    exact max_lt (sl (pairH (nt_rank _) (s_rank _))) ih

theorem nocoll : ¬ D0Collection H.E := by
  intro h
  let W : H := ⟨ZFSet.omega, om_rank.trans_lt om_lt⟩
  obtain ⟨b, hb⟩ := h phi (fun _ => W) W (by
    intro x hx
    have om : ∀ z : ZFSet.{0}, z ∈ ZFSet.omega → ∃ n, z = nt n := by
      intro z
      induction z using Quotient.inductionOn with
      | h z =>
        intro hz
        obtain ⟨⟨n⟩, hn⟩ := hz
        exact ⟨n, ZFSet.sound hn⟩
    obtain ⟨n, hx'⟩ := om x.1 hx
    refine ⟨⟨Y n n, Y_rank n n⟩, ?_, ?_⟩
    · rw [sat_ex]
      have hu := pairH (nt_rank 0) (s_rank 0)
      refine ⟨⟨_, hu⟩, ?_, ?_, ?_⟩
      · show ({nt 0, s 0} : ZFSet) ∈ Y n n
        exact (mem_Y _ _ _).2 ⟨0, Nat.zero_le _, rfl⟩
      · show ZFSet.omega ∈ ({nt 0, s 0} : ZFSet)
        exact mem_pair.2 (Or.inr rfl)
      · rw [sat_ex]
        refine ⟨⟨nt 0, nt_rank 0⟩, ?_, ?_⟩
        · show nt 0 ∈ ({nt 0, s 0} : ZFSet)
          exact mem_pair.2 (Or.inl rfl)
        · intro a ha
          exact absurd (show a.1 ∈ (∅ : ZFSet) from ha) (ZFSet.notMem_empty _)
    · intro k hk u hu
      rw [sat_imp]
      intro hku t ht
      rw [sat_imp]
      intro htw
      change k.1 ∈ x.1 at hk
      change u.1 ∈ Y n n at hu
      change k.1 ∈ u.1 at hku
      change t.1 ∈ u.1 at ht
      change t.1 ∉ ZFSet.omega at htw
      rw [hx'] at hk
      obtain ⟨j, hj, huj⟩ := (mem_Y _ _ _).1 hu
      rw [huj, mem_pair] at hku ht
      have hkω : k.1 ∈ ZFSet.omega := by
        have : nt n ⊆ ZFSet.omega := by
          clear hk hj hx' hu
          induction n with
          | zero => intro z hz; exact absurd hz (ZFSet.notMem_empty z)
          | succ n ih =>
            intro z hz
            have e : nt (n+1) = insert (nt n) (nt n) := rfl
            rw [e, mem_insert_iff] at hz
            rcases hz with rfl | hz
            · exact nt_mem n
            · exact ih hz
        exact this hk
      have hkj : k.1 = nt j := by
        rcases hku with h | h
        · exact h
        · exact absurd (h ▸ hkω) (s_not j)
      have htj : t.1 = s j := by
        rcases ht with h | h
        · exact absurd (h ▸ nt_mem j) htw
        · exact h
      have hjn : j < n := by
        rw [hkj] at hk
        have := rank_lt_of_mem hk
        have key : ∀ n, (nt n).rank = n := by
          intro n
          induction n with
          | zero => exact (rank_empty).trans (by simp)
          | succ n ih =>
            have e : nt (n+1) = insert (nt n) (nt n) := rfl
            rw [e, rank_insert, ih, max_eq_left (Order.le_succ _), Nat.cast_succ, Order.succ_eq_add_one]
        rw [key, key] at this
        exact_mod_cast this
      rw [sat_ex]
      refine ⟨⟨_, pairH (nt_rank (j+1)) (s_rank (j+1))⟩, ?_, ?_⟩
      · show ({nt (j+1), s (j+1)} : ZFSet) ∈ Y n n
        exact (mem_Y _ _ _).2 ⟨j+1, hjn, rfl⟩
      rw [sat_ex]
      refine ⟨⟨nt (j+1), nt_rank _⟩, ?_, ?_, ?_⟩
      · show nt (j+1) ∈ ({nt (j+1), s (j+1)} : ZFSet)
        exact mem_pair.2 (Or.inl rfl)
      · have e : nt (j+1) = insert (nt j) (nt j) := rfl
        refine ⟨?_, ?_, ?_⟩
        · show k.1 ∈ nt (j+1)
          rw [hkj, e]; exact mem_insert _ _
        · intro a ha
          change a.1 ∈ k.1 at ha
          show a.1 ∈ nt (j+1)
          rw [e, mem_insert_iff, ← hkj]; exact Or.inr ha
        · intro a ha hh
          change a.1 ∈ nt (j+1) at ha
          rw [e, mem_insert_iff] at ha
          rcases ha with h | h
          · exact hh.2 (Subtype.ext (h.trans hkj.symm))
          · exact hh.1 (show a.1 ∈ k.1 from hkj.symm ▸ h)
      · rw [sat_ex]
        refine ⟨⟨s (j+1), s_rank _⟩, ?_, ?_, ?_⟩
        · show s (j+1) ∈ ({nt (j+1), s (j+1)} : ZFSet)
          exact mem_pair.2 (Or.inr rfl)
        · show t.1 ∈ s (j+1)
          rw [htj]; exact mem_insert _ _
        · exact s_not (j+1))
  have : ω + ω ≤ b.1.rank := by
    rw [Ordinal.add_le_iff_of_isSuccLimit isSuccLimit_omega0]
    intro c hc
    obtain ⟨n, rfl⟩ := lt_omega0.1 hc
    obtain ⟨y, hy, h1, h2⟩ := hb ⟨nt n, nt_rank n⟩ (nt_mem n)
    have chain : ∀ k ≤ n, ∃ u : H, u.1 ∈ y.1 ∧ nt k ∈ u.1 ∧ ∃ t : H, t.1 ∈ u.1 ∧ t.1 ∉ ZFSet.omega ∧ ω + (k:Ordinal) ≤ t.1.rank := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [sat_ex] at h1
        obtain ⟨u, hu, hw, he⟩ := h1
        rw [sat_ex] at he
        obtain ⟨e, he, hemp⟩ := he
        change u.1 ∈ y.1 at hu
        change ZFSet.omega ∈ u.1 at hw
        change e.1 ∈ u.1 at he
        have : e.1 = nt 0 := by
          apply ZFSet.ext
          intro z
          constructor
          · intro hz; exact (hemp ⟨z, mem_H e hz⟩ hz rfl).elim
          · intro hz; exact absurd hz (ZFSet.notMem_empty z)
        refine ⟨u, hu, this ▸ he, W, hw, ZFSet.mem_irrefl _, ?_⟩
        simpa [W] using om_ge
      | succ k ih =>
        intro hk
        obtain ⟨u, hu, hku, t, ht, htw, hr⟩ := ih (by omega)
        have hkn : nt k ∈ nt n := by
          have : ∀ m, k < m → nt k ∈ nt m := by
            intro m hm
            induction m with
            | zero => omega
            | succ m ihm =>
              have e : nt (m+1) = insert (nt m) (nt m) := rfl
              rw [e, mem_insert_iff]
              rcases Nat.lt_or_ge k m with h' | h'
              · exact Or.inr (ihm h')
              · have : k = m := by omega
                subst this; exact Or.inl rfl
          exact this n (by omega)
        have h3 := h2 ⟨nt k, nt_rank k⟩ hkn u hu
        rw [sat_imp] at h3
        have h4 := h3 hku t ht
        rw [sat_imp] at h4
        have h5 := h4 htw
        rw [sat_ex] at h5
        obtain ⟨u', hu', h6⟩ := h5
        rw [sat_ex] at h6
        obtain ⟨k', hk', hsc, h7⟩ := h6
        rw [sat_ex] at h7
        obtain ⟨t', ht', htt, htw'⟩ := h7
        change u'.1 ∈ y.1 at hu'
        change k'.1 ∈ u'.1 at hk'
        change t'.1 ∈ u'.1 at ht'
        change t.1 ∈ t'.1 at htt
        change t'.1 ∉ ZFSet.omega at htw'
        obtain ⟨c1, c2, c3⟩ := hsc
        change nt k ∈ k'.1 at c1
        have ek : k'.1 = nt (k+1) := by
          have e : nt (k+1) = insert (nt k) (nt k) := rfl
          rw [e]
          apply ZFSet.ext
          intro z
          rw [mem_insert_iff]
          constructor
          · intro hz
            by_cases hzk : z ∈ nt k
            · exact Or.inr hzk
            · refine Or.inl (Classical.byContradiction fun hne => ?_)
              exact c3 ⟨z, mem_H k' hz⟩ hz ⟨hzk, fun h => hne (congrArg Subtype.val h)⟩
          · rintro (rfl | hz)
            · exact c1
            · exact c2 ⟨z, (rank_lt_of_mem hz).trans (nt_rank k)⟩ hz
        refine ⟨u', hu', ek ▸ hk', t', ht', htw', ?_⟩
        rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
        exact Order.succ_le_of_lt (hr.trans_lt (rank_lt_of_mem htt))
    obtain ⟨u, hu, _, t, ht, _, hr⟩ := chain n le_rfl
    have hy' : y.1 ∈ b.1 := hy
    exact (hr.trans_lt ((rank_lt_of_mem ht).trans ((rank_lt_of_mem hu).trans (rank_lt_of_mem hy')))).le
  exact absurd b.2 (not_lt.2 this)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_495983.main :=
  ⟨fun _ E hp hu => OMA_H_S.equiv E hp hu, OMA_H_S.rest, OMA_H_S.nocoll,
    fun h => OMA_H_S.nocoll ((OMA_H_S.equiv _ OMA_H_S.pairing OMA_H_S.union).2 h)⟩

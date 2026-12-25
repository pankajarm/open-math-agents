import OMAStatements.S_mo_322920
import Mathlib

namespace OMA_H_S
open OMA.S_mo_322920 ZFSet Ordinal
universe u

def ex (i : ℕ) (p : Fm) : Fm := .neg (.all i (.neg p))
def imp (p q : Fm) : Fm := .neg (.and p (.neg q))
def tr (i : ℕ) : Fm := .all 2 (imp (.mem 2 i) (.all 3 (imp (.mem 3 2) (.mem 3 i))))
def ord (i : ℕ) : Fm := .and (tr i) (.all 4 (imp (.mem 4 i) (tr 4)))
def lim (i : ℕ) : Fm := .and (ex 5 (.mem 5 i)) (.all 5 (imp (.mem 5 i) (ex 6 (.and (.mem 6 i) (.mem 5 6)))))
def cc : Fm := ex 0 (.and (ord 0) (.and (.all 1 (imp (ord 1) (imp (.neg (.mem 1 0)) (.eq 1 0))))
  (.and (lim 0) (.all 7 (imp (.mem 7 0) (.neg (lim 7)))))))

def Lim (m : ZFSet.{u}) : Prop := (∃ a, a ∈ m) ∧ ∀ a ∈ m, ∃ b ∈ m, a ∈ b

variable {A : Set ZFSet.{u}} (hA : ∀ x ∈ A, ∀ y ∈ x, y ∈ A)
include hA

lemma s_tr (i : ℕ) (h2 : i ≠ 2) (h3 : i ≠ 3) (v : ℕ → ZFSet.{u}) (hv : v i ∈ A) :
    Sat A (tr i) v ↔ (v i).IsTransitive := by
  simp [tr, imp, Sat, Function.update, h2, h3]
  constructor
  · intro h y hy z hz
    exact h y (hA _ hv _ hy) hy z (hA _ (hA _ hv _ hy) _ hz) hz
  · intro h y _ hy z _ hz
    exact h y hy hz

lemma s_ord (i : ℕ) (h2 : i ≠ 2) (h3 : i ≠ 3) (h4 : i ≠ 4) (v : ℕ → ZFSet.{u}) (hv : v i ∈ A) :
    Sat A (ord i) v ↔ (v i).IsOrdinal := by
  rw [isOrdinal_iff_forall_mem_isTransitive]
  simp only [ord, Sat]
  refine and_congr (s_tr hA i h2 h3 v hv) ?_
  have key : ∀ z ∈ A, Sat A (imp (.mem 4 i) (tr 4)) (Function.update v 4 z) ↔ (z ∈ v i → z.IsTransitive) := by
    intro z hz
    have := s_tr hA 4 (by decide) (by decide) (Function.update v 4 z) (by simpa using hz)
    simp only [imp, Sat, this]
    simp [Function.update, h4]
  constructor
  · intro h y hy
    exact (key y (hA _ hv _ hy)).1 (h y (hA _ hv _ hy)) hy
  · intro h z hz
    exact (key z hz).2 (h z)

lemma s_lim (i : ℕ) (h5 : i ≠ 5) (h6 : i ≠ 6) (v : ℕ → ZFSet.{u}) (hv : v i ∈ A) :
    Sat A (lim i) v ↔ Lim (v i) := by
  simp [lim, ex, imp, Sat, Function.update, h5, h6, Lim]
  refine and_congr ⟨fun ⟨a, _, ha⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, hA _ hv _ ha, ha⟩⟩ ?_
  constructor
  · intro h a ha
    obtain ⟨b, _, hb, hab⟩ := h a (hA _ hv _ ha) ha
    exact ⟨b, hb, hab⟩
  · intro h a _ ha
    obtain ⟨b, hb, hab⟩ := h a ha
    exact ⟨b, hA _ hv _ hb, hb, hab⟩

lemma s_cc (v : ℕ → ZFSet.{u}) : Sat A cc v ↔ ∃ m ∈ A, m.IsOrdinal ∧
    (∀ n ∈ A, n.IsOrdinal → n ∉ m → n = m) ∧ Lim m ∧ ∀ a ∈ m, ¬ Lim a := by
  have key : ∀ m ∈ A, Sat A (.and (ord 0) (.and (.all 1 (imp (ord 1) (imp (.neg (.mem 1 0)) (.eq 1 0))))
      (.and (lim 0) (.all 7 (imp (.mem 7 0) (.neg (lim 7))))))) (Function.update v 0 m) ↔
      (m.IsOrdinal ∧ (∀ n ∈ A, n.IsOrdinal → n ∉ m → n = m) ∧ Lim m ∧ ∀ a ∈ m, ¬ Lim a) := by
    intro m hm
    have h0 : Function.update v 0 m 0 ∈ A := by simpa using hm
    simp only [Sat]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
    · rw [s_ord hA 0 (by decide) (by decide) (by decide) _ h0]; simp
    · refine forall₂_congr fun n hn => ?_
      have := s_ord hA 1 (by decide) (by decide) (by decide) (Function.update (Function.update v 0 m) 1 n) (by simpa using hn)
      simp only [imp, Sat, this]
      simp [Function.update]
    · rw [s_lim hA 0 (by decide) (by decide) _ h0]; simp
    · have k2 : ∀ a ∈ A, Sat A (imp (.mem 7 0) (.neg (lim 7))) (Function.update (Function.update v 0 m) 7 a) ↔ (a ∈ m → ¬ Lim a) := by
        intro a ha
        have := s_lim hA 7 (by decide) (by decide) (Function.update (Function.update v 0 m) 7 a) (by simpa using ha)
        simp only [imp, Sat, this]
        simp [Function.update]
      constructor
      · intro h a ha
        exact (k2 a (hA _ hm _ ha)).1 (h a (hA _ hm _ ha)) ha
      · intro h a ha
        exact (k2 a ha).2 (h a)
  simp only [cc, ex]
  simp only [Sat]
  push Not
  exact exists_congr fun m => and_congr_right fun hm => key m hm

omit hA

lemma lim_iff (μ : Ordinal.{u}) : Lim μ.toZFSet ↔ Order.IsSuccLimit μ := by
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨?_, fun x hx => ?_⟩
    · rintro rfl
      obtain ⟨b, hb, _⟩ := mem_toZFSet_iff.1 ha
      exact not_lt_zero hb
    · obtain ⟨b, hb, hab⟩ := h _ (toZFSet_mem_toZFSet_iff.2 hx)
      obtain ⟨c, hc, rfl⟩ := mem_toZFSet_iff.1 hb
      exact lt_of_le_of_lt (Order.succ_le_of_lt (toZFSet_mem_toZFSet_iff.1 hab)) hc
  · intro h
    refine ⟨⟨_, toZFSet_mem_toZFSet_iff.2 h.bot_lt⟩, fun a ha => ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_toZFSet_iff.1 ha
    exact ⟨_, toZFSet_mem_toZFSet_iff.2 (h.succ_lt hc), toZFSet_mem_toZFSet_iff.2 (Order.lt_succ c)⟩

lemma main_cc (hA : ∀ x ∈ A, ∀ y ∈ x, y ∈ A) (k : Ordinal.{u}) (hk : ∀ α : Ordinal.{u}, α.toZFSet ∈ A ↔ α < k)
    (v : ℕ → ZFSet.{u}) : Sat A cc v ↔ k = ω + 1 := by
  rw [s_cc hA]
  constructor
  · rintro ⟨m, hm, ho, hmax, hl, hn⟩
    obtain ⟨μ, rfl⟩ : ∃ μ : Ordinal, μ.toZFSet = m := ⟨_, ho.toZFSet_rank_eq⟩
    have hμk := (hk μ).1 hm
    have h1 : μ = ω := by
      have hle := omega0_le_of_isSuccLimit ((lim_iff μ).1 hl)
      refine le_antisymm (le_of_not_gt fun h => ?_) hle
      exact hn _ (toZFSet_mem_toZFSet_iff.2 h) ((lim_iff _).2 isSuccLimit_omega0)
    subst h1
    refine le_antisymm (le_of_not_gt fun h => ?_) (Order.succ_le_of_lt hμk)
    have := hmax _ ((hk _).2 h) (isOrdinal_toZFSet _) (by
      rw [toZFSet_mem_toZFSet_iff]; exact not_lt_of_ge le_self_add)
    have := congrArg ZFSet.rank this
    simp at this
  · rintro rfl
    have hω : (ω : Ordinal.{u}) < ω + 1 := Order.lt_succ _
    refine ⟨_, (hk _).2 hω, isOrdinal_toZFSet _, ?_, (lim_iff _).2 isSuccLimit_omega0, ?_⟩
    · intro n hn ho hnm
      obtain ⟨ν, rfl⟩ : ∃ ν : Ordinal, ν.toZFSet = n := ⟨_, ho.toZFSet_rank_eq⟩
      rw [toZFSet_mem_toZFSet_iff, not_lt] at hnm
      have := Order.lt_add_one_iff.1 ((hk ν).1 hn)
      rw [le_antisymm this hnm]
    · intro a ha hl
      obtain ⟨c, hc, rfl⟩ := mem_toZFSet_iff.1 ha
      exact not_lt_of_ge (omega0_le_of_isSuccLimit ((lim_iff c).1 hl)) hc

lemma od_ord (α : Ordinal.{u}) : OD α.toZFSet := by
  refine ⟨α + 1, .eq 0 1, fun i => if i = 1 then α else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact Order.lt_succ _
    · exact lt_of_le_of_lt zero_le (Order.lt_succ α)
  · show _ ∈ vonNeumann _
    rw [mem_vonNeumann, rank_toZFSet]; exact Order.lt_succ _
  · intro z _
    simp [Sat]

lemma hod_ord (α : Ordinal.{u}) : α.toZFSet.Hereditarily OD := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rw [hereditarily_iff]
    refine ⟨od_ord α, fun y hy => ?_⟩
    obtain ⟨c, hc, rfl⟩ := mem_toZFSet_iff.1 hy
    exact ih c hc

lemma trV (l : Ordinal.{u}) : ∀ x ∈ VV l, ∀ y ∈ x, y ∈ VV l :=
  fun _ hx _ hy => (isTransitive_vonNeumann l).mem_trans hy hx

lemma trH (l : Ordinal.{u}) : ∀ x ∈ HH l, ∀ y ∈ x, y ∈ HH l :=
  fun _ hx _ hy => ⟨(isTransitive_vonNeumann l).mem_trans hy hx.1, (hereditarily_iff.1 hx.2).2 _ hy⟩

lemma cH (k : Ordinal.{u}) (v : ℕ → ZFSet.{u}) : Sat (HH k) cc v ↔ k = ω + 1 := by
  refine main_cc (trH k) k (fun α => ?_) v
  show (_ ∈ vonNeumann k ∧ _) ↔ _
  simp [mem_vonNeumann, hod_ord]

lemma cV (k : Ordinal.{u}) (v : ℕ → ZFSet.{u}) : Sat (VV k) cc v ↔ k = ω + 1 := by
  refine main_cc (trV k) k (fun α => ?_) v
  show _ ∈ vonNeumann k ↔ _
  simp [mem_vonNeumann]

end OMA_H_S

open OMA.S_mo_322920 ZFSet Ordinal OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_322920.main := by
  intro hC
  have P1 : ∀ y ∈ ODReal, ∀ (l : Ordinal) (c : Fm), y ∈ VV l → Sat (VV l) c (fun _ => y) →
      (∀ k, Sat (HH k) c (fun _ => y) → k = l) →
      ∀ p : Fm, Sat (VV l) p (fun _ => y) ↔ Sat (HH l) p fun _ => y := by
    intro y hy l c hyl hc huniq p
    have key : ∀ r : Fm, Sat (VV l) r (fun _ => y) → Sat (HH l) r fun _ => y := by
      intro r hr
      obtain ⟨k, _, hk⟩ := hC y hy (.and c r) ⟨l, hyl, hc, hr⟩
      have := huniq k hk.1
      subst this
      exact hk.2
    refine ⟨key p, fun h => ?_⟩
    by_contra hn
    exact key (.neg p) hn h
  have hyV : ∀ y : ZFSet, y ⊆ vonNeumann ω → y ∈ VV (ω + 1) := by
    intro y hy
    show y ∈ vonNeumann (ω + 1)
    rw [← Order.succ_eq_add_one, vonNeumann_succ, mem_powerset]; exact hy
  have P2 : ∀ y ∈ ODReal, ∀ p : Fm, Sat (VV (ω + 1)) p (fun _ => y) ↔ Sat (HH (ω + 1)) p fun _ => y :=
    fun y hy => P1 y hy (ω + 1) cc (hyV y hy.1) ((cV _ _).2 rfl) (fun k hk => (cH k _).1 hk)
  refine ⟨P1, P2, ?_⟩
  intro hcount y hy q hq
  by_contra hne
  push Not at hne
  have h1 : Sat (HH (ω + 1)) (.all 1 q) (fun _ => y) := hne
  have h2 := (P2 y hy (.all 1 q)).2 h1
  have h3 : ∀ u : ZFSet, u ⊆ vonNeumann ω → u ∈ ODReal := fun u hu =>
    ⟨hu, hq u (hyV u hu) (h2 u (hyV u hu))⟩
  let f : Set ℕ → ZFSet := fun s => ZFSet.sep (fun x => ∃ n ∈ s, x = (n : Ordinal).toZFSet) (vonNeumann ω)
  have hf : ∀ s, f s ∈ ODReal := fun s => h3 _ fun x hx => (ZFSet.mem_sep.1 hx).1
  have mem : ∀ s (n : ℕ), (n : Ordinal).toZFSet ∈ f s ↔ n ∈ s := by
    intro s n
    simp only [f, ZFSet.mem_sep, mem_vonNeumann, rank_toZFSet, nat_lt_omega0, true_and]
    constructor
    · rintro ⟨m, hm, h⟩
      have := congrArg ZFSet.rank h
      simp at this
      exact this ▸ hm
    · exact fun h => ⟨n, h, rfl⟩
  have := hcount.to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat ODReal
  refine Function.cantor_injective (fun s => g ⟨f s, hf s⟩) fun s t h => ?_
  have h' : f s = f t := congrArg Subtype.val (hg h)
  ext n
  rw [← mem s, ← mem t, h']

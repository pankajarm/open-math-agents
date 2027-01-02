import OMAStatements.S_mo_301944_c2
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
open OMA.S_mo_301944_c2
namespace PicCharts
variable {K : Type} [Field K] {g : ℕ}

lemma fixed (a b : Chart K) (g : ℕ) : (affine a ∧ infinity g b ∧ a - b = 0) ↔
    ∃ c : K, a = (Finsupp.single 0 c,0) ∧ b = a := by
  constructor
  · rintro ⟨ha,⟨hb,hc⟩,e⟩
    rw [sub_eq_zero] at e
    subst b
    refine ⟨a.1 0,Prod.ext (Finsupp.ext fun j => ?_) (Finsupp.ext fun j => ?_),rfl⟩
    · simp only [Finsupp.single_apply]
      split
      · next h => rw [← h]
      · next h => exact (lt_or_gt_of_ne h).elim (hb j) (fun hj => (ha j hj).1)
    · show a.2 j = 0
      exact (lt_or_ge j 0).elim (fun hj => (ha j hj).2) (fun hj => hc j (by omega))
  · rintro ⟨c,rfl,rfl⟩
    refine ⟨fun j hj => ?_,⟨fun j hj => ?_,fun _ _ => rfl⟩,sub_self _⟩
    · simp [ne_of_gt hj]
    · simp [ne_of_lt hj]

def idx {g : ℕ} (i : Fin g) : ℤ := -1 - i.val

def windows (g : ℕ) (s t : Chart K) := ∀ i : Fin g, s.2 (idx i) = t.2 (idx i)

lemma test (s t : Chart K) : isoLift g s t ↔ windows g s t := by
  constructor
  · rintro ⟨a,b,ha,⟨_,hb⟩,e⟩ i
    have h := congrArg (fun z : Chart K => z.2 (idx i)) e
    simp only [Prod.snd_sub, Finsupp.sub_apply, (ha (idx i) (by unfold idx; omega)).2,
      hb (idx i) (by unfold idx; omega), sub_zero,sub_eq_zero] at h
    exact h
  · intro h
    let d := s - t
    let a : Chart K := (d.1.filter (0 ≤ ·), d.2.filter (0 ≤ ·))
    let b := a - d
    refine ⟨a,b,?_,⟨?_,?_⟩,by unfold b; exact (sub_sub_cancel _ _).symm⟩
    · intro j hj
      simp [a,not_le.mpr hj]
    · intro j hj
      simp [b,a,hj.le]
    · intro j hj
      by_cases hn : 0 ≤ j
      · simp [b,a,hn]
      let i : Fin g := ⟨(-1-j).toNat, by omega⟩
      have hi : idx i = j := by simp only [idx, i]; omega
      have he := h i
      rw [hi] at he
      simp [b,a,d,hn,he]

lemma reg (h : Chart K) : higgs g h ↔
    (∀ j : ℤ, j < 0 ∨ (g:ℤ) ≤ j → h.1 j = 0) ∧ h.2 = 0 := by
  constructor
  · rintro ⟨ha,hb,hc⟩
    refine ⟨fun j hj => hj.elim (fun l => (ha j l).1) (hb j),Finsupp.ext fun j => ?_⟩
    exact (lt_or_ge j 0).elim (fun l => (ha j l).2) (fun l => hc j (by omega))
  · rintro ⟨ha,hb⟩
    exact ⟨fun j l => ⟨ha j (.inl l),by rw [hb]; rfl⟩, fun j l => ha j (.inr l),
      fun j _ => by rw [hb]; rfl⟩

noncomputable def atom (K : Type) [Field K] (i : Fin g) : Chart K := (0,Finsupp.single (idx i) 1)
noncomputable def form (K : Type) [Field K] (i : Fin g) : Chart K := (Finsupp.single (i.val : ℤ) 1,0)

lemma form_reg (i : Fin g) : higgs g (form K i) := by
  rw [reg]
  refine ⟨fun j hj => ?_,rfl⟩
  exact Finsupp.single_eq_of_ne (show j ≠ (i.val:ℤ) by omega)

lemma res_form (s : Chart K) (i : Fin g) : res g (form K i) s = s.2 (idx i) := by
  unfold res
  rw [Finset.sum_eq_single i]
  · simp [form,idx]
  · intro j _ hj
    have h : (i.val:ℤ) ≠ j.val := by omega
    simp [form,h]
  · simp

lemma res_atom (h : Chart K) (i : Fin g) : res g h (atom K i) = h.1 i.val := by
  unfold res
  rw [Finset.sum_eq_single i]
  · simp [atom,idx]
  · intro j _ hj
    have he : idx i ≠ -1 - (j.val:ℤ) := by unfold idx; omega
    simp [atom,he]
  · simp

lemma separates (s t : Chart K) : isoLift g s t ↔
    ∀ h, higgs g h → res g h s = res g h t := by
  rw [test]
  constructor
  · intro w h _
    exact Finset.sum_congr rfl (fun i _ => congrArg (· * h.1 i.val) (w i))
  · intro h i
    simpa only [res_form] using h _ (form_reg i)

def linear (g : ℕ) (h : Chart K) : Chart K →ₗ[K] K where
  toFun := res g h
  map_add' s t := by simp only [res,Prod.snd_add,Finsupp.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c t := by
    simp only [res,Prod.smul_snd,Finsupp.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.mul_sum,mul_assoc]

noncomputable def pack (φ : Fin g → K) : Chart K :=
  (∑ i, Finsupp.single (i.val:ℤ) (φ i),0)

lemma pack_reg (φ : Fin g → K) : higgs g (pack φ) := by
  rw [reg]
  refine ⟨fun j hj => ?_,rfl⟩
  simp only [pack,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (show j ≠ (i.val:ℤ) by omega)

lemma pack_eval (φ : Fin g → K) (i : Fin g) : (pack φ).1 i.val = φ i := by
  simp only [pack,Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact Finsupp.single_eq_of_ne (show (i.val:ℤ) ≠ j.val by omega)
  · simp

lemma normalize (g : ℕ) (s : Chart K) :
    isoLift g s (∑ i : Fin g, s.2 (idx i) • atom K i) := by
  rw [test]
  intro i
  simp only [Prod.snd_sum,Prod.smul_snd,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    atom,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have h : idx j ≠ idx i := by unfold idx; omega
    simp [h]
  · simp

lemma classify (L : Chart K →ₗ[K] K) (hL : cotangent g L) :
    ∃! h : Chart K, higgs g h ∧ ∀ s, L s = res g h s := by
  let φ : Fin g → K := fun i => L (atom K i)
  refine ⟨pack φ,⟨pack_reg _,fun s => ?_⟩,?_⟩
  · rw [hL _ _ (normalize g s),map_sum]
    simp only [res,pack_eval,map_smul,smul_eq_mul,idx,φ]
  · rintro h ⟨hh,hpair⟩
    have rh := ((reg _).mp hh)
    have rp := ((reg _).mp (pack_reg φ))
    refine Prod.ext (Finsupp.ext (fun j => ?_)) (rh.2.trans rp.2.symm)
    by_cases ho : j < 0 ∨ (g:ℤ) ≤ j
    · exact (rh.1 j ho).trans (rp.1 j ho).symm
    let i : Fin g := ⟨j.toNat,by omega⟩
    have e : j = (i.val:ℤ) := by simp only [i]; omega
    rw [e,pack_eval,← res_atom]
    exact (hpair _).symm

end PicCharts
open PicCharts

theorem OMA.solution : type_of% @OMA.S_mo_301944_c2.main := by
  intro K _ _ g _
  refine ⟨fun a b => fixed a b g,separates,?_,classify⟩
  intro h rh
  exact ⟨linear g h,fun s t p => (separates s t).mp p h rh,fun _ => rfl⟩

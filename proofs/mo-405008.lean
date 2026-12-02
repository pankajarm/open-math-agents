import OMAStatements.S_mo_405008
import Mathlib

namespace OMA.W215

open OMA.S_mo_405008

universe u v

abbrev QA := Quaternion ℤ

def qx : QA := ⟨1, 1, 1, 0⟩
def qb : QA := ⟨0, -1, -1, 0⟩
def qk : QA := ⟨0, 0, 0, 1⟩

lemma key_id : qx * qb + qk * (qx * qk) = 1 := by
  ext <;> decide

lemma key_id' (a : QA) : qx * qb * a + qk * (qx * qk * a) = a := by
  have h := congrArg (fun t => t * a) key_id
  simp only [add_mul, one_mul, mul_assoc] at h
  simpa only [mul_assoc] using h

lemma normx (a : QA) : qx * a ≠ 1 := by
  intro h
  have h1 := congrArg Quaternion.normSq h
  rw [map_mul, map_one] at h1
  have h2 : Quaternion.normSq qx = 3 := by rw [Quaternion.normSq_def']; norm_num [qx]
  rw [h2] at h1
  omega

def SS : Subring QA where
  carrier := {r | ∃ (c : ℤ) (a : QA), r = (c : QA) + qx * a}
  mul_mem' := by
    rintro _ _ ⟨c, a, rfl⟩ ⟨c', a', rfl⟩
    refine ⟨c * c', (c : QA) * a' + a * (c' : QA) + a * qx * a', ?_⟩
    have hc : (c : QA) * qx = qx * (c : QA) := (Int.cast_commute c qx).eq
    have e1 : ((c : QA) + qx * a) * ((c' : QA) + qx * a') =
        (c : QA) * (c' : QA) + (c : QA) * qx * a' + qx * a * (c' : QA) + qx * a * qx * a' := by
      noncomm_ring
    rw [e1, hc]
    push_cast
    noncomm_ring
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c, a, rfl⟩ ⟨c', a', rfl⟩
    refine ⟨c + c', a + a', ?_⟩
    push_cast
    rw [mul_add]
    abel
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨c, a, rfl⟩
    refine ⟨-c, -a, ?_⟩
    push_cast
    rw [mul_neg]
    abel

lemma xmem (a : QA) : qx * a ∈ SS := ⟨0, a, by simp⟩

instance modN : Module (ULift.{u} SS)ᵐᵒᵖ (ULift.{v} QA) where
  smul t n := ⟨n.down * (t.unop.down : QA)⟩
  one_smul n := by
    apply ULift.ext
    show n.down * ((1 : SS) : QA) = n.down
    simp
  mul_smul t1 t2 n := by
    apply ULift.ext
    show n.down * ((t2.unop.down : QA) * (t1.unop.down : QA)) =
      n.down * (t2.unop.down : QA) * (t1.unop.down : QA)
    rw [mul_assoc]
  smul_zero t := by
    apply ULift.ext
    show (0 : QA) * (t.unop.down : QA) = 0
    simp
  smul_add t n1 n2 := by
    apply ULift.ext
    show (n1.down + n2.down) * (t.unop.down : QA) =
      n1.down * (t.unop.down : QA) + n2.down * (t.unop.down : QA)
    rw [add_mul]
  add_smul t1 t2 n := by
    apply ULift.ext
    show n.down * ((t1.unop.down : QA) + (t2.unop.down : QA)) =
      n.down * (t1.unop.down : QA) + n.down * (t2.unop.down : QA)
    rw [mul_add]
  zero_smul n := by
    apply ULift.ext
    show n.down * ((0 : SS) : QA) = 0
    simp

lemma smul_down (t : (ULift.{u} SS)ᵐᵒᵖ) (n : ULift.{v} QA) :
    (t • n).down = n.down * (t.unop.down : QA) := rfl

def emb (c : QA) (n : ULift.{v} QA) : (ULift.{u} SS)ᵐᵒᵖ :=
  MulOpposite.op ⟨⟨qx * c * n.down, by rw [mul_assoc]; exact xmem _⟩⟩

lemma emb_val (c : QA) (n : ULift.{v} QA) :
    (((emb.{u, v} c n).unop.down : SS) : QA) = qx * c * n.down := rfl

lemma T_ext {s t : (ULift.{u} SS)ᵐᵒᵖ} (h : ((s.unop.down : SS) : QA) = (t.unop.down : SS)) :
    s = t := by
  apply MulOpposite.unop_injective
  apply ULift.ext
  exact Subtype.ext h

def iMap : ULift.{v} QA →ₗ[(ULift.{u} SS)ᵐᵒᵖ] ((ULift.{u} SS)ᵐᵒᵖ × (ULift.{u} SS)ᵐᵒᵖ) where
  toFun n := (emb qb n, emb qk n)
  map_add' n m := by
    apply Prod.ext
    · apply T_ext
      show qx * qb * (n.down + m.down) = qx * qb * n.down + qx * qb * m.down
      rw [mul_add]
    · apply T_ext
      show qx * qk * (n.down + m.down) = qx * qk * n.down + qx * qk * m.down
      rw [mul_add]
  map_smul' t n := by
    apply Prod.ext
    · apply T_ext
      show qx * qb * (n.down * (t.unop.down : QA)) = qx * qb * n.down * (t.unop.down : QA)
      simp only [mul_assoc]
    · apply T_ext
      show qx * qk * (n.down * (t.unop.down : QA)) = qx * qk * n.down * (t.unop.down : QA)
      simp only [mul_assoc]

def sMap : ((ULift.{u} SS)ᵐᵒᵖ × (ULift.{u} SS)ᵐᵒᵖ) →ₗ[(ULift.{u} SS)ᵐᵒᵖ] ULift.{v} QA where
  toFun p := ⟨(p.1.unop.down : QA) + qk * (p.2.unop.down : QA)⟩
  map_add' p q := by
    apply ULift.ext
    show ((p.1.unop.down : QA) + (q.1.unop.down : QA)) +
        qk * ((p.2.unop.down : QA) + (q.2.unop.down : QA)) =
      ((p.1.unop.down : QA) + qk * (p.2.unop.down : QA)) +
        ((q.1.unop.down : QA) + qk * (q.2.unop.down : QA))
    rw [mul_add]
    abel
  map_smul' t p := by
    apply ULift.ext
    show (p.1.unop.down : QA) * (t.unop.down : QA) +
        qk * ((p.2.unop.down : QA) * (t.unop.down : QA)) =
      ((p.1.unop.down : QA) + qk * (p.2.unop.down : QA)) * (t.unop.down : QA)
    rw [add_mul, mul_assoc]

lemma proj : Module.Projective (ULift.{u} SS)ᵐᵒᵖ (ULift.{v} QA) := by
  refine Module.Projective.of_split iMap.{u, v} sMap.{u, v} ?_
  apply LinearMap.ext
  intro n
  apply ULift.ext
  show qx * qb * n.down + qk * (qx * qk * n.down) = n.down
  exact key_id' n.down

def II : Ideal (ULift.{u} SS) where
  carrier := {r | ∃ a : QA, ((r.down : SS) : QA) = qx * a}
  add_mem' := by
    rintro r s ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    show ((r.down : SS) : QA) + ((s.down : SS) : QA) = qx * (a + b)
    rw [ha, hb, mul_add]
  zero_mem' := ⟨0, by show ((0 : SS) : QA) = qx * 0; simp⟩
  smul_mem' := by
    rintro c r ⟨a, ha⟩
    obtain ⟨c0, a0, hc⟩ := c.down.2
    refine ⟨(c0 : QA) * a + a0 * qx * a, ?_⟩
    show ((c.down : SS) : QA) * ((r.down : SS) : QA) = _
    rw [ha, hc]
    have hcc : (c0 : QA) * qx = qx * (c0 : QA) := (Int.cast_commute c0 qx).eq
    have e1 : ((c0 : QA) + qx * a0) * (qx * a) = (c0 : QA) * qx * a + qx * a0 * qx * a := by
      noncomm_ring
    rw [e1, hcc]
    noncomm_ring

lemma II_ne : (II.{u} : Ideal (ULift.{u} SS)) ≠ ⊤ := by
  intro h
  have h1 : (1 : ULift.{u} SS) ∈ II.{u} := by rw [h]; trivial
  obtain ⟨a, ha⟩ := h1
  have : ((1 : SS) : QA) = qx * a := ha
  exact normx a (by rw [← this]; rfl)

lemma top_eq : rightProducts (N := ULift.{v} QA) II.{u} = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro n
  have e : n = emb.{u, v} qb n • (⟨1⟩ : ULift.{v} QA) + emb.{u, v} qk n • (⟨qk⟩ : ULift.{v} QA) := by
    apply ULift.ext
    show n.down = 1 * (qx * qb * n.down) + qk * (qx * qk * n.down)
    rw [one_mul]
    exact (key_id' n.down).symm
  rw [e]
  unfold rightProducts
  apply AddSubgroup.add_mem
  · apply AddSubgroup.subset_closure
    exact ⟨⟨1⟩, (emb.{u, v} qb n).unop, ⟨qb * n.down, by
      show qx * qb * n.down = qx * (qb * n.down)
      rw [mul_assoc]⟩, rfl⟩
  · apply AddSubgroup.subset_closure
    exact ⟨⟨qk⟩, (emb.{u, v} qk n).unop, ⟨qk * n.down, by
      show qx * qk * n.down = qx * (qk * n.down)
      rw [mul_assoc]⟩, rfl⟩

theorem aux.{w1, w2} : ¬ (type_of% @OMA.S_mo_405008.main.{w1, w2}) := by
  intro h
  have dom : IsDomain (ULift.{w1} SS) := (ULift.ringEquiv (R := SS)).toMulEquiv.isDomain SS
  exact @h (ULift.{w1} SS) _ dom (ULift.{w2} QA) _ modN.{w1, w2} _ proj.{w1, w2} II.{w1}
    II_ne.{w1} top_eq.{w1, w2}

end OMA.W215

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405008.main) := OMA.W215.aux

import OMAStatements.S_mo_462066_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Tactic.Ring

open OMA.S_mo_462066_c2

theorem OMA.solution : type_of% @OMA.S_mo_462066_c2.main := by
  intro K _ σ O z a b c d ii real re det closed onto D w ne
  simp only [realEntries] at re
  obtain ⟨ha,hb,hc,hd⟩ := re
  have wd : w * D = a*σ z + b := div_mul_cancel₀ _ ne
  constructor
  · have u : σ w * σ D = a*z+b := by
      rw [← map_mul,wd,map_add,map_mul,ha,hb,ii]
    calc
      _ = (w*D)*σ D - (σ w*σ D)*D := by ring
      _ = (a*σ z+b)*(c*z+d)-(a*z+b)*(c*σ z+d) := by
        rw [wd,u]
        dsimp [D]
        rw [map_add,map_mul,hc,hd,ii]
      _ = (a*d-b*c)*(σ z-z) := by ring
      _ = _ := by rw [det]; ring
  have eq : ∀ m, O m →
      (D*(act m w).1,D*(act m w).2) =
      (σ (act (right m a b c d) z).1,σ (act (right m a b c d) z).2) := by
    intro m h
    have r := real _ (closed _ h)
    obtain ⟨e,f,g,k⟩ := r
    simp only [act,map_add,map_mul,e,f,g,k]
    apply Prod.ext <;> dsimp [right] <;>
      rw [mul_add,← mul_assoc,mul_comm D,mul_assoc,mul_comm D w,wd] <;>
      dsimp [D] <;> ring
  intro p
  constructor
  · rintro ⟨m,h,rfl⟩
    exact ⟨_,closed m h,(eq m h).symm⟩
  · rintro ⟨m,h,rfl⟩
    obtain ⟨n,hn,rfl⟩ := onto m h
    exact ⟨n,hn,eq n hn⟩

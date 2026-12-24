import OMAStatements.S_mo_270791
import Mathlib

namespace OMA_H_S

open OMA.S_mo_270791

variable {K : Type} [AddCommGroup K] (chi : K → K →ₗ[ℤ] ℤ)

lemma gen_zero : ∀ es : List K, Generated es (0 : K)
  | [] => rfl
  | e :: es => ⟨0, 0, gen_zero es, by simp⟩

lemma gen_sub : ∀ (es : List K) (x y : K), Generated es x → Generated es y → Generated es (x - y)
  | [], x, y, hx, hy => by
      simp only [Generated] at *
      simp [hx, hy]
  | e :: es, x, y, hx, hy => by
      obtain ⟨a, u, hu, rfl⟩ := hx
      obtain ⟨b, v, hv, rfl⟩ := hy
      exact ⟨a - b, u - v, gen_sub es u v hu hv, by rw [sub_smul]; abel⟩

lemma chi_gen (f : K) : ∀ (es : List K) (y : K), (∀ e ∈ es, chi f e = 0) → Generated es y → chi f y = 0
  | [], y, _, hy => by
      simp only [Generated] at hy
      simp [hy]
  | e :: es, y, h, hy => by
      obtain ⟨a, u, hu, rfl⟩ := hy
      rw [map_add, map_zsmul, h e List.mem_cons_self,
        chi_gen f es u (fun g hg => h g (List.mem_cons_of_mem _ hg)) hu]
      simp

lemma ex : ∀ es : List K, Exceptional chi es → ∀ x, ∃ y, Generated es y ∧ Orth chi es (x - y)
  | [], _, x => ⟨0, rfl, by intro e he; simp at he⟩
  | e :: es, h, x => by
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨y, hy, ho⟩ := ex es h3 (x - chi e x • e)
      refine ⟨chi e x • e + y, ⟨_, y, hy, rfl⟩, ?_⟩
      have e1 : x - (chi e x • e + y) = (x - chi e x • e) - y := by abel
      intro f hf
      rw [e1]
      rcases List.mem_cons.1 hf with rfl | hf
      · rw [map_sub, map_sub, map_zsmul, h1, chi_gen chi f es y h2 hy]; simp
      · exact ho f hf

lemma uniq : ∀ es : List K, Exceptional chi es → ∀ d, Generated es d → Orth chi es d → d = 0
  | [], _, d, hd, _ => hd
  | e :: es, h, d, hd, ho => by
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨a, u, hu, rfl⟩ := hd
      have ha := ho e List.mem_cons_self
      rw [map_add, map_zsmul, h1, chi_gen chi e es u h2 hu] at ha
      have ha0 : a = 0 := by simpa using ha
      subst ha0
      rw [zero_smul, zero_add] at ho ⊢
      exact uniq es h3 u hu (fun f hf => ho f (List.mem_cons_of_mem _ hf))

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_270791.main := by
  intro K _ chi es h
  refine ⟨fun x => ?_, fun hr x => ⟨fun ho => ?_, ?_⟩⟩
  · obtain ⟨y, hy, ho⟩ := OMA_H_S.ex chi es h x
    refine ⟨y, ⟨hy, ho⟩, ?_⟩
    rintro z ⟨hz, hoz⟩
    have : z - y = 0 := by
      refine OMA_H_S.uniq chi es h _ (OMA_H_S.gen_sub es z y hz hy) (fun e he => ?_)
      have : z - y = (x - y) - (x - z) := by abel
      rw [this, map_sub, ho e he, hoz e he, sub_zero]
    exact sub_eq_zero.1 this
  · obtain ⟨n, hn, hg⟩ := hr x
    refine ⟨n, hn, OMA_H_S.uniq chi es h _ hg (fun e he => ?_)⟩
    rw [map_zsmul, ho e he, smul_zero]
  · rintro ⟨n, hn, h0⟩ e _
    have := congrArg (chi e) h0
    rw [map_zsmul, map_zero, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hn

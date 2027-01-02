import OMAStatements.S_arxiv_1901_07252_c2
open OMA.S_arxiv_1901_07252_c2

private theorem forward {K : Type} [Field K] (n : ℕ) (hn : n < 7) (v : V K) :
    walk (C ∘ B) n v false 0 = v false ⟨n, hn⟩ := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih (by omega)]
    change v false (up ⟨n,_⟩) = _
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt hn

private theorem front {K : Type} (f : V K → V K) (n : ℕ) (v : V K) :
    walk f n (f v) = f (walk f n v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => exact ih (f v)

private theorem back {K : Type} [Field K] [CharZero K] (n : ℕ) (hn : n < 7)
    (v : V K) (b : Bool) (i : Fin 7) :
    walk (B ∘ C) n (pin v) b i =
      if b = false ∧ i.val = n then v false 0 else 0 := by
  induction n generalizing b i with
  | zero =>
    cases b <;> by_cases hi : i = 0
    · subst i
      simp [walk, pin, A, B, D]
      ring
    · have h : i.val ≠ 0 := fun e => hi (Fin.ext e)
      simp [walk, pin, A, B, D, hi, h]
    · subst i
      simp [walk, pin, A, B, D]
    · simp [walk, pin, A, B, D, hi]
  | succ n ih =>
    rw [walk, front]
    cases b
    · change walk (B ∘ C) n (pin v) false (dn i) = _
      rw [ih (by omega)]
      have he : (dn i).val = n ↔ i.val = n+1 := by simp only [dn]; omega
      simp only [he]
    · change walk (B ∘ C) n (pin v) true (up i) = _
      rw [ih (by omega)]
      simp

private theorem unit_eval {K : Type} [Field K] [CharZero K]
    (r s : Ix) (v : V K) (b : Bool) (i : Fin 7) :
    word r s v b i = if (b,i) = r then v s.1 s.2 else 0 := by
  rcases r with ⟨a,j⟩
  rcases s with ⟨c,k⟩
  have h : i.val = j.val ↔ i = j := ⟨Fin.ext, fun e => congrArg Fin.val e⟩
  cases a <;> cases b <;> cases c <;>
    simp only [word, flipSide, Bool.false_eq_true, ↓reduceIte] <;>
    simp only [show ∀ v : V K, ∀ b, B v b = v (!b) from fun _ _ => rfl, back _ j.isLt, forward _ k.isLt] <;> simp [h]

private theorem commute_walk {K : Type} (T f : V K → V K)
    (h : ∀ v, T (f v) = f (T v)) (n : ℕ) (v : V K) :
    T (walk f n v) = walk f n (T v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [walk, walk, ih, h]

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_07252_c2.main := by
  intro K _ _
  refine ⟨unit_eval, ?_⟩
  intro T lin ha hb hc hd
  obtain ⟨add, sm⟩ := lin
  have pf (b : Bool) (v : V K) : T (flipSide b v) = flipSide b (T v) := by
    cases b
    · rfl
    · exact hb v
  have pc (v : V K) : T ((C ∘ B) v) = (C ∘ B) (T v) := by
    simp only [Function.comp_apply, hc, hb]
  have pp (v : V K) : T (pin v) = pin (T v) := by
    have form (x : V K) :
        pin x = (let w : V K := fun b i => x b i + A x b i
                 fun b i => (4:K)⁻¹ * (w b i + (-1:K) * B (D w) b i)) := by
      funext b i
      dsimp [pin]
      ring
    rw [form, form]
    dsimp only
    rw [sm, add, sm, hb, hd, add, ha]
  let e : V K := fun b i => if b = false ∧ i.val = 0 then 1 else 0
  refine ⟨T e false 0, ?_⟩
  intro v b i
  let y := walk (C ∘ B) i.val (flipSide b v)
  have py : T y = walk (C ∘ B) i.val (flipSide b (T v)) := by
    unfold y
    rw [commute_walk T _ pc, pf]
  have pick (x : V K) : pin (walk (C ∘ B) i.val (flipSide b x)) =
      fun a j => x b i * e a j := by
    funext a j
    have he := back 0 (by decide) (walk (C ∘ B) i.val (flipSide b x)) a j
    rw [forward i.val i.isLt] at he
    change pin _ a j = _ at he
    rw [he]
    cases b <;> simp [flipSide, B, e, mul_ite]
  have h := pp y
  rw [py, pick v, pick (T v), sm] at h
  have z := congrArg (fun u : V K => u false 0) h
  simpa [e, mul_comm] using z.symm

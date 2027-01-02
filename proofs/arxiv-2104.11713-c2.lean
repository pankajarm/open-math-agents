import OMAStatements.S_arxiv_2104_11713_c2
import Mathlib.Data.Fintype.Card

open OMA.S_arxiv_2104_11713_c2

private def tag {ℓ : ℕ} : Row ℓ → Fin ℓ
  | .inl (_,_,r) => r
  | .inr (_,a) => a

private theorem count (k ℓ m : ℕ) : Nonempty (Slice k ℓ m ≃ Fin ℓ) := by
  have regular (p q : ℕ) (h : q < k ∧ q + (k+1)*p = m) :
      m/(k+1) = p ∧ m%(k+1) = q :=
    (Nat.div_mod_unique (Nat.succ_pos k)).mpr ⟨h.2,by omega⟩
  have special (p : ℕ) (h : k + (k+1)*p = m) :
      m/(k+1) = p ∧ m%(k+1) = k :=
    (Nat.div_mod_unique (Nat.succ_pos k)).mpr ⟨h,by omega⟩
  refine ⟨Equiv.ofBijective (fun x : Slice k ℓ m => tag x.val) ⟨?_,?_⟩⟩
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ eq
    apply Subtype.ext
    rcases x with ⟨p,q,r⟩|⟨p,a⟩ <;> rcases y with ⟨u,v,w⟩|⟨u,b⟩
    · have left := regular p q hx
      have right := regular u v hy
      change r = w at eq
      simp only [eq,←left.1,←left.2,←right.1,←right.2]
    · have left := regular p q hx
      have right := special u hy
      simp only [contributes] at hx
      omega
    · have left := special p hx
      have right := regular u v hy
      simp only [contributes] at hy
      omega
    · have left := special p hx
      have right := special u hy
      change a = b at eq
      simp only [eq,←left.1,←right.1]
  · intro i
    have e := Nat.mod_add_div m (k+1)
    by_cases h : m%(k+1) < k
    · exact ⟨⟨.inl (m/(k+1),m%(k+1),i),h,e⟩,rfl⟩
    · have top : m%(k+1) < k+1 := Nat.mod_lt m (Nat.succ_pos k)
      have eq : m%(k+1) = k := by omega
      rw [eq] at e
      exact ⟨⟨.inr (m/(k+1),i),e⟩,rfl⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11713_c2.main := by
  intro k ℓ _ _
  refine ⟨count k ℓ,?_⟩
  intro R basis h
  have rank (j : ℕ) : R j = ℓ := by
    obtain ⟨f⟩ := basis j
    obtain ⟨g⟩ := count k ℓ ((j+2)/2)
    simpa using Fintype.card_congr (f.symm.trans g)
  exact ⟨fun all => (all 0).symm.trans (rank 0),fun eq j => (rank j).trans eq.symm⟩

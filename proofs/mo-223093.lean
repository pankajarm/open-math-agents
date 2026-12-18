import OMAStatements.S_mo_223093
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_223093

def OMA.x244w3_bk (P : Nat → Type) (zero : ∀ n, P n) (set : ∀ n, P n → P (n+1) → P n)
    (z : ∀ j, P j) (k : Nat) (j : Nat) : P j :=
  if h : j < k then set j (z j) (OMA.x244w3_bk P zero set z k (j+1)) else zero j
termination_by k - j

theorem OMA.x244w3_bk_eq (P : Nat → Type) (zero : ∀ n, P n) (set : ∀ n, P n → P (n+1) → P n)
    (z : ∀ j, P j) (k : Nat) (j : Nat) (h : j < k) :
    OMA.x244w3_bk P zero set z k j = set j (z j) (OMA.x244w3_bk P zero set z k (j+1)) := by
  rw [OMA.x244w3_bk]; simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_223093.main := by
  intro A B P H a b f g zero δ set π hgf hfg hcomm hδ hcpt hπs hinj
  have hdelta : ∀ z : ∀ j, P j, ∃ x : ∀ j, P j, ∀ n, δ n (x n) (x (n+1)) = z n := by
    intro z
    apply hcpt (fun n p q => δ n p q = z n)
    intro k
    refine ⟨OMA.x244w3_bk P zero set z k, ?_⟩
    intro n hn
    show δ n _ _ = z n
    rw [OMA.x244w3_bk_eq P zero set z k n hn]
    exact hδ n _ _
  have hπi := hinj hdelta
  let φ : Limit A a → Limit B b := fun x => ⟨fun n => f n (x.val n), by
    intro n
    rw [← hcomm, x.property n]⟩
  have hφi : ∀ x y, φ x = φ y → x = y := by
    intro x y h
    apply Subtype.ext
    funext n
    have := congrArg (fun w : Limit B b => w.val n) h
    simp only [φ] at this
    rw [← hgf n (x.val n), this, hgf]
  have hφs : ∀ y, ∃ x, φ x = y := by
    intro y
    refine ⟨⟨fun n => g n (y.val n), ?_⟩, ?_⟩
    · intro n
      have h1 : f n (a n (g (n+1) (y.val (n+1)))) = f n (g n (y.val n)) := by
        rw [hcomm, hfg, hfg, y.property n]
      rw [← hgf n (a n _), h1, hgf]
    · apply Subtype.ext
      funext n
      simp only [φ]
      exact hfg n _
  choose F hF using fun x => hπs (φ x)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x n
    rw [hF x]
  · intro x y h
    apply hφi
    rw [← hF x, ← hF y, h]
  · intro w
    obtain ⟨x, hx⟩ := hφs (π w)
    exact ⟨x, hπi _ _ (by rw [hF x, hx])⟩

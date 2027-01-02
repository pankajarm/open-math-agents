import OMAStatements.S_arxiv_2206_05177_c2
import Mathlib.Init

open OMA.S_arxiv_2206_05177_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05177_c2.main := by
  intro K row col
  have finish (a b M : Parts) (i j : Nat) (len : a.length = b.length) :
      K a b [] M i j = K (a ++ List.replicate M.length 0) (b ++ M) [] [] i j := by
    induction M generalizing a b with
    | nil => simp
    | cons y M ih =>
      rw [col a b y M i j len]
      have eq : (a ++ [0]).length = (b ++ [y]).length := by simp [len]
      rw [ih _ _ eq]
      simp [List.replicate_succ]
  have reduce (a b L M : Parts) (i j : Nat) (len : a.length = b.length) :
      K a b L M i j =
        K (a ++ L ++ List.replicate M.length 0)
          (b ++ List.replicate L.length 0 ++ M) [] []
          (i+L.sum) (j+shift a L) := by
    induction L generalizing a b i j with
    | nil => simpa [shift] using finish a b M i j len
    | cons x L ih =>
      rw [row a b x L M i j len]
      have eq : (a ++ [x]).length = (b ++ [0]).length := by simp [len]
      rw [ih _ _ _ _ eq]
      simp [shift, List.replicate_succ, Nat.add_assoc]
  refine ⟨reduce, ?_⟩
  constructor
  · intro allK a b i j h
    exact allK a b [] [] i j h
  · intro base a b L M i j h
    rw [reduce a b L M i j h]
    apply base
    simp [h]

import OMAStatements.S_oeis_a079156_c2
import Mathlib.Init

open OMA.S_oeis_a079156_c2

private theorem move (a b : Point) (h : b ∈ nbrs a) :
    dist b = dist a + 1 ∨ dist a = dist b + 1 := by
  rcases a with ⟨x,y,z⟩
  simp [nbrs] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [dist] <;> omega

private theorem bound (k : Nat) (w : Path) (h : w ∈ walks k) :
    dist (w.headD origin) ≤ k+1 ∧ dist (w.headD origin)%2 = (k+1)%2 := by
  induction k generalizing w with
  | zero =>
    simp [walks] at h
    subst w
    decide
  | succ k ih =>
    obtain ⟨u,hu,hw⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
    have he := move (u.headD origin) b (List.mem_filter.mp hb).1
    have hi := ih u hu
    change dist b ≤ k+1+1 ∧ dist b%2 = (k+1+1)%2
    omega

private theorem sumBound (k : Nat) (L : List Path) (h : ∀ w ∈ L, w ∈ walks k) :
    total L ≤ L.length * (k+1) ∧ total L%2 = (L.length * (k+1))%2 := by
  induction L with
  | nil => simp [total]
  | cons w L ih =>
    have hw := bound k w (h w (by simp))
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [List.length_cons,Nat.succ_mul]
    change dist (w.headD origin) + total L ≤ _ ∧
      (dist (w.headD origin) + total L)%2 = _
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a079156_c2.main := by
  refine ⟨fun k => sumBound k _ (fun _ h => h),?_⟩
  decide +kernel

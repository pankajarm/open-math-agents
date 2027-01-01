import OMAStatements.S_mo_435350_c2
import Mathlib.Init

open OMA.S_mo_435350_c2

theorem OMA.solution : type_of% @OMA.S_mo_435350_c2.main := by
  intro X P C A copy T U
  have embed (n : Nat) (x : X) (h : outputs P (T n) x) : T (n+1) x :=
    fun _ _ incl => incl x h
  have step (n : Nat) (x : X) (h : T n x) : T (n+1) x := by
    apply embed
    exact ⟨[x],by simpa using h,copy x⟩
  have cl (n : Nat) : closedUnder C (T (n+1)) := by
    rintro x ⟨L,h,r⟩ B hb hi
    exact hb x ⟨L,fun y hy => h y hy B hb hi,r⟩
  have mono (n m : Nat) (h : n ≤ m) (x : X) (hx : T n x) : T m x := by
    induction h with
    | refl => exact hx
    | step _ ih => exact step _ _ ih
  have bounded (L : List X) (h : ∀ y ∈ L, U y) : ∃ n, ∀ y ∈ L, T n y := by
    induction L with
    | nil => exact ⟨0,by simp⟩
    | cons x L ih =>
      obtain ⟨m,hm⟩ := h x (by simp)
      obtain ⟨n,hn⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      refine ⟨m+n,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact mono m _ (by omega) _ hm
      · exact mono n _ (by omega) _ (hn y hy)
  refine ⟨step,?_,?_,?_,?_⟩
  · intro n hn
    constructor
    · rintro ⟨x,hx,hno⟩
      apply Classical.byContradiction
      intro h
      apply hno
      have hc : closedUnder C (T n) := by
        cases n with
        | zero => omega
        | succ n => exact cl n
      exact hx (T n) hc (fun y hy => Classical.byContradiction fun e => h ⟨y,hy,e⟩)
    · rintro ⟨x,hx,hno⟩
      exact ⟨x,embed n x hx,hno⟩
  · rintro x ⟨L,h,r⟩
    obtain ⟨n,hn⟩ := bounded L h
    exact ⟨_,embed n x ⟨L,hn,r⟩⟩
  · rintro x ⟨L,h,r⟩
    obtain ⟨n,hn⟩ := bounded L h
    exact ⟨_,cl n x ⟨L,fun y hy => step _ _ (hn y hy),r⟩⟩
  · rintro B bp bc ba x ⟨n,hn⟩
    induction n generalizing x with
    | zero => exact ba x hn
    | succ n ih =>
      refine hn B bc ?_
      rintro y ⟨L,h,r⟩
      exact bp y ⟨L,fun z hz => ih z (h z hz),r⟩

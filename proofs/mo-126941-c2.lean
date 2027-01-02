import OMAStatements.S_mo_126941_c2
import Mathlib.Data.List.Basic

open OMA.S_mo_126941_c2

private lemma quiet (agents : Net) (passive : ∀ a ∈ agents, principalRight a = false) :
    ∀ m, ¬ Step agents m := by
  induction agents with
  | nil => intro m hm; cases hm
  | cons a l ih =>
    intro m hm
    cases hm with
    | interact _ h _ _ => exact Bool.noConfusion ((passive a (by simp)).symm.trans h)
    | skip _ h => exact ih (fun b hb => passive b (by simp [hb])) _ h

private lemma passive (l : List Frame) :
    ∀ a ∈ compile l, principalRight a = false := by
  induction l with
  | nil => simp [compile]
  | cons f l ih =>
    cases f <;> simp only [compile,List.mem_cons] <;> intro a ha
    · rcases ha with rfl|ha
      · rfl
      · exact ih a ha
    · rcases ha with rfl|rfl|ha
      · rfl
      · rfl
      · exact ih a ha

private lemma uniqueAct {a b : Agent} {l out : Net} (h1 : principalRight a = true)
    (h2 : principalRight b = false) (h3 : rule a b = some out)
    (h4 : ∀ c ∈ l, principalRight c = false) :
    Step (a::b::l) (out ++ l) ∧ ∀ p, Step (a::b::l) p → p = out ++ l := by
  refine ⟨Step.interact _ h1 h2 h3, ?_⟩
  intro p hp
  cases hp with
  | interact _ _ _ eq => rw [Option.some.inj (eq.symm.trans h3)]
  | skip _ hs =>
    have h : ∀ c ∈ b::l, principalRight c = false := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact h2
      · exact h4 c hc
    exact (quiet _ h _ hs).elim

private lemma prior (a : Atom) {n m : Net} (h : Step (.saved a :: n) m) :
    ∃ k, Step n k ∧ m = .saved a :: k := by
  cases h with
  | interact _ _ _ eq => cases eq
  | skip _ s => exact ⟨_,s,rfl⟩

private lemma addSaved (a : Atom) {n m : Net} (h : Terminates n m) :
    Terminates (.saved a :: n) (.saved a :: m) := by
  induction h with
  | stop hs =>
    apply Terminates.stop
    intro k hk
    obtain ⟨l,hl,_⟩ := prior a hk
    exact hs l hl
  | next s u _ ih =>
    refine .next (.skip _ s) ?_ ih
    intro k hk
    obtain ⟨l,hl,rfl⟩ := prior a hk
    rw [u l hl]

private lemma liftSyntax (l : List Frame) {t u : Term} (h : Reduces t u) :
    Reduces (source t l) (source u l) := by
  induction l generalizing t u with
  | nil => exact h
  | cons f l ih =>
    cases f with
    | argument a => exact ih (.left _ h)
    | expand => exact ih (.under (.left _ h))

private lemma appendTerm (t : Term) (l : List Atom) (a : Atom) :
    readTerm t (l ++ [a]) = .app (readTerm t l) (atom a) := by
  induction l generalizing t with
  | nil => rfl
  | cons b l ih => exact ih (.app t (atom b))

private lemma normalRead (z : Atom) (xs : List Atom) (hz : z = .ident → xs = []) :
    fresh (readTerm (atom z) xs) ∧ normal (readTerm (atom z) xs) := by
  have fact (a : Atom) : fresh (atom a) ∧ normal (atom a) := by
    cases a <;> exact ⟨trivial,trivial⟩
  have aux (t : Term) (l : List Atom) (hf : fresh t) (hn : normal t) (hl : ¬ isLam t) :
      fresh (readTerm t l) ∧ normal (readTerm t l) := by
    induction l generalizing t with
    | nil => exact ⟨hf,hn⟩
    | cons a l ih =>
      exact ih (.app t (atom a)) ⟨hf,(fact a).1⟩ ⟨hl,hn,(fact a).2⟩ (fun e => e)
  cases z with
  | ident => rw [hz rfl]; exact fact .ident
  | letter b => exact aux _ xs trivial trivial (fun e => e)

private lemma runPath (l : List Frame) (z : Atom) (xs : List Atom)
    (hz : z = .ident → xs = []) :
    ∃ (b : Atom) (ys : List Atom), Terminates (.head z :: compile l) (ys.map Agent.saved ++ [.head b]) ∧
      Reduces (source (readTerm (atom z) xs) l) (readTerm (atom b) (xs ++ ys)) ∧
      normal (readTerm (atom b) (xs ++ ys)) := by
  induction l generalizing z xs with
  | nil =>
    refine ⟨z, [], ?_⟩
    rw [List.append_nil]
    refine ⟨.stop ?_, .refl _, (normalRead z xs hz).2⟩
    intro n h
    cases h with
    | skip _ h' => cases h'
  | cons f l ih =>
    cases f with
    | expand =>
      obtain ⟨b,ys,ht,hr,hn⟩ := ih z xs hz
      have hp : ∀ c ∈ Agent.abstract :: compile l, principalRight c = false := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl|hc
        · rfl
        · exact passive l c hc
      obtain ⟨h1,u1⟩ := uniqueAct (a := .head z) (b := .bound) (out := [.pending z])
        rfl rfl (by cases z <;> rfl) hp
      obtain ⟨h2,u2⟩ := uniqueAct (a := .pending z) (b := .abstract) (out := [.head z])
        rfl rfl rfl (passive l)
      exact ⟨b,ys,.next h1 u1 (.next h2 u2 ht),
        .trans (liftSyntax l (.eta (normalRead z xs hz).1)) hr,hn⟩
    | argument a =>
      cases z with
      | ident =>
        rw [hz rfl]
        obtain ⟨b,ys,ht,hr,hn⟩ := ih a [] (fun _ => rfl)
        obtain ⟨h1,u1⟩ := uniqueAct (a := .head .ident) (b := .apply a)
          (out := [.head a]) rfl rfl rfl (passive l)
        exact ⟨b,ys,.next h1 u1 ht,.trans (liftSyntax l (.beta (atom a))) hr,hn⟩
      | letter v =>
        obtain ⟨b,ys,ht,hr,hn⟩ := ih (.letter v) (xs ++ [a]) (by intro h; cases h)
        obtain ⟨h1,u1⟩ := uniqueAct (a := .head (.letter v)) (b := .apply a)
          (out := [.saved a,.head (.letter v)]) rfl rfl rfl (passive l)
        rw [appendTerm,List.append_assoc] at hr
        rw [List.append_assoc] at hn
        exact ⟨b,a::ys,.next h1 u1 (addSaved a ht),hr,hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_126941_c2.main := by
  intro start frames
  exact runPath frames start [] (fun _ => rfl)

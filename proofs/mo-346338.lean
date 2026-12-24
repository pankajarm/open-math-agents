import OMAStatements.S_mo_346338

theorem OMA.solution : type_of% @OMA.S_mo_346338.main := by
  intro A' A A'' B' B B'' T _ _ _ _ _ _ _ i p j q f g h hip hp hjq hj hgi hqg hh u v huv
  classical
  set φ : B' × A →+ B := j.coprod g with hφ
  set ψ : B' × A →+ T := u.coprod v with hψ
  have hsurj : Function.Surjective φ := by
    intro b
    obtain ⟨a'', ha''⟩ := hh.2 (q b)
    obtain ⟨a, rfl⟩ := hp a''
    have hk : b - g a ∈ q.ker := by
      rw [AddMonoidHom.mem_ker, map_sub]
      have := congrArg (fun F => F a) hqg
      simp only [AddMonoidHom.comp_apply] at this
      rw [this, ha'', sub_self]
    rw [← hjq] at hk
    obtain ⟨b', hb'⟩ := hk
    exact ⟨(b', a), by simp [φ, hb']⟩
  have hker : φ.ker ≤ ψ.ker := by
    rintro ⟨b', a⟩ hx
    rw [AddMonoidHom.mem_ker] at hx ⊢
    simp only [φ, ψ, AddMonoidHom.coprod_apply] at hx ⊢
    have hpa : p a = 0 := by
      apply hh.1
      have := congrArg (fun F => F a) hqg
      simp only [AddMonoidHom.comp_apply] at this
      rw [← this, map_zero]
      have : g a = -(j b') := eq_neg_of_add_eq_zero_right hx
      rw [this, map_neg]
      have : j b' ∈ q.ker := by rw [← hjq]; exact ⟨b', rfl⟩
      rw [AddMonoidHom.mem_ker] at this
      rw [this, neg_zero]
    have : a ∈ i.range := by rw [hip]; exact hpa
    obtain ⟨a', rfl⟩ := this
    have e1 := congrArg (fun F => F a') hgi
    have e2 := congrArg (fun F => F a') huv
    simp only [AddMonoidHom.comp_apply] at e1 e2
    rw [e1, ← map_add] at hx
    have hb : b' + f a' = 0 := hj (by rw [hx, map_zero])
    have : b' = -(f a') := eq_neg_of_add_eq_zero_left hb
    rw [this, map_neg, e2, neg_add_cancel]
  have hri := Function.rightInverse_surjInv hsurj
  set w := φ.liftOfRightInverseAux _ hri ψ hker with hw
  have hwφ : ∀ x, w (φ x) = ψ x := fun x => φ.liftOfRightInverseAux_comp_apply _ hri ψ hker x
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · ext b'
    have := hwφ (b', 0)
    simpa [φ, ψ] using this
  · ext a
    have := hwφ (0, a)
    simpa [φ, ψ] using this
  · rintro w' ⟨h1, h2⟩
    ext b
    obtain ⟨⟨b', a⟩, rfl⟩ := hsurj b
    rw [hwφ]
    simp only [φ, ψ, AddMonoidHom.coprod_apply, map_add]
    rw [← h1, ← h2]
    rfl

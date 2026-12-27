import RocchelliInfinitude

example : rocPrecedingGap 19 := by
  refine ⟨by decide, 17, by decide, by decide, ?_, ?_⟩
  · intro r h₁ h₂
    have : r = 18 := by omega
    subst r
    decide
  · decide +kernel

example : ¬rocPrecedingGap 5 := by
  rintro ⟨_, q, hq, hlt, hcon, hgap⟩
  have hq2 := hq.two_le
  have hq3 : q = 3 := by
    by_contra h
    have h4 : q ≠ 4 := by intro h4; subst q; exact (by decide : ¬Nat.Prime 4) hq
    have : q = 2 := by omega
    exact hcon 3 (by omega) (by decide) (by decide)
  subst q
  exact (by decide +kernel : ¬ Nat.primeCounting 5 * (5 - 3) < 3) hgap

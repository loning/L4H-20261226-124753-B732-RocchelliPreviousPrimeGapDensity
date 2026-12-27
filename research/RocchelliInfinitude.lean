import Target
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith

open Filter

theorem eventually_gap_test_for_bounded_gap (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, q < p → p - q ≤ D →
      Nat.primeCounting p * (p - q) < q := by
  let C : ℝ := Real.log 4 + 1
  have hC : 0 < C := by
    have h := Real.log_pos (by norm_num : (1 : ℝ) < 4)
    dsimp [C]
    linarith
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hCheb : ∀ᶠ x : ℕ in atTop,
      (Nat.primeCounting x : ℝ) ≤ C * (x : ℝ) / Real.log (x : ℝ) := by
    simpa [C] using hnat.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have hlog : ∀ᶠ x : ℕ in atTop, 2*C*D < Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp hnat).eventually (eventually_gt_atTop _)
  filter_upwards [hCheb, hlog, eventually_gt_atTop (2 * D)] with p hpp hpLog hpD q hqp hg
  have hL : 0 < Real.log (p : ℝ) := by
    apply lt_of_le_of_lt _ hpLog
    positivity
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hcount : (Nat.primeCounting p : ℝ) * Real.log (p : ℝ) ≤ C * p :=
    (le_div_iff₀ hL).mp hpp
  have h1 : (Nat.primeCounting p : ℝ) * (D : ℝ) < (p : ℝ) / 2 := by
    have hm := mul_le_mul_of_nonneg_right hcount (show 0 ≤ (D : ℝ) by positivity)
    have hstrict := mul_lt_mul_of_pos_right hpLog hp0
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply (mul_lt_mul_iff_of_pos_right hL).mp
    nlinarith only [hm, hstrict]
  have h2 : (p : ℝ) / 2 < (q : ℝ) := by
    have hn : p < 2*q := by omega
    have hr : (p : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hn
    linarith
  have h3 : (Nat.primeCounting p : ℝ) * ((p-q : ℕ) : ℝ) ≤
      (Nat.primeCounting p : ℝ) * D :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hg) (by positivity)
  exact_mod_cast h3.trans_lt (h1.trans h2)

theorem selected_infinite_of_bounded_consecutive_gaps (D : ℕ)
    (h : ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ p.Prime ∧ q.Prime ∧ q < p ∧
      (∀ r : ℕ, q < r → r < p → ¬ r.Prime) ∧ p - q ≤ D) :
    Set.Infinite {p : ℕ | rocPrecedingGap p} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨L, hL⟩ := eventually_atTop.mp (eventually_gap_test_for_bounded_gap D)
  obtain ⟨p, q, hp, hprime, hq, hqp, hcon, hgap⟩ := h (max N L)
  have hNL := lt_of_le_of_lt (le_max_left N L) hp
  have hLL := (le_max_right N L).trans hp.le
  exact ⟨p, ⟨hprime, q, hq, hqp, hcon, hL p hLL q hqp hgap⟩, hNL⟩

#print axioms eventually_gap_test_for_bounded_gap
#print axioms selected_infinite_of_bounded_consecutive_gaps

theorem selected_infinite_of_bounded_prime_pairs (D : ℕ)
    (h : ∀ N : ℕ, ∃ q p : ℕ, N ≤ q ∧ q < p ∧ q.Prime ∧ p.Prime ∧ p ≤ q + D) :
    Set.Infinite {p : ℕ | rocPrecedingGap p} := by
  apply selected_infinite_of_bounded_consecutive_gaps D
  intro N
  obtain ⟨q, p, hN, hqp, hq, hp, hWidth⟩ := h N
  have hex : ∃ s : ℕ, q < s ∧ s.Prime := ⟨p, hqp, hp⟩
  let s := Nat.find hex
  have hs := Nat.find_spec hex
  have hsp : s ≤ p := Nat.find_min' hex ⟨hqp, hp⟩
  refine ⟨s, q, by omega, hs.2, hq, hs.1, ?_, by omega⟩
  intro r hqr hrs hr
  exact Nat.find_min hex hrs ⟨hqr, hr⟩

#print axioms selected_infinite_of_bounded_prime_pairs

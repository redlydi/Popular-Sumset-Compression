import PSCC
namespace PSCC

/-- Scalar bound on an independent family of exceptional targets, once the
    signed residual vectors give the norm estimate. -/
theorem spectral_independent_bound (l n e k : ℝ)
    (hl : 0 < l) (hn : 0 < n) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hgap : 0 < e^2 / 16 - k)
    (h : l * e * n / 2 ≤ 2 * n * Real.sqrt (l + k * l^2)) :
    l ≤ (e^2 / 16 - k)⁻¹ := by
  have hcancel : (l * e / 2) * n ≤ (2 * Real.sqrt (l + k * l^2)) * n := by
    convert h using 1 <;> ring
  have h' := (mul_le_mul_right hn).mp hcancel
  have hs : (l * e / 2) * (l * e / 2) ≤
      (2 * Real.sqrt (l + k * l^2)) * (2 * Real.sqrt (l + k * l^2)) :=
    mul_le_mul h' h' (by positivity) (by positivity)
  have hr := Real.sq_sqrt (show 0 ≤ l + k * l^2 by positivity)
  have hprod : ((e^2 / 16 - k) * l) * l ≤ 1 * l := by
    nlinarith only [hs, hr]
  have hfin : (e^2 / 16 - k) * l ≤ 1 := (mul_le_mul_right hl).mp hprod
  rw [← one_div]
  exact (le_div_iff₀ hgap).mpr (by simpa [mul_comm] using hfin)

end PSCC

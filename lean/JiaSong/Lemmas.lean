import JiaSong.Basic

/-! # Two small lemmas shared by both families -/

namespace JiaSong

/-- Two nonzero vectors, each a scalar times an entrywise positive vector, are not orthogonal. -/
theorem sum_mul_ne_zero {V : Type*} [Fintype V] {y z : V → ℝ} {S T : ℝ}
    (hy : ∀ v, ∃ c : ℝ, 0 < c ∧ y v = c * S) (hz : ∀ v, ∃ c : ℝ, 0 < c ∧ z v = c * T)
    (hy0 : y ≠ 0) (hz0 : z ≠ 0) : ∑ v, y v * z v ≠ 0 := by
  choose c hc hyc using hy
  choose d hd hzd using hz
  have hS : S ≠ 0 := fun h => hy0 (funext fun v => by simp [hyc, h])
  have hT : T ≠ 0 := fun h => hz0 (funext fun v => by simp [hzd, h])
  obtain ⟨v0, -⟩ := Function.ne_iff.1 hy0
  have hpos : 0 < ∑ v, c v * d v :=
    Finset.sum_pos (fun v _ => mul_pos (hc v) (hd v)) ⟨v0, Finset.mem_univ _⟩
  have : ∑ v, y v * z v = (∑ v, c v * d v) * (S * T) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by rw [hyc, hzd]; ring
  rw [this]
  exact mul_ne_zero hpos.ne' (mul_ne_zero hS hT)

/-- If `l` and `μ < l` are both roots of `X² = pX + r` with `r > 0`, then `l > 0`. -/
theorem root_pos {l μ p r : ℝ} (hl : l ^ 2 = p * l + r) (hμ : μ ^ 2 = p * μ + r)
    (hr : 0 < r) (h : μ < l) : 0 < l := by
  have h1 : l + μ - p = 0 := by
    have : (l - μ) * (l + μ - p) = 0 := by linear_combination hl - hμ
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h.ne')
  have h2 : l * μ = -r := by linear_combination μ * h1 - hμ
  by_contra hneg
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hneg) (h.le.trans (not_lt.1 hneg))]

end JiaSong

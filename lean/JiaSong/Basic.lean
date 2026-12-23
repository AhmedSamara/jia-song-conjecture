import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-!
# Definitions, and a criterion for the second distance eigenvalue

All notions are defined from mathlib's `SimpleGraph.dist` and from the sorted spectrum
`Matrix.IsHermitian.eigenvalues₀`; no distance matrix or eigenvalue is assumed.
-/

open Matrix

namespace JiaSong

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The distance matrix `D(G)`, with real entries. -/
noncomputable def distMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v => (G.dist u v : ℝ)

omit [Fintype V] [DecidableEq V] in
theorem distMatrix_isHermitian (G : SimpleGraph V) : (distMatrix G).IsHermitian := by
  ext u v
  simp [distMatrix, SimpleGraph.dist_comm]

/-- The remoteness `ρ(G)`: the largest average distance from a vertex to the others. -/
noncomputable def remoteness (G : SimpleGraph V) : ℝ :=
  ⨆ v, (∑ u, (G.dist v u : ℝ)) / ((Fintype.card V : ℝ) - 1)

/-- `∂₂(G)`: the second entry of the decreasingly sorted distance spectrum. -/
noncomputable def secondEig (G : SimpleGraph V) (h : 1 < Fintype.card V) : ℝ :=
  (distMatrix_isHermitian G).eigenvalues₀ ⟨1, h⟩

/-- The bound `B(n)` in the conjecture. -/
noncomputable def bound (n : ℝ) : ℝ :=
  n / (n - 1) + (n - 1 - √((n - 1) ^ 2 + 8)) / 2

/-- If `μ ≤ 0` is an eigenvalue of `D(G)`, and any two eigenvectors belonging to eigenvalues
above `μ` fail to be orthogonal, then `μ` is the second-largest eigenvalue. -/
theorem secondEig_eq (G : SimpleGraph V) (h : 1 < Fintype.card V) {μ : ℝ} (hμ : μ ≤ 0)
    (x : V → ℝ) (hx0 : x ≠ 0) (hx : distMatrix G *ᵥ x = μ • x)
    (H : ∀ (a b : ℝ) (y z : V → ℝ), μ < a → μ < b → y ≠ 0 → z ≠ 0 →
      distMatrix G *ᵥ y = a • y → distMatrix G *ᵥ z = b • z → ∑ v, y v * z v ≠ 0) :
    secondEig G h = μ := by
  have hA := distMatrix_isHermitian G
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he : ∀ k, hA.eigenvalues (e k) = hA.eigenvalues₀ k := fun k => by
    simp [IsHermitian.eigenvalues, e]
  have hanti := hA.eigenvalues₀_antitone
  change hA.eigenvalues₀ ⟨1, h⟩ = μ
  let i0 : Fin (Fintype.card V) := ⟨0, by omega⟩
  let i1 : Fin (Fintype.card V) := ⟨1, h⟩
  have h01 : hA.eigenvalues₀ i1 ≤ hA.eigenvalues₀ i0 := hanti (by simp [i0, i1])
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hne : ∀ j, (⇑(hA.eigenvectorBasis j) : V → ℝ) ≠ 0 := fun j h0 =>
      hA.eigenvectorBasis.orthonormal.ne_zero j (by ext v; exact congrFun h0 v)
    refine H _ _ _ _ (lt_of_lt_of_le hlt h01) hlt (hne (e i0)) (hne (e i1))
      (by rw [← he]; exact hA.mulVec_eigenvectorBasis _)
      (by rw [← he]; exact hA.mulVec_eigenvectorBasis _) ?_
    have := hA.eigenvectorBasis.orthonormal.2
      (show e i0 ≠ e i1 from fun hh => by simpa [i0, i1] using e.injective hh)
    simpa [PiLp.inner_apply, mul_comm] using this
  · have hmem : μ ∈ spectrum ℝ (distMatrix G) := by
      rw [← Matrix.spectrum_mulVecLin]
      apply Module.End.HasEigenvalue.mem_spectrum
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hx), hx0⟩
    rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨j, hj⟩ := hmem
    obtain ⟨k, rfl⟩ := e.surjective j
    rw [he] at hj
    by_cases hk : 1 ≤ k.val
    · rw [← hj]; exact hanti (by simpa [Fin.le_def] using hk)
    · -- `μ` is the largest eigenvalue, so all are `≤ 0`; the trace is `0`, so all vanish.
      have hk0 : k = i0 := Fin.ext (by simp [i0]; omega)
      subst hk0
      have hle : ∀ v ∈ Finset.univ, hA.eigenvalues v ≤ 0 := fun v _ => by
        obtain ⟨l, rfl⟩ := e.surjective v
        rw [he]
        exact (hanti (show i0 ≤ l by simp [i0, Fin.le_def])).trans (hj.trans_le hμ)
      have htr : ∑ v, hA.eigenvalues v = 0 := by
        have := hA.trace_eq_sum_eigenvalues
        simpa [Matrix.trace, distMatrix] using this.symm
      have := (Finset.sum_eq_zero_iff_of_nonpos hle).1 htr (e i1) (Finset.mem_univ _)
      rw [he] at this
      exact hμ.trans this.ge

omit [Fintype V] in
/-- Distances in a graph of diameter at most two. -/
theorem dist_of_common {G : SimpleGraph V} [DecidableRel G.Adj]
    (hc : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj w v) (u v : V) :
    G.dist u v = if u = v then 0 else if G.Adj u v then 1 else 2 := by
  split_ifs with h1 h2
  · simp [h1]
  · exact SimpleGraph.dist_eq_one_iff_adj.2 h2
  · obtain ⟨w, hw1, hw2⟩ := hc u v h1 h2
    let p : G.Walk u v := .cons hw1 (.cons hw2 .nil)
    have hle : G.dist u v ≤ 2 := SimpleGraph.dist_le p
    have := p.reachable.one_lt_dist_of_ne_of_not_adj h1 h2
    omega

end JiaSong

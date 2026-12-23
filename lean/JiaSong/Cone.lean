import JiaSong.Lemmas

/-! # The cone over two disjoint cliques, `K₁ ∨ 2K_s` -/

open Matrix

namespace JiaSong

/-- `K₁ ∨ 2K_s`. The apex is `none`; `some (b, i)` is vertex `i` of clique `b`.
For `s = 2` this is the bowtie. -/
def cone (s : ℕ) : SimpleGraph (Option (Bool × Fin s)) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some (a, i), some (b, j) => a = b ∧ i ≠ j
  symm := ⟨by rintro (_ | ⟨a, i⟩) (_ | ⟨b, j⟩) h <;> simp_all [eq_comm]⟩
  loopless := ⟨by rintro (_ | ⟨a, i⟩) h <;> simp_all⟩

variable {s : ℕ}

@[simp] theorem cone_none_some (p) : (cone s).Adj none (some p) := trivial
@[simp] theorem cone_some_none (p) : (cone s).Adj (some p) none := trivial
@[simp] theorem cone_some_some (a b : Bool) (i j : Fin s) :
    (cone s).Adj (some (a, i)) (some (b, j)) ↔ a = b ∧ i ≠ j := Iff.rfl

theorem card_cone_vertices (s : ℕ) : Fintype.card (Option (Bool × Fin s)) = 2 * s + 1 := by
  simp

theorem cone_common (u v : Option (Bool × Fin s)) (h : u ≠ v) (h' : ¬ (cone s).Adj u v) :
    ∃ w, (cone s).Adj u w ∧ (cone s).Adj w v := by
  rcases u with _ | p <;> rcases v with _ | q
  · exact absurd rfl h
  · exact absurd (cone_none_some q) h'
  · exact absurd (cone_some_none p) h'
  · exact ⟨none, by simp, by simp⟩

theorem cone_connected (s : ℕ) : (cone s).Connected := by
  have key : ∀ u, (cone s).Reachable none u := by
    rintro (_ | p)
    · exact .refl _
    · exact (cone_none_some p).reachable
  exact { preconnected := fun u v => (key u).symm.trans (key v), nonempty := ⟨none⟩ }

theorem cone_dist_none_some (p : Bool × Fin s) : (cone s).dist none (some p) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.2 (cone_none_some p)

theorem cone_dist_some_none (p : Bool × Fin s) : (cone s).dist (some p) none = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.2 (cone_some_none p)

theorem cone_dist_some_some (a b : Bool) (i j : Fin s) :
    ((cone s).dist (some (a, i)) (some (b, j)) : ℝ) =
      if a = b then 1 - (if i = j then 1 else 0) else 2 := by
  classical
  rw [dist_of_common cone_common]
  by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij]

theorem cone_mulVec_none (y : Option (Bool × Fin s) → ℝ) :
    (distMatrix (cone s) *ᵥ y) none = ∑ b, ∑ i, y (some (b, i)) := by
  simp [mulVec, dotProduct, distMatrix, Fintype.sum_option, Fintype.sum_prod_type,
    cone_dist_none_some]

theorem cone_mulVec_some (y : Option (Bool × Fin s) → ℝ) (b : Bool) (i : Fin s) :
    (distMatrix (cone s) *ᵥ y) (some (b, i)) =
      y none + (∑ j, y (some (b, j)) - y (some (b, i))) + 2 * ∑ j, y (some (!b, j)) := by
  cases b <;>
  simp [mulVec, dotProduct, distMatrix, Fintype.sum_option, Fintype.sum_prod_type,
    cone_dist_some_none, cone_dist_some_some, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum] <;> ring

/-- `ρ(K₁ ∨ 2K_s) = 3/2`. -/
theorem remoteness_cone (hs : 1 ≤ s) : remoteness (cone s) = 3 / 2 := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hrow : ∀ v, ∑ u, ((cone s).dist v u : ℝ) = (distMatrix (cone s) *ᵥ fun _ => 1) v := by
    intro v; simp [mulVec, dotProduct, distMatrix]
  have hcard : (Fintype.card (Option (Bool × Fin s)) : ℝ) - 1 = 2 * s := by
    rw [card_cone_vertices]; push_cast; ring
  unfold remoteness
  simp_rw [hrow, hcard]
  apply le_antisymm
  · have : Nonempty (Option (Bool × Fin s)) := ⟨none⟩
    refine ciSup_le ?_
    rintro (_ | ⟨b, i⟩)
    · rw [cone_mulVec_none, div_le_iff₀ (by positivity)]
      simp; linarith
    · rw [cone_mulVec_some, div_le_iff₀ (by positivity)]
      simp; linarith
  · refine le_ciSup_of_le (Set.finite_range _).bddAbove (some (true, ⟨0, hs⟩)) ?_
    rw [cone_mulVec_some, le_div_iff₀ (by positivity)]
    simp; linarith

/-- The value of `∂₂(K₁ ∨ 2K_s)`. -/
noncomputable def coneEig (s : ℝ) : ℝ := (3 * s - 1 - √(9 * s ^ 2 + 2 * s + 1)) / 2

theorem coneEig_quadratic {s : ℝ} (hs : 0 ≤ s) :
    coneEig s ^ 2 = (3 * s - 1) * coneEig s + 2 * s := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 9 * s ^ 2 + 2 * s + 1 by positivity)
  unfold coneEig
  linear_combination this / 4

theorem coneEig_neg {s : ℝ} (hs : 0 < s) : coneEig s < 0 := by
  have : 3 * s - 1 < √(9 * s ^ 2 + 2 * s + 1) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  unfold coneEig; linarith

theorem neg_one_lt_coneEig {s : ℝ} (hs : 0 < s) : -1 < coneEig s := by
  have : √(9 * s ^ 2 + 2 * s + 1) < 3 * s + 1 :=
    (Real.sqrt_lt' (by positivity)).2 (by nlinarith)
  unfold coneEig; linarith

/-- Eigenvectors for an eigenvalue `l > -1` are constant on `C₁ ∪ C₂`. -/
theorem cone_eigenvector (hs : 1 ≤ s) {l : ℝ} (hl : -1 < l) {y : Option (Bool × Fin s) → ℝ}
    (hy : distMatrix (cone s) *ᵥ y = l • y) :
    ∃ t, (∀ p, y (some p) = t) ∧ y none = (l + 1 - 3 * s) * t ∧ l * y none = 2 * s * t := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h0 : ∑ b, ∑ i, y (some (b, i)) = l * y none := by
    rw [← cone_mulVec_none, hy]; simp
  have h1 : ∀ b i, (l + 1) * y (some (b, i)) =
      y none + ∑ j, y (some (b, j)) + 2 * ∑ j, y (some (!b, j)) := fun b i => by
    have := congrFun hy (some (b, i))
    rw [cone_mulVec_some] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    linarith
  let i0 : Fin s := ⟨0, hs⟩
  have hc : ∀ b i, y (some (b, i)) = y (some (b, i0)) := fun b i =>
    mul_left_cancel₀ (show l + 1 ≠ 0 by linarith) ((h1 b i).trans (h1 b i0).symm)
  have hsum : ∀ b, ∑ j, y (some (b, j)) = s * y (some (b, i0)) := fun b => by
    simp [hc b]
  have ht := h1 true i0
  have hf := h1 false i0
  simp only [hsum, Bool.not_true, Bool.not_false] at ht hf
  have heq : y (some (true, i0)) = y (some (false, i0)) := by
    have : (l + 1 + s) * (y (some (true, i0)) - y (some (false, i0))) = 0 := by
      linear_combination ht - hf
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by linarith))
  refine ⟨y (some (false, i0)), ?_, ?_, ?_⟩
  · rintro ⟨_ | _, i⟩
    · exact hc _ _
    · exact (hc _ _).trans heq
  · rw [heq] at hf; linear_combination -hf
  · rw [Fintype.sum_bool, hsum, hsum, heq] at h0; linear_combination -h0

/-- `∂₂(K₁ ∨ 2K_s) = (3s - 1 - √(9s² + 2s + 1)) / 2`. -/
theorem secondEig_cone (hs : 1 ≤ s) (h : 1 < Fintype.card (Option (Bool × Fin s))) :
    secondEig (cone s) h = coneEig s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hq := coneEig_quadratic hs'.le
  have hpos : ∀ (a : ℝ) (y : Option (Bool × Fin s) → ℝ), coneEig s < a → y ≠ 0 →
      distMatrix (cone s) *ᵥ y = a • y → ∃ t, ∀ v, ∃ c : ℝ, 0 < c ∧ y v = c * t := by
    intro a y ha hy0 hy
    obtain ⟨t, h1, h2, h3⟩ := cone_eigenvector hs ((neg_one_lt_coneEig hs').trans ha) hy
    have ht : t ≠ 0 := by
      rintro rfl
      exact hy0 (funext fun v => by rcases v with _ | p <;> simp [h1, h2])
    have hroot : a ^ 2 = (3 * s - 1) * a + 2 * s := by
      apply mul_right_cancel₀ ht
      rw [h2] at h3; linear_combination h3
    have ha0 : 0 < a := root_pos hroot hq (by positivity) ha
    refine ⟨t, ?_⟩
    rintro (_ | p)
    · refine ⟨2 * s / a, by positivity, ?_⟩
      field_simp; linear_combination h3
    · exact ⟨1, one_pos, by simp [h1]⟩
  refine secondEig_eq _ h (coneEig_neg hs').le
    (fun v => v.elim (coneEig s + 1 - 3 * s) fun _ => 1) ?_ ?_ ?_
  · intro h0
    simpa using congrFun h0 (some (true, ⟨0, hs⟩))
  · funext v
    rcases v with _ | ⟨b, i⟩
    · rw [cone_mulVec_none]; simp; linear_combination -hq
    · rw [cone_mulVec_some]; simp; ring
  · intro a b y z ha hb hy0 hz0 hy hz
    obtain ⟨S, hS⟩ := hpos a y ha hy0 hy
    obtain ⟨T, hT⟩ := hpos b z hb hz0 hz
    exact sum_mul_ne_zero hS hT hy0 hz0

end JiaSong

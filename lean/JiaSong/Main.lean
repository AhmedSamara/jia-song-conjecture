import JiaSong.Cone
import JiaSong.MatchingDeleted

/-! # The Jia–Song conjecture is false -/

open Matrix Filter Topology

namespace JiaSong

/-- `G` is `K_n - e`: the complete graph with one edge deleted. -/
def IsKnMinusE {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b, a ≠ b ∧ G = (⊤ : SimpleGraph V).deleteEdges {s(a, b)}

/-- `G` is `K_n - 2e`: the complete graph with two disjoint edges deleted. -/
def IsKnMinus2E {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b c d, [a, b, c, d].Nodup ∧ G = (⊤ : SimpleGraph V).deleteEdges {s(a, b), s(c, d)}

/-- The inequality in Jia–Song, Conjecture 3.8. -/
def JiaSongInequality : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : 4 ≤ Fintype.card V) (G : SimpleGraph V),
    G.Connected → G ≠ ⊤ → ¬ IsKnMinusE G →
      bound (Fintype.card V) ≤ remoteness G + secondEig G (by omega)

/-- Jia–Song, Conjecture 3.8, with its equality case. -/
def JiaSongConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : 4 ≤ Fintype.card V) (G : SimpleGraph V),
    G.Connected → G ≠ ⊤ → ¬ IsKnMinusE G →
      bound (Fintype.card V) ≤ remoteness G + secondEig G (by omega) ∧
      (remoteness G + secondEig G (by omega) = bound (Fintype.card V) ↔ IsKnMinus2E G)

/-- The value of `ρ + ∂₂` on `K₁ ∨ 2K_s`. -/
noncomputable def coneValue (s : ℝ) : ℝ := 3 * s / 2 + 1 - √(9 * s ^ 2 + 2 * s + 1) / 2

theorem cone_value {s : ℕ} (hs : 1 ≤ s) (h : 1 < Fintype.card (Option (Bool × Fin s))) :
    remoteness (cone s) + secondEig (cone s) h = coneValue s := by
  rw [remoteness_cone hs, secondEig_cone hs h, coneEig, coneValue]; ring

/-- The family stays strictly below `5/6`. -/
theorem coneValue_lt (s : ℝ) : coneValue s < 5 / 6 := by
  have : 3 * s + 1 / 3 < √(9 * s ^ 2 + 2 * s + 1) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  unfold coneValue; linarith

theorem sqrt_bound_lt {s : ℝ} (hs : 0 < s) :
    √((2 * s + 1 - 1) ^ 2 + 8) < 2 * s + 2 / s := by
  rw [Real.sqrt_lt' (by positivity)]
  have : (2 * s + 2 / s) ^ 2 = (2 * s + 1 - 1) ^ 2 + 8 + 4 / s ^ 2 := by field_simp; ring
  rw [this]
  have : 0 < 4 / s ^ 2 := by positivity
  linarith

theorem bound_eq {s : ℝ} (hs : 0 < s) :
    bound (2 * s + 1) = 1 + 1 / s / 2 + s - √((2 * s + 1 - 1) ^ 2 + 8) / 2 := by
  unfold bound; field_simp; ring

/-- Every member of the family with `s ≥ 2` violates the inequality. -/
theorem coneValue_lt_bound {s : ℕ} (hs : 2 ≤ s) : coneValue s < bound (2 * s + 1) := by
  rcases hs.eq_or_lt with rfl | hs3
  · have h41 : (6.403 : ℝ) < √41 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h24 : √24 < (4.8999 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    unfold coneValue bound
    norm_num at h41 h24 ⊢
    linarith
  · have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs3
    have h0 : (0 : ℝ) < s := by linarith
    have h1 := coneValue_lt (s : ℝ)
    have h2 := sqrt_bound_lt h0
    have h3 : 1 / (s : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hs'
    have h4 : 2 / (s : ℝ) = 2 * (1 / s) := by ring
    rw [bound_eq h0]
    linarith

theorem cone_ne_top {s : ℕ} (hs : 1 ≤ s) : cone s ≠ ⊤ := by
  intro h
  have : (cone s).Adj (some (true, ⟨0, hs⟩)) (some (false, ⟨0, hs⟩)) := by rw [h]; simp
  simp at this

theorem cone_not_isKnMinusE {s : ℕ} (hs : 2 ≤ s) : ¬ IsKnMinusE (cone s) := by
  rintro ⟨a, b, -, h⟩
  have key : ∀ i j : Fin s, s(some (true, i), some (false, j)) = s(a, b) := by
    intro i j
    by_contra hne
    have : (cone s).Adj (some (true, i)) (some (false, j)) := by
      rw [h, SimpleGraph.deleteEdges_adj]; exact ⟨by simp, by simpa using hne⟩
    simp at this
  have := (key ⟨0, by omega⟩ ⟨0, by omega⟩).trans (key ⟨1, by omega⟩ ⟨0, by omega⟩).symm
  simp at this

/-- **Main theorem**: the inequality fails, already for the bowtie `K₁ ∨ 2K₂`. -/
theorem not_jiaSongInequality : ¬ JiaSongInequality := by
  intro H
  have h := H _ (by simp) (cone 2) (cone_connected 2) (cone_ne_top (by norm_num))
    (cone_not_isKnMinusE le_rfl)
  rw [cone_value (by norm_num), card_cone_vertices] at h
  have := coneValue_lt_bound (le_refl 2)
  norm_num at h this
  linarith

theorem not_jiaSongConjecture : ¬ JiaSongConjecture := fun H =>
  not_jiaSongInequality fun V _ _ h G h1 h2 h3 => (H V h G h1 h2 h3).1

/-- Every `K₁ ∨ 2K_s` with `s ≥ 2` is a counterexample within the conjecture's hypotheses. -/
theorem cone_counterexample {s : ℕ} (hs : 2 ≤ s) :
    4 ≤ Fintype.card (Option (Bool × Fin s)) ∧ (cone s).Connected ∧ cone s ≠ ⊤ ∧
      ¬ IsKnMinusE (cone s) ∧
      remoteness (cone s) + secondEig (cone s) (by simp; omega) <
        bound (Fintype.card (Option (Bool × Fin s))) := by
  refine ⟨by simp; omega, cone_connected s, cone_ne_top (by omega), cone_not_isKnMinusE hs, ?_⟩
  rw [cone_value (by omega), card_cone_vertices]
  push_cast
  exact coneValue_lt_bound hs

/-- `ρ + ∂₂ → 5/6` along the family. -/
theorem tendsto_coneValue : Tendsto (fun s : ℕ => coneValue s) atTop (𝓝 (5 / 6)) := by
  have hz : Tendsto (fun s : ℕ => 5 / 6 - 1 / (s : ℝ)) atTop (𝓝 (5 / 6)) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hz tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with s hs
    have h0 : (0 : ℝ) < s := by exact_mod_cast hs
    have : √(9 * (s : ℝ) ^ 2 + 2 * s + 1) ≤ 3 * s + 1 / 3 + 1 / s := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have e : (3 * (s : ℝ) + 1 / 3 + 1 / s) ^ 2 =
          9 * s ^ 2 + 2 * s + 1 / 9 + 6 + 2 / 3 * (1 / s) + (1 / s) ^ 2 := by field_simp; ring
      rw [e]
      have : 0 < 1 / (s : ℝ) := by positivity
      nlinarith
    have hp : 0 < 1 / (s : ℝ) := by positivity
    unfold coneValue; linarith
  · exact Eventually.of_forall fun s => (coneValue_lt s).le

/-- `B(2s + 1) → 1`, so the deficit tends to `1/6`. -/
theorem tendsto_bound : Tendsto (fun s : ℕ => bound (2 * s + 1)) atTop (𝓝 1) := by
  have h1 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlo : Tendsto (fun s : ℕ => 1 - 1 / (s : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h1
  have hhi : Tendsto (fun s : ℕ => 1 + 1 / (s : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
  filter_upwards [eventually_ge_atTop 1] with s hs <;>
  have h0 : (0 : ℝ) < s := by exact_mod_cast hs
  · have h2 := sqrt_bound_lt h0
    have h4 : 2 / (s : ℝ) = 2 * (1 / s) := by ring
    have hp : 0 < 1 / (s : ℝ) := by positivity
    rw [bound_eq h0]; linarith
  · have h2 : 2 * (s : ℝ) ≤ √((2 * (s : ℝ) + 1 - 1) ^ 2 + 8) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have hp : 0 < 1 / (s : ℝ) := by positivity
    rw [bound_eq h0]; linarith

/-! ### The equality case -/

section Equality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `K_n - e`, which the conjecture excludes, attains the bound exactly. -/
theorem value_KnMinusE (hn : 4 ≤ Fintype.card V) {G : SimpleGraph V} (hG : IsKnMinusE G) :
    remoteness G + secondEig G (by omega) = bound (Fintype.card V) := by
  obtain ⟨a, b, hab, rfl⟩ := hG
  have hσ : Function.Involutive (Equiv.swap a b) := Equiv.swap_apply_self a b
  have hG : (⊤ : SimpleGraph V).deleteEdges {s(a, b)} = matchingDeleted _ hσ := by
    ext u v
    simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_singleton_iff,
      Sym2.eq_iff, matchingDeleted, Equiv.swap_apply_def]
    grind
  have ha : Equiv.swap a b a ≠ a := by simpa using hab.symm
  simp only [hG]
  rw [remoteness_matchingDeleted hσ (by omega) ha,
    secondEig_matchingDeleted_one hσ (by omega) ha (fun v h1 h2 => by
      rw [Equiv.swap_apply_left] at h2; exact Equiv.swap_apply_of_ne_of_ne h1 h2), bound]

/-- `ρ + ∂₂ = n / (n - 1)` for `K_n - me` with any `m ≥ 2`. -/
theorem value_matchingDeleted {σ : V → V} (hσ : Function.Involutive σ)
    (hn : 4 ≤ Fintype.card V) {a b : V} (ha : σ a ≠ a) (hb : σ b ≠ b) (hab : b ≠ a)
    (hab' : b ≠ σ a) :
    remoteness (matchingDeleted σ hσ) + secondEig (matchingDeleted σ hσ) (by omega) =
      Fintype.card V / ((Fintype.card V : ℝ) - 1) := by
  rw [remoteness_matchingDeleted hσ (by omega) ha,
    secondEig_matchingDeleted_two hσ (by omega) ha hb hab hab', add_zero]

theorem value_KnMinus2E (hn : 4 ≤ Fintype.card V) {G : SimpleGraph V} (hG : IsKnMinus2E G) :
    remoteness G + secondEig G (by omega) = Fintype.card V / ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨a, b, c, d, hnd, rfl⟩ := hG
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hnd
  let σ : V → V := fun v => if v = a then b else if v = b then a else if v = c then d
    else if v = d then c else v
  have hσ : Function.Involutive σ := fun v => by simp only [σ]; grind
  have hG : (⊤ : SimpleGraph V).deleteEdges {s(a, b), s(c, d)} = matchingDeleted σ hσ := by
    ext u v
    simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sym2.eq_iff, matchingDeleted, σ]
    grind
  simp only [hG]
  exact value_matchingDeleted hσ hn (a := a) (b := c) (by simp only [σ]; grind)
    (by simp only [σ]; grind) (Ne.symm hac) (by simp only [σ]; grind)

/-- The graph named as extremal, `K_n - 2e`, never attains the bound. -/
theorem bound_lt_KnMinus2E (hn : 4 ≤ Fintype.card V) {G : SimpleGraph V} (hG : IsKnMinus2E G) :
    bound (Fintype.card V) < remoteness G + secondEig G (by omega) := by
  rw [value_KnMinus2E hn hG, bound]
  have : (Fintype.card V : ℝ) - 1 < √(((Fintype.card V : ℝ) - 1) ^ 2 + 8) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  linarith

end Equality

end JiaSong

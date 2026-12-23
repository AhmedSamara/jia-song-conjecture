import JiaSong.Lemmas

/-! # Complete graphs with a matching deleted, `K_n - me` -/

open Matrix

namespace JiaSong

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complete graph with the edges `{v, σ v}` deleted. For an involution `σ` these edges form
a matching, with one edge for each pair of vertices swapped by `σ`. -/
def matchingDeleted (σ : V → V) (hσ : Function.Involutive σ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ σ u ≠ v
  symm := ⟨fun u v h => ⟨h.1.symm, fun h' => h.2 (by rw [← h', hσ])⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {σ : V → V} (hσ : Function.Involutive σ)

theorem matchingDeleted_dist (hn : 3 ≤ Fintype.card V) (u v : V) :
    ((matchingDeleted σ hσ).dist u v : ℝ) =
      1 - (if u = v then 1 else 0) + (if σ u = v then (if σ u = u then 0 else 1) else 0) := by
  classical
  have hc : ∀ u v, u ≠ v → ¬ (matchingDeleted σ hσ).Adj u v →
      ∃ w, (matchingDeleted σ hσ).Adj u w ∧ (matchingDeleted σ hσ).Adj w v := by
    intro u v huv hadj
    have hv : σ u = v := by by_contra h; exact hadj ⟨huv, h⟩
    obtain ⟨w, hw⟩ : ∃ w, w ∉ ({u, v} : Finset V) := by
      by_contra hall
      push Not at hall
      have := Finset.card_le_card (fun w _ => hall w : Finset.univ ⊆ ({u, v} : Finset V))
      have := Finset.card_le_two (a := u) (b := v)
      rw [Finset.card_univ] at *
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    refine ⟨w, ⟨Ne.symm hw.1, by rw [hv]; exact Ne.symm hw.2⟩, hw.2, fun h => hw.1 ?_⟩
    rw [← hσ w, h, ← hv, hσ]
  rw [dist_of_common hc]
  by_cases h1 : u = v
  · subst h1
    by_cases h2 : σ u = u <;> simp [h2]
  · by_cases h2 : σ u = v
    · subst h2
      simp [matchingDeleted, h1, Ne.symm h1]; norm_num
    · simp [matchingDeleted, h1, h2]

theorem matchingDeleted_mulVec (hn : 3 ≤ Fintype.card V) (y : V → ℝ) (u : V) :
    (distMatrix (matchingDeleted σ hσ) *ᵥ y) u =
      ∑ v, y v - y u + (if σ u = u then 0 else y (σ u)) := by
  simp only [mulVec, dotProduct, distMatrix, of_apply, matchingDeleted_dist hσ hn, add_mul,
    sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp

/-- `ρ(K_n - me) = n / (n - 1)` for `m ≥ 1`. -/
theorem remoteness_matchingDeleted (hn : 3 ≤ Fintype.card V) {a : V} (ha : σ a ≠ a) :
    remoteness (matchingDeleted σ hσ) = Fintype.card V / ((Fintype.card V : ℝ) - 1) := by
  have hn' : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hrow : ∀ v, ∑ u, ((matchingDeleted σ hσ).dist v u : ℝ) =
      Fintype.card V - 1 + (if σ v = v then 0 else 1) := by
    intro v
    have := matchingDeleted_mulVec hσ hn (fun _ => 1) v
    simpa [mulVec, dotProduct, distMatrix] using this
  unfold remoteness
  simp_rw [hrow]
  apply le_antisymm
  · have : Nonempty V := ⟨a⟩
    refine ciSup_le fun v => ?_
    gcongr
    · linarith
    · split_ifs <;> linarith
  · refine le_ciSup_of_le (Set.finite_range _).bddAbove a ?_
    simp [ha]

/-- The shape of eigenvectors of `D(K_n - me)` for eigenvalues above `-1`. -/
theorem matchingDeleted_eigenvector (hn : 3 ≤ Fintype.card V) {l : ℝ} (hl : -1 < l) {y : V → ℝ}
    (hy : distMatrix (matchingDeleted σ hσ) *ᵥ y = l • y) (v : V) :
    (if σ v = v then l + 1 else l) * y v = ∑ u, y u := by
  have h1 := congrFun hy v
  have h2 := congrFun hy (σ v)
  rw [matchingDeleted_mulVec hσ hn] at h1 h2
  simp only [Pi.smul_apply, smul_eq_mul, hσ v] at h1 h2
  by_cases hv : σ v = v
  · simp only [hv, ite_true] at h1 ⊢; linarith
  · simp only [hv, Ne.symm hv, ite_false] at h1 h2 ⊢
    have : (l + 2) * (y v - y (σ v)) = 0 := by linear_combination h2 - h1
    have := (mul_eq_zero.1 this).resolve_left (by linarith)
    linear_combination -h1 - this

theorem matchingDeleted_pos (hn : 3 ≤ Fintype.card V) {l : ℝ} (hl : 0 < l) {y : V → ℝ}
    (hy : distMatrix (matchingDeleted σ hσ) *ᵥ y = l • y) (v : V) :
    ∃ c : ℝ, 0 < c ∧ y v = c * ∑ u, y u := by
  have h := matchingDeleted_eigenvector hσ hn (by linarith) hy v
  have hp : 0 < (if σ v = v then l + 1 else l) := by split_ifs <;> linarith
  exact ⟨_, inv_pos.2 hp, by rw [← h, inv_mul_cancel_left₀ hp.ne']⟩

/-- `∂₂(K_n - me) = 0` for every `m ≥ 2`. -/
theorem secondEig_matchingDeleted_two (hn : 3 ≤ Fintype.card V) {a b : V} (ha : σ a ≠ a)
    (hb : σ b ≠ b) (hab : b ≠ a) (hab' : b ≠ σ a) (h : 1 < Fintype.card V) :
    secondEig (matchingDeleted σ hσ) h = 0 := by
  have h3 : σ b ≠ a := fun hh => hab' (by rw [← hh, hσ])
  have h4 : σ b ≠ σ a := fun hh => hab (hσ.injective hh)
  -- the eigenvector `1_{a, σ a} - 1_{b, σ b}`
  let x : V → ℝ := fun v => (if v = a then 1 else 0) + (if v = σ a then 1 else 0)
    - (if v = b then 1 else 0) - (if v = σ b then 1 else 0)
  have hinv : ∀ v, x (σ v) = x v := fun v => by
    have e : ∀ c, (σ v = c) = (v = σ c) := fun c => propext
      ⟨fun hh => by rw [← hh, hσ], fun hh => by rw [hh, hσ]⟩
    simp only [x, e, hσ a, hσ b]; ring
  have hfix : ∀ v, σ v = v → x v = 0 := fun v hv => by
    have e1 : v ≠ a := by rintro rfl; exact ha hv
    have e2 : v ≠ σ a := by rintro rfl; rw [hσ] at hv; exact ha hv.symm
    have e3 : v ≠ b := by rintro rfl; exact hb hv
    have e4 : v ≠ σ b := by rintro rfl; rw [hσ] at hv; exact hb hv.symm
    simp [x, e1, e2, e3, e4]
  have hsum : ∑ v, x v = 0 := by
    simp [x, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  refine secondEig_eq _ h le_rfl x ?_ ?_ ?_
  · intro h0
    have := congrFun h0 a
    simp [x, Ne.symm ha, Ne.symm hab, Ne.symm h3] at this
  · funext v
    rw [matchingDeleted_mulVec hσ hn, hsum]
    by_cases hv : σ v = v
    · simp [hv, hfix v hv]
    · simp [hv, hinv]
  · intro l l' y z hl hl' hy0 hz0 hy hz
    exact sum_mul_ne_zero (matchingDeleted_pos hσ hn hl hy) (matchingDeleted_pos hσ hn hl' hz)
      hy0 hz0

/-- `∂₂(K_n - e) = (n - 1 - √((n - 1)² + 8)) / 2`. -/
theorem secondEig_matchingDeleted_one (hn : 3 ≤ Fintype.card V) {a : V} (ha : σ a ≠ a)
    (hfix : ∀ v, v ≠ a → v ≠ σ a → σ v = v) (h : 1 < Fintype.card V) :
    secondEig (matchingDeleted σ hσ) h =
      ((Fintype.card V : ℝ) - 1 - √(((Fintype.card V : ℝ) - 1) ^ 2 + 8)) / 2 := by
  have hn' : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  set μ : ℝ := (n - 1 - √((n - 1) ^ 2 + 8)) / 2 with hμdef
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (n - 1) ^ 2 + 8 by positivity)
  have hq : μ ^ 2 = (n - 1) * μ + 2 := by rw [hμdef]; linear_combination hsq / 4
  have hneg : μ < 0 := by
    have : n - 1 < √((n - 1) ^ 2 + 8) := Real.lt_sqrt_of_sq_lt (by linarith)
    rw [hμdef]; linarith
  have hgt : -1 < μ := by
    have : √((n - 1) ^ 2 + 8) < n + 1 := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
    rw [hμdef]; linarith
  have hite : ∀ v (p q : ℝ), (if σ v = v then p else q) =
      p + (if v = a then q - p else 0) + (if v = σ a then q - p else 0) := by
    intro v p q
    by_cases h1 : v = a
    · subst h1; simp [ha, Ne.symm ha]
    · by_cases h2 : v = σ a
      · subst h2; simp [hσ a, ha, Ne.symm ha]
      · simp [h1, h2, hfix v h1 h2]
  have hpos : ∀ (l : ℝ) (y : V → ℝ), μ < l → y ≠ 0 →
      distMatrix (matchingDeleted σ hσ) *ᵥ y = l • y → 0 < l := by
    intro l y hl hy0 hy
    have hev := matchingDeleted_eigenvector hσ hn (hgt.trans hl) hy
    set S := ∑ u, y u with hS
    have hfull : ∀ v, l * (l + 1) * y v =
        l * S + (if v = a then S else 0) + (if v = σ a then S else 0) := by
      intro v
      have h1 := hev v
      have h2 := hite v (l * S) ((l + 1) * S)
      have e : (l + 1) * S - l * S = S := by ring
      rw [e] at h2
      rw [← h2]
      by_cases hv : σ v = v
      · simp only [hv, ite_true] at h1 ⊢; linear_combination l * h1
      · simp only [hv, ite_false] at h1 ⊢; linear_combination (l + 1) * h1
    have hS2 : l * (l + 1) * S = l * S * n + 2 * S := by
      conv_lhs => rw [hS, Finset.mul_sum]
      simp_rw [hfull]
      simp [Finset.sum_add_distrib, hndef]; ring
    have hS0 : S ≠ 0 := by
      intro hzero
      apply hy0
      by_cases hl0 : l = 0
      · -- then `y` is supported on `{a, σ a}` with equal values and zero sum
        subst hl0
        have hu : ∀ v, σ v = v → y v = 0 := fun v hv => by
          have := hev v; simpa [hv, hzero] using this
        have hswap : y (σ a) = y a := by
          have := congrFun hy a
          rw [matchingDeleted_mulVec hσ hn, ← hS, hzero] at this
          simp [ha] at this; linarith
        have hval : ∀ v, y v = (if v = a then y a else 0) + (if v = σ a then y a else 0) := by
          intro v
          by_cases h1 : v = a
          · subst h1; simp [Ne.symm ha]
          · by_cases h2 : v = σ a
            · subst h2; simp [ha, hswap]
            · simp [h1, h2, hu v (hfix v h1 h2)]
        have : S = 2 * y a := by
          rw [hS, Finset.sum_congr rfl fun v _ => hval v]
          simp [Finset.sum_add_distrib]; ring
        have hya : y a = 0 := by linarith
        funext v; rw [hval v, hya]; simp
      · funext v
        have := hfull v
        rw [hzero] at this
        have hne : l * (l + 1) ≠ 0 := mul_ne_zero hl0 (by linarith)
        simpa [hl0, show l + 1 ≠ 0 by linarith] using this
    refine root_pos (μ := μ) (p := n - 1) (r := 2) ?_ hq two_pos hl
    apply mul_right_cancel₀ hS0
    linear_combination hS2
  have hxsum : ∑ v, (if σ v = v then μ else μ + 1) = n * μ + 2 := by
    simp_rw [hite]
    simp [Finset.sum_add_distrib, hndef]; ring
  refine secondEig_eq _ h hneg.le (fun v => if σ v = v then μ else μ + 1) ?_ ?_ ?_
  · intro h0
    have := congrFun h0 a
    simp only [ha, ite_false, Pi.zero_apply] at this
    linarith
  · funext v
    rw [matchingDeleted_mulVec hσ hn, hxsum]
    by_cases hv : σ v = v
    · simp only [hv, ite_true, Pi.smul_apply, smul_eq_mul]; linear_combination -hq
    · simp only [hv, Ne.symm hv, hσ v, ite_false, Pi.smul_apply, smul_eq_mul]
      linear_combination -hq
  · intro l l' y z hl hl' hy0 hz0 hy hz
    exact sum_mul_ne_zero (matchingDeleted_pos hσ hn (hpos l y hl hy0 hy) hy)
      (matchingDeleted_pos hσ hn (hpos l' z hl' hz0 hz) hz) hy0 hz0

end JiaSong

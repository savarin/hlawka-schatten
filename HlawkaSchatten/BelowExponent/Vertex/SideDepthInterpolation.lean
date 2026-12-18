/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import HlawkaSchatten.BelowExponent.VertexRegion

/-!
# Interpolating the side witnesses in depth

At a fixed direction `e`, the normalized side test at depth `h` asks
`|∑ z + 2 h L|^q ≤ ∑ d_j |z_j|^q + q L ∑ W_j J(z_j)` for every row `z`, where `L` does not
depend on `h`. The left side is convex in `h` and the right side is affine in `(d, W)`. So the
tests at `h = 0` and `h = T` give the test at every `η ∈ [0, T]` with the interpolated
coefficient and weight rows. With `R = (W - η d) / (1 + 2 η)` these rows feed
`rowAt_of_normalized` directly; no concavity along the radical curve is used.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.mathlibStandardSet false

@[expose] public section

namespace HlawkaSchatten.BelowExponent.Vertex

noncomputable section

private theorem abs_rpow_lerp_le' {q u : ℝ} (hq : 1 ≤ q) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (a b : ℝ) : |(1 - u) * a + u * b| ^ q ≤ (1 - u) * |a| ^ q + u * |b| ^ q := by
  have hu : 0 ≤ 1 - u := sub_nonneg.mpr hu₁
  have hAbs : |(1 - u) * a + u * b| ≤ (1 - u) * |a| + u * |b| := by
    simpa only [abs_mul, abs_of_nonneg hu, abs_of_nonneg hu₀] using
      (abs_add_le ((1 - u) * a) (u * b))
  refine (Real.rpow_le_rpow (abs_nonneg _) hAbs (zero_le_one.trans hq)).trans ?_
  simpa only [smul_eq_mul] using (convexOn_rpow hq).2
    (Set.mem_Ici.mpr (abs_nonneg a)) (Set.mem_Ici.mpr (abs_nonneg b)) hu hu₀ (sub_add_cancel 1 u)

/-- The normalized side test at depth `h` with explicit coefficient and weight rows. -/
def DepthRowTest (q h : ℝ) (e d W : Row) : Prop :=
  ∀ z : Row, |argument h e z| ^ q ≤
    (∑ j, d j * |z j| ^ q) + q * linearRow e z * ∑ j, W j * signedPower q (z j)

theorem depthRowTest_of_gap {q a b h : ℝ} (hg : ∀ z, 0 ≤ parameterGap q z a b h) :
    DepthRowTest q h (parameterDirection a b) (parameterD a b h) (parameterWeight a b h) := by
  intro z
  exact sub_nonneg.mp (hg z)

theorem argument_lerp (e z : Row) {T η : ℝ} (hT : T ≠ 0) :
    argument η e z = (1 - η / T) * argument 0 e z + η / T * argument T e z := by
  unfold argument
  field_simp
  ring

/-- The two endpoint tests give the test at every intermediate depth. -/
theorem depthRowTest_lerp {q T η : ℝ} {e d₀ d₁ W₀ W₁ : Row} (hq : 1 ≤ q) (hT : 0 < T)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ T)
    (h₀ : DepthRowTest q 0 e d₀ W₀) (h₁ : DepthRowTest q T e d₁ W₁) :
    DepthRowTest q η e (rowLerp (η / T) d₀ d₁) (rowLerp (η / T) W₀ W₁) := by
  intro z
  have hu₀ : 0 ≤ η / T := div_nonneg hη₀ hT.le
  have hu₁ : η / T ≤ 1 := (div_le_one hT).2 hη₁
  rw [argument_lerp e z hT.ne']
  refine (abs_rpow_lerp_le' hq hu₀ hu₁ _ _).trans ?_
  have ha := mul_le_mul_of_nonneg_left (h₀ z) (sub_nonneg.2 hu₁)
  have hb := mul_le_mul_of_nonneg_left (h₁ z) hu₀
  have key : (∑ j, rowLerp (η / T) d₀ d₁ j * |z j| ^ q) +
      q * linearRow e z * ∑ j, rowLerp (η / T) W₀ W₁ j * signedPower q (z j) =
      (1 - η / T) * ((∑ j, d₀ j * |z j| ^ q) +
        q * linearRow e z * ∑ j, W₀ j * signedPower q (z j)) +
      η / T * ((∑ j, d₁ j * |z j| ^ q) +
        q * linearRow e z * ∑ j, W₁ j * signedPower q (z j)) := by
    simp only [rowLerp, Fin.sum_univ_three]
    ring
  rw [key]
  linarith only [ha, hb]

/-- A unit row at depth zero bounds each coefficient from below. -/
theorem unit_row_bound {q : ℝ} {e d W : Row} (hq : 1 < q) (h : DepthRowTest q 0 e d W)
    (j : Fin 3) : 1 ≤ d j + q * (1 - e j) * W j := by
  have hq0 : q ≠ 0 := by linarith only [hq]
  have hq1 : q - 1 ≠ 0 := by linarith only [hq]
  fin_cases j
  · have hz := h ![1, 0, 0]
    simp [argument, linearRow, signedPower, Fin.sum_univ_three, Real.zero_rpow hq0,
      Real.zero_rpow hq1] at hz
    simpa using hz
  · have hz := h ![0, 1, 0]
    simp [argument, linearRow, signedPower, Fin.sum_univ_three, Real.zero_rpow hq0,
      Real.zero_rpow hq1] at hz
    simpa using hz
  · have hz := h ![0, 0, 1]
    simp [argument, linearRow, signedPower, Fin.sum_univ_three, Real.zero_rpow hq0,
      Real.zero_rpow hq1] at hz
    simpa using hz

/-- The side directions: every entry is nonnegative and `4/25 ≤ σ ≤ 1 - e_j`. -/
theorem side_sigma_bounds {a b : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1/40) (hb : b ≤ 1-a-b)
    (hab : 1/5 ≤ a+b) (j : Fin 3) :
    0 ≤ parameterDirection a b j ∧ 4/25 ≤ sigmaTwo (parameterDirection a b) ∧
      sigmaTwo (parameterDirection a b) ≤ 1 - parameterDirection a b j := by
  have hb₀ : 0 ≤ b := by linarith only [ha₁, hab]
  have hc₀ : 0 ≤ 1-a-b := by linarith only [hb, hb₀]
  have hc₁ : 1-a-b ≤ 4/5 := by linarith only [hab]
  have hc₂ : 1/5 ≤ 1-a-b := by linarith only [ha₁, hb]
  have hσ : 4/25 ≤ a*b + a*(1-a-b) + b*(1-a-b) := by
    nlinarith [mul_nonneg ha hb₀, mul_nonneg (sub_nonneg.2 hc₁) (sub_nonneg.2 hc₂)]
  simp only [sigmaTwo, parameterDirection]
  fin_cases j
  · refine ⟨by simpa using ha, by simpa using hσ, ?_⟩
    simp
    nlinarith [sq_nonneg (1-a), sq_nonneg (b-(1-a-b))]
  · refine ⟨by simpa using hb₀, by simpa using hσ, ?_⟩
    simp
    nlinarith [sq_nonneg (1-b), sq_nonneg (a-(1-a-b))]
  · refine ⟨by simpa using hc₀, by simpa using hσ, ?_⟩
    simp
    nlinarith [sq_nonneg (a+b), sq_nonneg (a-b)]

/-- At depth zero each side weight lies in `[1, 21/10]`. -/
theorem side_weight_zero_bounds {a b : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1/40) (hb : b ≤ 1-a-b)
    (hab : 1/5 ≤ a+b) (j : Fin 3) :
    1 ≤ parameterWeight a b 0 j ∧ parameterWeight a b 0 j ≤ 21/10 := by
  obtain ⟨he₀, hσ₀, hσ₁⟩ := side_sigma_bounds ha ha₁ hb hab j
  set e := parameterDirection a b
  set σ := sigmaTwo e
  have hW : parameterWeight a b 0 j = radical 0 e j := by
    simp [parameterWeight, rowWeight, e]
  have hσpos : 0 < σ := by linarith only [hσ₀]
  have hrad : radicand 0 e j = (1 - e j) ^ 2 / σ ^ 2 := by
    simp [radicand, σ]
  have hlo : 1 ≤ radicand 0 e j := by
    rw [hrad, one_le_div (by positivity)]
    exact pow_le_pow_left₀ hσpos.le hσ₁ 2
  have hhi : radicand 0 e j ≤ 625/16 := by
    rw [hrad, div_le_iff₀ (by positivity)]
    have h1 : (1 - e j) ^ 2 ≤ 1 := by nlinarith only [he₀, hσ₁, hσpos]
    nlinarith only [h1, hσ₀, hσpos]
  have h5 := radical_fifth (le_trans zero_le_one hlo)
  have hR : 0 ≤ radical 0 e j := Real.rpow_nonneg (le_trans zero_le_one hlo) _
  rw [hW]
  constructor
  · by_contra hc
    rw [not_le] at hc
    have := pow_lt_one₀ hR hc (by norm_num : (5:ℕ) ≠ 0)
    linarith only [this, h5, hlo]
  · by_contra hc
    rw [not_le] at hc
    have := pow_lt_pow_left₀ hc (by norm_num) (by norm_num : (5:ℕ) ≠ 0)
    norm_num at this
    linarith only [this, h5, hhi]

theorem parameterD_sum {a b h : ℝ} (hh : 0 ≤ h) : ∑ j, parameterD a b h j = 1 := by
  have he : ∑ j, parameterDirection a b j = 1 := by
    simp [parameterDirection, Fin.sum_univ_three]
  have hε : h / (1 + 2 * h) * (1 + 2 * h) = h := div_mul_cancel₀ _ (by positivity)
  exact coefficient_sum he (beta_sum hh hε _) _

/-- The side region from checked coefficient signs and row tests at depths `0` and `1/6`. -/
theorem rowAt_of_depth_ends {q : ℝ} {t : Profile} (hq : 1 < q) (hq₁ : q ≤ 8/5)
    (ht : OrderedInterior t) (hmin : minDirection t ≤ 1/40) (hmax : maxDirection t ≤ 4/5)
    (hdepth : vertexDepth t ≤ 1/8)
    (ends : ∀ a b h : ℝ, 0 ≤ a → a ≤ 1/40 → b ≤ 1-a-b → 1/5 ≤ a+b → (h = 0 ∨ h = 1/6) →
      (∀ j, 0 ≤ parameterWeight a b h j) ∧ ∀ z, 0 ≤ parameterGap q z a b h) :
    RowAt q t := by
  let a := directions t 0
  let b := directions t 1
  have hden : 0 < 1-2*vertexDepth t := by linarith only [hdepth]
  let η := vertexDepth t/(1-2*vertexDepth t)
  have hηpos : 0 < η := div_pos ht.depth_pos hden
  have hη₁ : η ≤ 1/6 := (div_le_iff₀ hden).2 (by linarith only [hdepth])
  have hdep : η*(1-2*vertexDepth t) = vertexDepth t := div_mul_cancel₀ _ hden.ne'
  -- the side constraints on the direction
  have ha : 0 ≤ a := (directions_mem_unit ht 0).1
  have h₁ : directions t 1 ≤ directions t 2 :=
    div_le_div_of_nonneg_right ht.second_ge ht.depth_pos.le
  have hs : directions t 0+directions t 1+directions t 2 = 1 := by
    simpa only [Fin.sum_univ_three] using directions_sum ht
  change directions t 0 ≤ 1/40 at hmin
  change directions t 2 ≤ 4/5 at hmax
  have hb : b ≤ 1-a-b := by dsimp [a, b]; linarith only [h₁, hs]
  have hab : 1/5 ≤ a+b := by dsimp [a, b]; linarith only [hmax, hs]
  have he : parameterDirection a b = directions t := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · change 1-directions t 0-directions t 1 = directions t 2
      linarith only [hs]
  -- the two endpoints
  obtain ⟨hW₀, hg₀⟩ := ends a b 0 ha hmin hb hab (Or.inl rfl)
  obtain ⟨hW₁, hg₁⟩ := ends a b (1/6) ha hmin hb hab (Or.inr rfl)
  let T : ℝ := 1/6
  have hT : (0:ℝ) < T := by norm_num
  have t₀ : DepthRowTest q 0 (parameterDirection a b) (parameterD a b 0)
      (parameterWeight a b 0) := depthRowTest_of_gap hg₀
  have t₁ : DepthRowTest q T (parameterDirection a b) (parameterD a b T)
      (parameterWeight a b T) := depthRowTest_of_gap hg₁
  let u := η / T
  have hu₀ : 0 ≤ u := div_nonneg hηpos.le hT.le
  have hu₁ : u ≤ 1 := (div_le_one hT).2 hη₁
  let d := rowLerp u (parameterD a b 0) (parameterD a b T)
  let W := rowLerp u (parameterWeight a b 0) (parameterWeight a b T)
  let R : Row := fun j => (W j - η * d j) / (1 + 2 * η)
  have hpos : 0 < 1 + 2 * η := by positivity
  -- the coefficient bounds at depth zero
  have hd₀lo (j : Fin 3) : -(59/25) ≤ parameterD a b 0 j := by
    have hu := unit_row_bound hq t₀ j
    obtain ⟨hej, -, hσ⟩ := side_sigma_bounds ha hmin hb hab j
    obtain ⟨hw₀, hw₁⟩ := side_weight_zero_bounds ha hmin hb hab j
    have hA₀ : 0 ≤ 1 - parameterDirection a b j := by
      have := side_sigma_bounds ha hmin hb hab j
      linarith only [this.2.1, this.2.2]
    have hA₁ : 1 - parameterDirection a b j ≤ 1 := by linarith only [hej]
    have hprod : q * (1 - parameterDirection a b j) * parameterWeight a b 0 j ≤
        8/5 * 1 * (21/10) := by
      apply mul_le_mul (mul_le_mul hq₁ hA₁ hA₀ (by norm_num)) hw₁ (by linarith only [hw₀])
      norm_num
    linarith only [hu, hprod]
  have hd₀hi (j : Fin 3) : parameterD a b 0 j ≤ 143/25 := by
    have hsum := parameterD_sum (a := a) (b := b) (le_refl (0:ℝ))
    rw [Fin.sum_univ_three] at hsum
    have h0 := hd₀lo 0
    have h1 := hd₀lo 1
    have h2 := hd₀lo 2
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      linarith only [hsum, h0, h1, h2]
  -- signs of the new radical row
  have hR (j : Fin 3) : 0 ≤ R j := by
    apply div_nonneg _ hpos.le
    have hmix : W j - η * d j = (1 - u) * (parameterWeight a b 0 j - η * parameterD a b 0 j) +
        u * ((1 - u) * parameterWeight a b T j +
          u * (parameterWeight a b T j - T * parameterD a b T j)) := by
      have hη : η = u * T := (div_mul_cancel₀ η hT.ne').symm
      simp only [W, d, rowLerp]
      rw [hη]
      ring
    rw [hmix]
    have hz : 0 ≤ parameterWeight a b 0 j - η * parameterD a b 0 j := by
      obtain ⟨hw₀, -⟩ := side_weight_zero_bounds ha hmin hb hab j
      rcases le_total (parameterD a b 0 j) 0 with hneg | hnn
      · nlinarith only [hneg, hηpos, hw₀]
      · have := mul_le_mul hη₁ (hd₀hi j) hnn (by norm_num)
        linarith only [this, hw₀]
    have hT' : 0 ≤ parameterWeight a b T j - T * parameterD a b T j := by
      have hrad : 0 ≤ radical (T / (1 + 2 * T)) (parameterDirection a b) j := by
        apply Real.rpow_nonneg
        obtain ⟨hej, -, hσ⟩ := side_sigma_bounds ha hmin hb hab j
        have hσ₀ := (side_sigma_bounds ha hmin hb hab j).2.1
        have hej₁ : parameterDirection a b j ≤ 1 := by linarith only [hσ, hσ₀]
        have hc : 0 ≤ 1 - T / (1 + 2 * T) * parameterDirection a b j := by
          have : T / (1 + 2 * T) = 1/8 := by norm_num [T]
          rw [this]
          linarith only [hej₁]
        exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hc 3)) (sq_nonneg _)
      have : parameterWeight a b T j - T * parameterD a b T j =
          (1 + 2 * T) * radical (T / (1 + 2 * T)) (parameterDirection a b) j := by
        simp only [parameterWeight, rowWeight]
        ring
      rw [this]
      exact mul_nonneg (by norm_num [T]) hrad
    have hWT := hW₁ j
    have h1u : 0 ≤ 1 - u := sub_nonneg.2 hu₁
    have hin : 0 ≤ (1 - u) * parameterWeight a b T j +
        u * (parameterWeight a b T j - T * parameterD a b T j) :=
      add_nonneg (mul_nonneg h1u hWT) (mul_nonneg hu₀ hT')
    exact add_nonneg (mul_nonneg h1u hz) (mul_nonneg hu₀ hin)
  have hrw : ∀ j, rowWeight η R d j = W j := by
    intro j
    simp only [rowWeight, R]
    have := hpos.ne'
    field_simp
    ring
  have hG (j : Fin 3) : 0 ≤ rowWeight η R d j := by
    rw [hrw]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hu₁) (hW₀ j)) (mul_nonneg hu₀ (hW₁ j))
  have hd : ∑ j, d j = 1 := by
    have s0 := parameterD_sum (a := a) (b := b) (le_refl (0:ℝ))
    have s1 := parameterD_sum (a := a) (b := b) hT.le
    simp only [d, rowLerp, Fin.sum_univ_three] at s0 s1 ⊢
    linear_combination (1 - u) * s0 + u * s1
  have hsum : 0 ≤ ∑ j, R j := Finset.sum_nonneg fun i _ => hR i
  have hn : 0 < η + (1 + 2 * η) * ∑ j, R j := by positivity
  have hesum : ∑ j, parameterDirection a b j = 1 := by rw [he]; exact directions_sum ht
  have hcoeff : ∀ z : Row, |argument η (parameterDirection a b) z| ^ q ≤
      feature q η (parameterDirection a b) R d z := by
    intro z
    have hl := depthRowTest_lerp hq.le hT hηpos.le hη₁ t₀ t₁ z
    unfold feature
    simp only [hrw]
    exact hl
  have hrow := rowAt_of_normalized hq hesum hηpos.le (inv_pos.mpr hn) hdep hR hd hG
    (inv_mul_cancel₀ hn.ne') hcoeff
  rw [he, profile_directions ht] at hrow
  exact hrow

end

end HlawkaSchatten.BelowExponent.Vertex

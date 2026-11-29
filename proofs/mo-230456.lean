import OMAStatements.S_mo_230456
import Mathlib

/-!
Exponential tail of the stochastic covering number of the unit cube.

Cover the cube by finitely many open balls of radius r/2 centred at points of the cube
(compactness). Each such ball meets the open cube, so it has positive mass under the uniform law.
If every one of these balls contains one of the first t points, then every point of the cube is
within r of one of them, so the first t closed balls of radius r cover the cube. Hence the event
N > t is contained in the union, over the finitely many balls, of the event that the first t
points all miss that ball; by independence each has probability (1 - q)^t ≤ exp(-q t).
-/

open MeasureTheory ProbabilityTheory OMA.S_mo_230456

namespace MO230456

/-- The open unit cube. -/
def ocube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}

lemma cube_eq (d : ℕ) :
    cube d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
  ext x
  simp [cube]

lemma ocube_eq (d : ℕ) :
    ocube d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
  ext x
  simp [ocube]

lemma isClosed_cube (d : ℕ) : IsClosed (cube d) := by
  rw [cube_eq]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)

lemma isOpen_ocube (d : ℕ) : IsOpen (ocube d) := by
  rw [ocube_eq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)

lemma ocube_subset (d : ℕ) : ocube d ⊆ cube d :=
  fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩

lemma norm_le_of_mem_cube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cube d) :
    ‖x‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  have h : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have h := hx i
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [h.1, h.2]
  simpa using h

lemma isCompact_cube (d : ℕ) : IsCompact (cube d) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_cube d)
    ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := Real.sqrt d)).subset fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact norm_le_of_mem_cube hx)

/-- Every point of the cube is close to a point of the open cube. -/
lemma exists_near {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ cube d) : ∃ y ∈ ocube d, dist y x < ρ := by
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hc : ∃ c : EuclideanSpace ℝ (Fin d), ∀ i, c i = 1 / 2 :=
    ⟨WithLp.toLp 2 (fun _ => (1 / 2 : ℝ)), fun i => rfl⟩
  obtain ⟨c, hci⟩ := hc
  have hcc : c ∈ cube d := fun i => by
    rw [hci i]
    constructor <;> norm_num
  have hden : 0 < 4 * (Real.sqrt d + 1) := by positivity
  have hε0 : 0 < ρ / (4 * (Real.sqrt d + 1)) := div_pos hρ hden
  have hε1 : ρ / (4 * (Real.sqrt d + 1)) < 1 := by
    rw [div_lt_one hden]
    linarith
  have hεeq : ρ / (4 * (Real.sqrt d + 1)) * (4 * (Real.sqrt d + 1)) = ρ :=
    div_mul_cancel₀ ρ hden.ne'
  generalize ρ / (4 * (Real.sqrt d + 1)) = ε at hε0 hε1 hεeq
  refine ⟨x + ε • (c - x), fun i => ?_, ?_⟩
  · have h := hx i
    have hval : (x + ε • (c - x)) i = x i + ε * (1 / 2 - x i) := by
      simp [hci i]
    rw [hval]
    have h1 : 0 ≤ (1 - ε) * x i := mul_nonneg (by linarith) h.1
    have h2 : 0 ≤ (1 - ε) * (1 - x i) := mul_nonneg (by linarith) (by linarith [h.2])
    constructor <;> nlinarith
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε0.le]
    have h1 : ‖c - x‖ ≤ 2 * Real.sqrt d := by
      calc ‖c - x‖ ≤ ‖c‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ Real.sqrt d + Real.sqrt d :=
          add_le_add (norm_le_of_mem_cube hcc) (norm_le_of_mem_cube hx)
        _ = 2 * Real.sqrt d := by ring
    have h2 : ε * ‖c - x‖ ≤ ε * (2 * Real.sqrt d) := mul_le_mul_of_nonneg_left h1 hε0.le
    nlinarith

lemma volume_cube_ne_top (d : ℕ) : volume (cube d) ≠ ⊤ :=
  (isCompact_cube d).measure_lt_top.ne

/-- The uniform law on the cube gives mass at most one to every set. -/
lemma law_le_one (d : ℕ) (B : Set (EuclideanSpace ℝ (Fin d))) :
    (cond volume (cube d)) B ≤ 1 := by
  rw [cond_apply (isClosed_cube d).measurableSet]
  by_cases h0 : volume (cube d) = 0
  · have : volume (cube d ∩ B) = 0 := measure_mono_null Set.inter_subset_left h0
    rw [this, mul_zero]
    exact zero_le_one
  · calc (volume (cube d))⁻¹ * volume (cube d ∩ B)
        ≤ (volume (cube d))⁻¹ * volume (cube d) :=
          mul_le_mul' le_rfl (measure_mono Set.inter_subset_left)
      _ = 1 := ENNReal.inv_mul_cancel h0 (volume_cube_ne_top d)

/-- A ball centred at a point of the cube has positive mass under the uniform law. -/
lemma law_ball_pos {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ cube d) : 0 < (cond volume (cube d)) (Metric.ball y ρ) := by
  rw [cond_apply (isClosed_cube d).measurableSet]
  obtain ⟨z, hz, hzy⟩ := exists_near hρ hρ1 hy
  have hsub : ocube d ∩ Metric.ball y ρ ⊆ cube d ∩ Metric.ball y ρ :=
    Set.inter_subset_inter_left _ (ocube_subset d)
  have hpos : 0 < volume (ocube d ∩ Metric.ball y ρ) :=
    ((isOpen_ocube d).inter Metric.isOpen_ball).measure_pos volume
      ⟨z, hz, Metric.mem_ball.mpr hzy⟩
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (volume_cube_ne_top d))
    (hpos.trans_le (measure_mono hsub)).ne'

end MO230456

open MO230456 in
theorem OMA.solution : type_of% @OMA.S_mo_230456.main := by
  classical
  intro d r _hd hr hr1
  have hr2 : 0 < r / 2 := half_pos hr
  have hr21 : r / 2 < 1 := by linarith
  obtain ⟨T0, hT0, hfin, hcov⟩ := finite_cover_balls_of_compact (isCompact_cube d) hr2
  have hq0 : ∀ y ∈ hfin.toFinset,
      0 < ((cond volume (cube d)) (Metric.ball y (r / 2))).toReal := fun y hy =>
    ENNReal.toReal_pos (law_ball_pos hr2 hr21 (hT0 (hfin.mem_toFinset.mp hy))).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (law_le_one d _))
  have hq1 : ∀ y : EuclideanSpace ℝ (Fin d),
      ((cond volume (cube d)) (Metric.ball y (r / 2))).toReal ≤ 1 := fun y => by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top (law_le_one d (Metric.ball y (r / 2)))
    simpa using h
  have hγle : ∀ y ∈ hfin.toFinset,
      ∏ z ∈ hfin.toFinset, ((cond volume (cube d)) (Metric.ball z (r / 2))).toReal
        ≤ ((cond volume (cube d)) (Metric.ball y (r / 2))).toReal := by
    intro y hy
    rw [← Finset.mul_prod_erase hfin.toFinset _ hy]
    have h1 : ∏ z ∈ hfin.toFinset.erase y,
        ((cond volume (cube d)) (Metric.ball z (r / 2))).toReal ≤ 1 :=
      Finset.prod_le_one (fun z _ => ENNReal.toReal_nonneg) (fun z _ => hq1 z)
    have h2 := mul_le_mul_of_nonneg_left h1
      (ENNReal.toReal_nonneg (a := (cond volume (cube d)) (Metric.ball y (r / 2))))
    linarith
  refine ⟨(hfin.toFinset.card : ℝ) + 1,
    ∏ z ∈ hfin.toFinset, ((cond volume (cube d)) (Metric.ball z (r / 2))).toReal,
    by positivity, Finset.prod_pos hq0, ?_⟩
  intro Ω _ P _ X hind hlaw t
  have hprob : IsProbabilityMeasure (cond volume (cube d)) := by
    rw [← (hlaw 0).map_eq]
    exact Measure.isProbabilityMeasure_map (hlaw 0).aemeasurable
  -- the event is contained in a finite union of events: all of the first t points miss a ball
  have hS : {ω | (t : ℕ∞) < coveringNumber d r X ω} ⊆
      ⋃ y ∈ hfin.toFinset, ⋂ i ∈ Finset.range t, (X i) ⁻¹' (Metric.ball y (r / 2))ᶜ := by
    intro ω hω
    by_contra hno
    have h2 : ∀ y ∈ hfin.toFinset, ∃ i ∈ Finset.range t, X i ω ∈ Metric.ball y (r / 2) := by
      intro y hy
      by_contra h3
      apply hno
      refine Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩
      refine Set.mem_iInter₂.mpr fun i hi => ?_
      intro h4
      exact h3 ⟨i, hi, h4⟩
    have hc : cube d ⊆ ⋃ i ∈ Finset.range t, Metric.closedBall (X i ω) r := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
      obtain ⟨i, hi, hXi⟩ := h2 y (hfin.mem_toFinset.mpr hy)
      refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
      rw [Metric.mem_closedBall]
      rw [Metric.mem_ball] at hxy hXi
      have h5 := dist_triangle x y (X i ω)
      rw [dist_comm y (X i ω)] at h5
      linarith
    have hle : coveringNumber d r X ω ≤ t := by
      unfold coveringNumber
      exact iInf₂_le t hc
    exact absurd hω (not_lt.mpr hle)
  -- independence
  have hinter : ∀ y : EuclideanSpace ℝ (Fin d),
      P (⋂ i ∈ Finset.range t, (X i) ⁻¹' (Metric.ball y (r / 2))ᶜ) =
        (1 - (cond volume (cube d)) (Metric.ball y (r / 2))) ^ t := by
    intro y
    rw [hind.meas_biInter (S := Finset.range t)
      (s := fun i => (X i) ⁻¹' (Metric.ball y (r / 2))ᶜ)
      (fun i _ => ⟨(Metric.ball y (r / 2))ᶜ, Metric.isOpen_ball.measurableSet.compl, rfl⟩)]
    have h1 : ∀ i ∈ Finset.range t, P ((X i) ⁻¹' (Metric.ball y (r / 2))ᶜ) =
        1 - (cond volume (cube d)) (Metric.ball y (r / 2)) := by
      intro i _
      rw [← Measure.map_apply_of_aemeasurable (hlaw i).aemeasurable
        Metric.isOpen_ball.measurableSet.compl, (hlaw i).map_eq]
      exact prob_compl_eq_one_sub Metric.isOpen_ball.measurableSet
    rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_range]
  have hE : P {ω | (t : ℕ∞) < coveringNumber d r X ω} ≤
      ∑ y ∈ hfin.toFinset, (1 - (cond volume (cube d)) (Metric.ball y (r / 2))) ^ t := by
    calc P {ω | (t : ℕ∞) < coveringNumber d r X ω}
        ≤ P (⋃ y ∈ hfin.toFinset,
            ⋂ i ∈ Finset.range t, (X i) ⁻¹' (Metric.ball y (r / 2))ᶜ) := measure_mono hS
      _ ≤ ∑ y ∈ hfin.toFinset,
            P (⋂ i ∈ Finset.range t, (X i) ⁻¹' (Metric.ball y (r / 2))ᶜ) :=
          measure_biUnion_finset_le _ _
      _ = ∑ y ∈ hfin.toFinset, (1 - (cond volume (cube d)) (Metric.ball y (r / 2))) ^ t :=
          Finset.sum_congr rfl fun y _ => hinter y
  have hne : ∀ y ∈ hfin.toFinset,
      (1 - (cond volume (cube d)) (Metric.ball y (r / 2))) ^ t ≠ ⊤ := fun y _ =>
    ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  have hR : P.real {ω | (t : ℕ∞) < coveringNumber d r X ω} ≤
      ∑ y ∈ hfin.toFinset,
        (1 - ((cond volume (cube d)) (Metric.ball y (r / 2))).toReal) ^ t := by
    rw [measureReal_def]
    calc (P {ω | (t : ℕ∞) < coveringNumber d r X ω}).toReal
        ≤ (∑ y ∈ hfin.toFinset,
            (1 - (cond volume (cube d)) (Metric.ball y (r / 2))) ^ t).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) hE
      _ = ∑ y ∈ hfin.toFinset,
            ((1 - (cond volume (cube d)) (Metric.ball y (r / 2))) ^ t).toReal :=
          ENNReal.toReal_sum hne
      _ = ∑ y ∈ hfin.toFinset,
            (1 - ((cond volume (cube d)) (Metric.ball y (r / 2))).toReal) ^ t :=
          Finset.sum_congr rfl fun y _ => by
            rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le (law_le_one d _) ENNReal.one_ne_top,
              ENNReal.toReal_one]
  have hterm : ∀ y ∈ hfin.toFinset,
      (1 - ((cond volume (cube d)) (Metric.ball y (r / 2))).toReal) ^ t ≤
        Real.exp (-(∏ z ∈ hfin.toFinset,
          ((cond volume (cube d)) (Metric.ball z (r / 2))).toReal) * t) := by
    intro y hy
    have hle := hγle y hy
    have hq := hq1 y
    generalize ((cond volume (cube d)) (Metric.ball y (r / 2))).toReal = q at hle hq
    generalize ∏ z ∈ hfin.toFinset,
      ((cond volume (cube d)) (Metric.ball z (r / 2))).toReal = γ at hle
    have h0 : 0 ≤ 1 - q := by linarith
    have h1 : 1 - q ≤ Real.exp (-q) := by
      have := Real.add_one_le_exp (-q)
      linarith
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    calc (1 - q) ^ t ≤ Real.exp (-q) ^ t := pow_le_pow_left₀ h0 h1 t
      _ = Real.exp (t * -q) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-γ * t) := Real.exp_le_exp.mpr (by nlinarith)
  calc P.real {ω | (t : ℕ∞) < coveringNumber d r X ω}
      ≤ ∑ y ∈ hfin.toFinset,
          (1 - ((cond volume (cube d)) (Metric.ball y (r / 2))).toReal) ^ t := hR
    _ ≤ ∑ _y ∈ hfin.toFinset, Real.exp (-(∏ z ∈ hfin.toFinset,
          ((cond volume (cube d)) (Metric.ball z (r / 2))).toReal) * t) :=
        Finset.sum_le_sum hterm
    _ = (hfin.toFinset.card : ℝ) * Real.exp (-(∏ z ∈ hfin.toFinset,
          ((cond volume (cube d)) (Metric.ball z (r / 2))).toReal) * t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((hfin.toFinset.card : ℝ) + 1) * Real.exp (-(∏ z ∈ hfin.toFinset,
          ((cond volume (cube d)) (Metric.ball z (r / 2))).toReal) * t) := by
        have := Real.exp_pos (-(∏ z ∈ hfin.toFinset,
          ((cond volume (cube d)) (Metric.ball z (r / 2))).toReal) * t)
        nlinarith

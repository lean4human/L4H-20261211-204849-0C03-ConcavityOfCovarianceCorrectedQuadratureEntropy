import Target

private lemma gauss_integrable_exp (b : ℝ) (hb : 0 < b) :
    MeasureTheory.Integrable (fun x : ℝ => Real.exp (-b * x ^ 2))
      MeasureTheory.MeasureSpace.volume :=
  integrable_exp_neg_mul_sq hb

private lemma gauss_integrable_mul_exp (b : ℝ) (hb : 0 < b) :
    MeasureTheory.Integrable (fun x : ℝ => x * Real.exp (-b * x ^ 2))
      MeasureTheory.MeasureSpace.volume :=
  integrable_mul_exp_neg_mul_sq hb

private lemma gauss_integrable_sq_exp (b : ℝ) (hb : 0 < b) :
    MeasureTheory.Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2))
      MeasureTheory.MeasureSpace.volume := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)

private lemma gauss_integral_mul_exp (b : ℝ) :
    ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  have h : ∫ x : ℝ, (-x) * Real.exp (-b * (-x) ^ 2) =
      ∫ x : ℝ, x * Real.exp (-b * x ^ 2) :=
    MeasureTheory.integral_neg_eq_self (fun x : ℝ => x * Real.exp (-b * x ^ 2)) _
  have h2 : ∫ x : ℝ, (-x) * Real.exp (-b * (-x) ^ 2) =
      -(∫ x : ℝ, x * Real.exp (-b * x ^ 2)) := by
    simp_rw [neg_sq, neg_mul, MeasureTheory.integral_neg]
  linarith

private lemma gauss_integral_sq_exp (b : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  let F : ℝ → ℝ := fun x => -(x / (2 * b)) * Real.exp (-b * x ^ 2)
  let f : ℝ → ℝ := fun x => -(1 / (2 * b)) * Real.exp (-b * x ^ 2) + x ^ 2 * Real.exp (-b * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F (f x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(t / (2 * b))) (-(1 / (2 * b))) x := by
      have hid : HasDerivAt (fun t : ℝ => -(1 / (2 * b)) * t) (-(1 / (2 * b)) * 1) x :=
        (hasDerivAt_id x).const_mul (-(1 / (2 * b)))
      rw [mul_one] at hid
      refine hid.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by ring))
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-b * t ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
      have hsq : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-b * (2 * x)) x := by
        simpa [mul_assoc] using (hasDerivAt_pow 2 x).const_mul (-b)
      exact hsq.exp
    convert h1.mul h2 using 1
    simp only [f]
    have hb0 : b ≠ 0 := hb.ne'
    field_simp
  have hf_int : MeasureTheory.Integrable f MeasureTheory.MeasureSpace.volume :=
    ((gauss_integrable_exp b hb).const_mul _).add (gauss_integrable_sq_exp b hb)
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ => x * Real.exp (-b * x ^ 2)) Filter.atTop (nhds 0) := by
      have hlo := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 1
      have ht : Filter.Tendsto (fun x : ℝ => Real.exp (-(1 / 2) * x)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) Filter.tendsto_id)
      have hprod := hlo.tendsto_zero_of_tendsto ht
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x _
      simp [Real.rpow_one]
    have hmul := h0.const_mul (-(1 / (2 * b)))
    simp only [mul_zero] at hmul
    refine hmul.congr (fun x => ?_)
    simp only [F]
    ring
  have hbot : Filter.Tendsto F Filter.atBot (nhds 0) := by
    have hcomp := htop.comp Filter.tendsto_neg_atBot_atTop
    have hneg := hcomp.neg
    simp only [neg_zero] at hneg
    refine hneg.congr (fun x => ?_)
    simp only [Function.comp_apply, F, neg_sq]
    ring
  have hzero : ∫ x : ℝ, f x = 0 - 0 :=
    MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hf_int hbot htop
  have hadd : ∫ x : ℝ, f x =
      -(1 / (2 * b)) * (∫ x : ℝ, Real.exp (-b * x ^ 2)) +
      ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) := by
    simp only [f]
    rw [MeasureTheory.integral_add ((gauss_integrable_exp b hb).const_mul _)
      (gauss_integrable_sq_exp b hb), MeasureTheory.integral_const_mul]
  rw [integral_gaussian] at hadd
  linarith

private noncomputable def gDens (b c x : ℝ) : ℝ :=
  (1 / Real.sqrt (Real.pi / b)) * Real.exp (-b * (x - c) ^ 2)

private lemma gDens_pos (b c x : ℝ) (hb : 0 < b) : 0 < gDens b c x := by
  unfold gDens
  positivity

private lemma gDens_le_const (b c x : ℝ) (hb : 0 < b) :
    gDens b c x ≤ 1 / Real.sqrt (Real.pi / b) := by
  unfold gDens
  have h1 : Real.exp (-b * (x - c) ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg (x - c)]
  have h2 : 0 ≤ 1 / Real.sqrt (Real.pi / b) := by positivity
  nlinarith

private lemma gDens_integrable (b c : ℝ) (hb : 0 < b) :
    MeasureTheory.Integrable (gDens b c) MeasureTheory.MeasureSpace.volume := by
  unfold gDens
  exact ((gauss_integrable_exp b hb).comp_sub_right c).const_mul _

private lemma gDens_integral (b c : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, gDens b c x = 1 := by
  unfold gDens
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun x : ℝ => Real.exp (-b * x ^ 2)) c,
    integral_gaussian]
  have hpos : 0 < Real.sqrt (Real.pi / b) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
  field_simp

private lemma gDens_integrable_mul (b c : ℝ) (hb : 0 < b) :
    MeasureTheory.Integrable (fun x : ℝ => x * gDens b c x) MeasureTheory.MeasureSpace.volume := by
  have h1 : MeasureTheory.Integrable
      (fun x : ℝ => (x - c) * gDens b c x + c * gDens b c x)
      MeasureTheory.MeasureSpace.volume := by
    refine MeasureTheory.Integrable.add ?_ ((gDens_integrable b c hb).const_mul c)
    unfold gDens
    have h2 : MeasureTheory.Integrable
        (fun x : ℝ => (1 / Real.sqrt (Real.pi / b)) * ((x - c) * Real.exp (-b * (x - c) ^ 2)))
        MeasureTheory.MeasureSpace.volume :=
      ((gauss_integrable_mul_exp b hb).comp_sub_right c).const_mul _
    refine h2.congr (Filter.Eventually.of_forall (fun x => by ring))
  refine h1.congr (Filter.Eventually.of_forall (fun x => by ring))

private lemma gDens_integrable_sq (b c : ℝ) (hb : 0 < b) :
    MeasureTheory.Integrable (fun x : ℝ => x ^ 2 * gDens b c x)
      MeasureTheory.MeasureSpace.volume := by
  have h1 : MeasureTheory.Integrable
      (fun x : ℝ => (x - c) ^ 2 * gDens b c x + 2 * c * ((x - c) * gDens b c x) +
        c ^ 2 * gDens b c x)
      MeasureTheory.MeasureSpace.volume := by
    refine (MeasureTheory.Integrable.add ?_ ?_).add ((gDens_integrable b c hb).const_mul _)
    · unfold gDens
      have h2 : MeasureTheory.Integrable
          (fun x : ℝ => (1 / Real.sqrt (Real.pi / b)) * ((x - c) ^ 2 * Real.exp (-b * (x - c) ^ 2)))
          MeasureTheory.MeasureSpace.volume :=
        ((gauss_integrable_sq_exp b hb).comp_sub_right c).const_mul _
      refine h2.congr (Filter.Eventually.of_forall (fun x => by ring))
    · unfold gDens
      have h2 : MeasureTheory.Integrable
          (fun x : ℝ => (2 * c * (1 / Real.sqrt (Real.pi / b))) *
            ((x - c) * Real.exp (-b * (x - c) ^ 2)))
          MeasureTheory.MeasureSpace.volume :=
        ((gauss_integrable_mul_exp b hb).comp_sub_right c).const_mul _
      refine h2.congr (Filter.Eventually.of_forall (fun x => by ring))
  refine h1.congr (Filter.Eventually.of_forall (fun x => by ring))

private lemma gDens_integral_mul (b c : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, x * gDens b c x = c := by
  have hshift : ∫ x : ℝ, (x + c) * gDens b c (x + c) = ∫ x : ℝ, x * gDens b c x :=
    MeasureTheory.integral_add_right_eq_self (fun x : ℝ => x * gDens b c x) c
  rw [← hshift]
  have hfun : (fun x : ℝ => (x + c) * gDens b c (x + c)) =
      (fun x : ℝ => (1 / Real.sqrt (Real.pi / b)) * (x * Real.exp (-b * x ^ 2)) +
        c * ((1 / Real.sqrt (Real.pi / b)) * Real.exp (-b * x ^ 2))) := by
    ext x; unfold gDens; simp only [add_sub_cancel_right]; ring
  rw [hfun, MeasureTheory.integral_add
    ((gauss_integrable_mul_exp b hb).const_mul _)
    (((gauss_integrable_exp b hb).const_mul _).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, gauss_integral_mul_exp, integral_gaussian]
  have hpos : 0 < Real.sqrt (Real.pi / b) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
  field_simp
  ring

private lemma gDens_integral_sq (b c : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * gDens b c x = c ^ 2 + 1 / (2 * b) := by
  have hshift : ∫ x : ℝ, (x + c) ^ 2 * gDens b c (x + c) = ∫ x : ℝ, x ^ 2 * gDens b c x :=
    MeasureTheory.integral_add_right_eq_self (fun x : ℝ => x ^ 2 * gDens b c x) c
  rw [← hshift]
  have hi1 : MeasureTheory.Integrable
      (fun x : ℝ => (1 / Real.sqrt (Real.pi / b)) * (x ^ 2 * Real.exp (-b * x ^ 2)))
      MeasureTheory.MeasureSpace.volume := (gauss_integrable_sq_exp b hb).const_mul _
  have hi2 : MeasureTheory.Integrable
      (fun x : ℝ => (2 * c / Real.sqrt (Real.pi / b)) * (x * Real.exp (-b * x ^ 2)))
      MeasureTheory.MeasureSpace.volume := (gauss_integrable_mul_exp b hb).const_mul _
  have hi3 : MeasureTheory.Integrable
      (fun x : ℝ => (c ^ 2 / Real.sqrt (Real.pi / b)) * Real.exp (-b * x ^ 2))
      MeasureTheory.MeasureSpace.volume := (gauss_integrable_exp b hb).const_mul _
  have hi12 : MeasureTheory.Integrable
      (fun x : ℝ => (1 / Real.sqrt (Real.pi / b)) * (x ^ 2 * Real.exp (-b * x ^ 2)) +
        (2 * c / Real.sqrt (Real.pi / b)) * (x * Real.exp (-b * x ^ 2)))
      MeasureTheory.MeasureSpace.volume := hi1.add hi2
  have hfun : (fun x : ℝ => (x + c) ^ 2 * gDens b c (x + c)) =
      (fun x : ℝ => ((1 / Real.sqrt (Real.pi / b)) * (x ^ 2 * Real.exp (-b * x ^ 2)) +
        (2 * c / Real.sqrt (Real.pi / b)) * (x * Real.exp (-b * x ^ 2))) +
        (c ^ 2 / Real.sqrt (Real.pi / b)) * Real.exp (-b * x ^ 2)) := by
    ext x; unfold gDens; simp only [add_sub_cancel_right]; ring
  rw [hfun, MeasureTheory.integral_add hi12 hi3, MeasureTheory.integral_add hi1 hi2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul,
    gauss_integral_sq_exp b hb, gauss_integral_mul_exp, integral_gaussian]
  have hpos : 0 < Real.sqrt (Real.pi / b) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
  have hb0 : b ≠ 0 := hb.ne'
  field_simp
  ring

private lemma gDens_integrable_entropy (b c : ℝ) (hb : 0 < b) :
    MeasureTheory.Integrable (fun x : ℝ => gDens b c x * Real.log (gDens b c x))
      MeasureTheory.MeasureSpace.volume := by
  have hfun : (fun x : ℝ => gDens b c x * Real.log (gDens b c x)) =
      (fun x : ℝ => Real.log (1 / Real.sqrt (Real.pi / b)) * gDens b c x +
        (-b) * ((x - c) ^ 2 * gDens b c x)) := by
    ext x
    unfold gDens
    have hpos1 : 0 < 1 / Real.sqrt (Real.pi / b) := by positivity
    rw [Real.log_mul hpos1.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hfun]
  refine ((gDens_integrable b c hb).const_mul _).add ?_
  have hsq : MeasureTheory.Integrable (fun x : ℝ => (x - c) ^ 2 * gDens b c x)
      MeasureTheory.MeasureSpace.volume := by
    unfold gDens
    have h2 : MeasureTheory.Integrable
        (fun x : ℝ => (1 / Real.sqrt (Real.pi / b)) * ((x - c) ^ 2 * Real.exp (-b * (x - c) ^ 2)))
        MeasureTheory.MeasureSpace.volume :=
      ((gauss_integrable_sq_exp b hb).comp_sub_right c).const_mul _
    refine h2.congr (Filter.Eventually.of_forall (fun x => by ring))
  exact hsq.const_mul _

private lemma gDens_integral_entropy (b c : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, gDens b c x * Real.log (gDens b c x) =
      Real.log (1 / Real.sqrt (Real.pi / b)) - 1 / 2 := by
  have hfun : (fun x : ℝ => gDens b c x * Real.log (gDens b c x)) =
      (fun x : ℝ => Real.log (1 / Real.sqrt (Real.pi / b)) * gDens b c x +
        (-b) * ((x - c) ^ 2 * gDens b c x)) := by
    ext x
    unfold gDens
    have hpos1 : 0 < 1 / Real.sqrt (Real.pi / b) := by positivity
    rw [Real.log_mul hpos1.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hfun]
  have hsq_int : MeasureTheory.Integrable (fun x : ℝ => (x - c) ^ 2 * gDens b c x)
      MeasureTheory.MeasureSpace.volume := by
    unfold gDens
    have h2 : MeasureTheory.Integrable
        (fun x : ℝ => (1 / Real.sqrt (Real.pi / b)) * ((x - c) ^ 2 * Real.exp (-b * (x - c) ^ 2)))
        MeasureTheory.MeasureSpace.volume :=
      ((gauss_integrable_sq_exp b hb).comp_sub_right c).const_mul _
    refine h2.congr (Filter.Eventually.of_forall (fun x => by ring))
  rw [MeasureTheory.integral_add ((gDens_integrable b c hb).const_mul _) (hsq_int.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, gDens_integral b c hb]
  have hsq_val : ∫ x : ℝ, (x - c) ^ 2 * gDens b c x = 1 / (2 * b) := by
    have hshift : ∫ x : ℝ, (x + c - c) ^ 2 * gDens b c (x + c) =
        ∫ x : ℝ, (x - c) ^ 2 * gDens b c x :=
      MeasureTheory.integral_add_right_eq_self (fun x : ℝ => (x - c) ^ 2 * gDens b c x) c
    rw [← hshift]
    have h2 : (fun x : ℝ => (x + c - c) ^ 2 * gDens b c (x + c)) =
        (fun x : ℝ => (1 / Real.sqrt (Real.pi / b)) * (x ^ 2 * Real.exp (-b * x ^ 2))) := by
      ext x; unfold gDens; simp only [add_sub_cancel_right]; ring
    rw [h2, MeasureTheory.integral_const_mul, gauss_integral_sq_exp b hb]
    have hpos : 0 < Real.sqrt (Real.pi / b) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
    field_simp
  rw [hsq_val]
  have hb0 : b ≠ 0 := hb.ne'
  field_simp
  ring

private noncomputable def psiWave (c x : ℝ) : ℂ :=
  ((1 / Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
    Complex.exp (-(((x - c) ^ 2 / 2 : ℝ) : ℂ) + ((c * x : ℝ) : ℂ) * Complex.I)

private lemma norm_sq_psiWave (c x : ℝ) :
    ‖psiWave c x‖ ^ 2 = gDens 1 c x := by
  unfold psiWave gDens
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp]
  have hre : (-(((x - c) ^ 2 / 2 : ℝ) : ℂ) + ((c * x : ℝ) : ℂ) * Complex.I).re =
      -((x - c) ^ 2 / 2) := by
    rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
    ring
  rw [hre, mul_pow, one_div_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.exp_nat_mul]
  simp only [div_one]
  congr 2
  push_cast
  ring

private lemma integrable_psiWave (c : ℝ) :
    MeasureTheory.Integrable (psiWave c) MeasureTheory.MeasureSpace.volume := by
  have hfun : psiWave c = fun x : ℝ =>
      ((1 / Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
        Complex.exp ((-((1 / 2 : ℝ) : ℂ)) * (x : ℂ) ^ 2 +
          ((c : ℂ) + (c : ℂ) * Complex.I) * (x : ℂ) + (-((c ^ 2 / 2 : ℝ) : ℂ))) := by
    ext x
    unfold psiWave
    congr 2
    push_cast
    ring
  rw [hfun]
  have hb : (0 : ℝ) < ((1 / 2 : ℝ) : ℂ).re := by norm_num
  exact (integrable_cexp_quadratic hb _ _).const_mul _

private lemma norm_cpow_half_sq (z : ℂ) : ‖z ^ (1 / 2 : ℂ)‖ ^ 2 = ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [← norm_pow, ← Complex.cpow_mul_nat]
    norm_num

private lemma norm_sq_fourier0_psiWave (c p : ℝ) :
    ‖(∫ x : ℝ, Complex.exp (((((0 : ℝ) * x ^ 2 / 2 - p * x) / 1 : ℝ) : ℂ) * Complex.I) *
        psiWave c x) / ((Real.sqrt (2 * Real.pi * 1) : ℝ) : ℂ)‖ ^ 2 = gDens 1 c p := by
  have hint : (fun x : ℝ =>
      Complex.exp (((((0 : ℝ) * x ^ 2 / 2 - p * x) / 1 : ℝ) : ℂ) * Complex.I) * psiWave c x) =
      fun x : ℝ => ((1 / Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
        Complex.exp ((-((1 / 2 : ℝ) : ℂ)) * (x : ℂ) ^ 2 +
          ((c : ℂ) + ((c - p : ℝ) : ℂ) * Complex.I) * (x : ℂ) + (-((c ^ 2 / 2 : ℝ) : ℂ))) := by
    ext x
    unfold psiWave
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hint, MeasureTheory.integral_const_mul]
  have hb : (-((1 / 2 : ℝ) : ℂ)).re < 0 := by norm_num
  rw [integral_cexp_quadratic hb]
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Complex.norm_exp]
  have hpi : (↑Real.pi / - -((1 / 2 : ℝ) : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by
    push_cast; ring
  rw [hpi]
  have hre : (-((c ^ 2 / 2 : ℝ) : ℂ) -
      ((c : ℂ) + ((c - p : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * -((1 / 2 : ℝ) : ℂ))).re =
      -(p - c) ^ 2 / 2 := by
    have hsimp : (-((c ^ 2 / 2 : ℝ) : ℂ) -
        ((c : ℂ) + ((c - p : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * -((1 / 2 : ℝ) : ℂ))) =
        ((-(p - c) ^ 2 / 2 : ℝ) : ℂ) + ((c * (c - p) : ℝ) : ℂ) * Complex.I := by
      push_cast
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination ((1 / 2 : ℂ) * (c - p) ^ 2) * hI
    rw [hsimp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
    ring
  rw [hre]
  have hsq : Real.sqrt (2 * Real.pi * 1) = Real.sqrt (2 * Real.pi) := by rw [mul_one]
  rw [hsq]
  unfold gDens
  rw [div_one, div_pow, mul_pow, mul_pow, one_div_pow, Real.sq_sqrt (Real.sqrt_nonneg _),
    norm_cpow_half_sq, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hexp : Real.exp (((2 : ℕ) : ℝ) * (-(p - c) ^ 2 / 2)) = Real.exp (-1 * (p - c) ^ 2) := by
    congr 1; push_cast; ring
  rw [hexp]
  field_simp

private lemma norm_sq_fourier1_psiWave (c p : ℝ) :
    ‖(∫ x : ℝ, Complex.exp (((((1 : ℝ) * x ^ 2 / 2 - p * x) / 1 : ℝ) : ℂ) * Complex.I) *
        psiWave c x) / ((Real.sqrt (2 * Real.pi * 1) : ℝ) : ℂ)‖ ^ 2 = gDens (1 / 2) (2 * c) p := by
  have hint : (fun x : ℝ =>
      Complex.exp (((((1 : ℝ) * x ^ 2 / 2 - p * x) / 1 : ℝ) : ℂ) * Complex.I) * psiWave c x) =
      fun x : ℝ => ((1 / Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
        Complex.exp (((-(1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I)) * (x : ℂ) ^ 2 +
          ((c : ℂ) + ((c - p : ℝ) : ℂ) * Complex.I) * (x : ℂ) + (-((c ^ 2 / 2 : ℝ) : ℂ))) := by
    ext x
    unfold psiWave
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hint, MeasureTheory.integral_const_mul]
  have hb : (-(1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I).re < 0 := by
    simp
  rw [integral_cexp_quadratic hb]
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Complex.norm_exp]
  have hcpow_sq : ‖(↑Real.pi / -(-(1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I)) ^ (1 / 2 : ℂ)‖ ^ 2 =
      Real.pi * Real.sqrt 2 := by
    rw [norm_cpow_half_sq, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg]
    have hden : ‖-(-(1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I)‖ = 1 / Real.sqrt 2 := by
      rw [Complex.norm_def]
      have hns : Complex.normSq (-(-(1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I)) = 1 / 2 := by
        simp [Complex.normSq_apply]
        norm_num
      rw [hns, Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [hden, one_div, div_inv_eq_mul]
  have hre : (-((c ^ 2 / 2 : ℝ) : ℂ) -
      ((c : ℂ) + ((c - p : ℝ) : ℂ) * Complex.I) ^ 2 /
        (4 * (-(1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I))).re =
      -(p - 2 * c) ^ 2 / 4 := by
    have hden : (4 * (-(1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I)) = -2 + 2 * Complex.I := by ring
    have hinv : (-2 + 2 * Complex.I)⁻¹ = -(1 / 4 : ℂ) - (1 / 4 : ℂ) * Complex.I := by
      apply inv_eq_of_mul_eq_one_right
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(1 / 2 : ℂ) * hI
    have hsimp : (-((c ^ 2 / 2 : ℝ) : ℂ) -
        ((c : ℂ) + ((c - p : ℝ) : ℂ) * Complex.I) ^ 2 /
          (4 * (-(1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I))) =
        ((-(p - 2 * c) ^ 2 / 4 : ℝ) : ℂ) +
          (((c ^ 2 - (c - p) ^ 2 + 2 * c * (c - p)) / 4 : ℝ) : ℂ) * Complex.I := by
      rw [hden, show ((c : ℂ) + ((c - p : ℝ) : ℂ) * Complex.I) ^ 2 / (-2 + 2 * Complex.I) = ((c : ℂ) + ((c - p : ℝ) : ℂ) * Complex.I) ^ 2 * (-2 + 2 * Complex.I)⁻¹ by rw [div_eq_mul_inv], hinv]
      push_cast
      apply Complex.ext <;> simp [sq] <;> ring
    rw [hsimp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
    ring
  rw [hre]
  unfold gDens
  rw [div_pow, mul_pow, mul_pow, one_div_pow, Real.sq_sqrt (Real.sqrt_nonneg _),
    hcpow_sq, ← Real.exp_nat_mul, Real.sq_sqrt (by positivity)]
  have hpi2 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi2]
  have hsq2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  rw [hsq2]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hsqrt_2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hexp : Real.exp (((2 : ℕ) : ℝ) * (-(p - 2 * c) ^ 2 / 4)) =
      Real.exp (-(1 / 2) * (p - 2 * c) ^ 2) := by
    congr 1; push_cast; ring
  rw [hexp]
  have hmul : 1 / Real.sqrt Real.pi * (Real.pi * Real.sqrt 2) / (2 * Real.pi * 1) =
      1 / (Real.sqrt 2 * Real.sqrt Real.pi) := by
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  calc 1 / Real.sqrt Real.pi * (Real.pi * Real.sqrt 2 * Real.exp (-(1 / 2) * (p - 2 * c) ^ 2)) /
        (2 * Real.pi * 1)
      = (1 / Real.sqrt Real.pi * (Real.pi * Real.sqrt 2) / (2 * Real.pi * 1)) *
          Real.exp (-(1 / 2) * (p - 2 * c) ^ 2) := by ring
    _ = 1 / (Real.sqrt 2 * Real.sqrt Real.pi) * Real.exp (-(1 / 2) * (p - 2 * c) ^ 2) := by
        rw [hmul]

private lemma tsum_indicator_zero (f : ℕ → ℝ) :
    (∑' i : ℕ, (if i = 0 then (1 : ℝ) else 0) * f i) = f 0 := by
  have h : (fun i : ℕ => (if i = 0 then (1 : ℝ) else 0) * f i) =
      fun i : ℕ => if i = 0 then f 0 else 0 := by
    ext i; split_ifs with hi <;> simp [hi]
  rw [h, tsum_ite_eq]

private lemma entropy_mix_integrable_and_bound (a : ℝ) :
    let f := gDens 1 a
    let g := gDens 1 (-a)
    let m := fun q : ℝ => (1 / 2 : ℝ) * f q + (1 / 2 : ℝ) * g q
    MeasureTheory.Integrable (fun q : ℝ => m q * Real.log (m q))
      MeasureTheory.MeasureSpace.volume ∧
    (1 / 2 : ℝ) * (∫ q : ℝ, f q * Real.log (f q)) +
      (1 / 2 : ℝ) * (∫ q : ℝ, g q * Real.log (g q)) - Real.log 2 ≤
      ∫ q : ℝ, m q * Real.log (m q) := by
  intro f g m
  have hf_pos : ∀ q, 0 < f q := fun q => gDens_pos 1 a q one_pos
  have hg_pos : ∀ q, 0 < g q := fun q => gDens_pos 1 (-a) q one_pos
  have hm_pos : ∀ q, 0 < m q := fun q => by dsimp [m]; linarith [hf_pos q, hg_pos q]
  have hpi_gt_1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hsqrt_gt_1 : (1 : ℝ) < Real.sqrt (Real.pi / 1) := by
    rw [div_one, Real.lt_sqrt zero_le_one]
    linarith
  have hm_le_one : ∀ q, m q ≤ 1 := fun q => by
    have hf1 : f q ≤ 1 := le_trans (gDens_le_const 1 a q one_pos)
      (by rw [div_le_one (by positivity)]; linarith)
    have hg1 : g q ≤ 1 := le_trans (gDens_le_const 1 (-a) q one_pos)
      (by rw [div_le_one (by positivity)]; linarith)
    dsimp [m]; linarith
  let lower : ℝ → ℝ := fun q =>
    (1 / 2 : ℝ) * (f q * Real.log (f q)) + (1 / 2 : ℝ) * (g q * Real.log (g q)) -
      Real.log 2 * m q
  have hlow_le : ∀ q, lower q ≤ m q * Real.log (m q) := fun q => by
    have h1 : Real.log ((1 / 2 : ℝ) * f q) ≤ Real.log (m q) :=
      Real.log_le_log (by linarith [hf_pos q]) (by dsimp [m]; linarith [hg_pos q])
    have h2 : Real.log ((1 / 2 : ℝ) * g q) ≤ Real.log (m q) :=
      Real.log_le_log (by linarith [hg_pos q]) (by dsimp [m]; linarith [hf_pos q])
    have hlog1 : Real.log ((1 / 2 : ℝ) * f q) = Real.log (f q) - Real.log 2 := by
      rw [Real.log_mul (by norm_num) (hf_pos q).ne', one_div, Real.log_inv]
      ring
    have hlog2 : Real.log ((1 / 2 : ℝ) * g q) = Real.log (g q) - Real.log 2 := by
      rw [Real.log_mul (by norm_num) (hg_pos q).ne', one_div, Real.log_inv]
      ring
    rw [hlog1] at h1
    rw [hlog2] at h2
    have hm_nonneg : m q * Real.log (m q) =
        (1 / 2 : ℝ) * f q * Real.log (m q) + (1 / 2 : ℝ) * g q * Real.log (m q) := by
      dsimp [m]; ring
    rw [hm_nonneg]
    dsimp [lower, m]
    nlinarith [hf_pos q, hg_pos q]
  have hm_nonpos : ∀ q, m q * Real.log (m q) ≤ 0 := fun q =>
    mul_nonpos_of_nonneg_of_nonpos (hm_pos q).le (Real.log_nonpos (hm_pos q).le (hm_le_one q))
  have hm_int : MeasureTheory.Integrable m MeasureTheory.MeasureSpace.volume :=
    ((gDens_integrable 1 a one_pos).const_mul _).add ((gDens_integrable 1 (-a) one_pos).const_mul _)
  have hi_f : MeasureTheory.Integrable (fun q : ℝ => (1 / 2 : ℝ) * (f q * Real.log (f q)))
      MeasureTheory.MeasureSpace.volume := (gDens_integrable_entropy 1 a one_pos).const_mul _
  have hi_g : MeasureTheory.Integrable (fun q : ℝ => (1 / 2 : ℝ) * (g q * Real.log (g q)))
      MeasureTheory.MeasureSpace.volume := (gDens_integrable_entropy 1 (-a) one_pos).const_mul _
  have hi_fg : MeasureTheory.Integrable
      (fun q : ℝ => (1 / 2 : ℝ) * (f q * Real.log (f q)) + (1 / 2 : ℝ) * (g q * Real.log (g q)))
      MeasureTheory.MeasureSpace.volume := hi_f.add hi_g
  have hi_m : MeasureTheory.Integrable (fun q : ℝ => Real.log 2 * m q)
      MeasureTheory.MeasureSpace.volume := hm_int.const_mul _
  have hlow_int : MeasureTheory.Integrable lower MeasureTheory.MeasureSpace.volume :=
    hi_fg.sub hi_m
  have hmlogm_int : MeasureTheory.Integrable (fun q : ℝ => m q * Real.log (m q))
      MeasureTheory.MeasureSpace.volume := by
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun q : ℝ => m q * Real.log (m q))
        MeasureTheory.MeasureSpace.volume := by
      unfold m f g gDens
      fun_prop
    refine hlow_int.norm.mono' hmeas (Filter.Eventually.of_forall (fun q => ?_))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (hm_nonpos q)]
    have hle := hlow_le q
    have hnonpos := hm_nonpos q
    rw [abs_of_nonpos (by linarith)]
    linarith
  refine ⟨hmlogm_int, ?_⟩
  have hle_int := MeasureTheory.integral_mono hlow_int hmlogm_int hlow_le
  have hlow_val : ∫ q : ℝ, lower q =
      (1 / 2 : ℝ) * (∫ q : ℝ, f q * Real.log (f q)) +
      (1 / 2 : ℝ) * (∫ q : ℝ, g q * Real.log (g q)) - Real.log 2 := by
    dsimp [lower]
    rw [MeasureTheory.integral_sub hi_fg hi_m, MeasureTheory.integral_add hi_f hi_g,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
    have hm_val : ∫ q : ℝ, m q = 1 := by
      dsimp [m]
      rw [MeasureTheory.integral_add ((gDens_integrable 1 a one_pos).const_mul _)
        ((gDens_integrable 1 (-a) one_pos).const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        gDens_integral 1 a one_pos, gDens_integral 1 (-a) one_pos]
      ring
    rw [hm_val, mul_one]
  linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h1 := h 1 one_pos
  let w : ℕ → ℝ := fun i => if i = 0 then 1 else 0
  let w1 : ℕ → ℝ → ℂ := fun _ => psiWave 5
  let w2 : ℕ → ℝ → ℂ := fun _ => psiWave (-5)
  have hvalid : ∀ c : ℝ,
      (∀ i, 0 ≤ w i) ∧ Summable w ∧ (∑' i, w i) = 1 ∧
      (∀ i : ℕ, MeasureTheory.Integrable (psiWave c) MeasureTheory.MeasureSpace.volume ∧
        MeasureTheory.Integrable (fun x => ‖psiWave c x‖ ^ 2) MeasureTheory.MeasureSpace.volume ∧
        (∫ x : ℝ, ‖psiWave c x‖ ^ 2) = 1) := by
    intro c
    refine ⟨fun i => by dsimp [w]; split_ifs <;> norm_num,
      summable_of_ne_finset_zero (s := {0}) (fun i hi => by
        have hne : i ≠ 0 := by simpa using hi
        dsimp [w]; split_ifs with h0; exact (hne h0).elim; rfl),
      by dsimp [w]; exact tsum_ite_eq (0 : ℕ) (fun _ => (1 : ℝ)),
      fun _ => ⟨integrable_psiWave c, ?_, ?_⟩⟩
    · simp_rw [norm_sq_psiWave]; exact gDens_integrable 1 c one_pos
    · simp_rw [norm_sq_psiWave]; exact gDens_integral 1 c one_pos
  have hmain := h1 w w w1 w2 (1 / 2) (hvalid 5) (hvalid (-5)) (by norm_num) (by norm_num)
  dsimp only at hmain
  have hL1 : (fun q => ∑' i, w i * ‖w1 i q‖ ^ 2) = gDens 1 5 := by
    ext q; dsimp [w, w1]; rw [tsum_indicator_zero, norm_sq_psiWave]
  have hL2 : (fun q => ∑' i, w i * ‖(∫ x : ℝ,
      Complex.exp (((((0 : ℝ) * x ^ 2 / 2 - q * x) / 1 : ℝ) : ℂ) * Complex.I) * w1 i x) /
      ((Real.sqrt (2 * Real.pi * 1) : ℝ) : ℂ)‖ ^ 2) = gDens 1 5 := by
    ext q; dsimp [w, w1]; rw [tsum_indicator_zero, norm_sq_fourier0_psiWave]
  have hL3 : (fun q => ∑' i, w i * ‖(∫ x : ℝ,
      Complex.exp (((((1 : ℝ) * x ^ 2 / 2 - q * x) / 1 : ℝ) : ℂ) * Complex.I) * w1 i x) /
      ((Real.sqrt (2 * Real.pi * 1) : ℝ) : ℂ)‖ ^ 2) = gDens (1 / 2) 10 := by
    ext q; dsimp [w, w1]; rw [tsum_indicator_zero, norm_sq_fourier1_psiWave]; norm_num
  have hR1 : (fun q => ∑' i, w i * ‖w2 i q‖ ^ 2) = gDens 1 (-5) := by
    ext q; dsimp [w, w2]; rw [tsum_indicator_zero, norm_sq_psiWave]
  have hR2 : (fun q => ∑' i, w i * ‖(∫ x : ℝ,
      Complex.exp (((((0 : ℝ) * x ^ 2 / 2 - q * x) / 1 : ℝ) : ℂ) * Complex.I) * w2 i x) /
      ((Real.sqrt (2 * Real.pi * 1) : ℝ) : ℂ)‖ ^ 2) = gDens 1 (-5) := by
    ext q; dsimp [w, w2]; rw [tsum_indicator_zero, norm_sq_fourier0_psiWave]
  have hR3 : (fun q => ∑' i, w i * ‖(∫ x : ℝ,
      Complex.exp (((((1 : ℝ) * x ^ 2 / 2 - q * x) / 1 : ℝ) : ℂ) * Complex.I) * w2 i x) /
      ((Real.sqrt (2 * Real.pi * 1) : ℝ) : ℂ)‖ ^ 2) = gDens (1 / 2) (-10) := by
    ext q; dsimp [w, w2]; rw [tsum_indicator_zero, norm_sq_fourier1_psiWave]; norm_num
  have hL1' : ∀ q, (∑' i, w i * ‖w1 i q‖ ^ 2) = gDens 1 5 q := fun q => congrFun hL1 q
  have hL2' : ∀ q, (∑' i, w i * ‖(∫ x : ℝ,
      Complex.exp (((((0 : ℝ) * x ^ 2 / 2 - q * x) / 1 : ℝ) : ℂ) * Complex.I) * w1 i x) /
      ((Real.sqrt (2 * Real.pi * 1) : ℝ) : ℂ)‖ ^ 2) = gDens 1 5 q := fun q => congrFun hL2 q
  have hL3' : ∀ q, (∑' i, w i * ‖(∫ x : ℝ,
      Complex.exp (((((1 : ℝ) * x ^ 2 / 2 - q * x) / 1 : ℝ) : ℂ) * Complex.I) * w1 i x) /
      ((Real.sqrt (2 * Real.pi * 1) : ℝ) : ℂ)‖ ^ 2) = gDens (1 / 2) 10 q := fun q => congrFun hL3 q
  have hR1' : ∀ q, (∑' i, w i * ‖w2 i q‖ ^ 2) = gDens 1 (-5) q := fun q => congrFun hR1 q
  have hR2' : ∀ q, (∑' i, w i * ‖(∫ x : ℝ,
      Complex.exp (((((0 : ℝ) * x ^ 2 / 2 - q * x) / 1 : ℝ) : ℂ) * Complex.I) * w2 i x) /
      ((Real.sqrt (2 * Real.pi * 1) : ℝ) : ℂ)‖ ^ 2) = gDens 1 (-5) q := fun q => congrFun hR2 q
  have hR3' : ∀ q, (∑' i, w i * ‖(∫ x : ℝ,
      Complex.exp (((((1 : ℝ) * x ^ 2 / 2 - q * x) / 1 : ℝ) : ℂ) * Complex.I) * w2 i x) /
      ((Real.sqrt (2 * Real.pi * 1) : ℝ) : ℂ)‖ ^ 2) = gDens (1 / 2) (-10) q := fun q => congrFun hR3 q
  simp only [hL1', hL2', hL3', hR1', hR2', hR3'] at hmain
  have hvar_g : ∀ (b c : ℝ), 0 < b →
      (∫ q : ℝ, q ^ 2 * gDens b c q) - (∫ q : ℝ, q * gDens b c q) ^ 2 = 1 / (2 * b) := by
    intro b c hb
    rw [gDens_integral_sq b c hb, gDens_integral_mul b c hb]
    ring
  have hvar_mix : ∀ (b c : ℝ), 0 < b →
      (∫ q : ℝ, q ^ 2 * ((1 / 2 : ℝ) * gDens b c q + (1 - 1 / 2) * gDens b (-c) q)) -
      (∫ q : ℝ, q * ((1 / 2 : ℝ) * gDens b c q + (1 - 1 / 2) * gDens b (-c) q)) ^ 2 =
      c ^ 2 + 1 / (2 * b) := by
    intro b c hb
    have h2 : (fun q : ℝ => q ^ 2 * ((1 / 2 : ℝ) * gDens b c q + (1 - 1 / 2) * gDens b (-c) q)) =
        fun q : ℝ => (1 / 2 : ℝ) * (q ^ 2 * gDens b c q) + (1 / 2 : ℝ) * (q ^ 2 * gDens b (-c) q) := by
      ext q; ring
    have h1' : (fun q : ℝ => q * ((1 / 2 : ℝ) * gDens b c q + (1 - 1 / 2) * gDens b (-c) q)) =
        fun q : ℝ => (1 / 2 : ℝ) * (q * gDens b c q) + (1 / 2 : ℝ) * (q * gDens b (-c) q) := by
      ext q; ring
    rw [h2, h1',
      MeasureTheory.integral_add ((gDens_integrable_sq b c hb).const_mul _)
        ((gDens_integrable_sq b (-c) hb).const_mul _),
      MeasureTheory.integral_add ((gDens_integrable_mul b c hb).const_mul _)
        ((gDens_integrable_mul b (-c) hb).const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      gDens_integral_sq b c hb, gDens_integral_sq b (-c) hb,
      gDens_integral_mul b c hb, gDens_integral_mul b (-c) hb]
    ring
  have hmix_sq_int : ∀ (b c : ℝ), 0 < b →
      MeasureTheory.Integrable
        (fun q : ℝ => q ^ 2 * ((1 / 2 : ℝ) * gDens b c q + (1 - 1 / 2) * gDens b (-c) q))
        MeasureTheory.MeasureSpace.volume := by
    intro b c hb
    have h2 : (fun q : ℝ => q ^ 2 * ((1 / 2 : ℝ) * gDens b c q + (1 - 1 / 2) * gDens b (-c) q)) =
        fun q : ℝ => (1 / 2 : ℝ) * (q ^ 2 * gDens b c q) + (1 / 2 : ℝ) * (q ^ 2 * gDens b (-c) q) := by
      ext q; ring
    rw [h2]
    exact ((gDens_integrable_sq b c hb).const_mul _).add ((gDens_integrable_sq b (-c) hb).const_mul _)
  have hmix_ent := entropy_mix_integrable_and_bound 5
  have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hdefL :
      MeasureTheory.Integrable (fun q => q ^ 2 * gDens 1 5 q) MeasureTheory.MeasureSpace.volume ∧
      MeasureTheory.Integrable (fun q => q ^ 2 * gDens 1 5 q) MeasureTheory.MeasureSpace.volume ∧
      MeasureTheory.Integrable (fun q => q ^ 2 * gDens (1 / 2) 10 q) MeasureTheory.MeasureSpace.volume ∧
      MeasureTheory.Integrable (fun q => gDens 1 5 q * Real.log (gDens 1 5 q)) MeasureTheory.MeasureSpace.volume ∧
      MeasureTheory.Integrable (fun q => gDens 1 5 q * Real.log (gDens 1 5 q)) MeasureTheory.MeasureSpace.volume ∧
      0 < (∫ q : ℝ, q ^ 2 * gDens 1 5 q) - (∫ q : ℝ, q * gDens 1 5 q) ^ 2 ∧
      0 < (∫ q : ℝ, q ^ 2 * gDens 1 5 q) - (∫ q : ℝ, q * gDens 1 5 q) ^ 2 ∧
      0 < ((∫ q : ℝ, q ^ 2 * gDens 1 5 q) - (∫ q : ℝ, q * gDens 1 5 q) ^ 2) *
          ((∫ q : ℝ, q ^ 2 * gDens 1 5 q) - (∫ q : ℝ, q * gDens 1 5 q) ^ 2) -
          (((∫ q : ℝ, q ^ 2 * gDens (1 / 2) 10 q) - (∫ q : ℝ, q * gDens (1 / 2) 10 q) ^ 2 -
            ((∫ q : ℝ, q ^ 2 * gDens 1 5 q) - (∫ q : ℝ, q * gDens 1 5 q) ^ 2) -
            ((∫ q : ℝ, q ^ 2 * gDens 1 5 q) - (∫ q : ℝ, q * gDens 1 5 q) ^ 2)) / 2) ^ 2 := by
    refine ⟨gDens_integrable_sq 1 5 one_pos, gDens_integrable_sq 1 5 one_pos,
      gDens_integrable_sq (1 / 2) 10 (by norm_num),
      gDens_integrable_entropy 1 5 one_pos, gDens_integrable_entropy 1 5 one_pos, ?_, ?_, ?_⟩
    · rw [hvar_g 1 5 one_pos]; norm_num
    · rw [hvar_g 1 5 one_pos]; norm_num
    · rw [hvar_g 1 5 one_pos, hvar_g (1 / 2) 10 (by norm_num)]; norm_num
  have hdefR :
      MeasureTheory.Integrable (fun q => q ^ 2 * gDens 1 (-5) q) MeasureTheory.MeasureSpace.volume ∧
      MeasureTheory.Integrable (fun q => q ^ 2 * gDens 1 (-5) q) MeasureTheory.MeasureSpace.volume ∧
      MeasureTheory.Integrable (fun q => q ^ 2 * gDens (1 / 2) (-10) q) MeasureTheory.MeasureSpace.volume ∧
      MeasureTheory.Integrable (fun q => gDens 1 (-5) q * Real.log (gDens 1 (-5) q)) MeasureTheory.MeasureSpace.volume ∧
      MeasureTheory.Integrable (fun q => gDens 1 (-5) q * Real.log (gDens 1 (-5) q)) MeasureTheory.MeasureSpace.volume ∧
      0 < (∫ q : ℝ, q ^ 2 * gDens 1 (-5) q) - (∫ q : ℝ, q * gDens 1 (-5) q) ^ 2 ∧
      0 < (∫ q : ℝ, q ^ 2 * gDens 1 (-5) q) - (∫ q : ℝ, q * gDens 1 (-5) q) ^ 2 ∧
      0 < ((∫ q : ℝ, q ^ 2 * gDens 1 (-5) q) - (∫ q : ℝ, q * gDens 1 (-5) q) ^ 2) *
          ((∫ q : ℝ, q ^ 2 * gDens 1 (-5) q) - (∫ q : ℝ, q * gDens 1 (-5) q) ^ 2) -
          (((∫ q : ℝ, q ^ 2 * gDens (1 / 2) (-10) q) - (∫ q : ℝ, q * gDens (1 / 2) (-10) q) ^ 2 -
            ((∫ q : ℝ, q ^ 2 * gDens 1 (-5) q) - (∫ q : ℝ, q * gDens 1 (-5) q) ^ 2) -
            ((∫ q : ℝ, q ^ 2 * gDens 1 (-5) q) - (∫ q : ℝ, q * gDens 1 (-5) q) ^ 2)) / 2) ^ 2 := by
    refine ⟨gDens_integrable_sq 1 (-5) one_pos, gDens_integrable_sq 1 (-5) one_pos,
      gDens_integrable_sq (1 / 2) (-10) (by norm_num),
      gDens_integrable_entropy 1 (-5) one_pos, gDens_integrable_entropy 1 (-5) one_pos, ?_, ?_, ?_⟩
    · rw [hvar_g 1 (-5) one_pos]; norm_num
    · rw [hvar_g 1 (-5) one_pos]; norm_num
    · rw [hvar_g 1 (-5) one_pos, hvar_g (1 / 2) (-10) (by norm_num)]; norm_num
  have hdefM :
      MeasureTheory.Integrable (fun q => q ^ 2 * ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q))
        MeasureTheory.MeasureSpace.volume ∧
      MeasureTheory.Integrable (fun q => q ^ 2 * ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q))
        MeasureTheory.MeasureSpace.volume ∧
      MeasureTheory.Integrable (fun q => q ^ 2 * ((1 / 2 : ℝ) * gDens (1 / 2) 10 q + (1 - 1 / 2) * gDens (1 / 2) (-10) q))
        MeasureTheory.MeasureSpace.volume ∧
      MeasureTheory.Integrable (fun q => ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q) *
        Real.log ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q))
        MeasureTheory.MeasureSpace.volume ∧
      MeasureTheory.Integrable (fun q => ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q) *
        Real.log ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q))
        MeasureTheory.MeasureSpace.volume ∧
      0 < (∫ q : ℝ, q ^ 2 * ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q)) -
          (∫ q : ℝ, q * ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q)) ^ 2 ∧
      0 < (∫ q : ℝ, q ^ 2 * ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q)) -
          (∫ q : ℝ, q * ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q)) ^ 2 ∧
      0 < ((∫ q : ℝ, q ^ 2 * ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q)) -
            (∫ q : ℝ, q * ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q)) ^ 2) *
          ((∫ q : ℝ, q ^ 2 * ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q)) -
            (∫ q : ℝ, q * ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q)) ^ 2) -
          (((∫ q : ℝ, q ^ 2 * ((1 / 2 : ℝ) * gDens (1 / 2) 10 q + (1 - 1 / 2) * gDens (1 / 2) (-10) q)) -
              (∫ q : ℝ, q * ((1 / 2 : ℝ) * gDens (1 / 2) 10 q + (1 - 1 / 2) * gDens (1 / 2) (-10) q)) ^ 2 -
            ((∫ q : ℝ, q ^ 2 * ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q)) -
              (∫ q : ℝ, q * ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q)) ^ 2) -
            ((∫ q : ℝ, q ^ 2 * ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q)) -
              (∫ q : ℝ, q * ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q)) ^ 2)) / 2) ^ 2 := by
    refine ⟨hmix_sq_int 1 5 one_pos, hmix_sq_int 1 5 one_pos,
      hmix_sq_int (1 / 2) 10 (by norm_num),
      by simpa only [hhalf] using hmix_ent.1,
      by simpa only [hhalf] using hmix_ent.1, ?_, ?_, ?_⟩
    · rw [hvar_mix 1 5 one_pos]; norm_num
    · rw [hvar_mix 1 5 one_pos]; norm_num
    · rw [hvar_mix 1 5 one_pos, hvar_mix (1 / 2) 10 (by norm_num)]; norm_num
  have hineq := hmain hdefL hdefR hdefM
  rw [hvar_g 1 5 one_pos, hvar_g (1 / 2) 10 (by norm_num),
    hvar_g 1 (-5) one_pos, hvar_g (1 / 2) (-10) (by norm_num),
    hvar_mix 1 5 one_pos, hvar_mix (1 / 2) 10 (by norm_num),
    gDens_integral_entropy 1 5 one_pos, gDens_integral_entropy 1 (-5) one_pos] at hineq
  have hlog1 : Real.log ((1 / (2 * 1 : ℝ)) * (1 / (2 * 1)) /
      ((1 / (2 * 1)) * (1 / (2 * 1)) - ((1 / (2 * (1 / 2)) - 1 / (2 * 1) - 1 / (2 * 1)) / 2) ^ 2)) = 0 := by
    norm_num
  rw [hlog1] at hineq
  have hratio : ((5 : ℝ) ^ 2 + 1 / (2 * 1)) * (5 ^ 2 + 1 / (2 * 1)) /
      ((5 ^ 2 + 1 / (2 * 1)) * (5 ^ 2 + 1 / (2 * 1)) -
        ((10 ^ 2 + 1 / (2 * (1 / 2)) - (5 ^ 2 + 1 / (2 * 1)) - (5 ^ 2 + 1 / (2 * 1))) / 2) ^ 2) =
      (2601 : ℝ) / 101 := by
    norm_num
  rw [hratio] at hineq
  have hbound : Real.log (1 / Real.sqrt (Real.pi / 1)) - 1 / 2 - Real.log 2 ≤
      ∫ q : ℝ, ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q) *
        Real.log ((1 / 2 : ℝ) * gDens 1 5 q + (1 - 1 / 2) * gDens 1 (-5) q) := by
    have hb := hmix_ent.2
    rw [gDens_integral_entropy 1 5 one_pos, gDens_integral_entropy 1 (-5) one_pos] at hb
    simpa only [hhalf] using (by linarith : Real.log (1 / Real.sqrt (Real.pi / 1)) - 1 / 2 - Real.log 2 ≤ _)
  have hlog_gt : 4 * Real.log 2 < Real.log ((2601 : ℝ) / 101) := by
    have h4 : 4 * Real.log 2 = Real.log (2 ^ (4 : ℕ) : ℝ) := by
      rw [Real.log_pow]; norm_num
    rw [h4]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

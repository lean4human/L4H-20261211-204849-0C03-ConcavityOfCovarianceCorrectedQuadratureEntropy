import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (hbar : ℝ), 0 < hbar →
    let integral (f : ℝ → ℝ) : ℝ :=
      MeasureTheory.integral MeasureTheory.MeasureSpace.volume f
    let finite (f : ℝ → ℝ) : Prop :=
      MeasureTheory.Integrable f MeasureTheory.MeasureSpace.volume
    let fourier (chirp : ℝ) (wave : ℝ → ℂ) (p : ℝ) : ℂ :=
      (MeasureTheory.integral MeasureTheory.MeasureSpace.volume (fun x : ℝ =>
        Complex.exp ((((chirp * x ^ 2 / 2 - p * x) / hbar : ℝ) : ℂ) * Complex.I) * wave x)) /
        (↑(Real.sqrt (2 * Real.pi * hbar)) : ℂ)
    let validEnsemble (weights : ℕ → ℝ) (waves : ℕ → ℝ → ℂ) : Prop :=
      (∀ i, 0 ≤ weights i) ∧ Summable weights ∧ tsum weights = 1 ∧
      (∀ i, MeasureTheory.Integrable (waves i) MeasureTheory.MeasureSpace.volume ∧
        finite (fun x => ‖waves i x‖ ^ 2) ∧ integral (fun x => ‖waves i x‖ ^ 2) = 1)
    let density (weights : ℕ → ℝ) (waves : ℕ → ℝ → ℂ) (q : ℝ) : ℝ :=
      tsum (fun i : ℕ => weights i * ‖waves i q‖ ^ 2)
    let quadratureLaws (weights : ℕ → ℝ) (waves : ℕ → ℝ → ℂ) :
        (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
      (density weights waves, density weights (fun i => fourier 0 (waves i)),
        density weights (fun i => fourier 1 (waves i)))
    let mixDensity (weight : ℝ) (f g : ℝ → ℝ) (q : ℝ) : ℝ :=
      weight * f q + (1 - weight) * g q
    let variance (f : ℝ → ℝ) : ℝ :=
      integral (fun q => q ^ 2 * f q) - (integral (fun q => q * f q)) ^ 2
    let covariance (laws : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) : ℝ :=
      (variance laws.2.2 - variance laws.1 - variance laws.2.1) / 2
    let determinant (laws : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) : ℝ :=
      variance laws.1 * variance laws.2.1 - covariance laws ^ 2
    let entropyIntegrand (f : ℝ → ℝ) (q : ℝ) : ℝ := f q * Real.log (f q)
    let defined (laws : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
      finite (fun q => q ^ 2 * laws.1 q) ∧
      finite (fun q => q ^ 2 * laws.2.1 q) ∧
      finite (fun q => q ^ 2 * laws.2.2 q) ∧
      finite (entropyIntegrand laws.1) ∧ finite (entropyIntegrand laws.2.1) ∧
      0 < variance laws.1 ∧ 0 < variance laws.2.1 ∧ 0 < determinant laws
    let functional (laws : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) : ℝ :=
      -(integral (entropyIntegrand laws.1)) - integral (entropyIntegrand laws.2.1) -
        (1 / 2 : ℝ) * Real.log (variance laws.1 * variance laws.2.1 / determinant laws)
    ∀ (weightsOne weightsTwo : ℕ → ℝ) (wavesOne wavesTwo : ℕ → ℝ → ℂ) (weight : ℝ),
      validEnsemble weightsOne wavesOne → validEnsemble weightsTwo wavesTwo →
      0 ≤ weight → weight ≤ 1 →
      let leftLaws := quadratureLaws weightsOne wavesOne
      let rightLaws := quadratureLaws weightsTwo wavesTwo
      let mixedLaws := (mixDensity weight leftLaws.1 rightLaws.1,
        mixDensity weight leftLaws.2.1 rightLaws.2.1, mixDensity weight leftLaws.2.2 rightLaws.2.2)
      defined leftLaws → defined rightLaws → defined mixedLaws →
        weight * functional leftLaws + (1 - weight) * functional rightLaws ≤ functional mixedLaws

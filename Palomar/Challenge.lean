/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import Mathlib

/-!
# Challenge: Fractional Calderón Problem (Ghosh–Salo–Uhlmann 2020 & Harrach–Lin 2019)

Self-contained variational formulation on spatial `L²(ℝᵈ)` using Mathlib's unitary Plancherel
transform `Lp.fourierTransformₗᵢ`, covering ALL dimensions `d ≥ 1` and ALL fractional exponents
`0 < s < 1`.

**Test-space convention:** `IsHtilde d s Ω u` defines `H̃^s_ae(Ω) = {u ∈ H^s(ℝᵈ) : u = 0 a.e. on Ωᶜ}`.
On bounded Lipschitz (or smooth) open domains `Ω`, this space coincides with the `H^s(ℝᵈ)` closure
of `C_c^∞(Ω)` used in Ghosh–Salo–Uhlmann (*Analysis & PDE* 2020) and Harrach–Lin (*SIAM J. Math.
Anal.* 2019); on irregular domains with measure-zero interior slits (when `s > 1/2`), the
a.e.-vanishing space can be strictly larger.

1. `fractional_poincare_inequality`: explicit fractional Poincaré inequality on `H̃^s_ae(Ω)` for
   measurable `Ω ⊆ closedBall 0 R`.
2. `fractional_dirichlet_wellposed`: unique existence of weak solutions `u ∈ H^s(ℝᵈ)` to
   `(-Δ)^s u + q u = 0` in measurable `Ω ⊆ closedBall 0 R` with exterior value `g ∈ H^s(ℝᵈ)`.
3. `nonlocal_runge_approximation_density`: Ghosh–Salo–Uhlmann (*Analysis & PDE* 2020) nonlocal
   Runge approximation density in `L²(Ω)` from nonempty open exterior sets `W ⊆ (closedBall 0 R)ᶜ`
   lying outside the enclosing ball `closedBall 0 R ⊇ Ω`.
4. `fractional_calderon_gsu_global_uniqueness`: Ghosh–Salo–Uhlmann (*Analysis & PDE* 2020) global
   `L^∞` uniqueness from exterior Dirichlet-to-Neumann forms on nonempty open sets
   `W₁, W₂ ⊆ (closedBall 0 R)ᶜ` outside the enclosing ball `closedBall 0 R ⊇ Ω`.
5. `fractional_calderon_gsu_pointwise_uniqueness`: pointwise uniqueness for continuous potentials.
6. `fractional_calderon_monotonicity`: Harrach–Lin (2019) two-sided monotonicity inequalities on
   measurable `Ω ⊆ closedBall 0 R`.
7. `fractional_calderon_single_measurement_stability`: specialization of the Harrach–Lin (2019)
   monotonicity inequalities to two nonnegative constant potentials `c₁, c₂ ≥ 0`, giving explicit
   pair-dependent single-measurement Lipschitz stability from any nonzero smooth compactly
   supported (Schwartz) exterior source `φ ∈ 𝓢(ℝᵈ, ℂ)` supported in `closedBall b r` with
   `R + r < ‖b‖`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Metric Set Filter
open scoped SchwartzMap

namespace FractionalCalderonGSUChallenge

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Exact normalization constant `c_{d,s} = 4^s s Γ(d/2 + s) / (π^{d/2} Γ(1 - s))`. -/
noncomputable def fractionalLaplacianConst (d : ℕ) (s : ℝ) : ℝ :=
  (4 : ℝ) ^ s * s * Real.Gamma ((d : ℝ) / 2 + s) /
    (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (1 - s))

/-- Explicit fractional Poincaré constant on `closedBall (0 : Rd d) R`. -/
noncomputable def fractionalPoincareConst (d : ℕ) (s R : ℝ) : ℝ :=
  (fractionalLaplacianConst d s / 2) * (5 * R) ^ (-((d : ℝ) + 2 * s)) *
    (volume (Metric.ball (0 : Rd d) R)).toReal

/-- Spatial `L²` function `u` belongs to `H^s(ℝᵈ)` iff `(2π‖ξ‖)^{2s} ‖û(ξ)‖²` is integrable. -/
def IsHs (d : ℕ) (s : ℝ) (u : Lp ℂ 2 (volume : Measure (Rd d))) : Prop :=
  Integrable
    (fun ξ : Rd d =>
      (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(Lp.fourierTransformₗᵢ (Rd d) ℂ u : Rd d → ℂ) ξ‖ ^ 2)
    volume

/-- `u ∈ H̃^s_ae(Ω)`: `u ∈ H^s(ℝᵈ)` and `u = 0` a.e. on `Ωᶜ`. Coincides with the `H^s(ℝᵈ)`
closure of `C_c^∞(Ω)` on bounded Lipschitz open domains `Ω`. -/
def IsHtilde (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) (u : Lp ℂ 2 (volume : Measure (Rd d))) : Prop :=
  IsHs d s u ∧ (u : Rd d → ℂ) =ᵐ[volume.restrict Ωᶜ] 0

/-- Fractional Schrödinger sesquilinear form
`B_q(u, v) = ∫ (2π‖ξ‖)^{2s} û(ξ) conj(v̂(ξ)) dξ + ∫_Ω q(x) u(x) conj(v(x)) dx`. -/
noncomputable def fracSesqForm (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) (q : Rd d → ℂ)
    (u v : Lp ℂ 2 (volume : Measure (Rd d))) : ℂ :=
  (∫ ξ : Rd d,
      (((2 * Real.pi * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ (Rd d) ℂ u : Rd d → ℂ) ξ *
        starRingEnd ℂ ((Lp.fourierTransformₗᵢ (Rd d) ℂ v : Rd d → ℂ) ξ)) +
    (∫ x in Ω, q x * (u : Rd d → ℂ) x * starRingEnd ℂ ((v : Rd d → ℂ) x))

/-- `u ∈ H^s(ℝᵈ)` is a weak solution to `(-Δ)^s u + q u = 0` in `Ω` with exterior datum `g`
iff `u - g ∈ H̃^s_ae(Ω)` and `B_q(u, w) = 0` for all `w ∈ H̃^s_ae(Ω)`. -/
def IsWeakFracSol (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) (q : Rd d → ℂ)
    (g u : Lp ℂ 2 (volume : Measure (Rd d))) : Prop :=
  IsHs d s u ∧ IsHtilde d s Ω (u - g) ∧
    ∀ w : Lp ℂ 2 (volume : Measure (Rd d)), IsHtilde d s Ω w → fracSesqForm d s Ω q u w = 0

/-- **Explicit Fractional Poincaré Inequality (`∀ d ≥ 1`, `∀ 0 < s < 1`):**
for measurable `Ω ⊆ closedBall 0 R` and `u ∈ H̃^s_ae(Ω)`,
`C_P(d, s, R) ‖u‖_{L²}² ≤ ∫ (2π‖ξ‖)^{2s} ‖û(ξ)‖²`. -/
theorem fractional_poincare_inequality (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {Ω : Set (Rd d)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {u : Lp ℂ 2 (volume : Measure (Rd d))} (hu : IsHtilde d s Ω u) :
    fractionalPoincareConst d s R * ‖u‖ ^ 2 ≤
      ∫ ξ : Rd d,
        (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(Lp.fourierTransformₗᵢ (Rd d) ℂ u : Rd d → ℂ) ξ‖ ^ 2 := by
  sorry

/-- **Fractional Dirichlet Problem Well-Posedness (`∀ d ≥ 1`, `∀ 0 < s < 1`):**
for any measurable `Ω ⊆ closedBall 0 R`, every exterior datum `g ∈ H^s(ℝᵈ)` admits a unique weak
solution `u ∈ H^s(ℝᵈ)` to `(-Δ)^s u + q u = 0` in `Ω`, `u = g` a.e. in `Ωᶜ`, for any bounded
accretive `q ∈ L^∞(Ω, ℂ)`. -/
theorem fractional_dirichlet_wellposed (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {Ω : Set (Rd d)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re)
    {g : Lp ℂ 2 (volume : Measure (Rd d))} (hg : IsHs d s g) :
    ∃! u : Lp ℂ 2 (volume : Measure (Rd d)), IsWeakFracSol d s Ω q g u := by
  sorry

/-- **Nonlocal Runge Approximation Density (Ghosh–Salo–Uhlmann, *Analysis & PDE* 2020):**
for any open bounded `Ω ⊆ closedBall 0 R` and any nonempty open exterior set
`W ⊆ (closedBall 0 R)ᶜ` lying outside the enclosing ball `closedBall 0 R`, weak solutions with
smooth compactly supported (Schwartz) exterior data `φ ∈ 𝓢(ℝᵈ, ℂ)` supported in `W` are dense
in `L²(Ω)`. -/
theorem nonlocal_runge_approximation_density (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_open : IsOpen Ω) (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re)
    {W : Set (Rd d)} (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    (hW_disj : W ⊆ (closedBall (0 : Rd d) R)ᶜ)
    (f : Lp ℂ 2 (volume.restrict Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : 𝓢(Rd d, ℂ)) (u : Lp ℂ 2 (volume : Measure (Rd d))),
      HasCompactSupport (φ : Rd d → ℂ) ∧
      tsupport (φ : Rd d → ℂ) ⊆ W ∧
      IsWeakFracSol d s Ω q (φ.toLp 2 (volume : Measure (Rd d))) u ∧
      (∫ x in Ω, ‖(u : Rd d → ℂ) x - (f : Rd d → ℂ) x‖ ^ 2) < ε ^ 2 := by
  sorry

/-- **Global Uniqueness for the Fractional Calderón Problem (Ghosh–Salo–Uhlmann, *Analysis & PDE* 2020):**
equal exterior Dirichlet-to-Neumann forms on nonempty open sets `W₁, W₂ ⊆ (closedBall 0 R)ᶜ`
lying outside the enclosing ball `closedBall 0 R ⊇ Ω` uniquely determine a bounded measurable
accretive potential `q` a.e. on `Ω`, for all `d ≥ 1` and `0 < s < 1`. -/
theorem fractional_calderon_gsu_global_uniqueness (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_open : IsOpen Ω) (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {W₁ W₂ : Set (Rd d)} (hW₁_open : IsOpen W₁) (hW₁_ne : W₁.Nonempty)
    (hW₁_disj : W₁ ⊆ (closedBall (0 : Rd d) R)ᶜ)
    (hW₂_open : IsOpen W₂) (hW₂_ne : W₂.Nonempty)
    (hW₂_disj : W₂ ⊆ (closedBall (0 : Rd d) R)ᶜ)
    {q₁ q₂ : Rd d → ℂ} {M₁ M₂ : ℝ}
    (hq₁_meas : AEStronglyMeasurable q₁ (volume.restrict Ω))
    (hq₁_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q₁ x‖ ≤ M₁) (hM₁ : 0 ≤ M₁)
    (hq₁_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q₁ x).re)
    (hq₂_meas : AEStronglyMeasurable q₂ (volume.restrict Ω))
    (hq₂_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q₂ x‖ ≤ M₂) (hM₂ : 0 ≤ M₂)
    (hq₂_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q₂ x).re)
    (hdn_eq : ∀ (φ₁ φ₂ : 𝓢(Rd d, ℂ)) (u₁ u₂ : Lp ℂ 2 (volume : Measure (Rd d))),
      HasCompactSupport (φ₁ : Rd d → ℂ) → tsupport (φ₁ : Rd d → ℂ) ⊆ W₁ →
      HasCompactSupport (φ₂ : Rd d → ℂ) → tsupport (φ₂ : Rd d → ℂ) ⊆ W₂ →
      IsWeakFracSol d s Ω q₁ (φ₁.toLp 2 (volume : Measure (Rd d))) u₁ →
      IsWeakFracSol d s Ω q₂ (φ₁.toLp 2 (volume : Measure (Rd d))) u₂ →
      fracSesqForm d s Ω q₁ u₁ (φ₂.toLp 2 (volume : Measure (Rd d))) =
        fracSesqForm d s Ω q₂ u₂ (φ₂.toLp 2 (volume : Measure (Rd d)))) :
    q₁ =ᵐ[volume.restrict Ω] q₂ := by
  sorry

/-- **Pointwise Global Uniqueness for Continuous Potentials:** if `q₁, q₂` are continuous on the
open set `Ω`, equal exterior Dirichlet-to-Neumann forms on `W₁ × W₂` imply `q₁ x = q₂ x` for
every `x ∈ Ω`. -/
theorem fractional_calderon_gsu_pointwise_uniqueness (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_open : IsOpen Ω) (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {W₁ W₂ : Set (Rd d)} (hW₁_open : IsOpen W₁) (hW₁_ne : W₁.Nonempty)
    (hW₁_disj : W₁ ⊆ (closedBall (0 : Rd d) R)ᶜ)
    (hW₂_open : IsOpen W₂) (hW₂_ne : W₂.Nonempty)
    (hW₂_disj : W₂ ⊆ (closedBall (0 : Rd d) R)ᶜ)
    {q₁ q₂ : Rd d → ℂ} {M₁ M₂ : ℝ}
    (hq₁_cont : ContinuousOn q₁ Ω)
    (hq₁_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q₁ x‖ ≤ M₁) (hM₁ : 0 ≤ M₁)
    (hq₁_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q₁ x).re)
    (hq₂_cont : ContinuousOn q₂ Ω)
    (hq₂_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q₂ x‖ ≤ M₂) (hM₂ : 0 ≤ M₂)
    (hq₂_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q₂ x).re)
    (hdn_eq : ∀ (φ₁ φ₂ : 𝓢(Rd d, ℂ)) (u₁ u₂ : Lp ℂ 2 (volume : Measure (Rd d))),
      HasCompactSupport (φ₁ : Rd d → ℂ) → tsupport (φ₁ : Rd d → ℂ) ⊆ W₁ →
      HasCompactSupport (φ₂ : Rd d → ℂ) → tsupport (φ₂ : Rd d → ℂ) ⊆ W₂ →
      IsWeakFracSol d s Ω q₁ (φ₁.toLp 2 (volume : Measure (Rd d))) u₁ →
      IsWeakFracSol d s Ω q₂ (φ₁.toLp 2 (volume : Measure (Rd d))) u₂ →
      fracSesqForm d s Ω q₁ u₁ (φ₂.toLp 2 (volume : Measure (Rd d))) =
        fracSesqForm d s Ω q₂ u₂ (φ₂.toLp 2 (volume : Measure (Rd d)))) :
    ∀ x ∈ Ω, q₁ x = q₂ x := by
  sorry

/-- **Harrach–Lin (2019) Two-Sided Monotonicity Inequalities:** for measurable `Ω ⊆ closedBall 0 R`,
real nonnegative bounded measurable potentials `q₁, q₂` on `Ω`, and weak solutions `u₁, u₂` for
exterior datum `g ∈ H^s(ℝᵈ)`,
`∫_Ω (q₁ - q₂) ‖u₁‖² ≤ Re(B_{q₁}(u₁, g) - B_{q₂}(u₂, g)) ≤ ∫_Ω (q₁ - q₂) ‖u₂‖²`. -/
theorem fractional_calderon_monotonicity (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {Ω : Set (Rd d)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {q₁ q₂ : Rd d → ℝ} {M₁ M₂ : ℝ}
    (hq₁_meas : AEStronglyMeasurable q₁ (volume.restrict Ω))
    (hq₁_bd : ∀ᵐ x ∂(volume.restrict Ω), |q₁ x| ≤ M₁) (hM₁ : 0 ≤ M₁)
    (hq₁_nn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ q₁ x)
    (hq₂_meas : AEStronglyMeasurable q₂ (volume.restrict Ω))
    (hq₂_bd : ∀ᵐ x ∂(volume.restrict Ω), |q₂ x| ≤ M₂) (hM₂ : 0 ≤ M₂)
    (hq₂_nn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ q₂ x)
    {g u₁ u₂ : Lp ℂ 2 (volume : Measure (Rd d))} (hg : IsHs d s g)
    (hu₁ : IsWeakFracSol d s Ω (fun x => (q₁ x : ℂ)) g u₁)
    (hu₂ : IsWeakFracSol d s Ω (fun x => (q₂ x : ℂ)) g u₂) :
    (∫ x in Ω, (q₁ x - q₂ x) * ‖(u₁ : Rd d → ℂ) x‖ ^ 2) ≤
      (fracSesqForm d s Ω (fun x => (q₁ x : ℂ)) u₁ g -
        fracSesqForm d s Ω (fun x => (q₂ x : ℂ)) u₂ g).re ∧
    (fracSesqForm d s Ω (fun x => (q₁ x : ℂ)) u₁ g -
      fracSesqForm d s Ω (fun x => (q₂ x : ℂ)) u₂ g).re ≤
      ∫ x in Ω, (q₁ x - q₂ x) * ‖(u₂ : Rd d → ℂ) x‖ ^ 2 := by
  sorry

/-- **Single-Measurement Constant-Potential Stability (specializing Harrach–Lin 2019 monotonicity):**
for any nonzero smooth compactly supported (Schwartz) exterior source `φ ∈ 𝓢(ℝᵈ, ℂ)` with
`tsupport φ ⊆ closedBall b r` strictly separated from the enclosing ball `closedBall 0 R ⊇ Ω` by
`R + r < ‖b‖`, and any two nonnegative constant potentials `c₁, c₂ ≥ 0`, the pair-dependent
interior energy floor `m = min (∫_Ω ‖u₁‖²) (∫_Ω ‖u₂‖²)` is strictly positive and satisfies
`|c₁ - c₂| ≤ m⁻¹ ‖B_{c₁}(u₁, φ) - B_{c₂}(u₂, φ)‖`. -/
theorem fractional_calderon_single_measurement_stability (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {b : Rd d} {r : ℝ} (hr : 0 < r) (hbr : R + r < ‖b‖)
    {φ : 𝓢(Rd d, ℂ)} (hφ_sub : tsupport (φ : Rd d → ℂ) ⊆ closedBall b r)
    {x₀ : Rd d} (hx₀ : φ x₀ ≠ 0)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {u₁ u₂ : Lp ℂ 2 (volume : Measure (Rd d))}
    (hu₁ : IsWeakFracSol d s Ω (fun _ => (c₁ : ℂ)) (φ.toLp 2 (volume : Measure (Rd d))) u₁)
    (hu₂ : IsWeakFracSol d s Ω (fun _ => (c₂ : ℂ)) (φ.toLp 2 (volume : Measure (Rd d))) u₂) :
    let m := min (∫ x in Ω, ‖(u₁ : Rd d → ℂ) x‖ ^ 2) (∫ x in Ω, ‖(u₂ : Rd d → ℂ) x‖ ^ 2)
    0 < m ∧
      |c₁ - c₂| ≤ m⁻¹ *
        ‖fracSesqForm d s Ω (fun _ => (c₁ : ℂ)) u₁ (φ.toLp 2 (volume : Measure (Rd d))) -
          fracSesqForm d s Ω (fun _ => (c₂ : ℂ)) u₂ (φ.toLp 2 (volume : Measure (Rd d)))‖ := by
  sorry

end FractionalCalderonGSUChallenge

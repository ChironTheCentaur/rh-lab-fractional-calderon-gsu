/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/

module

public import Mathlib
public import FractionalCalderonGSU

/-!
# Solution: Fractional Calderón Problem (Ghosh–Salo–Uhlmann 2020 & Harrach–Lin 2019)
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

/-- `u ∈ H̃^s(Ω)`: `u ∈ H^s(ℝᵈ)` and `u = 0` a.e. on `Ωᶜ`. -/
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
iff `u - g ∈ H̃^s(Ω)` and `B_q(u, w) = 0` for all `w ∈ H̃^s(Ω)`. -/
def IsWeakFracSol (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) (q : Rd d → ℂ)
    (g u : Lp ℂ 2 (volume : Measure (Rd d))) : Prop :=
  IsHs d s u ∧ IsHtilde d s Ω (u - g) ∧
    ∀ w : Lp ℂ 2 (volume : Measure (Rd d)), IsHtilde d s Ω w → fracSesqForm d s Ω q u w = 0

section Bridge

private lemma isHs_of_hsToL2 (d : ℕ) (s : ℝ) (U : FractionalCalderonGSU.HsSpace d s) :
    IsHs d s (FractionalCalderonGSU.hsToL2 d s U) := by
  have hu_hs : Integrable (fun ξ : Rd d => FractionalCalderonGSU.hsWeight d s ξ * ‖(U : Rd d → ℂ) ξ‖ ^ 2) volume := by
    have h1 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
    rw [FractionalCalderonGSU.integrable_hsMeasure_iff] at h1
    simpa only [smul_eq_mul] using h1
  have hu_2s : Integrable (fun ξ : Rd d => (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(U : Rd d → ℂ) ξ‖ ^ 2) volume := by
    refine hu_hs.mono'
      (((measurable_const.mul continuous_norm.measurable).pow_const (2 * s)).aestronglyMeasurable.mul
        (((Lp.aestronglyMeasurable U).mono_ac
          (FractionalCalderonGSU.volume_absolutelyContinuous_hsMeasure d s)).norm.pow 2))
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))]
    have hle : (2 * Real.pi * ‖ξ‖) ^ (2 * s) ≤ FractionalCalderonGSU.hsWeight d s ξ := by
      unfold FractionalCalderonGSU.hsWeight; linarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  refine hu_2s.congr ?_
  have hfou := FractionalCalderonGSU.fourier_hsToL2 d s U
  have hcoe := FractionalCalderonGSU.hsToFreqL2_coeFn d s U
  filter_upwards [hcoe] with ξ hξ
  rw [hfou, hξ]

private lemma exists_hsToL2_eq (d : ℕ) (s : ℝ) {u : Lp ℂ 2 (volume : Measure (Rd d))}
    (hu : IsHs d s u) :
    ∃ U : FractionalCalderonGSU.HsSpace d s, FractionalCalderonGSU.hsToL2 d s U = u := by
  set uhat : Lp ℂ 2 (volume : Measure (Rd d)) := Lp.fourierTransformₗᵢ (Rd d) ℂ u
  have hl2 : Integrable (fun ξ : Rd d => ‖(uhat : Rd d → ℂ) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable uhat)).mp (Lp.memLp uhat)
  have hwt : Integrable (fun ξ : Rd d => FractionalCalderonGSU.hsWeight d s ξ • ‖(uhat : Rd d → ℂ) ξ‖ ^ 2) volume := by
    have hsum : Integrable (fun ξ : Rd d =>
        ‖(uhat : Rd d → ℂ) ξ‖ ^ 2 + (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(uhat : Rd d → ℂ) ξ‖ ^ 2) volume :=
      hl2.add hu
    refine hsum.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only
    unfold FractionalCalderonGSU.hsWeight
    rw [smul_eq_mul]; ring
  have hmem : MemLp (uhat : Rd d → ℂ) 2 (FractionalCalderonGSU.hsMeasure d s) := by
    rw [memLp_two_iff_integrable_sq_norm
      ((Lp.aestronglyMeasurable uhat).mono_ac (FractionalCalderonGSU.hsMeasure_absolutelyContinuous_volume d s))]
    exact (FractionalCalderonGSU.integrable_hsMeasure_iff d s _).mpr hwt
  refine ⟨hmem.toLp (uhat : Rd d → ℂ), ?_⟩
  apply (Lp.fourierTransformₗᵢ (Rd d) ℂ).injective
  rw [FractionalCalderonGSU.fourier_hsToL2]
  apply Lp.ext
  have h1 := FractionalCalderonGSU.hsToFreqL2_coeFn d s (hmem.toLp (uhat : Rd d → ℂ))
  have h2 := (FractionalCalderonGSU.volume_absolutelyContinuous_hsMeasure d s).ae_eq hmem.coeFn_toLp
  exact h1.trans h2

private lemma isHtilde_iff_mem_Htilde (d : ℕ) (s : ℝ) (Ω : Set (Rd d))
    (U : FractionalCalderonGSU.HsSpace d s) :
    IsHtilde d s Ω (FractionalCalderonGSU.hsToL2 d s U) ↔
      U ∈ FractionalCalderonGSU.Htilde d s Ω := by
  rw [FractionalCalderonGSU.mem_Htilde_iff]
  exact ⟨fun h => h.2, fun h => ⟨isHs_of_hsToL2 d s U, h⟩⟩

private lemma fracSesqForm_hsToL2 (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) (q : Rd d → ℂ)
    (U V : FractionalCalderonGSU.HsSpace d s) :
    fracSesqForm d s Ω q (FractionalCalderonGSU.hsToL2 d s U) (FractionalCalderonGSU.hsToL2 d s V) =
      FractionalCalderonGSU.fracSesqForm d s Ω q U V := by
  unfold fracSesqForm FractionalCalderonGSU.fracSesqForm
  congr 1
  refine integral_congr_ae ?_
  rw [FractionalCalderonGSU.fourier_hsToL2, FractionalCalderonGSU.fourier_hsToL2]
  filter_upwards [FractionalCalderonGSU.hsToFreqL2_coeFn d s U,
    FractionalCalderonGSU.hsToFreqL2_coeFn d s V] with ξ hU hV
  rw [hU, hV]

private lemma isWeakFracSol_iff_eq_poissonSol (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {Ω : Set (Rd d)}
    (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re)
    (G : FractionalCalderonGSU.HsSpace d s)
    (u : Lp ℂ 2 (volume : Measure (Rd d))) :
    IsWeakFracSol d s Ω q (FractionalCalderonGSU.hsToL2 d s G) u ↔
      u = FractionalCalderonGSU.hsToL2 d s
        (FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G) := by
  constructor
  · rintro ⟨hu_hs, hsub, hweak⟩
    obtain ⟨U, rfl⟩ := exists_hsToL2_eq d s hu_hs
    have hU_sub : U - G ∈ FractionalCalderonGSU.Htilde d s Ω := by
      rw [← isHtilde_iff_mem_Htilde, map_sub]
      exact hsub
    have hU_weak : ∀ W ∈ FractionalCalderonGSU.Htilde d s Ω,
        FractionalCalderonGSU.fracSesqForm d s Ω q U W = 0 := by
      intro W hW
      rw [← fracSesqForm_hsToL2]
      exact hweak _ ((isHtilde_iff_mem_Htilde d s Ω W).mpr hW)
    have hU_eq := FractionalCalderonGSU.poissonSol_unique d hd hs0 hs1 hR hΩ_sub
      hq_meas hq_bd hM_nn hq_re G U hU_sub hU_weak
    rw [hU_eq]
  · rintro rfl
    set U := FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G
    refine ⟨isHs_of_hsToL2 d s U, ?_, ?_⟩
    · rw [← map_sub, isHtilde_iff_mem_Htilde]
      exact FractionalCalderonGSU.poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G
    · intro w hw
      obtain ⟨W, rfl⟩ := exists_hsToL2_eq d s hw.1
      rw [fracSesqForm_hsToL2]
      exact FractionalCalderonGSU.poissonSol_weak d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G
        ((isHtilde_iff_mem_Htilde d s Ω W).mp hw)

private lemma poissonSol_add (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {Ω : Set (Rd d)}
    (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re)
    (G₁ G₂ : FractionalCalderonGSU.HsSpace d s) :
    FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re (G₁ + G₂) =
      FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G₁ +
        FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G₂ := by
  symm
  refine FractionalCalderonGSU.poissonSol_unique d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re
    (G₁ + G₂) _ ?_ ?_
  · have h1 := FractionalCalderonGSU.poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G₁
    have h2 := FractionalCalderonGSU.poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G₂
    have heq : (FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G₁ +
        FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G₂) - (G₁ + G₂) =
        (FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G₁ - G₁) +
        (FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G₂ - G₂) := by abel
    rw [heq]
    exact (FractionalCalderonGSU.Htilde d s Ω).add_mem h1 h2
  · intro w hw
    rw [FractionalCalderonGSU.fracSesqForm_add_left d s Ω hq_meas hq_bd hM_nn,
      FractionalCalderonGSU.poissonSol_weak d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G₁ hw,
      FractionalCalderonGSU.poissonSol_weak d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G₂ hw,
      add_zero]

private lemma poissonSol_smul (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {Ω : Set (Rd d)}
    (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re)
    (c : ℂ) (G : FractionalCalderonGSU.HsSpace d s) :
    FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re (c • G) =
      c • FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G := by
  symm
  refine FractionalCalderonGSU.poissonSol_unique d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re
    (c • G) _ ?_ ?_
  · rw [← smul_sub]
    exact (FractionalCalderonGSU.Htilde d s Ω).smul_mem c
      (FractionalCalderonGSU.poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G)
  · intro w hw
    rw [FractionalCalderonGSU.fracSesqForm_smul_left d s Ω hq_meas hq_bd hM_nn,
      FractionalCalderonGSU.poissonSol_weak d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G hw,
      mul_zero]

private lemma schwartzToHs_zero (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    FractionalCalderonGSU.schwartzToHs d hs0 hs1 0 = 0 := by
  apply FractionalCalderonGSU.hsToL2_injective d s
  rw [FractionalCalderonGSU.hsToL2_schwartzToHs, map_zero]
  apply Lp.ext
  exact ((0 : 𝓢(Rd d, ℂ)).coeFn_toLp 2 (volume : Measure (Rd d))).trans
    (Lp.coeFn_zero ℂ 2 (volume : Measure (Rd d))).symm

private lemma schwartzToHs_add (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (φ₁ φ₂ : 𝓢(Rd d, ℂ)) :
    FractionalCalderonGSU.schwartzToHs d hs0 hs1 (φ₁ + φ₂) =
      FractionalCalderonGSU.schwartzToHs d hs0 hs1 φ₁ +
        FractionalCalderonGSU.schwartzToHs d hs0 hs1 φ₂ := by
  apply FractionalCalderonGSU.hsToL2_injective d s
  rw [map_add, FractionalCalderonGSU.hsToL2_schwartzToHs,
    FractionalCalderonGSU.hsToL2_schwartzToHs, FractionalCalderonGSU.hsToL2_schwartzToHs]
  apply Lp.ext
  filter_upwards [(φ₁ + φ₂).coeFn_toLp 2 (volume : Measure (Rd d)),
    φ₁.coeFn_toLp 2 (volume : Measure (Rd d)),
    φ₂.coeFn_toLp 2 (volume : Measure (Rd d)),
    Lp.coeFn_add (φ₁.toLp 2 (volume : Measure (Rd d))) (φ₂.toLp 2 (volume : Measure (Rd d)))]
    with x h12 h1 h2 ha
  rw [h12, ha, Pi.add_apply, h1, h2]; rfl

private lemma schwartzToHs_smul (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (c : ℂ) (φ : 𝓢(Rd d, ℂ)) :
    FractionalCalderonGSU.schwartzToHs d hs0 hs1 (c • φ) =
      c • FractionalCalderonGSU.schwartzToHs d hs0 hs1 φ := by
  apply FractionalCalderonGSU.hsToL2_injective d s
  rw [map_smul, FractionalCalderonGSU.hsToL2_schwartzToHs,
    FractionalCalderonGSU.hsToL2_schwartzToHs]
  apply Lp.ext
  filter_upwards [(c • φ).coeFn_toLp 2 (volume : Measure (Rd d)),
    φ.coeFn_toLp 2 (volume : Measure (Rd d)),
    Lp.coeFn_smul c (φ.toLp 2 (volume : Measure (Rd d)))]
    with x hc h1 hs
  rw [hc, hs, Pi.smul_apply, h1]; rfl

private lemma l2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖(f : α → ℂ) x‖ ^ 2 ∂μ := by
  have hre : ‖f‖ ^ 2 = (inner ℂ f f).re := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, L2.inner_def, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner f f)]
  congr 1; funext x
  rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma integral_restrict_norm_sq_eq (d : ℕ) (Ω : Set (Rd d))
    (u : Lp ℂ 2 (volume : Measure (Rd d))) :
    ‖FractionalCalderonGSU.lpRestrict d Ω u‖ ^ 2 = ∫ x in Ω, ‖(u : Rd d → ℂ) x‖ ^ 2 := by
  rw [l2_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [FractionalCalderonGSU.lpRestrict_coeFn d Ω u] with x hx
  rw [hx]

end Bridge

/-- **Explicit Fractional Poincaré Inequality (`∀ d ≥ 1`, `∀ 0 < s < 1`).** -/
theorem fractional_poincare_inequality (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {Ω : Set (Rd d)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {u : Lp ℂ 2 (volume : Measure (Rd d))} (hu : IsHtilde d s Ω u) :
    fractionalPoincareConst d s R * ‖u‖ ^ 2 ≤
      ∫ ξ : Rd d,
        (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(Lp.fourierTransformₗᵢ (Rd d) ℂ u : Rd d → ℂ) ξ‖ ^ 2 := by
  let _ := hΩ_meas
  obtain ⟨U, rfl⟩ := exists_hsToL2_eq d s hu.1
  have hU : U ∈ FractionalCalderonGSU.Htilde d s Ω := (isHtilde_iff_mem_Htilde d s Ω U).mp hu
  have h := FractionalCalderonGSU.fractional_poincare_on_Htilde d hd hs0 hs1 hR hΩ_sub hU
  have heq : (∫ ξ : Rd d, (2 * Real.pi * ‖ξ‖) ^ (2 * s) * ‖(U : Rd d → ℂ) ξ‖ ^ 2) =
      ∫ ξ : Rd d, (2 * Real.pi * ‖ξ‖) ^ (2 * s) *
        ‖(Lp.fourierTransformₗᵢ (Rd d) ℂ (FractionalCalderonGSU.hsToL2 d s U) : Rd d → ℂ) ξ‖ ^ 2 := by
    rw [FractionalCalderonGSU.fourier_hsToL2]
    refine integral_congr_ae ?_
    filter_upwards [FractionalCalderonGSU.hsToFreqL2_coeFn d s U] with ξ hξ
    rw [hξ]
  rw [← heq]
  exact h

/-- **Fractional Dirichlet Problem Well-Posedness (`∀ d ≥ 1`, `∀ 0 < s < 1`).** -/
theorem fractional_dirichlet_wellposed (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {Ω : Set (Rd d)}
    (hΩ_meas : MeasurableSet Ω) (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re)
    {g : Lp ℂ 2 (volume : Measure (Rd d))} (hg : IsHs d s g) :
    ∃! u : Lp ℂ 2 (volume : Measure (Rd d)), IsWeakFracSol d s Ω q g u := by
  let _ := hΩ_meas
  obtain ⟨G, rfl⟩ := exists_hsToL2_eq d s hg
  refine ⟨FractionalCalderonGSU.hsToL2 d s
      (FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G),
    (isWeakFracSol_iff_eq_poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G _).mpr rfl,
    fun u hu => (isWeakFracSol_iff_eq_poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re G u).mp hu⟩

/-- **Nonlocal Runge Approximation Density (Ghosh–Salo–Uhlmann, *Analysis & PDE* 2020).** -/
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
  set Sset : Set (Lp ℂ 2 (volume.restrict Ω)) :=
    {h | ∃ φ : 𝓢(Rd d, ℂ), HasCompactSupport (φ : Rd d → ℂ) ∧ tsupport (φ : Rd d → ℂ) ⊆ W ∧
      h = FractionalCalderonGSU.lpRestrict d Ω (FractionalCalderonGSU.hsToL2 d s
        (FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re
          (FractionalCalderonGSU.schwartzToHs d hs0 hs1 φ)))}
  have hdense := FractionalCalderonGSU.nonlocal_runge_approximation_density d hd hs0 hs1 hR
    hΩ_open hΩ_sub hq_meas hq_bd hM_nn hq_re hW_open hW_ne hW_disj
  have hf_mem : f ∈ (Submodule.span ℂ Sset).topologicalClosure := by
    rw [hdense]; trivial
  have hclos : f ∈ closure (Submodule.span ℂ Sset : Set (Lp ℂ 2 (volume.restrict Ω))) := hf_mem
  obtain ⟨h, hh_span, hdist⟩ := Metric.mem_closure_iff.mp hclos ε hε
  -- Every element of `Submodule.span ℂ Sset` is itself in `Sset` by linearity of `poissonSol` & `schwartzToHs`!
  have hh_mem : h ∈ Sset := by
    refine Submodule.span_induction (p := fun y _ => y ∈ Sset)
      (fun y hy => hy) ?_ ?_ ?_ hh_span
    · have hts0 : tsupport ((0 : 𝓢(Rd d, ℂ)) : Rd d → ℂ) ⊆ W := by
        have : Function.support ((0 : 𝓢(Rd d, ℂ)) : Rd d → ℂ) = ∅ := by
          ext x; simp
        simp [tsupport, this]
      have hc0 : HasCompactSupport ((0 : 𝓢(Rd d, ℂ)) : Rd d → ℂ) := by
        have : Function.support ((0 : 𝓢(Rd d, ℂ)) : Rd d → ℂ) = ∅ := by
          ext x; simp
        simp [HasCompactSupport, tsupport, this]
      refine ⟨0, hc0, hts0, ?_⟩
      rw [schwartzToHs_zero]
      have hp0 : FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re 0 = 0 := by
        have := poissonSol_smul d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re 0 0
        simpa using this
      rw [hp0, map_zero, map_zero]
    · rintro _ _ _ _ ⟨φ₁, hc₁, hw₁, rfl⟩ ⟨φ₂, hc₂, hw₂, rfl⟩
      have hsupp_sub : Function.support ((φ₁ + φ₂ : 𝓢(Rd d, ℂ)) : Rd d → ℂ) ⊆
          Function.support (φ₁ : Rd d → ℂ) ∪ Function.support (φ₂ : Rd d → ℂ) := by
        intro x hx
        simp only [Function.mem_support, ne_eq, add_apply, mem_union] at hx ⊢
        by_contra h
        push Not at h
        exact hx (by rw [h.1, h.2, add_zero])
      have htsupp : tsupport ((φ₁ + φ₂ : 𝓢(Rd d, ℂ)) : Rd d → ℂ) ⊆
          tsupport (φ₁ : Rd d → ℂ) ∪ tsupport (φ₂ : Rd d → ℂ) := by
        calc tsupport ((φ₁ + φ₂ : 𝓢(Rd d, ℂ)) : Rd d → ℂ)
            ⊆ closure (Function.support (φ₁ : Rd d → ℂ) ∪ Function.support (φ₂ : Rd d → ℂ)) :=
              closure_mono hsupp_sub
          _ = tsupport (φ₁ : Rd d → ℂ) ∪ tsupport (φ₂ : Rd d → ℂ) := closure_union
      have hc12 : HasCompactSupport ((φ₁ + φ₂ : 𝓢(Rd d, ℂ)) : Rd d → ℂ) :=
        (hc₁.isCompact.union hc₂.isCompact).of_isClosed_subset (isClosed_tsupport _) htsupp
      refine ⟨φ₁ + φ₂, hc12, htsupp.trans (union_subset hw₁ hw₂), ?_⟩
      rw [schwartzToHs_add, poissonSol_add, map_add, map_add]
    · rintro c _ _ ⟨φ, hc, hw, rfl⟩
      have hsupp_sub : Function.support ((c • φ : 𝓢(Rd d, ℂ)) : Rd d → ℂ) ⊆
          Function.support (φ : Rd d → ℂ) := by
        intro x hx
        simp only [Function.mem_support, ne_eq, smul_apply, smul_eq_mul] at hx ⊢
        exact right_ne_zero_of_mul hx
      have htsupp : tsupport ((c • φ : 𝓢(Rd d, ℂ)) : Rd d → ℂ) ⊆ tsupport (φ : Rd d → ℂ) :=
        closure_mono hsupp_sub
      have hcc : HasCompactSupport ((c • φ : 𝓢(Rd d, ℂ)) : Rd d → ℂ) :=
        hc.isCompact.of_isClosed_subset (isClosed_tsupport _) htsupp
      refine ⟨c • φ, hcc, htsupp.trans hw, ?_⟩
      rw [schwartzToHs_smul, poissonSol_smul, map_smul, map_smul]
  rcases hh_mem with ⟨φ, hφ_c, hφ_w, rfl⟩
  set U := FractionalCalderonGSU.poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re
    (FractionalCalderonGSU.schwartzToHs d hs0 hs1 φ)
  refine ⟨φ, FractionalCalderonGSU.hsToL2 d s U, hφ_c, hφ_w, ?_, ?_⟩
  · rw [← FractionalCalderonGSU.hsToL2_schwartzToHs d hs0 hs1 φ,
      isWeakFracSol_iff_eq_poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re]
  · have hnorm_lt : ‖FractionalCalderonGSU.lpRestrict d Ω (FractionalCalderonGSU.hsToL2 d s U) - f‖ < ε := by
      rwa [dist_eq_norm, norm_sub_rev] at hdist
    have hsq_lt : ‖FractionalCalderonGSU.lpRestrict d Ω (FractionalCalderonGSU.hsToL2 d s U) - f‖ ^ 2 < ε ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (FractionalCalderonGSU.lpRestrict d Ω (FractionalCalderonGSU.hsToL2 d s U) - f)]) hnorm_lt
    have hint_eq : (∫ x in Ω, ‖(FractionalCalderonGSU.hsToL2 d s U : Rd d → ℂ) x - (f : Rd d → ℂ) x‖ ^ 2) =
        ‖FractionalCalderonGSU.lpRestrict d Ω (FractionalCalderonGSU.hsToL2 d s U) - f‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (FractionalCalderonGSU.lpRestrict d Ω (FractionalCalderonGSU.hsToL2 d s U)) f,
        FractionalCalderonGSU.lpRestrict_coeFn d Ω (FractionalCalderonGSU.hsToL2 d s U)] with x hsub hres
      rw [hsub, Pi.sub_apply, hres]
    rwa [hint_eq]

/-- **Global Uniqueness for the Fractional Calderón Problem (Ghosh–Salo–Uhlmann, *Analysis & PDE* 2020).** -/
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
  refine FractionalCalderonGSU.fractional_calderon_gsu_global_uniqueness d hd hs0 hs1 hR
    hΩ_open hΩ_sub hW₁_open hW₁_ne hW₁_disj hW₂_open hW₂_ne hW₂_disj
    hq₁_meas hq₁_bd hM₁ hq₁_re hq₂_meas hq₂_bd hM₂ hq₂_re ?_
  intro φ₁ φ₂ h1c h1w h2c h2w
  unfold FractionalCalderonGSU.dnForm
  rw [← fracSesqForm_hsToL2, ← fracSesqForm_hsToL2,
    FractionalCalderonGSU.hsToL2_schwartzToHs d hs0 hs1 φ₂]
  refine hdn_eq φ₁ φ₂ _ _ h1c h1w h2c h2w ?_ ?_
  · rw [← FractionalCalderonGSU.hsToL2_schwartzToHs d hs0 hs1 φ₁,
      isWeakFracSol_iff_eq_poissonSol d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re]
  · rw [← FractionalCalderonGSU.hsToL2_schwartzToHs d hs0 hs1 φ₁,
      isWeakFracSol_iff_eq_poissonSol d hd hs0 hs1 hR hΩ_sub hq₂_meas hq₂_bd hM₂ hq₂_re]

/-- **Pointwise Global Uniqueness for Continuous Potentials.** -/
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
  refine FractionalCalderonGSU.fractional_calderon_gsu_pointwise_uniqueness d hd hs0 hs1 hR
    hΩ_open hΩ_sub hW₁_open hW₁_ne hW₁_disj hW₂_open hW₂_ne hW₂_disj
    hq₁_cont hq₁_bd hM₁ hq₁_re hq₂_cont hq₂_bd hM₂ hq₂_re ?_
  intro φ₁ φ₂ h1c h1w h2c h2w
  unfold FractionalCalderonGSU.dnForm
  rw [← fracSesqForm_hsToL2, ← fracSesqForm_hsToL2,
    FractionalCalderonGSU.hsToL2_schwartzToHs d hs0 hs1 φ₂]
  refine hdn_eq φ₁ φ₂ _ _ h1c h1w h2c h2w ?_ ?_
  · rw [← FractionalCalderonGSU.hsToL2_schwartzToHs d hs0 hs1 φ₁,
      isWeakFracSol_iff_eq_poissonSol d hd hs0 hs1 hR hΩ_sub
        (hq₁_cont.aestronglyMeasurable hΩ_open.measurableSet) hq₁_bd hM₁ hq₁_re]
  · rw [← FractionalCalderonGSU.hsToL2_schwartzToHs d hs0 hs1 φ₁,
      isWeakFracSol_iff_eq_poissonSol d hd hs0 hs1 hR hΩ_sub
        (hq₂_cont.aestronglyMeasurable hΩ_open.measurableSet) hq₂_bd hM₂ hq₂_re]

/-- **Harrach–Lin (2019) Two-Sided Monotonicity Inequalities.** -/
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
  let _ := hΩ_meas
  obtain ⟨G, rfl⟩ := exists_hsToL2_eq d s hg
  have h1m : AEStronglyMeasurable (fun x => (q₁ x : ℂ)) (volume.restrict Ω) :=
    Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hq₁_meas
  have h1b : ∀ᵐ x ∂(volume.restrict Ω), ‖(q₁ x : ℂ)‖ ≤ M₁ := by
    filter_upwards [hq₁_bd] with x hx; simpa using hx
  have h1r : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q₁ x : ℂ).re := by
    filter_upwards [hq₁_nn] with x hx; simpa using hx
  have h2m : AEStronglyMeasurable (fun x => (q₂ x : ℂ)) (volume.restrict Ω) :=
    Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hq₂_meas
  have h2b : ∀ᵐ x ∂(volume.restrict Ω), ‖(q₂ x : ℂ)‖ ≤ M₂ := by
    filter_upwards [hq₂_bd] with x hx; simpa using hx
  have h2r : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q₂ x : ℂ).re := by
    filter_upwards [hq₂_nn] with x hx; simpa using hx
  have hu₁_eq := (isWeakFracSol_iff_eq_poissonSol d hd hs0 hs1 hR hΩ_sub h1m h1b hM₁ h1r G u₁).mp hu₁
  have hu₂_eq := (isWeakFracSol_iff_eq_poissonSol d hd hs0 hs1 hR hΩ_sub h2m h2b hM₂ h2r G u₂).mp hu₂
  rw [hu₁_eq, hu₂_eq, fracSesqForm_hsToL2, fracSesqForm_hsToL2]
  exact FractionalCalderonGSU.fractional_calderon_monotonicity d hd hs0 hs1 hR hΩ_sub
    hq₁_meas hq₁_bd hM₁ hq₁_nn hq₂_meas hq₂_bd hM₂ hq₂_nn G

/-- **Harrach–Lin (2019) Single-Measurement Lipschitz Stability.** -/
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
  have h1m : AEStronglyMeasurable (fun _ : Rd d => (c₁ : ℂ)) (volume.restrict Ω) :=
    aestronglyMeasurable_const
  have h1b : ∀ᵐ _ : Rd d ∂(volume.restrict Ω), ‖(c₁ : ℂ)‖ ≤ c₁ :=
    Eventually.of_forall fun _ => by rw [Complex.norm_real, Real.norm_of_nonneg hc₁]
  have h1r : ∀ᵐ _ : Rd d ∂(volume.restrict Ω), 0 ≤ ((c₁ : ℂ)).re :=
    Eventually.of_forall fun _ => by simpa only [Complex.ofReal_re] using hc₁
  have h2m : AEStronglyMeasurable (fun _ : Rd d => (c₂ : ℂ)) (volume.restrict Ω) :=
    aestronglyMeasurable_const
  have h2b : ∀ᵐ _ : Rd d ∂(volume.restrict Ω), ‖(c₂ : ℂ)‖ ≤ c₂ :=
    Eventually.of_forall fun _ => by rw [Complex.norm_real, Real.norm_of_nonneg hc₂]
  have h2r : ∀ᵐ _ : Rd d ∂(volume.restrict Ω), 0 ≤ ((c₂ : ℂ)).re :=
    Eventually.of_forall fun _ => by simpa only [Complex.ofReal_re] using hc₂
  rw [← FractionalCalderonGSU.hsToL2_schwartzToHs d hs0 hs1 φ] at hu₁ hu₂ ⊢
  have hu₁_eq := (isWeakFracSol_iff_eq_poissonSol d hd hs0 hs1 hR hΩ_sub h1m h1b hc₁ h1r _ u₁).mp hu₁
  have hu₂_eq := (isWeakFracSol_iff_eq_poissonSol d hd hs0 hs1 hR hΩ_sub h2m h2b hc₂ h2r _ u₂).mp hu₂
  dsimp only
  rw [hu₁_eq, hu₂_eq, fracSesqForm_hsToL2, fracSesqForm_hsToL2,
    ← integral_restrict_norm_sq_eq, ← integral_restrict_norm_sq_eq]
  exact FractionalCalderonGSU.fractional_calderon_single_measurement_stability d hd hs0 hs1 hR
    hΩ_open hΩ_ne hΩ_sub hr hbr hφ_sub hx₀ hc₁ hc₂

end FractionalCalderonGSUChallenge

/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Fractional Calderón Problem (Ghosh–Salo–Uhlmann, *Analysis & PDE* 2020)

This module formalizes the complete end-to-end solution of the **Fractional Calderón Problem**
for the nonlocal Schrödinger equation
$$(-\Delta)^s u + q\,u = 0 \quad \text{in } \Omega \subset \mathbb{R}^d, \qquad
  u = g \quad \text{in } \mathbb{R}^d \setminus \Omega,$$
for **EVERY dimension $d \ge 1$** and **EVERY fractional exponent $s \in (0, 1)$** (including
the half-Laplacian $s = 1/2$), in pure Mathlib with zero custom axioms and zero black-box PDE
assumptions:

1. **Section 1 — Exact Balakrishnan Heat-Semigroup & Gagliardo Equivalence:**
   - Exact normalization constant
     $c_{d,s} = \frac{4^s s\,\Gamma(d/2 + s)}{\pi^{d/2}\Gamma(1 - s)} > 0$.
   - Exact Balakrishnan subordination identity
     $\int_0^\infty (1 - e^{-t\lambda})\,t^{-1-s}\,dt = \frac{\Gamma(1-s)}{s}\,\lambda^s$.
   - Exact heat-kernel integral identity
     $\int_0^\infty (4\pi t)^{-d/2} e^{-\|z\|^2/(4t)} t^{-1-s}\,dt
       = \frac{4^s \Gamma(d/2+s)}{\pi^{d/2}}\,\|z\|^{-(d+2s)}$.
   - Exact Fourier–Heat–Gagliardo symbol equivalence:
     $$\|2\pi\xi\|^{2s}
       = \frac{s}{\Gamma(1-s)}\int_0^\infty (1 - e^{-t\|2\pi\xi\|^2})\,t^{-1-s}\,dt
       = \frac{c_{d,s}}{2}\int_{\mathbb{R}^d}
           \frac{\|1 - e^{2\pi i \langle \xi, z\rangle}\|^2}{\|z\|^{d+2s}}\,dz.$$
2. **Section 2 — Fractional Sobolev Space $H^s(\mathbb{R}^d)$, Exact Fractional Poincaré
   Inequality, and Exterior Singular Integral:**
   - Fourier-weighted Hilbert space `HsSpace d s := Lp ℂ 2 (hsMeasure d s)` and closed subspace
     `Htilde d s Ω` of functions vanishing a.e. outside `Ω`.
   - Exact `L²` Gagliardo = Fourier energy identity for EVERY `u : HsSpace d s`, yielding an
     explicit **Fractional Poincaré Inequality** on `Htilde d s Ω` for any `Ω ⊆ closedBall 0 R`.
   - Exact off-support exterior representation
     $(-\Delta)^s u(x) = -c_{d,s}\int_{\mathbb{R}^d} \frac{u(y)}{\|x - y\|^{d+2s}}\,dy$
     for every $x \notin K$ whenever $\operatorname{supp} u \subseteq K$ is compact, and exact
     disjoint-support nonlocal pairing for all $v \in \widetilde{H}^s(\Omega)$ and smooth
     compactly supported exterior sources $g \in C_c^\infty(W)$.
3. **Section 3 — Full Unrestricted Nonlocal Unique Continuation Principle (`∀ d ≥ 1`,
   `∀ 0 < s < 1`):**
   - Paley–Wiener antilocality lemma: if $g, h : \mathbb{C} \to \mathbb{C}$ are entire and
     $h(t) = (2\pi)^{2s}|t|^{2s} g(t)$ for all $t \in \mathbb{R}$, then $g \equiv 0$ (covering
     all $0 < s < 1$, including the sign-flip contradiction at $s = 1/2$).
   - 1D complex-strip holomorphic propagation along segments in $(\overline{B}(0, R))^c$ and
     explicit 2-hop analytic continuation in all dimensions $d \ge 2$.
   - 1D multipole power-series UCP ($d = 1$) and Schwartz mollification + antilocality UCP
     ($d \ge 2$), proving **unrestricted $L^1$ unique continuation**: if $u \in L^1(\mathbb{R}^d)$
     is supported in $\overline{B}(0, R)$ and $\int u(y)/\|x-y\|^{d+2s}\,dy = 0$ on ANY nonempty
     open ball $B(a, \varepsilon) \subseteq (\overline{B}(0, R))^c$, then $u = 0$ a.e.
4. **Section 4 — Self-Contained Complex Lax–Milgram Solver, Fractional Alessandrini Identity,
   Nonlocal Runge Density, Global GSU Uniqueness & Single-Measurement Stability:**
   - Complete complex Lax–Milgram existence & uniqueness of the exterior Dirichlet Poisson solver
     `poissonSol` and adjoint solver `adjointSol` on `Htilde d s Ω` for every bounded accretive
     potential $q \in L^\infty(\Omega; \mathbb{C})$ ($\operatorname{Re} q \ge 0$).
   - Exact **Fractional Alessandrini Identity** on arbitrary exterior data $g_1, g_2 \in H^s$.
   - **Nonlocal Runge Approximation Density:** $\{u_g|_\Omega : g \in C_c^\infty(W)\}$ is dense
     in $L^2(\Omega)$ for ANY nonempty open exterior set $W \subseteq (\overline{B}(0, R))^c$.
   - **Global Ghosh–Salo–Uhlmann Uniqueness (`∀ d ≥ 1`, `∀ 0 < s < 1`):** equality of the
     exterior DN pairing $\Lambda_{q_1} = \Lambda_{q_2}$ on $C_c^\infty(W_1) \times C_c^\infty(W_2)$
     for arbitrarily small disjoint open sets $W_1, W_2 \subseteq (\overline{B}(0, R))^c$ forces
     $q_1 = q_2$ a.e. on $\Omega$ (and everywhere on $\Omega$ if continuous).
   - **Quantitative Alessandrini & Single-Measurement Lipschitz Stability** + Unified Capstone.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Real InnerProductSpace ComplexConjugate FourierTransform Topology ENNReal
  Convolution SchwartzMap
open MeasureTheory Set Filter Complex Metric

namespace FractionalCalderonGSU

/-- Ambient `d`-dimensional Euclidean space `ℝᵈ`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Section 1: Exact Balakrishnan Heat-Semigroup & Gagliardo Equivalence -/

section BalakrishnanAndGagliardo

/-- Exact normalization constant `c_{d,s}` of the `d`-dimensional fractional Laplacian `(-Δ)^s`:
$$c_{d,s} = \frac{4^s\,s\,\Gamma(d/2 + s)}{\pi^{d/2}\,\Gamma(1 - s)}.$$ -/
def fractionalLaplacianConst (d : ℕ) (s : ℝ) : ℝ :=
  (4 : ℝ) ^ s * s * Real.Gamma ((d : ℝ) / 2 + s) /
    (π ^ ((d : ℝ) / 2) * Real.Gamma (1 - s))

/-- Positivity of `fractionalLaplacianConst d s` for all `d : ℕ` and `0 < s < 1`. -/
theorem fractionalLaplacianConst_pos (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < fractionalLaplacianConst d s := by
  unfold fractionalLaplacianConst
  have h1 : 0 < (4 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have h2 : 0 < Real.Gamma ((d : ℝ) / 2 + s) :=
    Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < π ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have h4 : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (by linarith)
  positivity

private lemma conj_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) :
    conj (∫ a, f a ∂μ) = ∫ a, conj (f a) ∂μ := by
  have h1 := ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hf
  simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using h1.symm

/-- Positive scaling change of variables on `(0, ∞)` for Bochner integrals:
for `c > 0`, `∫ t in Ioi 0, f (c * t) = c⁻¹ • ∫ u in Ioi 0, f u`. -/
private lemma integral_Ioi_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), f (c * t) = c⁻¹ • ∫ u in Ioi (0 : ℝ), f u := by
  have h1 := MeasureTheory.integral_comp_mul_left_Ioi f 0 hc
  simpa only [mul_zero] using h1

/-- Positive inversion change of variables on `(0, ∞)` for Lebesgue integrals of non-negative
functions: for `c > 0` and measurable `f : ℝ → ℝ≥0∞`,
`∫⁻ t in Ioi 0, f (c / t) * ENNReal.ofReal (c / t ^ 2) = ∫⁻ v in Ioi 0, f v`. -/
private lemma lintegral_Ioi_div_subst {f : ℝ → ℝ≥0∞} (hf : Measurable f) {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), f (c / t) * ENNReal.ofReal (c / t ^ 2) =
      ∫⁻ v in Ioi (0 : ℝ), f v := by
  have hinj : InjOn (fun t : ℝ => c / t) (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have hx' : x ≠ 0 := ne_of_gt hx
    have hy' : y ≠ 0 := ne_of_gt hy
    have h1 : c * y = c * x := (div_eq_div_iff hx' hy').mp hxy
    exact (mul_left_cancel₀ hc.ne' h1).symm
  have himg : (fun t : ℝ => c / t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext v
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact div_pos hc ht
    · intro hv
      refine ⟨c / v, div_pos hc hv, ?_⟩
      field_simp [hv.ne']
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun r : ℝ => c / r) (-(c / t ^ 2)) (Ioi (0 : ℝ)) t := fun t (ht : 0 < t) =>
    ((hasDerivAt_const t c).div (hasDerivAt_id t) ht.ne').hasDerivWithinAt.congr_deriv (by
      simp only [zero_mul, mul_one, zero_sub, neg_div, id_eq])
  have hmeas_g : Measurable (fun v : ℝ => f v) := hf
  have hsub := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv
    hinj f
  rw [himg] at hsub
  rw [hsub]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have hpos : 0 ≤ c / t ^ 2 := div_nonneg hc.le (sq_nonneg t)
  rw [abs_neg, abs_of_nonneg hpos, mul_comm]

/-- **Exact Balakrishnan Subordination Identity (`0 < s < 1`, `λ ≥ 0`):**
$$\int_0^\infty \bigl(1 - e^{-t\lambda}\bigr)\,t^{-1 - s}\,dt
  = \frac{\Gamma(1 - s)}{s}\,\lambda^s.$$ -/
theorem balakrishnan_rpow_integral {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * lam)) * t ^ (-1 - s) =
      Real.Gamma (1 - s) / s * lam ^ s := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [Real.zero_rpow hs0.ne']
  -- Step 1: Prove the λ = 1 case via Tonelli on 1 - e^{-u} = ∫_0^1 u * e^{-u * r} dr
  have hunit : ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-u)) * u ^ (-1 - s) =
      Real.Gamma (1 - s) / s := by
    have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ (1 - Real.exp (-u)) * u ^ (-1 - s) := fun u (hu : 0 < u) =>
      mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)))
        (Real.rpow_nonneg hu.le _)
    have h1_sub : ∀ u : ℝ, 0 < u →
        (1 - Real.exp (-u)) * u ^ (-1 - s) =
          ∫ r in Ioc (0 : ℝ) 1, Real.exp (-u * r) * u ^ (-s) := fun u hu => by
      have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => -Real.exp (-u * x)) (u * Real.exp (-u * r)) r := fun r _ => by
        have h1 : HasDerivAt (fun x : ℝ => -u * x) (-u) r := by
          simpa using (hasDerivAt_id r).const_mul (-u)
        convert ((Real.hasDerivAt_exp (-u * r)).comp r h1).neg using 1
        · funext x; rfl
        · ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
      simp only [mul_one, mul_zero, Real.exp_zero, sub_neg_eq_add] at hftc
      have hdiff : 1 - Real.exp (-u) = ∫ r in Ioc (0 : ℝ) 1, u * Real.exp (-u * r) := by
        rw [← intervalIntegral.integral_of_le zero_le_one, hftc]; ring
      rw [hdiff, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      have hpow : u * u ^ (-1 - s) = u ^ (-s) := by
        conv_lhs => arg 1; rw [← Real.rpow_one u]
        rw [← Real.rpow_add hu]
        congr 1; ring
      calc u * Real.exp (-u * r) * u ^ (-1 - s)
          = Real.exp (-u * r) * (u * u ^ (-1 - s)) := by ring
        _ = Real.exp (-u * r) * u ^ (-s) := by rw [hpow]
    -- Compute the lintegral by Tonelli on (0, ∞) × (0, 1]
    have hmeas_F : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (-p.1 * p.2) * p.1 ^ (-s))) := by
      refine ENNReal.measurable_ofReal.comp ?_
      exact (Real.continuous_exp.comp (continuous_fst.neg.mul continuous_snd)).measurable.mul
        (measurable_fst.pow_const (-s))
    have hinner_u : ∀ r ∈ Ioc (0 : ℝ) 1,
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u * r) * u ^ (-s)) =
          ENNReal.ofReal (Real.Gamma (1 - s) * r ^ (s - 1)) := fun r hr => by
      have hr_pos : 0 < r := hr.1
      have hgamma : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ ((1 - s) - 1) =
          Real.Gamma (1 - s) := by
        rw [Real.Gamma_eq_integral (by linarith : 0 < 1 - s)]
      have hint_g : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (-s)) (Ioi (0 : ℝ)) volume := by
        have h1 := Real.GammaIntegral_convergent (by linarith : 0 < 1 - s)
        refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
        simp only [sub_sub_cancel_left, mul_comm]
      have hch := integral_Ioi_mul_left (fun t : ℝ => Real.exp (-t) * t ^ (-s)) hr_pos
      have hint_scaled : IntegrableOn (fun u : ℝ => Real.exp (-u * r) * u ^ (-s))
          (Ioi (0 : ℝ)) volume := by
        have hsc : IntegrableOn (fun u : ℝ => Real.exp (-(r * u)) * (r * u) ^ (-s))
            (Ioi (0 : ℝ)) volume := by
          have hind : Integrable ((Ioi (0 : ℝ)).indicator
              (fun t : ℝ => Real.exp (-t) * t ^ (-s))) volume :=
            (integrable_indicator_iff measurableSet_Ioi).mpr hint_g
          have h1 := hind.comp_mul_left' hr_pos.ne'
          rw [← integrable_indicator_iff measurableSet_Ioi]
          refine h1.congr (Eventually.of_forall fun u => ?_)
          dsimp only
          by_cases hu : 0 < u
          · have hru : r * u ∈ Ioi (0 : ℝ) := mul_pos hr_pos hu
            rw [indicator_of_mem hru, indicator_of_mem hu]
          · have hru : r * u ∉ Ioi (0 : ℝ) := by
              rw [mem_Ioi, mul_pos_iff_of_pos_left hr_pos]; exact hu
            rw [indicator_of_notMem hru, indicator_of_notMem hu]
        refine IntegrableOn.congr_fun (hsc.const_mul (r ^ s)) (fun u (hu : 0 < u) => ?_)
          measurableSet_Ioi
        rw [Real.mul_rpow hr_pos.le hu.le, neg_mul, mul_comm r u]
        have hcancel : r ^ s * r ^ (-s) = 1 := by
          rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero]
        calc r ^ s * (Real.exp (-(u * r)) * (r ^ (-s) * u ^ (-s)))
            = (r ^ s * r ^ (-s)) * (Real.exp (-(u * r)) * u ^ (-s)) := by ring
          _ = Real.exp (-(u * r)) * u ^ (-s) := by rw [hcancel, one_mul]
      have hval : ∫ u in Ioi (0 : ℝ), Real.exp (-u * r) * u ^ (-s) =
          Real.Gamma (1 - s) * r ^ (s - 1) := by
        have h1 : ∫ u in Ioi (0 : ℝ), Real.exp (-u * r) * u ^ (-s) =
            r ^ s * ∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * (r * u) ^ (-s) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
          rw [Real.mul_rpow hr_pos.le hu.le, neg_mul, mul_comm r u]
          have hcancel : r ^ s * r ^ (-s) = 1 := by
            rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero]
          calc Real.exp (-(u * r)) * u ^ (-s)
              = (r ^ s * r ^ (-s)) * (Real.exp (-(u * r)) * u ^ (-s)) := by rw [hcancel, one_mul]
            _ = r ^ s * (Real.exp (-(u * r)) * (r ^ (-s) * u ^ (-s))) := by ring
        rw [h1, hch, smul_eq_mul]
        have hg' : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (-s) = Real.Gamma (1 - s) := by
          simpa only [sub_sub_cancel_left] using hgamma
        rw [hg', ← mul_assoc, ← Real.rpow_neg_one r, ← Real.rpow_add hr_pos, mul_comm]
        rfl
      rw [← ofReal_integral_eq_lintegral_ofReal hint_scaled
        ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) =>
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _)), hval]
    have houter_r : ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.Gamma (1 - s) * r ^ (s - 1)) =
        ENNReal.ofReal (Real.Gamma (1 - s) / s) := by
      have hint_r : IntegrableOn (fun r : ℝ => Real.Gamma (1 - s) * r ^ (s - 1))
          (Ioc (0 : ℝ) 1) volume := by
        have h1 : IntervalIntegrable (fun r : ℝ => r ^ (s - 1)) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1).const_mul _
      have hval_r : ∫ r in Ioc (0 : ℝ) 1, Real.Gamma (1 - s) * r ^ (s - 1) =
          Real.Gamma (1 - s) / s := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < s - 1))]
        have hsp : s - 1 + 1 = s := by ring
        rw [hsp, Real.one_rpow, Real.zero_rpow hs0.ne', sub_zero, div_eq_mul_inv, one_mul,
          div_eq_mul_inv]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_r
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
          mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.rpow_nonneg hr.1.le _)),
        hval_r]
    have hlint : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-u)) * u ^ (-1 - s)) =
        ENNReal.ofReal (Real.Gamma (1 - s) / s) := by
      have hrew : ∀ u ∈ Ioi (0 : ℝ),
          ENNReal.ofReal ((1 - Real.exp (-u)) * u ^ (-1 - s)) =
            ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-u * r) * u ^ (-s)) := fun u hu => by
        rw [h1_sub u hu]
        have hcont_r : ContinuousOn (fun r : ℝ => Real.exp (-u * r) * u ^ (-s)) (Icc 0 1) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            continuous_const).continuousOn
        have hint_r : IntegrableOn (fun r : ℝ => Real.exp (-u * r) * u ^ (-s))
            (Ioc (0 : ℝ) 1) volume :=
          (hcont_r.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
        rw [ofReal_integral_eq_lintegral_ofReal hint_r
          ((ae_restrict_mem measurableSet_Ioc).mono fun r _ =>
            mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))]
      rw [setLIntegral_congr_fun measurableSet_Ioi hrew,
        MeasureTheory.lintegral_lintegral_swap hmeas_F.aemeasurable,
        setLIntegral_congr_fun measurableSet_Ioc hinner_u, houter_r]
    have hmeas_u : AEStronglyMeasurable (fun u : ℝ => (1 - Real.exp (-u)) * u ^ (-1 - s))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).measurable.mul
        (measurable_id.pow_const (-1 - s))).aestronglyMeasurable)
    have hint_u : IntegrableOn (fun u : ℝ => (1 - Real.exp (-u)) * u ^ (-1 - s))
        (Ioi (0 : ℝ)) volume := by
      refine ⟨hmeas_u, ?_⟩
      rw [HasFiniteIntegral]
      have hnorm : ∫⁻ u in Ioi (0 : ℝ), ‖(1 - Real.exp (-u)) * u ^ (-1 - s)‖ₑ =
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-u)) * u ^ (-1 - s)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (hnn u hu)]
      rw [hnorm, hlint]
      exact ENNReal.ofReal_lt_top
    have hfin := ofReal_integral_eq_lintegral_ofReal hint_u
      ((ae_restrict_mem measurableSet_Ioi).mono hnn)
    rw [hlint] at hfin
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioi hnn)
      (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le hs0.le)).mp hfin
  -- Step 2: Scale u = lam * t for arbitrary lam > 0!
  have heq_sc : ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * lam)) * t ^ (-1 - s) =
      lam ^ (1 + s) * ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-(lam * t))) * (lam * t) ^ (-1 - s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [Real.mul_rpow hlam_pos.le ht.le, mul_comm lam t, neg_mul]
    have hcancel : lam ^ (1 + s) * lam ^ (-1 - s) = 1 := by
      rw [← Real.rpow_add hlam_pos]; ring_nf; exact Real.rpow_zero lam
    calc (1 - Real.exp (-(t * lam))) * t ^ (-1 - s)
        = (lam ^ (1 + s) * lam ^ (-1 - s)) * ((1 - Real.exp (-(t * lam))) * t ^ (-1 - s)) := by
            rw [hcancel, one_mul]
      _ = lam ^ (1 + s) * ((1 - Real.exp (-(t * lam))) * (lam ^ (-1 - s) * t ^ (-1 - s))) := by
            ring
  rw [heq_sc, integral_Ioi_mul_left (fun u : ℝ => (1 - Real.exp (-u)) * u ^ (-1 - s)) hlam_pos,
    smul_eq_mul, hunit, ← mul_assoc, ← Real.rpow_neg_one lam, ← Real.rpow_add hlam_pos]
  have hexp : 1 + s + -1 = s := by ring
  rw [hexp, mul_comm]

/-- **Exact Heat-Kernel Time Integral (`d : ℕ`, `0 < s < 1`, `z ≠ 0`):**
$$\int_0^\infty (4\pi t)^{-d/2}\,e^{-\|z\|^2 / (4 t)}\,t^{-1 - s}\,dt
  = \frac{4^s\,\Gamma(d/2 + s)}{\pi^{d/2}}\,\|z\|^{-(d + 2 s)}.$$ -/
theorem gagliardo_kernel_heat_integral (d : ℕ) {s : ℝ} (hs0 : 0 < s) (_hs1 : s < 1)
    {z : Rd d} (hz : z ≠ 0) :
    ∫ t in Ioi (0 : ℝ), (4 * π * t) ^ (-(d : ℝ) / 2) *
        Real.exp (-(‖z‖ ^ 2) / (4 * t)) * t ^ (-1 - s) =
      (4 : ℝ) ^ s * Real.Gamma ((d : ℝ) / 2 + s) / π ^ ((d : ℝ) / 2) *
        ‖z‖ ^ (-((d : ℝ) + 2 * s)) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set c : ℝ := ‖z‖ ^ 2 / 4 with hc_def
  have hc_pos : 0 < c := by positivity
  set α : ℝ := (d : ℝ) / 2 + s with hα_def
  have hα_pos : 0 < α := by positivity
  -- Rewrite integrand as C₀ * (e^{-c/t} * (c/t)^{α - 1}) * (c / t^2)!
  set C₀ : ℝ := (4 : ℝ) ^ s / π ^ ((d : ℝ) / 2) * ‖z‖ ^ (-((d : ℝ) + 2 * s)) with hC₀_def
  have hC₀_pos : 0 < C₀ := by positivity
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) * t ^ (-1 - s) =
        C₀ * ((Real.exp (-(c / t)) * (c / t) ^ (α - 1)) * (c / t ^ 2)) := fun t (ht : 0 < t) => by
    have h4pi : 0 < 4 * π := by positivity
    have hexp_arg : -(‖z‖ ^ 2) / (4 * t) = -(c / t) := by rw [hc_def]; ring
    rw [hexp_arg]
    have h1 : (4 * π * t) ^ (-(d : ℝ) / 2) =
        (4 : ℝ) ^ (-(d : ℝ) / 2) * π ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
      rw [Real.mul_rpow h4pi.le ht.le, Real.mul_rpow (by norm_num) Real.pi_pos.le]
    have h2 : (c / t) ^ (α - 1) = c ^ (α - 1) * t ^ (1 - α) := by
      rw [div_eq_mul_inv, Real.mul_rpow hc_pos.le (inv_nonneg.mpr ht.le),
        Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_sub]
    have hc_pow : c ^ α = ‖z‖ ^ (2 * α) * (4 : ℝ) ^ (-α) := by
      rw [hc_def, div_eq_mul_inv, Real.mul_rpow (sq_nonneg _) (by norm_num),
        ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz_pos.le, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      norm_cast
    have hpow_c : c ^ (α - 1) * c = c ^ α := by
      conv_lhs => arg 2; rw [← Real.rpow_one c]
      rw [← Real.rpow_add hc_pos]; congr 1; ring
    have hpow_t_rhs : t ^ (1 - α) / t ^ 2 = t ^ (-(d : ℝ) / 2) * t ^ (-1 - s) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht.le,
        ← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1; rw [hα_def]; push_cast; ring
    have hpow_C : C₀ * c ^ α = (4 : ℝ) ^ (-(d : ℝ) / 2) * π ^ (-(d : ℝ) / 2) := by
      rw [hC₀_def, hc_pow, div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le]
      have h4 : (4 : ℝ) ^ s * (4 : ℝ) ^ (-α) = (4 : ℝ) ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
        congr 1; rw [hα_def]; ring
      have hz1 : ‖z‖ ^ (-((d : ℝ) + 2 * s)) * ‖z‖ ^ (2 * α) = 1 := by
        rw [← Real.rpow_add hz_pos]
        have : -((d : ℝ) + 2 * s) + 2 * α = 0 := by rw [hα_def]; ring
        rw [this, Real.rpow_zero]
      calc (4 : ℝ) ^ s * π ^ (-((d : ℝ) / 2)) * ‖z‖ ^ (-((d : ℝ) + 2 * s)) *
              (‖z‖ ^ (2 * α) * (4 : ℝ) ^ (-α))
          = ((4 : ℝ) ^ s * (4 : ℝ) ^ (-α)) * π ^ (-((d : ℝ) / 2)) *
              (‖z‖ ^ (-((d : ℝ) + 2 * s)) * ‖z‖ ^ (2 * α)) := by ring
        _ = (4 : ℝ) ^ (-(d : ℝ) / 2) * π ^ (-(d : ℝ) / 2) * 1 := by
            rw [h4, hz1, neg_div]
        _ = (4 : ℝ) ^ (-(d : ℝ) / 2) * π ^ (-(d : ℝ) / 2) := mul_one _
    calc (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(c / t)) * t ^ (-1 - s)
        = ((4 : ℝ) ^ (-(d : ℝ) / 2) * π ^ (-(d : ℝ) / 2)) *
            Real.exp (-(c / t)) * (t ^ (-(d : ℝ) / 2) * t ^ (-1 - s)) := by rw [h1]; ring
      _ = (C₀ * c ^ α) * Real.exp (-(c / t)) * (t ^ (1 - α) / t ^ 2) := by
            rw [← hpow_C, ← hpow_t_rhs]
      _ = C₀ * ((Real.exp (-(c / t)) * (c ^ (α - 1) * t ^ (1 - α))) * (c / t ^ 2)) := by
            rw [← hpow_c]; ring
      _ = C₀ * ((Real.exp (-(c / t)) * (c / t) ^ (α - 1)) * (c / t ^ 2)) := by rw [h2]
  have hnn : ∀ t ∈ Ioi (0 : ℝ),
      0 ≤ (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) * t ^ (-1 - s) :=
    fun t (ht : 0 < t) => mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) (Real.rpow_nonneg ht.le _)
  -- Compute the lintegral via lintegral_Ioi_div_subst!
  have hmeas_v : Measurable (fun v : ℝ => ENNReal.ofReal (Real.exp (-v) * v ^ (α - 1))) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp continuous_neg).measurable.mul (measurable_id.pow_const _))
  have hgamma_lint : ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-v) * v ^ (α - 1)) =
      ENNReal.ofReal (Real.Gamma α) := by
    have hint_g : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ (α - 1)) (Ioi (0 : ℝ)) volume :=
      (Real.GammaIntegral_convergent hα_pos).congr_fun (fun v _ => by ring) measurableSet_Ioi
    have hval_g : ∫ v in Ioi (0 : ℝ), Real.exp (-v) * v ^ (α - 1) = Real.Gamma α := by
      rw [Real.Gamma_eq_integral hα_pos]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g
      ((ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) =>
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv.le _)), hval_g]
  have hlint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
      ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) * t ^ (-1 - s)) =
      ENNReal.ofReal (C₀ * Real.Gamma α) := by
    have h1 : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal ((4 * π * t) ^ (-(d : ℝ) / 2) *
          Real.exp (-(‖z‖ ^ 2) / (4 * t)) * t ^ (-1 - s)) =
        ENNReal.ofReal C₀ * (ENNReal.ofReal (Real.exp (-(c / t)) * (c / t) ^ (α - 1)) *
          ENNReal.ofReal (c / t ^ 2)) := fun t (ht : 0 < t) => by
      rw [hpt t ht, ENNReal.ofReal_mul hC₀_pos.le,
        ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg (div_pos hc_pos ht).le _))]
    have hmeas_int : AEMeasurable (fun t : ℝ =>
        ENNReal.ofReal (Real.exp (-(c / t)) * (c / t) ^ (α - 1)) *
          ENNReal.ofReal (c / t ^ 2)) (volume.restrict (Ioi (0 : ℝ))) :=
      ((hmeas_v.comp (measurable_const.div measurable_id)).mul
        (ENNReal.measurable_ofReal.comp
          (measurable_const.div (measurable_id.pow_const 2)))).aemeasurable
    rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_const_mul'' _ hmeas_int,
      lintegral_Ioi_div_subst hmeas_v hc_pos, hgamma_lint, ← ENNReal.ofReal_mul hC₀_pos.le]
  have hmeas_t : AEStronglyMeasurable (fun t : ℝ =>
      (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) * t ^ (-1 - s))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((((measurable_const.mul measurable_id).pow_const _).mul
      (Real.continuous_exp.measurable.comp (measurable_const.div
        (measurable_const.mul measurable_id)))).mul
      (measurable_id.pow_const _)).aestronglyMeasurable
  have hint_t : IntegrableOn (fun t : ℝ =>
      (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) * t ^ (-1 - s))
      (Ioi (0 : ℝ)) volume := by
    refine ⟨hmeas_t, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∫⁻ t in Ioi (0 : ℝ), ‖(4 * π * t) ^ (-(d : ℝ) / 2) *
          Real.exp (-(‖z‖ ^ 2) / (4 * t)) * t ^ (-1 - s)‖ₑ =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((4 * π * t) ^ (-(d : ℝ) / 2) *
          Real.exp (-(‖z‖ ^ 2) / (4 * t)) * t ^ (-1 - s)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (hnn t ht)]
    rw [hnorm, hlint]
    exact ENNReal.ofReal_lt_top
  have hfin := ofReal_integral_eq_lintegral_ofReal hint_t
    ((ae_restrict_mem measurableSet_Ioi).mono hnn)
  rw [hlint] at hfin
  have heq := (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi hnn)
    (mul_nonneg hC₀_pos.le (Real.Gamma_pos_of_pos hα_pos).le)).mp hfin
  rw [heq, hC₀_def, hα_def]
  ring

private lemma integrable_rexp_neg_mul_sq_norm (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : Rd d => Real.exp (-b * ‖z‖ ^ 2)) volume := by
  have hbC : 0 < (b : ℂ).re := by simpa using hb
  have h1 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Rd d) hbC 0 0).norm
  refine h1.congr (Eventually.of_forall fun z => ?_)
  dsimp only
  have harg : -(b : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * (⟪(0 : Rd d), z⟫_ℝ : ℂ) =
      ((-b * ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal]

/-- **Exact `d`-Dimensional Heat-Kernel Fourier Identity (`t > 0`):**
$$\int_{\mathbb{R}^d} (4\pi t)^{-d/2}\,e^{-\|z\|^2 / (4 t)}\,
    \bigl(1 - \cos(2\pi\langle \xi, z\rangle)\bigr)\,dz
  = 1 - e^{-t \|2\pi\xi\|^2}.$$ -/
theorem heat_kernel_fourier_identity (d : ℕ) {t : ℝ} (ht : 0 < t) (ξ : Rd d) :
    ∫ z : Rd d, (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) *
        (1 - Real.cos (2 * π * ⟪ξ, z⟫_ℝ)) =
      1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2) := by
  have hb : (0 : ℝ) < (4 * t)⁻¹ := inv_pos.mpr (by positivity)
  have hdim : (Module.finrank ℝ (Rd d) : ℝ) = (d : ℝ) := by simp [Rd]
  have hnorm_fac : (4 * π * t) ^ (-(d : ℝ) / 2) * (π / (4 * t)⁻¹) ^ ((d : ℝ) / 2) = 1 := by
    have h4pt : π / (4 * t)⁻¹ = 4 * π * t := by field_simp [ht.ne']
    rw [h4pt, neg_div, ← Real.rpow_add (by positivity : 0 < 4 * π * t), neg_add_cancel,
      Real.rpow_zero]
  -- Integral of the normalized heat kernel = 1
  have h1_int : ∫ z : Rd d, (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) = 1 := by
    rw [integral_const_mul]
    have heq : (fun z : Rd d => Real.exp (-(‖z‖ ^ 2) / (4 * t))) =
        fun z : Rd d => Real.exp (-(4 * t)⁻¹ * ‖z‖ ^ 2) := by
      funext z; congr 1; ring
    rw [heq, GaussianFourier.integral_rexp_neg_mul_sq_norm hb, hdim]
    exact hnorm_fac
  -- Complex Gaussian integral gives exp(-t * (2π‖ξ‖)^2)
  have hcos_int : ∫ z : Rd d, (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) *
        Real.cos (2 * π * ⟪ξ, z⟫_ℝ) = Real.exp (-t * (2 * π * ‖ξ‖) ^ 2) := by
    have hbC : 0 < (((4 * t)⁻¹ : ℝ) : ℂ).re := by simpa using hb
    have hG := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Rd d) hbC ((2 * π : ℂ) * I) ξ
    have hre := congrArg Complex.re hG
    have hint_c : Integrable (fun z : Rd d =>
        Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 +
          ((2 * π : ℂ) * I) * (⟪ξ, z⟫_ℝ : ℂ))) volume :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Rd d) hbC ((2 * π : ℂ) * I) ξ
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_c] at hre
    have hlhs : ∫ z : Rd d, Complex.reCLM (Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 +
          ((2 * π : ℂ) * I) * (⟪ξ, z⟫_ℝ : ℂ))) =
        ∫ z : Rd d, Real.exp (-(‖z‖ ^ 2) / (4 * t)) * Real.cos (2 * π * ⟪ξ, z⟫_ℝ) := by
      congr 1; funext z
      rw [Complex.reCLM_apply, Complex.exp_add]
      have harg1 : -(((4 * t)⁻¹ : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2 =
          ((-(‖z‖ ^ 2) / (4 * t) : ℝ) : ℂ) := by push_cast; ring
      have harg2 : (2 * π : ℂ) * I * (⟪ξ, z⟫_ℝ : ℂ) = (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [harg1, harg2, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero,
        zero_mul]
    have hrhs : (((π : ℂ) / (((4 * t)⁻¹ : ℝ) : ℂ)) ^ ((Module.finrank ℝ (Rd d) : ℂ) / 2) *
          Complex.exp (((2 * π : ℂ) * I) ^ 2 * (‖ξ‖ : ℂ) ^ 2 /
            (4 * (((4 * t)⁻¹ : ℝ) : ℂ)))).re =
        (π / (4 * t)⁻¹) ^ ((d : ℝ) / 2) * Real.exp (-t * (2 * π * ‖ξ‖) ^ 2) := by
      have hpow : ((π : ℂ) / (((4 * t)⁻¹ : ℝ) : ℂ)) ^ ((Module.finrank ℝ (Rd d) : ℂ) / 2) =
          (((π / (4 * t)⁻¹) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
        congr 1; simp [Rd]
      have hexp : ((2 * π : ℂ) * I) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (4 * (((4 * t)⁻¹ : ℝ) : ℂ)) =
          ((-t * (2 * π * ‖ξ‖) ^ 2 : ℝ) : ℂ) := by
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        rw [mul_pow, Complex.I_sq]
        push_cast; field_simp [htC]
      rw [hpow, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hlhs, hrhs] at hre
    calc ∫ z : Rd d, (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) *
            Real.cos (2 * π * ⟪ξ, z⟫_ℝ)
        = (4 * π * t) ^ (-(d : ℝ) / 2) *
            ∫ z : Rd d, Real.exp (-(‖z‖ ^ 2) / (4 * t)) * Real.cos (2 * π * ⟪ξ, z⟫_ℝ) := by
            rw [← integral_const_mul]; congr 1; funext z; ring
      _ = (4 * π * t) ^ (-(d : ℝ) / 2) *
            ((π / (4 * t)⁻¹) ^ ((d : ℝ) / 2) * Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) := by rw [hre]
      _ = ((4 * π * t) ^ (-(d : ℝ) / 2) * (π / (4 * t)⁻¹) ^ ((d : ℝ) / 2)) *
            Real.exp (-t * (2 * π * ‖ξ‖) ^ 2) := by ring
      _ = Real.exp (-t * (2 * π * ‖ξ‖) ^ 2) := by rw [hnorm_fac, one_mul]
  have hint_g : Integrable (fun z : Rd d =>
      (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t))) volume := by
    have heq : (fun z : Rd d => (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t))) =
        fun z : Rd d => (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(4 * t)⁻¹ * ‖z‖ ^ 2) := by
      funext z; congr 2; ring
    rw [heq]
    exact (integrable_rexp_neg_mul_sq_norm d hb).const_mul _
  have hint_gc : Integrable (fun z : Rd d =>
      (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) *
        Real.cos (2 * π * ⟪ξ, z⟫_ℝ)) volume := by
    refine hint_g.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact (hint_g.aestronglyMeasurable.mul
        (Real.continuous_cos.comp (continuous_const.mul
          (continuous_inner.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
    · rw [norm_mul, Real.norm_eq_abs]
      calc ‖(4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t))‖ *
              |Real.cos (2 * π * ⟪ξ, z⟫_ℝ)|
          ≤ ‖(4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t))‖ * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (norm_nonneg _)
        _ = ‖(4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t))‖ := mul_one _
  have hsub : (fun z : Rd d => (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) *
        (1 - Real.cos (2 * π * ⟪ξ, z⟫_ℝ))) =
      fun z : Rd d =>
        (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) -
        (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) *
          Real.cos (2 * π * ⟪ξ, z⟫_ℝ) := by funext z; ring
  rw [hsub, integral_sub hint_g hint_gc, h1_int, hcos_int]

/-- **Exact Fourier–Heat–Gagliardo Symbol Equivalence (`d ≥ 1`, `0 < s < 1`):**
for EVERY frequency `ξ : Rd d`,
1. `(2 * π * ‖ξ‖) ^ (2 * s) = (s / Γ(1 - s)) * ∫_0^∞ (1 - exp(-t * (2π‖ξ‖)^2)) * t^{-1-s} dt`;
2. `(2 * π * ‖ξ‖) ^ (2 * s) = (c_{d,s} / 2) * ∫_{ℝᵈ} ‖1 - exp(2πi ⟪ξ, z⟫)‖^2 / ‖z‖^{d + 2s} dz`. -/
theorem fractional_laplacian_symbol_eq_gagliardo (d : ℕ) (hd : 1 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ξ : Rd d) :
    (2 * π * ‖ξ‖) ^ (2 * s) =
      (s / Real.Gamma (1 - s)) *
        ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s) ∧
    (2 * π * ‖ξ‖) ^ (2 * s) =
      (fractionalLaplacianConst d s / 2) *
        ∫ z : Rd d, ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 /
          ‖z‖ ^ ((d : ℝ) + 2 * s) := by
  have hG1s : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (by linarith)
  have h1 : (2 * π * ‖ξ‖) ^ (2 * s) =
      (s / Real.Gamma (1 - s)) *
        ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s) := by
    rw [balakrishnan_rpow_integral hs0 hs1 (sq_nonneg (2 * π * ‖ξ‖))]
    have hpow : ((2 * π * ‖ξ‖) ^ 2) ^ s = (2 * π * ‖ξ‖) ^ (2 * s) := by
      rw [← Real.rpow_natCast (2 * π * ‖ξ‖) 2, ← Real.rpow_mul (by positivity)]
      norm_cast
    rw [hpow]
    field_simp [hs0.ne', hG1s.ne']
  refine ⟨h1, ?_⟩
  -- Part 2: Tonelli on (t, z) ∈ Ioi 0 × Rd d with nonnegative integrand!
  have hnorm_sq : ∀ z : Rd d,
      ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 =
        2 * (1 - Real.cos (2 * π * ⟪ξ, z⟫_ℝ)) := fun z => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_add, zero_sub]
    have hsc := Real.sin_sq_add_cos_sq (2 * π * ⟪ξ, z⟫_ℝ)
    nlinarith
  have hnn_cos : ∀ z : Rd d, 0 ≤ 1 - Real.cos (2 * π * ⟪ξ, z⟫_ℝ) := fun z =>
    sub_nonneg.mpr (Real.cos_le_one _)
  -- Joint measurable nonnegative function K(t, z) = heat(t, z) * t^{-1-s} * (1 - cos(2π⟪ξ, z⟫))
  let K : ℝ × Rd d → ℝ := fun p =>
    (4 * π * p.1) ^ (-(d : ℝ) / 2) * Real.exp (-(‖p.2‖ ^ 2) / (4 * p.1)) *
      p.1 ^ (-1 - s) * (1 - Real.cos (2 * π * ⟪ξ, p.2⟫_ℝ))
  have hmeas_K : Measurable (fun p : ℝ × Rd d => ENNReal.ofReal (K p)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (((((measurable_const.mul measurable_fst).pow_const _).mul
      (Real.continuous_exp.measurable.comp ((continuous_norm.pow 2).neg.measurable.comp
        measurable_snd |>.div (measurable_const.mul measurable_fst)))).mul
      (measurable_fst.pow_const _)).mul
      (measurable_const.sub (Real.continuous_cos.measurable.comp
        (measurable_const.mul (continuous_inner.comp
          (continuous_const.prodMk continuous_snd)).measurable))))
  -- t-inner integral for z ≠ 0 via gagliardo_kernel_heat_integral
  have hz_ne0 : ∀ᵐ z : Rd d ∂volume, z ≠ 0 := by
    have : Nontrivial (Rd d) := ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h => by
      have h0 := congrArg (fun v : Rd d => v ⟨0, by omega⟩) h
      simp at h0⟩⟩
    rw [ae_iff]
    simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using
      measure_singleton (μ := (volume : Measure (Rd d))) (0 : Rd d)
  have hinner_z : ∀ᵐ z : Rd d ∂volume,
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (K (t, z)) =
        ENNReal.ofReal ((4 : ℝ) ^ s * Real.Gamma ((d : ℝ) / 2 + s) / π ^ ((d : ℝ) / 2) *
          ((1 - Real.cos (2 * π * ⟪ξ, z⟫_ℝ)) / ‖z‖ ^ ((d : ℝ) + 2 * s))) := by
    filter_upwards [hz_ne0] with z hz
    have h1_eq : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (K (t, z)) =
          ENNReal.ofReal ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) *
            t ^ (-1 - s)) * ENNReal.ofReal (1 - Real.cos (2 * π * ⟪ξ, z⟫_ℝ)) :=
      fun t (ht : 0 < t) => by
      dsimp only [K]
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) (Real.rpow_nonneg ht.le _))]
    have hmeas_ht : AEMeasurable (fun t : ℝ => ENNReal.ofReal
        ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) * t ^ (-1 - s)))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (ENNReal.measurable_ofReal.comp ((((measurable_const.mul measurable_id).pow_const _).mul
        (Real.continuous_exp.measurable.comp (measurable_const.div
          (measurable_const.mul measurable_id)))).mul (measurable_id.pow_const _))).aemeasurable
    rw [setLIntegral_congr_fun measurableSet_Ioi h1_eq, lintegral_mul_const'' _ hmeas_ht]
    have hgk := gagliardo_kernel_heat_integral d hs0 hs1 hz
    have hint_t : IntegrableOn (fun t : ℝ =>
        (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * t)) * t ^ (-1 - s))
        (Ioi (0 : ℝ)) volume := by
      by_contra hnot
      have h0 := integral_undef hnot
      rw [h0] at hgk
      have hpos : 0 < (4 : ℝ) ^ s * Real.Gamma ((d : ℝ) / 2 + s) / π ^ ((d : ℝ) / 2) *
          ‖z‖ ^ (-((d : ℝ) + 2 * s)) := by
        have hG : 0 < Real.Gamma ((d : ℝ) / 2 + s) := Real.Gamma_pos_of_pos (by positivity)
        have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
        positivity
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)
          (Real.rpow_nonneg ht.le _)),
      hgk, ← ENNReal.ofReal_mul (by
        have hG : 0 < Real.Gamma ((d : ℝ) / 2 + s) := Real.Gamma_pos_of_pos (by positivity)
        have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
        positivity)]
    congr 1
    rw [Real.rpow_neg (norm_nonneg z)]; ring
  -- z-inner integral for t > 0 via heat_kernel_fourier_identity
  have hinner_t : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ z : Rd d, ENNReal.ofReal (K (t, z)) =
        ENNReal.ofReal ((1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s)) :=
    fun t (ht : 0 < t) => by
      have hpull : (fun z : Rd d => K (t, z)) =
          fun z : Rd d => t ^ (-1 - s) * ((4 * π * t) ^ (-(d : ℝ) / 2) *
            Real.exp (-(‖z‖ ^ 2) / (4 * t)) * (1 - Real.cos (2 * π * ⟪ξ, z⟫_ℝ))) := by
        funext z; dsimp only [K]; ring
      have hint_z : Integrable (fun z : Rd d => K (t, z)) volume := by
        rw [hpull]
        have hb : (0 : ℝ) < (4 * t)⁻¹ := inv_pos.mpr (by positivity)
        have hdom : Integrable (fun z : Rd d =>
            (t ^ (-1 - s) * (4 * π * t) ^ (-(d : ℝ) / 2) * 2) *
              Real.exp (-(4 * t)⁻¹ * ‖z‖ ^ 2)) volume :=
          (integrable_rexp_neg_mul_sq_norm d hb).const_mul _
        refine hdom.mono' ?_ (Eventually.of_forall fun z => ?_)
        · exact ((continuous_const.mul ((continuous_const.mul
            (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const _))).mul
            (continuous_const.sub (Real.continuous_cos.comp
              (continuous_const.mul (continuous_inner.comp
                (continuous_const.prodMk continuous_id))))))).aestronglyMeasurable)
        · have hnn1 : 0 ≤ t ^ (-1 - s) * ((4 * π * t) ^ (-(d : ℝ) / 2) *
              Real.exp (-(‖z‖ ^ 2) / (4 * t)) * (1 - Real.cos (2 * π * ⟪ξ, z⟫_ℝ))) :=
            mul_nonneg (Real.rpow_nonneg ht.le _) (mul_nonneg (mul_nonneg
              (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) (hnn_cos z))
          rw [Real.norm_of_nonneg hnn1]
          have hcos2 : 1 - Real.cos (2 * π * ⟪ξ, z⟫_ℝ) ≤ 2 := by
            linarith [Real.neg_one_le_cos (2 * π * ⟪ξ, z⟫_ℝ)]
          have hexp_eq : Real.exp (-(‖z‖ ^ 2) / (4 * t)) = Real.exp (-(4 * t)⁻¹ * ‖z‖ ^ 2) := by
            congr 1; ring
          rw [hexp_eq]
          have hfac : 0 ≤ t ^ (-1 - s) * (4 * π * t) ^ (-(d : ℝ) / 2) *
              Real.exp (-(4 * t)⁻¹ * ‖z‖ ^ 2) := by positivity
          nlinarith
      rw [← ofReal_integral_eq_lintegral_ofReal hint_z (Eventually.of_forall fun z => by
        dsimp only [K]; exact mul_nonneg (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)
          (Real.rpow_nonneg ht.le _)) (hnn_cos z))]
      rw [hpull, integral_const_mul, heat_kernel_fourier_identity d ht ξ, mul_comm]
  -- Swap via Tonelli!
  have htonelli := MeasureTheory.lintegral_lintegral_swap
    (μ := volume.restrict (Ioi (0 : ℝ))) (ν := (volume : Measure (Rd d)))
    (f := fun t z => ENNReal.ofReal (K (t, z))) hmeas_K.aemeasurable
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t, lintegral_congr_ae hinner_z] at htonelli
  -- LHS of htonelli equals ENNReal.ofReal ((Γ(1-s)/s) * (2π‖ξ‖)^{2s})
  have hlhs_val : ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal ((1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s)) =
      ENNReal.ofReal (Real.Gamma (1 - s) / s * (2 * π * ‖ξ‖) ^ (2 * s)) := by
    have hbal := balakrishnan_rpow_integral hs0 hs1 (sq_nonneg (2 * π * ‖ξ‖))
    have hpow : ((2 * π * ‖ξ‖) ^ 2) ^ s = (2 * π * ‖ξ‖) ^ (2 * s) := by
      rw [← Real.rpow_natCast (2 * π * ‖ξ‖) 2, ← Real.rpow_mul (by positivity)]; norm_cast
    rw [hpow] at hbal
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [Real.zero_rpow (by positivity : 2 * s ≠ 0)]
    · have hint_b : IntegrableOn (fun t : ℝ =>
          (1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s)) (Ioi (0 : ℝ)) volume := by
        by_contra hnot
        rw [integral_undef hnot] at hbal
        have hpos : 0 < Real.Gamma (1 - s) / s * (2 * π * ‖ξ‖) ^ (2 * s) := by
          have hξp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
          positivity
        linarith
      rw [← ofReal_integral_eq_lintegral_ofReal hint_b
        ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) =>
          mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))))
            (Real.rpow_nonneg ht.le _)), hbal]
  rw [hlhs_val] at htonelli
  -- Extract Bochner integral of ‖1 - e^{2πi⟪ξ, z⟫}‖² / ‖z‖^{d+2s}!
  set A : ℝ := (4 : ℝ) ^ s * Real.Gamma ((d : ℝ) / 2 + s) / π ^ ((d : ℝ) / 2) with hA_def
  have hA_pos : 0 < A := by
    have hG : 0 < Real.Gamma ((d : ℝ) / 2 + s) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hlint_g : ∫⁻ z : Rd d, ENNReal.ofReal
      (‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 /
        ‖z‖ ^ ((d : ℝ) + 2 * s)) =
      ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s) / (fractionalLaplacianConst d s / 2)) := by
    have h2 : ∀ z : Rd d,
        ENNReal.ofReal (A * ((1 - Real.cos (2 * π * ⟪ξ, z⟫_ℝ)) / ‖z‖ ^ ((d : ℝ) + 2 * s))) =
        ENNReal.ofReal (A / 2) * ENNReal.ofReal
          (‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 /
            ‖z‖ ^ ((d : ℝ) + 2 * s)) := fun z => by
      rw [hnorm_sq z, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp_rw [h2] at htonelli
    have hmeas_g : AEMeasurable (fun z : Rd d => ENNReal.ofReal
        (‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 /
          ‖z‖ ^ ((d : ℝ) + 2 * s))) volume :=
      (ENNReal.measurable_ofReal.comp
        (((continuous_const.sub (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul
            (continuous_inner.comp (continuous_const.prodMk continuous_id)))).mul
            continuous_const))).norm.pow 2).measurable.div
          (continuous_norm.measurable.pow_const _))).aemeasurable
    rw [lintegral_const_mul'' _ hmeas_g] at htonelli
    have hA2_ne0 : ENNReal.ofReal (A / 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hA2_top : ENNReal.ofReal (A / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul := congrArg (fun r => (ENNReal.ofReal (A / 2))⁻¹ * r) htonelli.symm
    rw [← mul_assoc, ENNReal.inv_mul_cancel hA2_ne0 hA2_top, one_mul,
      ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at hmul
    rw [hmul]
    congr 1
    unfold fractionalLaplacianConst
    rw [hA_def]
    have hGds : (Real.Gamma ((d : ℝ) / 2 + s)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 2 + s)).ne'
    field_simp [hs0.ne', hG1s.ne', hGds,
      (Real.rpow_pos_of_pos Real.pi_pos ((d : ℝ) / 2)).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) s).ne']
  have hmeas_g : AEStronglyMeasurable (fun z : Rd d =>
      ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 /
        ‖z‖ ^ ((d : ℝ) + 2 * s)) volume :=
    (((continuous_const.sub (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul
        (continuous_inner.comp (continuous_const.prodMk continuous_id)))).mul
        continuous_const))).norm.pow 2).measurable.div
      (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
  have hint_g : Integrable (fun z : Rd d =>
      ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 /
        ‖z‖ ^ ((d : ℝ) + 2 * s)) volume := by
    refine ⟨hmeas_g, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∫⁻ z : Rd d, ‖‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 /
          ‖z‖ ^ ((d : ℝ) + 2 * s)‖ₑ =
        ∫⁻ z : Rd d, ENNReal.ofReal
          (‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 /
            ‖z‖ ^ ((d : ℝ) + 2 * s)) := by
      congr 1; funext z
      rw [← ofReal_norm, Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (norm_nonneg z) _))]
    rw [hnorm, hlint_g]
    exact ENNReal.ofReal_lt_top
  have hfin := ofReal_integral_eq_lintegral_ofReal hint_g
    (Eventually.of_forall fun z => div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _))
  rw [hlint_g] at hfin
  have hc_pos := fractionalLaplacianConst_pos d hs0 hs1
  have hval := (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun z => div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _))
    (div_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity))).mp hfin
  rw [hval]
  field_simp [hc_pos.ne']

end BalakrishnanAndGagliardo

/-! ## Section 2: Fractional Sobolev Space `H^s(ℝᵈ)`, Fractional Poincaré & Exterior Integral -/

section FractionalSobolevAndExteriorIntegral

/-- Fourier Sobolev weight `1 + (2π‖ξ‖)^{2s}` defining `H^s(ℝᵈ)`. -/
def hsWeight (d : ℕ) (s : ℝ) (ξ : Rd d) : ℝ :=
  1 + (2 * π * ‖ξ‖) ^ (2 * s)

/-- Weighted Fourier measure `μ_s(dξ) = (1 + (2π‖ξ‖)^{2s}) dξ` on `ℝᵈ`. -/
def hsMeasure (d : ℕ) (s : ℝ) : Measure (Rd d) :=
  volume.withDensity (fun ξ : Rd d => ENNReal.ofReal (hsWeight d s ξ))

/-- The fractional Sobolev Hilbert space `H^s(ℝᵈ)` realized on the Fourier side as `L²(ℝᵈ, μ_s)`. -/
abbrev HsSpace (d : ℕ) (s : ℝ) := Lp ℂ 2 (hsMeasure d s)

lemma hsWeight_ge_one (d : ℕ) (s : ℝ) (ξ : Rd d) : 1 ≤ hsWeight d s ξ := by
  unfold hsWeight
  linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * ‖ξ‖) (2 * s)]

lemma measurable_hsWeight (d : ℕ) (s : ℝ) : Measurable (hsWeight d s) :=
  measurable_const.add ((measurable_const.mul continuous_norm.measurable).pow_const (2 * s))

lemma volume_le_hsMeasure (d : ℕ) (s : ℝ) : (volume : Measure (Rd d)) ≤ hsMeasure d s := by
  refine Measure.le_iff.mpr fun A hA => ?_
  unfold hsMeasure
  rw [withDensity_apply _ hA]
  calc volume A = ∫⁻ _ in A, (1 : ℝ≥0∞) ∂volume := by rw [setLIntegral_one]
    _ ≤ ∫⁻ ξ in A, ENNReal.ofReal (hsWeight d s ξ) ∂volume := by
      refine setLIntegral_mono_ae (ENNReal.measurable_ofReal.comp
        (measurable_hsWeight d s)).aemeasurable (Eventually.of_forall fun ξ _ => ?_)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hsWeight_ge_one d s ξ)

lemma hsMeasure_absolutelyContinuous_volume (d : ℕ) (s : ℝ) :
    hsMeasure d s ≪ (volume : Measure (Rd d)) :=
  withDensity_absolutelyContinuous _ _

lemma volume_absolutelyContinuous_hsMeasure (d : ℕ) (s : ℝ) :
    (volume : Measure (Rd d)) ≪ hsMeasure d s :=
  Measure.absolutelyContinuous_of_le (volume_le_hsMeasure d s)

/-- Natural contractive inclusion `HsSpace d s →L[ℂ] Lp ℂ 2 volume` (Fourier-side forgetting of
the weight `1 + (2π‖ξ‖)^{2s} ≥ 1`). -/
def hsToFreqL2 (d : ℕ) (s : ℝ) : HsSpace d s →L[ℂ] Lp ℂ 2 (volume : Measure (Rd d)) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ((Lp.memLp u).mono_measure (volume_le_hsMeasure d s)).toLp (u : Rd d → ℂ)
      map_add' := fun u v => by
        apply Lp.ext
        have h1 := ((Lp.memLp (u + v)).mono_measure (volume_le_hsMeasure d s)).coeFn_toLp
        have h2 := ((Lp.memLp u).mono_measure (volume_le_hsMeasure d s)).coeFn_toLp
        have h3 := ((Lp.memLp v).mono_measure (volume_le_hsMeasure d s)).coeFn_toLp
        have hadd := (volume_absolutelyContinuous_hsMeasure d s).ae_eq (Lp.coeFn_add u v)
        filter_upwards [h1, h2, h3, hadd,
          Lp.coeFn_add (((Lp.memLp u).mono_measure (volume_le_hsMeasure d s)).toLp (u : Rd d → ℂ))
            (((Lp.memLp v).mono_measure (volume_le_hsMeasure d s)).toLp (v : Rd d → ℂ))]
          with ξ a1 a2 a3 a4 a5
        rw [a1, a5, Pi.add_apply, a2, a3, a4, Pi.add_apply]
      map_smul' := fun c u => by
        apply Lp.ext
        have h1 := ((Lp.memLp (c • u)).mono_measure (volume_le_hsMeasure d s)).coeFn_toLp
        have h2 := ((Lp.memLp u).mono_measure (volume_le_hsMeasure d s)).coeFn_toLp
        have hsm := (volume_absolutelyContinuous_hsMeasure d s).ae_eq (Lp.coeFn_smul c u)
        filter_upwards [h1, h2, hsm,
          Lp.coeFn_smul c (((Lp.memLp u).mono_measure (volume_le_hsMeasure d s)).toLp
            (u : Rd d → ℂ))]
          with ξ a1 a2 a3 a4
        rw [a1, RingHom.id_apply, a4, Pi.smul_apply, a2, a3, Pi.smul_apply] }
    1 (fun u => by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [eLpNorm_congr_ae (((Lp.memLp u).mono_measure (volume_le_hsMeasure d s)).coeFn_toLp)]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
        (eLpNorm_mono_measure _ (volume_le_hsMeasure d s)))

lemma hsToFreqL2_coeFn (d : ℕ) (s : ℝ) (u : HsSpace d s) :
    (hsToFreqL2 d s u : Rd d → ℂ) =ᵐ[volume] (u : Rd d → ℂ) :=
  ((Lp.memLp u).mono_measure (volume_le_hsMeasure d s)).coeFn_toLp

/-- Spatial `L²(ℝᵈ)` realization of an element `u : HsSpace d s`, defined by inverse `L²`-Fourier
transform `𝓕⁻ (hsToFreqL2 d s u)`. -/
def hsToL2 (d : ℕ) (s : ℝ) : HsSpace d s →L[ℂ] Lp ℂ 2 (volume : Measure (Rd d)) :=
  (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (hsToFreqL2 d s)

lemma hsToL2_norm_le (d : ℕ) (s : ℝ) (u : HsSpace d s) : ‖hsToL2 d s u‖ ≤ ‖u‖ := by
  unfold hsToL2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hsToFreqL2_coeFn d s u)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure _ (volume_le_hsMeasure d s))

lemma fourier_hsToL2 (d : ℕ) (s : ℝ) (u : HsSpace d s) :
    (Lp.fourierTransformₗᵢ (Rd d) ℂ) (hsToL2 d s u) = hsToFreqL2 d s u := by
  unfold hsToL2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply]

/-- Continuous restriction map `Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 (volume.restrict S)`. -/
def lpRestrict (d : ℕ) (S : Set (Rd d)) :
    Lp ℂ 2 (volume : Measure (Rd d)) →L[ℂ] Lp ℂ 2 (volume.restrict S) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ((Lp.memLp f).mono_measure (Measure.restrict_le_self (s := S))).toLp (f : Rd d → ℂ)
      map_add' := fun f g => by
        apply Lp.ext
        have h1 := ((Lp.memLp (f + g)).mono_measure (Measure.restrict_le_self (s := S))).coeFn_toLp
        have h2 := ((Lp.memLp f).mono_measure (Measure.restrict_le_self (s := S))).coeFn_toLp
        have h3 := ((Lp.memLp g).mono_measure (Measure.restrict_le_self (s := S))).coeFn_toLp
        have hadd := ae_restrict_of_ae (s := S) (Lp.coeFn_add f g)
        filter_upwards [h1, h2, h3, hadd,
          Lp.coeFn_add
            (((Lp.memLp f).mono_measure (Measure.restrict_le_self (s := S))).toLp (f : Rd d → ℂ))
            (((Lp.memLp g).mono_measure (Measure.restrict_le_self (s := S))).toLp (g : Rd d → ℂ))]
          with x a1 a2 a3 a4 a5
        rw [a1, a5, Pi.add_apply, a2, a3, a4, Pi.add_apply]
      map_smul' := fun c f => by
        apply Lp.ext
        have h1 := ((Lp.memLp (c • f)).mono_measure (Measure.restrict_le_self (s := S))).coeFn_toLp
        have h2 := ((Lp.memLp f).mono_measure (Measure.restrict_le_self (s := S))).coeFn_toLp
        have hsm := ae_restrict_of_ae (s := S) (Lp.coeFn_smul c f)
        filter_upwards [h1, h2, hsm,
          Lp.coeFn_smul c (((Lp.memLp f).mono_measure (Measure.restrict_le_self (s := S))).toLp
            (f : Rd d → ℂ))]
          with x a1 a2 a3 a4
        rw [a1, RingHom.id_apply, a4, Pi.smul_apply, a2, a3, Pi.smul_apply] }
    1 (fun f => by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [eLpNorm_congr_ae
        (((Lp.memLp f).mono_measure (Measure.restrict_le_self (s := S))).coeFn_toLp)]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_mono_measure _ Measure.restrict_le_self))

lemma lpRestrict_coeFn (d : ℕ) (S : Set (Rd d)) (f : Lp ℂ 2 (volume : Measure (Rd d))) :
    (lpRestrict d S f : Rd d → ℂ) =ᵐ[volume.restrict S] (f : Rd d → ℂ) :=
  ((Lp.memLp f).mono_measure (Measure.restrict_le_self (s := S))).coeFn_toLp

/-- The closed Sobolev subspace `H̃^s(Ω) ⊆ H^s(ℝᵈ)` of functions whose spatial `L²` realization
vanishes a.e. on `Ωᶜ` (defined as the kernel of `lpRestrict d Ωᶜ ∘ hsToL2 d s`). -/
def Htilde (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) : Submodule ℂ (HsSpace d s) :=
  ((lpRestrict d Ωᶜ).comp (hsToL2 d s)).ker

lemma isClosed_Htilde (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) :
    IsClosed (Htilde d s Ω : Set (HsSpace d s)) :=
  ((lpRestrict d Ωᶜ).comp (hsToL2 d s)).isClosed_ker

instance completeSpace_Htilde (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) :
    CompleteSpace (Htilde d s Ω) :=
  (isClosed_Htilde d s Ω).completeSpace_coe

lemma mem_Htilde_iff (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) (u : HsSpace d s) :
    u ∈ Htilde d s Ω ↔ (hsToL2 d s u : Rd d → ℂ) =ᵐ[volume.restrict Ωᶜ] 0 := by
  change (lpRestrict d Ωᶜ) (hsToL2 d s u) = 0 ↔ _
  constructor
  · intro h
    have h1 := lpRestrict_coeFn d Ωᶜ (hsToL2 d s u)
    rw [h] at h1
    exact h1.symm.trans (Lp.coeFn_zero ℂ 2 (volume.restrict Ωᶜ))
  · intro h
    apply Lp.ext
    exact (lpRestrict_coeFn d Ωᶜ (hsToL2 d s u)).trans
      (h.trans (Lp.coeFn_zero ℂ 2 (volume.restrict Ωᶜ)).symm)

lemma schwartzToHs_memLp (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (φ : 𝓢(Rd d, ℂ)) :
    MemLp (((𝓕 φ : 𝓢(Rd d, ℂ)) : Rd d → ℂ)) 2 (hsMeasure d s) := by
  let hF : 𝓢(Rd d, ℂ) := 𝓕 φ
  have hmeas : AEStronglyMeasurable (hF : Rd d → ℂ) (hsMeasure d s) :=
    hF.continuous.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  change Integrable (fun ξ : Rd d => ‖hF ξ‖ ^ 2)
    (volume.withDensity (ENNReal.ofReal ∘ hsWeight d s))
  rw [integrable_withDensity_iff_integrable_smul₀'
    (ENNReal.measurable_ofReal.comp (measurable_hsWeight d s)).aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hbd_wt : ∀ ξ : Rd d, hsWeight d s ξ ≤ 2 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := fun ξ => by
    unfold hsWeight
    have h1 : (2 * π * ‖ξ‖) ^ (2 * s) ≤ 1 + (2 * π * ‖ξ‖) ^ 2 := by
      by_cases hle : 2 * π * ‖ξ‖ ≤ 1
      · have := Real.rpow_le_one (by positivity) hle (by linarith : 0 ≤ 2 * s)
        nlinarith [sq_nonneg (2 * π * ‖ξ‖)]
      · push Not at hle
        have h2 : (2 * π * ‖ξ‖) ^ (2 * s) ≤ (2 * π * ‖ξ‖) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast (2 * π * ‖ξ‖) 2]
          exact Real.rpow_le_rpow_of_exponent_le hle.le (by norm_num; linarith)
        linarith
    linarith [show (2 * π * ‖ξ‖) ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 by ring]
  obtain ⟨C0, hC0⟩ := hF.decay' 0 0
  have hF_bd : ∀ ξ : Rd d, ‖hF ξ‖ ≤ C0 := fun ξ => by
    change ‖hF.toFun ξ‖ ≤ C0
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hC0 ξ
  have hC0_nn : 0 ≤ C0 := (norm_nonneg (hF 0)).trans (hF_bd 0)
  have hdom : Integrable (fun ξ : Rd d =>
      (2 * C0) * ‖hF ξ‖ + ((2 * π) ^ 2 * C0) * (‖ξ‖ ^ 2 * ‖hF ξ‖)) volume :=
    (hF.integrable.norm.const_mul _).add ((hF.integrable_pow_mul volume 2).const_mul _)
  refine hdom.mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact ((ENNReal.measurable_ofReal.comp (measurable_hsWeight d s)).ennreal_toReal.mul
      (hF.continuous.norm.pow 2).measurable).aestronglyMeasurable
  · simp only [Function.comp, smul_eq_mul,
      ENNReal.toReal_ofReal (le_trans zero_le_one (hsWeight_ge_one d s ξ))]
    have hnn : 0 ≤ hsWeight d s ξ * ‖hF ξ‖ ^ 2 :=
      mul_nonneg (le_trans zero_le_one (hsWeight_ge_one d s ξ)) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have hsq : ‖hF ξ‖ ^ 2 ≤ C0 * ‖hF ξ‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hF_bd ξ) (norm_nonneg _)
    calc hsWeight d s ξ * ‖hF ξ‖ ^ 2
        ≤ (2 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * (C0 * ‖hF ξ‖) :=
          mul_le_mul (hbd_wt ξ) hsq (sq_nonneg _) (by positivity)
      _ = (2 * C0) * ‖hF ξ‖ + ((2 * π) ^ 2 * C0) * (‖ξ‖ ^ 2 * ‖hF ξ‖) := by ring

/-- Embed any Schwartz function `φ : 𝓢(Rd d, ℂ)` into `HsSpace d s` (for `0 < s < 1`). -/
def schwartzToHs (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (φ : 𝓢(Rd d, ℂ)) : HsSpace d s :=
  (schwartzToHs_memLp d hs0 hs1 φ).toLp (((𝓕 φ : 𝓢(Rd d, ℂ)) : Rd d → ℂ))

lemma hsToFreqL2_schwartzToHs (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (φ : 𝓢(Rd d, ℂ)) :
    hsToFreqL2 d s (schwartzToHs d hs0 hs1 φ) = (𝓕 φ).toLp 2 := by
  apply Lp.ext
  have h1 := hsToFreqL2_coeFn d s (schwartzToHs d hs0 hs1 φ)
  have h2 : (schwartzToHs d hs0 hs1 φ : Rd d → ℂ) =ᵐ[volume] ((𝓕 φ : 𝓢(Rd d, ℂ)) : Rd d → ℂ) :=
    (volume_absolutelyContinuous_hsMeasure d s).ae_eq (schwartzToHs_memLp d hs0 hs1 φ).coeFn_toLp
  have h3 := (𝓕 φ).coeFn_toLp 2 (volume : Measure (Rd d))
  filter_upwards [h1, h2, h3] with ξ a1 a2 a3
  rw [a1, a2, a3]

lemma hsToL2_schwartzToHs (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (φ : 𝓢(Rd d, ℂ)) :
    hsToL2 d s (schwartzToHs d hs0 hs1 φ) = φ.toLp 2 := by
  apply (Lp.fourierTransformₗᵢ (Rd d) ℂ).injective
  rw [fourier_hsToL2, hsToFreqL2_schwartzToHs]
  exact (SchwartzMap.toLp_fourier_eq φ).symm

/-- Any Schwartz function `φ : 𝓢(Rd d, ℂ)` vanishing outside a measurable set `Ω` belongs to
`Htilde d s Ω`. -/
lemma schwartzToHs_mem_Htilde (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set (Rd d)}
    (hΩ : MeasurableSet Ω) {φ : 𝓢(Rd d, ℂ)} (hsupp : ∀ x, x ∉ Ω → φ x = 0) :
    schwartzToHs d hs0 hs1 φ ∈ Htilde d s Ω := by
  rw [mem_Htilde_iff, hsToL2_schwartzToHs]
  have h1 := ae_restrict_of_ae (s := Ωᶜ) (φ.coeFn_toLp 2 (volume : Measure (Rd d)))
  filter_upwards [h1, ae_restrict_mem hΩ.compl] with x hx hxΩ
  rw [hx, hsupp x hxΩ]; rfl

/-- Compatibility between `L²` and `L¹` Fourier transforms on `L¹ ∩ L²`:
if `f : Rd d → ℂ` is in `L¹ ∩ L²` and `𝓕 f ∈ L²`, then `𝓕_{L²} f = (𝓕 f).toLp 2`. -/
lemma fourier_L2_eq_of_integrable (d : ℕ) {f : Rd d → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) (hF2 : MemLp (𝓕 f) 2 volume) :
    (Lp.fourierTransformₗᵢ (Rd d) ℂ) (hf2.toLp f) = hF2.toLp (𝓕 f) := by
  have hinner_eq : ∀ φ : 𝓢(Rd d, ℂ),
      ⟪(Lp.fourierTransformₗᵢ (Rd d) ℂ) (hf2.toLp f), φ.toLp 2⟫_ℂ =
        ⟪hF2.toLp (𝓕 f), φ.toLp 2⟫_ℂ := fun φ => by
    have hstep1 : ⟪(Lp.fourierTransformₗᵢ (Rd d) ℂ) (hf2.toLp f), φ.toLp 2⟫_ℂ =
        ⟪hf2.toLp f, (𝓕⁻ φ).toLp 2⟫_ℂ := by
      have h1 := (Lp.fourierTransformₗᵢ (Rd d) ℂ).inner_map_map (hf2.toLp f) ((𝓕⁻ φ).toLp 2)
      have h2 : (Lp.fourierTransformₗᵢ (Rd d) ℂ) ((𝓕⁻ φ).toLp 2) = φ.toLp 2 := by
        rw [← SchwartzMap.toLp_fourierInv_eq φ]
        exact (Lp.fourierTransformₗᵢ (Rd d) ℂ).apply_symm_apply (φ.toLp 2)
      rw [h2] at h1
      exact h1
    rw [hstep1, L2.inner_def, L2.inner_def]
    have hlhs : ∫ x : Rd d, ⟪(hf2.toLp f : Rd d → ℂ) x, ((𝓕⁻ φ).toLp 2 : Rd d → ℂ) x⟫_ℂ =
        ∫ x : Rd d, conj (f x) * (𝓕⁻ (φ : Rd d → ℂ)) x := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp, (𝓕⁻ φ).coeFn_toLp 2 (volume : Measure (Rd d))] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, mul_comm, SchwartzMap.fourierInv_coe]
    have hrhs : ∫ ξ : Rd d, ⟪(hF2.toLp (𝓕 f) : Rd d → ℂ) ξ, (φ.toLp 2 : Rd d → ℂ) ξ⟫_ℂ =
        ∫ ξ : Rd d, conj (𝓕 f ξ) * φ ξ := by
      refine integral_congr_ae ?_
      filter_upwards [hF2.coeFn_toLp, φ.coeFn_toLp 2 (volume : Measure (Rd d))] with ξ hξ1 hξ2
      rw [hξ1, hξ2, RCLike.inner_apply, mul_comm]
    rw [hlhs, hrhs]
    -- Fubini on L¹(f) × L¹(φ)!
    have hprod_int : Integrable (fun p : Rd d × Rd d =>
        conj (f p.1) * (Real.fourierChar ⟪p.1, p.2⟫_ℝ • φ p.2)) (volume.prod volume) := by
      have hdom : Integrable (fun p : Rd d × Rd d => ‖f p.1‖ * ‖φ p.2‖) (volume.prod volume) :=
        hf1.norm.mul_prod φ.integrable.norm
      refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
      · have hm1 : AEStronglyMeasurable (fun p : Rd d × Rd d => conj (f p.1))
            (volume.prod volume) :=
          (Complex.conjCLE.continuous.comp_aestronglyMeasurable hf1.aestronglyMeasurable).comp_fst
        have hm2 : AEStronglyMeasurable
            (fun p : Rd d × Rd d => Real.fourierChar ⟪p.1, p.2⟫_ℝ • φ p.2) (volume.prod volume) :=
          ((Real.continuous_fourierChar.comp continuous_inner).smul
            (φ.continuous.comp continuous_snd)).aestronglyMeasurable
        exact hm1.mul hm2
      · rw [norm_mul, RCLike.norm_conj, Circle.smul_def, smul_eq_mul, norm_mul,
          mem_sphere_zero_iff_norm.mp (Real.fourierChar ⟪p.1, p.2⟫_ℝ).2, one_mul]
    calc ∫ x : Rd d, conj (f x) * (𝓕⁻ (φ : Rd d → ℂ)) x
        = ∫ x : Rd d, ∫ ξ : Rd d, conj (f x) * (Real.fourierChar ⟪x, ξ⟫_ℝ • φ ξ) := by
            congr 1; funext x
            rw [Real.fourierInv_eq, ← integral_const_mul]
            congr 1; funext ξ; rw [real_inner_comm]
      _ = ∫ ξ : Rd d, ∫ x : Rd d, conj (f x) * (Real.fourierChar ⟪x, ξ⟫_ℝ • φ ξ) :=
            MeasureTheory.integral_integral_swap hprod_int
      _ = ∫ ξ : Rd d, conj (𝓕 f ξ) * φ ξ := by
            congr 1; funext ξ
            rw [Real.fourier_eq, conj_integral
                (by
                  refine hf1.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
                  · exact ((Real.continuous_fourierChar.comp
                      (continuous_inner.comp
                        (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable).smul
                      hf1.aestronglyMeasurable
                  · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]),
              ← integral_mul_const]
            congr 1; funext x
            rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
              Real.fourierChar_apply, Real.fourierChar_apply, map_mul, ← Complex.exp_conj,
              map_mul, Complex.conj_ofReal, Complex.conj_I]
            have hneg : (((2 * π * -⟪x, ξ⟫_ℝ : ℝ) : ℂ) * -I) =
                (((2 * π * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * I) := by push_cast; ring
            rw [hneg]; ring
  have hdiff_zero : (Lp.fourierTransformₗᵢ (Rd d) ℂ) (hf2.toLp f) - hF2.toLp (𝓕 f) = 0 := by
    have hdense := SchwartzMap.denseRange_toLpCLM (E := Rd d) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top
    have hcont : Continuous (fun y : Lp ℂ 2 (volume : Measure (Rd d)) =>
        ⟪(Lp.fourierTransformₗᵢ (Rd d) ℂ) (hf2.toLp f) - hF2.toLp (𝓕 f), y⟫_ℂ) :=
      continuous_const.inner continuous_id
    have hzero_all : ∀ y : Lp ℂ 2 (volume : Measure (Rd d)),
        ⟪(Lp.fourierTransformₗᵢ (Rd d) ℂ) (hf2.toLp f) - hF2.toLp (𝓕 f), y⟫_ℂ = 0 := fun y => by
      refine hdense.induction_on y (isClosed_eq hcont continuous_const) fun φ => ?_
      rw [inner_sub_left]
      exact sub_eq_zero.mpr (hinner_eq φ)
    exact inner_self_eq_zero.mp (hzero_all _)
  exact sub_eq_zero.mp hdiff_zero

/-- Compatibility between `L²` and `L¹` inverse Fourier transforms on `L¹ ∩ L²`. -/
lemma fourierInv_L2_eq_of_integrable (d : ℕ) {g : Rd d → ℂ} (hg1 : Integrable g volume)
    (hg2 : MemLp g 2 volume) (hG2 : MemLp (𝓕⁻ g) 2 volume) :
    (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hg2.toLp g) = hG2.toLp (𝓕⁻ g) := by
  have hinner_eq : ∀ φ : 𝓢(Rd d, ℂ),
      ⟪(Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hg2.toLp g), φ.toLp 2⟫_ℂ =
        ⟪hG2.toLp (𝓕⁻ g), φ.toLp 2⟫_ℂ := fun φ => by
    have hstep1 : ⟪(Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hg2.toLp g), φ.toLp 2⟫_ℂ =
        ⟪hg2.toLp g, (𝓕 φ).toLp 2⟫_ℂ := by
      have h1 := (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm.inner_map_map (hg2.toLp g) ((𝓕 φ).toLp 2)
      have h2 : (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm ((𝓕 φ).toLp 2) = φ.toLp 2 := by
        rw [← SchwartzMap.toLp_fourier_eq φ]
        exact (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm_apply_apply (φ.toLp 2)
      rw [h2] at h1
      exact h1
    rw [hstep1, L2.inner_def, L2.inner_def]
    have hlhs : ∫ ξ : Rd d, ⟪(hg2.toLp g : Rd d → ℂ) ξ, ((𝓕 φ).toLp 2 : Rd d → ℂ) ξ⟫_ℂ =
        ∫ ξ : Rd d, conj (g ξ) * (𝓕 (φ : Rd d → ℂ)) ξ := by
      refine integral_congr_ae ?_
      filter_upwards [hg2.coeFn_toLp, (𝓕 φ).coeFn_toLp 2 (volume : Measure (Rd d))] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm, SchwartzMap.fourier_coe]
    have hrhs : ∫ x : Rd d, ⟪(hG2.toLp (𝓕⁻ g) : Rd d → ℂ) x, (φ.toLp 2 : Rd d → ℂ) x⟫_ℂ =
        ∫ x : Rd d, conj (𝓕⁻ g x) * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hG2.coeFn_toLp, φ.coeFn_toLp 2 (volume : Measure (Rd d))] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
    rw [hlhs, hrhs]
    have hprod_int : Integrable (fun p : Rd d × Rd d =>
        conj (g p.1) * (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) • φ p.2)) (volume.prod volume) := by
      have hdom : Integrable (fun p : Rd d × Rd d => ‖g p.1‖ * ‖φ p.2‖) (volume.prod volume) :=
        hg1.norm.mul_prod φ.integrable.norm
      refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
      · have hm1 : AEStronglyMeasurable (fun p : Rd d × Rd d => conj (g p.1))
            (volume.prod volume) :=
          (Complex.conjCLE.continuous.comp_aestronglyMeasurable hg1.aestronglyMeasurable).comp_fst
        have hm2 : AEStronglyMeasurable
            (fun p : Rd d × Rd d => Real.fourierChar (-⟪p.2, p.1⟫_ℝ) • φ p.2)
            (volume.prod volume) :=
          ((Real.continuous_fourierChar.comp
            (continuous_inner.comp (continuous_snd.prodMk continuous_fst)).neg).smul
            (φ.continuous.comp continuous_snd)).aestronglyMeasurable
        exact hm1.mul hm2
      · rw [norm_mul, RCLike.norm_conj, Circle.smul_def, smul_eq_mul, norm_mul,
          Circle.norm_coe, one_mul]
    calc ∫ ξ : Rd d, conj (g ξ) * (𝓕 (φ : Rd d → ℂ)) ξ
        = ∫ ξ : Rd d, ∫ x : Rd d, conj (g ξ) * (Real.fourierChar (-⟪x, ξ⟫_ℝ) • φ x) := by
            congr 1; funext ξ
            rw [Real.fourier_eq, ← integral_const_mul]
      _ = ∫ x : Rd d, ∫ ξ : Rd d, conj (g ξ) * (Real.fourierChar (-⟪x, ξ⟫_ℝ) • φ x) :=
            MeasureTheory.integral_integral_swap hprod_int
      _ = ∫ x : Rd d, conj (𝓕⁻ g x) * φ x := by
            congr 1; funext x
            rw [Real.fourierInv_eq, conj_integral
                (by
                  refine hg1.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
                  · exact ((Real.continuous_fourierChar.comp
                      (continuous_inner.comp
                        (continuous_id.prodMk continuous_const))).aestronglyMeasurable).smul
                      hg1.aestronglyMeasurable
                  · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]),
              ← integral_mul_const]
            congr 1; funext ξ
            rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
              Real.fourierChar_apply, Real.fourierChar_apply, map_mul, ← Complex.exp_conj,
              map_mul, Complex.conj_ofReal, Complex.conj_I, real_inner_comm ξ x]
            have hneg : (((2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * -I) =
                (((2 * π * -⟪ξ, x⟫_ℝ : ℝ) : ℂ) * I) := by push_cast; ring
            rw [hneg]; ring
  have hdiff_zero : (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hg2.toLp g) - hG2.toLp (𝓕⁻ g) = 0 := by
    have hdense := SchwartzMap.denseRange_toLpCLM (E := Rd d) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top
    have hcont : Continuous (fun y : Lp ℂ 2 (volume : Measure (Rd d)) =>
        ⟪(Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hg2.toLp g) - hG2.toLp (𝓕⁻ g), y⟫_ℂ) :=
      continuous_const.inner continuous_id
    have hzero_all : ∀ y : Lp ℂ 2 (volume : Measure (Rd d)),
        ⟪(Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hg2.toLp g) - hG2.toLp (𝓕⁻ g), y⟫_ℂ = 0 :=
      fun y => by
      refine hdense.induction_on y (isClosed_eq hcont continuous_const) fun φ => ?_
      rw [inner_sub_left]
      exact sub_eq_zero.mpr (hinner_eq φ)
    exact inner_self_eq_zero.mp (hzero_all _)
  exact sub_eq_zero.mp hdiff_zero

private lemma l2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖(f : α → ℂ) x‖ ^ 2 ∂μ := by
  have hre : ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, L2.inner_def, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner f f)]
  congr 1; funext x
  rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Exact `L²` translation-difference Plancherel identity for EVERY `f : Lp ℂ 2 volume` and
EVERY shift `z : Rd d`:
$$\int_{\mathbb{R}^d} \|f(x + z) - f(x)\|^2\,dx
  = \int_{\mathbb{R}^d} \bigl\|1 - e^{2\pi i \langle \xi, z\rangle}\bigr\|^2\,
      \|(\mathcal{F}_{L^2} f)(\xi)\|^2\,d\xi.$$ -/
theorem l2_translate_diff_plancherel (d : ℕ) (f : Lp ℂ 2 (volume : Measure (Rd d))) (z : Rd d) :
    ∫ x : Rd d, ‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2 =
      ∫ ξ : Rd d, ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 *
        ‖((Lp.fourierTransformₗᵢ (Rd d) ℂ) f : Rd d → ℂ) ξ‖ ^ 2 := by
  have hmp : MeasurePreserving (fun x : Rd d => x + z) volume volume :=
    measurePreserving_add_right volume z
  have hmem_tr : ∀ g : Lp ℂ 2 (volume : Measure (Rd d)),
      MemLp (fun x : Rd d => (g : Rd d → ℂ) (x + z)) 2 volume := fun g =>
    (Lp.memLp g).comp_measurePreserving hmp
  let T : Lp ℂ 2 (volume : Measure (Rd d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Rd d)) :=
    LinearMap.mkContinuous
      { toFun := fun g => (hmem_tr g).toLp (fun x => (g : Rd d → ℂ) (x + z))
        map_add' := fun g₁ g₂ => by
          apply Lp.ext
          have hadd := hmp.quasiMeasurePreserving.ae (Lp.coeFn_add g₁ g₂)
          filter_upwards [(hmem_tr (g₁ + g₂)).coeFn_toLp, (hmem_tr g₁).coeFn_toLp,
            (hmem_tr g₂).coeFn_toLp, hadd,
            Lp.coeFn_add ((hmem_tr g₁).toLp _) ((hmem_tr g₂).toLp _)] with x a1 a2 a3 a4 a5
          rw [a1, a5, Pi.add_apply, a2, a3, a4, Pi.add_apply]
        map_smul' := fun c g => by
          apply Lp.ext
          have hsm := hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c g)
          filter_upwards [(hmem_tr (c • g)).coeFn_toLp, (hmem_tr g).coeFn_toLp, hsm,
            Lp.coeFn_smul c ((hmem_tr g).toLp _)] with x a1 a2 a3 a4
          rw [a1, RingHom.id_apply, a4, Pi.smul_apply, a2, a3, Pi.smul_apply] }
      1 (fun g => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, Lp.norm_def, Lp.norm_def,
          eLpNorm_congr_ae (hmem_tr g).coeFn_toLp]
        have heq : eLpNorm (fun x : Rd d => (g : Rd d → ℂ) (x + z)) 2 volume =
            eLpNorm (g : Rd d → ℂ) 2 volume :=
          eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g) hmp
        rw [heq])
  let m : Rd d → ℂ := fun ξ => Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I) - 1
  have hm_cont : Continuous m :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_inner.comp
        (continuous_id.prodMk continuous_const)))).mul continuous_const)).sub continuous_const
  have hm_bd : ∀ ξ : Rd d, ‖m ξ‖ ≤ 2 := fun ξ => by
    dsimp only [m]
    calc ‖Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I) - 1‖
        ≤ ‖Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  have hmem_M : ∀ g : Lp ℂ 2 (volume : Measure (Rd d)),
      MemLp (fun ξ : Rd d => m ξ * (g : Rd d → ℂ) ξ) 2 volume := fun g => by
    refine MemLp.mono' ((Lp.memLp g).norm.const_mul 2)
      (hm_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) ?_
    filter_upwards with ξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hm_bd ξ) (norm_nonneg ((g : Rd d → ℂ) ξ))
  let M : Lp ℂ 2 (volume : Measure (Rd d)) →L[ℂ] Lp ℂ 2 (volume : Measure (Rd d)) :=
    LinearMap.mkContinuous
      { toFun := fun g => (hmem_M g).toLp (fun ξ => m ξ * (g : Rd d → ℂ) ξ)
        map_add' := fun g₁ g₂ => by
          apply Lp.ext
          filter_upwards [(hmem_M (g₁ + g₂)).coeFn_toLp, (hmem_M g₁).coeFn_toLp,
            (hmem_M g₂).coeFn_toLp, Lp.coeFn_add g₁ g₂,
            Lp.coeFn_add ((hmem_M g₁).toLp _) ((hmem_M g₂).toLp _)] with ξ a1 a2 a3 a4 a5
          rw [a1, a5, Pi.add_apply, a2, a3, a4, Pi.add_apply, mul_add]
        map_smul' := fun c g => by
          apply Lp.ext
          filter_upwards [(hmem_M (c • g)).coeFn_toLp, (hmem_M g).coeFn_toLp,
            Lp.coeFn_smul c g, Lp.coeFn_smul c ((hmem_M g).toLp _)] with ξ a1 a2 a3 a4
          rw [a1, RingHom.id_apply, a4, Pi.smul_apply, a2, a3, Pi.smul_apply, smul_eq_mul,
            smul_eq_mul]; ring }
      2 (fun g => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hm_g := hm_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
        have hle : eLpNorm (fun ξ => m ξ * (g : Rd d → ℂ) ξ) 2 volume ≤
            ENNReal.ofReal 2 * eLpNorm (g : Rd d → ℂ) 2 volume := by
          calc eLpNorm (fun ξ => m ξ * (g : Rd d → ℂ) ξ) 2 volume
              ≤ eLpNorm ((2 : ℝ) • fun ξ => ‖(g : Rd d → ℂ) ξ‖) 2 volume := by
                refine eLpNorm_mono_ae hm_g (Eventually.of_forall fun ξ => ?_)
                simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
                  abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                  abs_of_nonneg (norm_nonneg ((g : Rd d → ℂ) ξ))]
                exact mul_le_mul_of_nonneg_right (hm_bd ξ) (norm_nonneg ((g : Rd d → ℂ) ξ))
            _ = ENNReal.ofReal 2 * eLpNorm (fun ξ => ‖(g : Rd d → ℂ) ξ‖) 2 volume := by
                rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by norm_num)]
            _ = ENNReal.ofReal 2 * eLpNorm (g : Rd d → ℂ) 2 volume := by
                rw [eLpNorm_norm (g : Rd d → ℂ) (Lp.aestronglyMeasurable g)]
        have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (Lp.eLpNorm_ne_top g)) hle
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hto
        rw [Lp.norm_def, Lp.norm_def]
        rwa [eLpNorm_congr_ae (hmem_M g).coeFn_toLp])
  -- Show 𝓕(T g - g) = M (𝓕 g) for all g by density of SchwartzMap!
  have hop_eq : ∀ g : Lp ℂ 2 (volume : Measure (Rd d)),
      (Lp.fourierTransformₗᵢ (Rd d) ℂ) (T g - g) = M ((Lp.fourierTransformₗᵢ (Rd d) ℂ) g) :=
    fun g => by
    have hdense := SchwartzMap.denseRange_toLpCLM (E := Rd d) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top
    have hc1 : Continuous (fun y : Lp ℂ 2 (volume : Measure (Rd d)) =>
        (Lp.fourierTransformₗᵢ (Rd d) ℂ) (T y - y)) :=
      (Lp.fourierTransformₗᵢ (Rd d) ℂ).continuous.comp (T.continuous.sub continuous_id)
    have hc2 : Continuous (fun y : Lp ℂ 2 (volume : Measure (Rd d)) =>
        M ((Lp.fourierTransformₗᵢ (Rd d) ℂ) y)) :=
      M.continuous.comp (Lp.fourierTransformₗᵢ (Rd d) ℂ).continuous
    refine hdense.induction_on g (isClosed_eq hc1 hc2) fun φ => ?_
    let hfun : Rd d → ℂ := fun x => φ (x + z) - φ x
    have hh1 : Integrable hfun volume :=
      (φ.integrable.comp_add_right z).sub φ.integrable
    have hh2 : MemLp hfun 2 volume :=
      ((φ.memLp 2 volume).comp_measurePreserving hmp).sub (φ.memLp 2 volume)
    have hFh_eq : ∀ ξ : Rd d, 𝓕 hfun ξ = m ξ * ((𝓕 φ : 𝓢(Rd d, ℂ)) ξ) := fun ξ => by
      rw [SchwartzMap.fourier_coe φ]
      dsimp only [hfun, m]
      rw [Real.fourier_eq, Real.fourier_eq]
      have hint1 : Integrable
          (fun x : Rd d => Real.fourierChar (-⟪x, ξ⟫_ℝ) • φ (x + z)) volume := by
        refine (φ.integrable.comp_add_right z).norm.mono' ?_ (Eventually.of_forall fun x => ?_)
        · exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
            (continuous_id.prodMk continuous_const)).neg).smul
            (φ.continuous.comp (continuous_id.add continuous_const))).aestronglyMeasurable
        · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
      have hint2 : Integrable (fun x : Rd d => Real.fourierChar (-⟪x, ξ⟫_ℝ) • φ x) volume := by
        refine φ.integrable.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
        · exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
            (continuous_id.prodMk continuous_const)).neg).smul φ.continuous).aestronglyMeasurable
        · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
      have hsub_s : (fun x : Rd d => Real.fourierChar (-⟪x, ξ⟫_ℝ) • (φ (x + z) - φ x)) =
          fun x => Real.fourierChar (-⟪x, ξ⟫_ℝ) • φ (x + z) -
            Real.fourierChar (-⟪x, ξ⟫_ℝ) • φ x := by
        funext x; rw [smul_sub]
      rw [hsub_s, integral_sub hint1 hint2]
      have hshift : ∫ x : Rd d, Real.fourierChar (-⟪x, ξ⟫_ℝ) • φ (x + z) =
          Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I) *
            ∫ y : Rd d, Real.fourierChar (-⟪y, ξ⟫_ℝ) • φ y := by
        calc ∫ x : Rd d, Real.fourierChar (-⟪x, ξ⟫_ℝ) • φ (x + z)
            = ∫ x : Rd d, Real.fourierChar (-⟪(x + z) - z, ξ⟫_ℝ) • φ (x + z) := by
                simp_rw [add_sub_cancel_right]
          _ = ∫ y : Rd d, Real.fourierChar (-⟪y - z, ξ⟫_ℝ) • φ y :=
                integral_add_right_eq_self
                  (fun y : Rd d => Real.fourierChar (-⟪y - z, ξ⟫_ℝ) • φ y) z
          _ = Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I) *
                ∫ y : Rd d, Real.fourierChar (-⟪y, ξ⟫_ℝ) • φ y := by
                rw [← integral_const_mul]
                congr 1; funext x
                rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
                  Real.fourierChar_apply, Real.fourierChar_apply, ← mul_assoc, ← Complex.exp_add]
                congr 2
                rw [inner_sub_left, real_inner_comm ξ z]; push_cast; ring
      rw [hshift]; ring
    have hF2 : MemLp (𝓕 hfun) 2 volume := by
      let hFφ_S : 𝓢(Rd d, ℂ) := 𝓕 φ
      have hFφ : MemLp (hFφ_S : Rd d → ℂ) 2 volume := hFφ_S.memLp 2 volume
      refine MemLp.mono' (hFφ.norm.const_mul 2)
        ((hm_cont.mul hFφ_S.continuous).aestronglyMeasurable.congr
          (Eventually.of_forall fun ξ => (hFh_eq ξ).symm)) ?_
      filter_upwards with ξ
      rw [hFh_eq ξ, norm_mul]
      exact mul_le_mul_of_nonneg_right (hm_bd ξ) (norm_nonneg _)
    rw [SchwartzMap.toLpCLM_apply]
    have hT_eq : T (φ.toLp 2 (volume : Measure (Rd d))) - φ.toLp 2 (volume : Measure (Rd d)) =
        hh2.toLp hfun := by
      apply Lp.ext
      have htr_ae := hmp.quasiMeasurePreserving.ae (φ.coeFn_toLp 2 (volume : Measure (Rd d)))
      filter_upwards [Lp.coeFn_sub (T (φ.toLp 2 (volume : Measure (Rd d))))
          (φ.toLp 2 (volume : Measure (Rd d))),
        (hmem_tr (φ.toLp 2 (volume : Measure (Rd d)))).coeFn_toLp, htr_ae,
        φ.coeFn_toLp 2 (volume : Measure (Rd d)), hh2.coeFn_toLp] with x a1 a2 a3 a4 a5
      rw [a1, Pi.sub_apply]
      change ((hmem_tr (φ.toLp 2 (volume : Measure (Rd d)))).toLp _ : Rd d → ℂ) x -
        (φ.toLp 2 (volume : Measure (Rd d)) : Rd d → ℂ) x = (hh2.toLp hfun : Rd d → ℂ) x
      rw [a2, a3, a4, a5]
    rw [hT_eq, fourier_L2_eq_of_integrable d hh1 hh2 hF2]
    apply Lp.ext
    have hFφ_eq : (Lp.fourierTransformₗᵢ (Rd d) ℂ) (φ.toLp 2 (volume : Measure (Rd d))) =
        (𝓕 φ).toLp 2 (volume : Measure (Rd d)) :=
      SchwartzMap.toLp_fourier_eq φ
    rw [hFφ_eq]
    filter_upwards [hF2.coeFn_toLp, (hmem_M ((𝓕 φ).toLp 2 (volume : Measure (Rd d)))).coeFn_toLp,
      (𝓕 φ).coeFn_toLp 2 (volume : Measure (Rd d))] with ξ a1 a2 a3
    change (hF2.toLp (𝓕 hfun) : Rd d → ℂ) ξ =
      ((hmem_M ((𝓕 φ).toLp 2 (volume : Measure (Rd d)))).toLp _ : Rd d → ℂ) ξ
    rw [a1, a2, a3, hFh_eq ξ]
  -- Take ‖·‖^2 of hop_eq f!
  have hnorm_sq : ‖T f - f‖ ^ 2 = ‖M ((Lp.fourierTransformₗᵢ (Rd d) ℂ) f)‖ ^ 2 := by
    rw [← (Lp.fourierTransformₗᵢ (Rd d) ℂ).norm_map (T f - f), hop_eq f]
  have hlhs : ‖T f - f‖ ^ 2 = ∫ x : Rd d, ‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (T f) f, (hmem_tr f).coeFn_toLp] with x a1 a2
    rw [a1, Pi.sub_apply]
    change ‖((hmem_tr f).toLp _ : Rd d → ℂ) x - (f : Rd d → ℂ) x‖ ^ 2 = _
    rw [a2]
  have hrhs : ‖M ((Lp.fourierTransformₗᵢ (Rd d) ℂ) f)‖ ^ 2 =
      ∫ ξ : Rd d, ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 *
        ‖((Lp.fourierTransformₗᵢ (Rd d) ℂ) f : Rd d → ℂ) ξ‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(hmem_M ((Lp.fourierTransformₗᵢ (Rd d) ℂ) f)).coeFn_toLp] with ξ hξ
    change ‖((hmem_M ((Lp.fourierTransformₗᵢ (Rd d) ℂ) f)).toLp _ : Rd d → ℂ) ξ‖ ^ 2 = _
    rw [hξ, norm_mul, mul_pow]
    congr 1
    dsimp only [m]
    rw [norm_sub_rev]
  rw [← hlhs, ← hrhs, hnorm_sq]

/-- **Exact `H^s(ℝᵈ)` Gagliardo = Fourier Energy Identity (ALL `u : HsSpace d s`, ZERO smoothness
assumption!):** for `d ≥ 1`, `0 < s < 1`, and EVERY `u : HsSpace d s`:
$$\int_{\mathbb{R}^d} (2\pi \|\xi\|)^{2s}\,\|u(\xi)\|^2\,d\xi
  = \frac{c_{d,s}}{2} \int_{\mathbb{R}^d}
      \frac{\int_{\mathbb{R}^d} \|(\mathrm{hsToL2}\,u)(x + z) - (\mathrm{hsToL2}\,u)(x)\|^2\,dx}
        {\|z\|^{d + 2s}}\,dz.$$ -/
theorem hs_gagliardo_norm_eq_fourier (d : ℕ) (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (u : HsSpace d s) :
    Integrable (fun z : Rd d => (∫ x : Rd d,
      ‖(hsToL2 d s u : Rd d → ℂ) (x + z) - (hsToL2 d s u : Rd d → ℂ) x‖ ^ 2) /
      ‖z‖ ^ ((d : ℝ) + 2 * s)) volume ∧
    ∫ ξ : Rd d, (2 * π * ‖ξ‖) ^ (2 * s) * ‖(u : Rd d → ℂ) ξ‖ ^ 2 =
      (fractionalLaplacianConst d s / 2) *
        ∫ z : Rd d, (∫ x : Rd d,
          ‖(hsToL2 d s u : Rd d → ℂ) (x + z) - (hsToL2 d s u : Rd d → ℂ) x‖ ^ 2) /
          ‖z‖ ^ ((d : ℝ) + 2 * s) := by
  let f := hsToL2 d s u
  have hFu : (Lp.fourierTransformₗᵢ (Rd d) ℂ) f = hsToFreqL2 d s u := fourier_hsToL2 d s u
  have hu_sq_int : Integrable (fun ξ : Rd d => hsWeight d s ξ * ‖(u : Rd d → ℂ) ξ‖ ^ 2) volume := by
    have hmem2 : Integrable (fun ξ : Rd d => ‖(u : Rd d → ℂ) ξ‖ ^ 2)
        (volume.withDensity (ENNReal.ofReal ∘ hsWeight d s)) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    rw [integrable_withDensity_iff_integrable_smul₀'
      (ENNReal.measurable_ofReal.comp (measurable_hsWeight d s)).aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hmem2
    refine hmem2.congr (Eventually.of_forall fun ξ => ?_)
    simp only [Function.comp, smul_eq_mul,
      ENNReal.toReal_ofReal (le_trans zero_le_one (hsWeight_ge_one d s ξ))]
  have hlhs_int : Integrable
      (fun ξ : Rd d => (2 * π * ‖ξ‖) ^ (2 * s) * ‖(u : Rd d → ℂ) ξ‖ ^ 2) volume := by
    refine hu_sq_int.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (((measurable_const.mul continuous_norm.measurable).pow_const
          (2 * s)).aestronglyMeasurable.mul
        (((Lp.aestronglyMeasurable u).mono_ac
          (volume_absolutelyContinuous_hsMeasure d s)).norm.pow 2))
    · have hnn : 0 ≤ (2 * π * ‖ξ‖) ^ (2 * s) * ‖(u : Rd d → ℂ) ξ‖ ^ 2 :=
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      unfold hsWeight
      nlinarith [sq_nonneg ‖(u : Rd d → ℂ) ξ‖]
  -- Tonelli on (z, ξ) ∈ Rd d × Rd d for nonnegative integrand
  let Φ : Rd d × Rd d → ℝ := fun p =>
    (‖(1 : ℂ) - Complex.exp (((2 * π * ⟪p.2, p.1⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 /
      ‖p.1‖ ^ ((d : ℝ) + 2 * s)) * ‖(u : Rd d → ℂ) p.2‖ ^ 2
  have hmeas_u : AEMeasurable (fun ξ : Rd d => ‖(u : Rd d → ℂ) ξ‖ ^ 2) volume :=
    (((Lp.aestronglyMeasurable u).mono_ac
      (volume_absolutelyContinuous_hsMeasure d s)).norm.pow 2).aemeasurable
  have hmeas_Φ : AEMeasurable (fun p : Rd d × Rd d => ENNReal.ofReal (Φ p))
      (volume.prod volume) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
    have hm1 : Measurable (fun p : Rd d × Rd d =>
        ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪p.2, p.1⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 /
          ‖p.1‖ ^ ((d : ℝ) + 2 * s)) :=
      (((continuous_const.sub (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul
          (continuous_inner.comp (continuous_snd.prodMk continuous_fst)))).mul
          continuous_const))).norm.pow 2).measurable.div
        ((continuous_norm.comp continuous_fst).measurable.pow_const _))
    exact hm1.aemeasurable.mul
      (hmeas_u.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have htonelli := MeasureTheory.lintegral_lintegral_swap (μ := (volume : Measure (Rd d)))
    (ν := (volume : Measure (Rd d))) (f := fun z ξ => ENNReal.ofReal (Φ (z, ξ))) hmeas_Φ
  -- Compute ξ-outer / z-inner side:
  have hinner_ξ : ∀ ξ : Rd d,
      ∫⁻ z : Rd d, ENNReal.ofReal (Φ (z, ξ)) =
        ENNReal.ofReal (((2 * π * ‖ξ‖) ^ (2 * s) / (fractionalLaplacianConst d s / 2)) *
          ‖(u : Rd d → ℂ) ξ‖ ^ 2) := fun ξ => by
    have hsplit : ∀ z : Rd d, ENNReal.ofReal (Φ (z, ξ)) =
        ENNReal.ofReal (‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 /
          ‖z‖ ^ ((d : ℝ) + 2 * s)) * ENNReal.ofReal (‖(u : Rd d → ℂ) ξ‖ ^ 2) := fun z => by
      dsimp only [Φ]
      rw [ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _))]
    simp_rw [hsplit]
    have hmeas_g : AEMeasurable (fun z : Rd d => ENNReal.ofReal
        (‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 /
          ‖z‖ ^ ((d : ℝ) + 2 * s))) volume :=
      (ENNReal.measurable_ofReal.comp
        (((continuous_const.sub (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul
            (continuous_inner.comp (continuous_const.prodMk continuous_id)))).mul
            continuous_const))).norm.pow 2).measurable.div
          (continuous_norm.measurable.pow_const _))).aemeasurable
    rw [lintegral_mul_const'' _ hmeas_g]
    have hsym := (fractional_laplacian_symbol_eq_gagliardo d hd hs0 hs1 ξ).2
    have hc_pos := fractionalLaplacianConst_pos d hs0 hs1
    have hg_val : ∫ z : Rd d,
        ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 /
          ‖z‖ ^ ((d : ℝ) + 2 * s) =
        (2 * π * ‖ξ‖) ^ (2 * s) / (fractionalLaplacianConst d s / 2) := by
      rw [eq_div_iff (by positivity)]; linarith
    have hint_g : Integrable (fun z : Rd d =>
        ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 /
          ‖z‖ ^ ((d : ℝ) + 2 * s)) volume := by
      rcases eq_or_ne ξ 0 with rfl | hξ
      · simp only [inner_zero_left, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
          sub_self, norm_zero, sq, zero_div]
        exact integrable_zero _ _ _
      · by_contra hnot
        rw [integral_undef hnot] at hg_val
        have hpos : 0 < (2 * π * ‖ξ‖) ^ (2 * s) / (fractionalLaplacianConst d s / 2) := by
          have : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ; positivity
        linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g
      (Eventually.of_forall fun z => div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _)),
      hg_val, ← ENNReal.ofReal_mul (by positivity)]
  -- Compute z-outer / ξ-inner side via l2_translate_diff_plancherel!
  have hinner_z : ∀ z : Rd d,
      ∫⁻ ξ : Rd d, ENNReal.ofReal (Φ (z, ξ)) =
        ENNReal.ofReal ((∫ x : Rd d, ‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2) /
          ‖z‖ ^ ((d : ℝ) + 2 * s)) := fun z => by
    have hsplit : ∀ ξ : Rd d, ENNReal.ofReal (Φ (z, ξ)) =
        ENNReal.ofReal (‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 *
          ‖(u : Rd d → ℂ) ξ‖ ^ 2) * ENNReal.ofReal ((‖z‖ ^ ((d : ℝ) + 2 * s))⁻¹) := fun ξ => by
      dsimp only [Φ]
      rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      congr 1; ring
    simp_rw [hsplit]
    have hmeas_ξ : AEMeasurable (fun ξ : Rd d => ENNReal.ofReal
        (‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 *
          ‖(u : Rd d → ℂ) ξ‖ ^ 2)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((((continuous_const.sub (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul
            (continuous_inner.comp (continuous_id.prodMk continuous_const)))).mul
            continuous_const))).norm.pow 2).measurable.aemeasurable).mul hmeas_u)
    rw [lintegral_mul_const'' _ hmeas_ξ]
    have hpl := l2_translate_diff_plancherel d f z
    rw [hFu] at hpl
    have hcongr : ∫ ξ : Rd d,
          ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 *
            ‖(hsToFreqL2 d s u : Rd d → ℂ) ξ‖ ^ 2 =
        ∫ ξ : Rd d,
          ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 *
            ‖(u : Rd d → ℂ) ξ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hsToFreqL2_coeFn d s u] with ξ hξ; rw [hξ]
    rw [hcongr] at hpl
    have hint_ξ : Integrable (fun ξ : Rd d =>
        ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 *
          ‖(u : Rd d → ℂ) ξ‖ ^ 2) volume := by
      refine (hu_sq_int.const_mul 4).mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · exact (((continuous_const.sub (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul
            (continuous_inner.comp (continuous_id.prodMk continuous_const)))).mul
            continuous_const))).norm.pow 2).aestronglyMeasurable.mul
          (((Lp.aestronglyMeasurable u).mono_ac
            (volume_absolutelyContinuous_hsMeasure d s)).norm.pow 2))
      · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hbd2 : ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ≤ 2 := by
          calc ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖
              ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_one, Complex.norm_exp_ofReal_mul_I]; norm_num
        have hsq4 : ‖(1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I)‖ ^ 2 ≤ 4 := by
          nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (((2 * π * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * I))]
        have h1w : 1 ≤ hsWeight d s ξ := hsWeight_ge_one d s ξ
        nlinarith [sq_nonneg ‖(u : Rd d → ℂ) ξ‖]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ξ
      (Eventually.of_forall fun ξ => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      ← hpl, ← ENNReal.ofReal_mul (integral_nonneg fun x => sq_nonneg _), div_eq_mul_inv]
  simp_rw [hinner_z, hinner_ξ] at htonelli
  have hc_pos := fractionalLaplacianConst_pos d hs0 hs1
  have hrhs_lint : ∫⁻ ξ : Rd d, ENNReal.ofReal
      (((2 * π * ‖ξ‖) ^ (2 * s) / (fractionalLaplacianConst d s / 2)) * ‖(u : Rd d → ℂ) ξ‖ ^ 2) =
      ENNReal.ofReal ((∫ ξ : Rd d, (2 * π * ‖ξ‖) ^ (2 * s) * ‖(u : Rd d → ℂ) ξ‖ ^ 2) /
        (fractionalLaplacianConst d s / 2)) := by
    have hdiv_int : Integrable (fun ξ : Rd d =>
        ((2 * π * ‖ξ‖) ^ (2 * s) / (fractionalLaplacianConst d s / 2)) *
          ‖(u : Rd d → ℂ) ξ‖ ^ 2) volume := by
      have heq : (fun ξ : Rd d =>
            ((2 * π * ‖ξ‖) ^ (2 * s) / (fractionalLaplacianConst d s / 2)) *
              ‖(u : Rd d → ℂ) ξ‖ ^ 2) =
          fun ξ : Rd d => (fractionalLaplacianConst d s / 2)⁻¹ *
            ((2 * π * ‖ξ‖) ^ (2 * s) * ‖(u : Rd d → ℂ) ξ‖ ^ 2) := by funext ξ; ring
      rw [heq]; exact hlhs_int.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hdiv_int (Eventually.of_forall fun ξ =>
      mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)) (sq_nonneg _))]
    congr 1
    rw [← integral_div]
    congr 1; funext ξ; ring
  rw [hrhs_lint] at htonelli
  -- Deduce integrability of the z-integral and match Bochner integrals!
  have hmeas_z : AEStronglyMeasurable (fun z : Rd d =>
      (∫ x : Rd d, ‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2) /
        ‖z‖ ^ ((d : ℝ) + 2 * s)) volume := by
    have heq_m : ∀ z : Rd d,
        (∫ x : Rd d, ‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2) /
          ‖z‖ ^ ((d : ℝ) + 2 * s) =
        (∫⁻ ξ : Rd d, ENNReal.ofReal (Φ (z, ξ))).toReal := fun z => by
      rw [hinner_z z, ENNReal.toReal_ofReal (div_nonneg
        (integral_nonneg fun x => sq_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _))]
    have hm_lint : AEMeasurable (fun z : Rd d => ∫⁻ ξ : Rd d, ENNReal.ofReal (Φ (z, ξ))) volume :=
      hmeas_Φ.lintegral_prod_right'
    exact (hm_lint.ennreal_toReal.aestronglyMeasurable).congr
      (Eventually.of_forall fun z => (heq_m z).symm)
  have hint_z : Integrable (fun z : Rd d =>
      (∫ x : Rd d, ‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2) /
        ‖z‖ ^ ((d : ℝ) + 2 * s)) volume := by
    refine ⟨hmeas_z, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∫⁻ z : Rd d, ‖(∫ x : Rd d, ‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2) /
          ‖z‖ ^ ((d : ℝ) + 2 * s)‖ₑ =
        ∫⁻ z : Rd d, ENNReal.ofReal
          ((∫ x : Rd d, ‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2) /
            ‖z‖ ^ ((d : ℝ) + 2 * s)) := by
      congr 1; funext z
      rw [← ofReal_norm, Real.norm_of_nonneg (div_nonneg
        (integral_nonneg fun x => sq_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _))]
    rw [hnorm, htonelli]
    exact ENNReal.ofReal_lt_top
  have hfin := ofReal_integral_eq_lintegral_ofReal hint_z (Eventually.of_forall fun z =>
    div_nonneg (integral_nonneg fun x => sq_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _))
  rw [htonelli] at hfin
  have hval := (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun z => div_nonneg (integral_nonneg fun x => sq_nonneg _)
      (Real.rpow_nonneg (norm_nonneg z) _))
    (div_nonneg (integral_nonneg fun ξ => mul_nonneg
      (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)) (by positivity))).mp hfin
  refine ⟨hint_z, ?_⟩
  rw [hval]
  field_simp [hc_pos.ne']

/-- Explicit Fractional Poincaré constant `C_P(d, s, R) > 0` on `closedBall 0 R`. -/
def fractionalPoincareConst (d : ℕ) (s R : ℝ) : ℝ :=
  (fractionalLaplacianConst d s / 2) * (5 * R) ^ (-((d : ℝ) + 2 * s)) *
    (volume (ball (0 : Rd d) R)).toReal

lemma fractionalPoincareConst_pos (d : ℕ) {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) :
    0 < fractionalPoincareConst d s R := by
  unfold fractionalPoincareConst
  have hc := fractionalLaplacianConst_pos d hs0 hs1
  have hvol_pos : 0 < volume (ball (0 : Rd d) R) := measure_ball_pos volume 0 hR
  have hvol_lt : volume (ball (0 : Rd d) R) < ⊤ := measure_ball_lt_top
  have hvolR : 0 < (volume (ball (0 : Rd d) R)).toReal :=
    ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  positivity

/-- **Explicit Fractional Poincaré Inequality on `H̃^s(Ω)` (`∀ d ≥ 1`, `∀ 0 < s < 1`):**
for ANY measurable `Ω ⊆ closedBall (0 : Rd d) R` (`R > 0`) and EVERY `u ∈ Htilde d s Ω`:
$$C_P(d, s, R)\,\|\mathrm{hsToL2}\,u\|_{L^2}^2
  \le \int_{\mathbb{R}^d} (2\pi \|\xi\|)^{2s}\,\|u(\xi)\|^2\,d\xi.$$ -/
theorem fractional_poincare_on_Htilde (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {Ω : Set (Rd d)}
    (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R) {u : HsSpace d s} (hu : u ∈ Htilde d s Ω) :
    fractionalPoincareConst d s R * ‖hsToL2 d s u‖ ^ 2 ≤
      ∫ ξ : Rd d, (2 * π * ‖ξ‖) ^ (2 * s) * ‖(u : Rd d → ℂ) ξ‖ ^ 2 := by
  rw [(hs_gagliardo_norm_eq_fourier d hd hs0 hs1 u).2]
  let f := hsToL2 d s u
  have hf_zero_compl : (f : Rd d → ℂ) =ᵐ[volume.restrict Ωᶜ] 0 := (mem_Htilde_iff d s Ω u).mp hu
  have hf_zero_ball : (f : Rd d → ℂ) =ᵐ[volume.restrict (closedBall (0 : Rd d) R)ᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hΩ_sub) hf_zero_compl
  -- Pick exterior ball B_ext := ball (3 * R • e₀) R ⊆ (closedBall 0 R)ᶜ
  let e₀ : Rd d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let B_ext : Set (Rd d) := ball ((3 * R) • e₀) R
  have hB_sub : B_ext ⊆ (closedBall (0 : Rd d) R)ᶜ := by
    intro y hy
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    rw [mem_ball, dist_eq_norm] at hy
    have htri := norm_sub_norm_le ((3 * R) • e₀) y
    rw [norm_sub_rev] at htri
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * R), he₀_norm,
      mul_one] at htri
    linarith
  have hf_zero_B : (f : Rd d → ℂ) =ᵐ[volume.restrict B_ext] 0 :=
    ae_restrict_of_ae_restrict_of_subset hB_sub hf_zero_ball
  -- Work in ℝ≥0∞ via measure-preserving shear (x, z) ↦ (x, x + z)!
  have hshear : MeasurePreserving (fun p : Rd d × Rd d => (p.1, p.1 + p.2))
      (volume.prod volume) (volume.prod volume) := by
    have heq_f : (fun p : Rd d × Rd d => (p.1, p.1 + p.2)) =
        Prod.swap ∘ (fun p : Rd d × Rd d => (p.1 + p.2, p.2)) ∘ Prod.swap := by
      funext p; simp [add_comm]
    rw [heq_f]
    exact Measure.measurePreserving_swap.comp
      ((measurePreserving_add_prod (volume : Measure (Rd d)) volume).comp
        Measure.measurePreserving_swap)
  have hmeas_G : AEMeasurable (fun p : Rd d × Rd d =>
      ENNReal.ofReal (‖(f : Rd d → ℂ) p.2 - (f : Rd d → ℂ) p.1‖ ^ 2 /
        ‖p.2 - p.1‖ ^ ((d : ℝ) + 2 * s))) (volume.prod volume) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
    have hf_m := (Lp.aestronglyMeasurable f).aemeasurable
    have h1 := (hf_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).sub
      (hf_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    exact (h1.norm.pow_const 2).div
      ((continuous_norm.comp
        (continuous_snd.sub continuous_fst)).measurable.pow_const _).aemeasurable
  -- Compare lintegrals: LHS = ∫_z (∫_x ‖f(x+z) - f(x)‖² dx) / ‖z‖^{d+2s} dz
  have hlint_eq : ∫⁻ z : Rd d, ENNReal.ofReal
        ((∫ x : Rd d, ‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2) /
          ‖z‖ ^ ((d : ℝ) + 2 * s)) =
      ∫⁻ p : Rd d × Rd d, ENNReal.ofReal
        (‖(f : Rd d → ℂ) p.2 - (f : Rd d → ℂ) p.1‖ ^ 2 / ‖p.2 - p.1‖ ^ ((d : ℝ) + 2 * s)) := by
    have h1 : ∀ z : Rd d, ENNReal.ofReal
        ((∫ x : Rd d, ‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2) /
          ‖z‖ ^ ((d : ℝ) + 2 * s)) =
        ∫⁻ x : Rd d, ENNReal.ofReal
          (‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2 / ‖z‖ ^ ((d : ℝ) + 2 * s)) := fun z => by
      have hint_x : Integrable (fun x : Rd d =>
          ‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2) volume := by
        have hmem_tr : MemLp (fun x : Rd d => (f : Rd d → ℂ) (x + z)) 2 volume :=
          (Lp.memLp f).comp_measurePreserving (measurePreserving_add_right volume z)
        exact (memLp_two_iff_integrable_sq_norm (hmem_tr.sub (Lp.memLp f)).aestronglyMeasurable).mp
          (hmem_tr.sub (Lp.memLp f))
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (integral_nonneg fun x => sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hint_x (Eventually.of_forall fun _ => sq_nonneg _),
        ← lintegral_mul_const'' _ (hint_x.aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
      congr 1; funext x
      rw [← ENNReal.ofReal_mul (sq_nonneg _), div_eq_mul_inv]
    simp_rw [h1]
    have hmeas_sh : AEMeasurable (fun p : Rd d × Rd d => ENNReal.ofReal
        (‖(f : Rd d → ℂ) (p.1 + p.2) - (f : Rd d → ℂ) p.1‖ ^ 2 / ‖p.2‖ ^ ((d : ℝ) + 2 * s)))
        (volume.prod volume) := by
      have h0 := hmeas_G.comp_quasiMeasurePreserving hshear.quasiMeasurePreserving
      refine h0.congr (Eventually.of_forall fun p => ?_)
      simp only [Function.comp, add_sub_cancel_left]
    rw [← MeasureTheory.lintegral_prod_symm _ hmeas_sh]
    have heq_sh : (fun p : Rd d × Rd d => ENNReal.ofReal
          (‖(f : Rd d → ℂ) (p.1 + p.2) - (f : Rd d → ℂ) p.1‖ ^ 2 / ‖p.2‖ ^ ((d : ℝ) + 2 * s))) =
        fun p : Rd d × Rd d => ENNReal.ofReal
          (‖(f : Rd d → ℂ) (p.1, p.1 + p.2).2 - (f : Rd d → ℂ) (p.1, p.1 + p.2).1‖ ^ 2 /
            ‖(p.1, p.1 + p.2).2 - (p.1, p.1 + p.2).1‖ ^ ((d : ℝ) + 2 * s)) := by
      funext p; simp only [add_sub_cancel_left]
    rw [heq_sh]
    exact hshear.lintegral_comp_emb
      (f := fun p : Rd d × Rd d => ENNReal.ofReal
        (‖(f : Rd d → ℂ) p.2 - (f : Rd d → ℂ) p.1‖ ^ 2 / ‖p.2 - p.1‖ ^ ((d : ℝ) + 2 * s)))
      (Homeomorph.measurableEmbedding
        { toFun := fun p : Rd d × Rd d => (p.1, p.1 + p.2)
          invFun := fun p : Rd d × Rd d => (p.1, p.2 - p.1)
          left_inv := fun p => by ext <;> simp
          right_inv := fun p => by ext <;> simp
          continuous_toFun := continuous_fst.prodMk (continuous_fst.add continuous_snd)
          continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst) })
  -- Lower bound the product lintegral by restricting to closedBall 0 R ×ˢ B_ext!
  have hlow_lint : ENNReal.ofReal ((5 * R) ^ (-((d : ℝ) + 2 * s))) * volume (ball (0 : Rd d) R) *
        ENNReal.ofReal (‖f‖ ^ 2) ≤
      ∫⁻ p : Rd d × Rd d, ENNReal.ofReal
        (‖(f : Rd d → ℂ) p.2 - (f : Rd d → ℂ) p.1‖ ^ 2 / ‖p.2 - p.1‖ ^ ((d : ℝ) + 2 * s)) := by
    calc ENNReal.ofReal ((5 * R) ^ (-((d : ℝ) + 2 * s))) * volume (ball (0 : Rd d) R) *
            ENNReal.ofReal (‖f‖ ^ 2)
        = ∫⁻ x in closedBall (0 : Rd d) R, ∫⁻ _ in B_ext,
            ENNReal.ofReal ((5 * R) ^ (-((d : ℝ) + 2 * s)) * ‖(f : Rd d → ℂ) x‖ ^ 2) := by
          have hvol_B : volume B_ext = volume (ball (0 : Rd d) R) := by
            dsimp only [B_ext]; exact Measure.addHaar_ball_center volume _ _
          have hnorm_ball : ENNReal.ofReal (‖f‖ ^ 2) =
              ∫⁻ x in closedBall (0 : Rd d) R, ENNReal.ofReal (‖(f : Rd d → ℂ) x‖ ^ 2) := by
            rw [l2_norm_sq_eq_integral]
            have hf2 := (memLp_two_iff_integrable_sq_norm
              (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
            rw [ofReal_integral_eq_lintegral_ofReal hf2 (Eventually.of_forall fun _ => sq_nonneg _),
              ← lintegral_add_compl (fun x : Rd d => ENNReal.ofReal (‖(f : Rd d → ℂ) x‖ ^ 2))
                (isClosed_closedBall (x := (0 : Rd d)) (ε := R)).measurableSet]
            have hcompl0 : ∫⁻ x in (closedBall (0 : Rd d) R)ᶜ,
                ENNReal.ofReal (‖(f : Rd d → ℂ) x‖ ^ 2) = 0 := by
              rw [lintegral_eq_zero_iff'
                (hf2.aestronglyMeasurable.aemeasurable.ennreal_ofReal.mono_measure
                  Measure.restrict_le_self)]
              filter_upwards [hf_zero_ball] with x hx
              simp [hx]
            rw [hcompl0, add_zero]
          have hinner_const : ∀ x : Rd d, ∫⁻ _ in B_ext,
                ENNReal.ofReal ((5 * R) ^ (-((d : ℝ) + 2 * s)) * ‖(f : Rd d → ℂ) x‖ ^ 2) =
              (ENNReal.ofReal ((5 * R) ^ (-((d : ℝ) + 2 * s))) *
                ENNReal.ofReal (‖(f : Rd d → ℂ) x‖ ^ 2)) * volume (ball (0 : Rd d) R) := fun x => by
            rw [setLIntegral_const, hvol_B, ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
          simp_rw [hinner_const]
          have hm_f2 : AEMeasurable (fun a : Rd d => ENNReal.ofReal (‖(f : Rd d → ℂ) a‖ ^ 2))
              (volume.restrict (closedBall (0 : Rd d) R)) :=
            (((Lp.aestronglyMeasurable f).norm.pow 2).aemeasurable.ennreal_ofReal).mono_measure
              Measure.restrict_le_self
          have hm_prod : AEMeasurable (fun x : Rd d =>
                ENNReal.ofReal ((5 * R) ^ (-((d : ℝ) + 2 * s))) *
                  ENNReal.ofReal (‖(f : Rd d → ℂ) x‖ ^ 2))
              (volume.restrict (closedBall (0 : Rd d) R)) :=
            aemeasurable_const.mul hm_f2
          rw [lintegral_mul_const'' _ hm_prod, lintegral_const_mul'' _ hm_f2, ← hnorm_ball]
          ring
      _ ≤ ∫⁻ x in closedBall (0 : Rd d) R, ∫⁻ y in B_ext,
            ENNReal.ofReal (‖(f : Rd d → ℂ) y - (f : Rd d → ℂ) x‖ ^ 2 /
              ‖y - x‖ ^ ((d : ℝ) + 2 * s)) := by
          refine setLIntegral_mono_ae' isClosed_closedBall.measurableSet
            (Eventually.of_forall fun x hx => ?_)
          refine lintegral_mono_ae ?_
          filter_upwards [hf_zero_B, ae_restrict_mem isOpen_ball.measurableSet] with y hy0 hyB
          rw [hy0, Pi.zero_apply, zero_sub, norm_neg]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_eq_mul_inv, mul_comm ((5 * R) ^ _), ← Real.rpow_neg (norm_nonneg (y - x))]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hdist_le : ‖y - x‖ ≤ 5 * R := by
            rw [mem_closedBall, dist_zero_right] at hx
            rw [mem_ball, dist_eq_norm] at hyB
            have hy_le : ‖y‖ ≤ 4 * R := by
              have h1 := norm_sub_le y ((3 * R) • e₀)
              have h2 := norm_le_insert' y ((3 * R) • e₀)
              have h3 : ‖(3 * R) • e₀‖ = 3 * R := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀_norm, mul_one]
              linarith [norm_add_le (y - (3 * R) • e₀) ((3 * R) • e₀),
                show y = (y - (3 * R) • e₀) + (3 * R) • e₀ by abel]
            calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
              _ ≤ 4 * R + R := add_le_add hy_le hx
              _ = 5 * R := by ring
          have hdist_pos : 0 < ‖y - x‖ := by
            have hy_gt : R < ‖y‖ := by
              have h := hB_sub hyB
              rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at h
              exact h
            rw [mem_closedBall, dist_zero_right] at hx
            linarith [norm_sub_norm_le y x]
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hdist_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hdist_pos _)
            (Real.rpow_le_rpow hdist_pos.le hdist_le (by positivity))
      _ ≤ ∫⁻ x : Rd d, ∫⁻ y : Rd d,
            ENNReal.ofReal (‖(f : Rd d → ℂ) y - (f : Rd d → ℂ) x‖ ^ 2 /
              ‖y - x‖ ^ ((d : ℝ) + 2 * s)) := by
          refine (setLIntegral_le_lintegral _ _).trans ?_
          exact lintegral_mono fun x => setLIntegral_le_lintegral _ _
      _ = ∫⁻ p : Rd d × Rd d, ENNReal.ofReal
            (‖(f : Rd d → ℂ) p.2 - (f : Rd d → ℂ) p.1‖ ^ 2 / ‖p.2 - p.1‖ ^ ((d : ℝ) + 2 * s)) :=
          (MeasureTheory.lintegral_prod _ hmeas_G).symm
  have hRHS_int : Integrable (fun z : Rd d =>
      (∫ x : Rd d, ‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2) /
        ‖z‖ ^ ((d : ℝ) + 2 * s)) volume :=
    (hs_gagliardo_norm_eq_fourier d hd hs0 hs1 u).1
  have h_ofReal_le : ENNReal.ofReal
        ((5 * R) ^ (-((d : ℝ) + 2 * s)) * (volume (ball (0 : Rd d) R)).toReal * ‖f‖ ^ 2) ≤
      ENNReal.ofReal (∫ z : Rd d,
        (∫ x : Rd d, ‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2) /
          ‖z‖ ^ ((d : ℝ) + 2 * s)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hRHS_int (Eventually.of_forall fun z =>
      div_nonneg (integral_nonneg fun _ => sq_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _)),
      hlint_eq,
      ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ENNReal.ofReal_toReal (measure_ball_lt_top.ne)]
    exact hlow_lint
  have hle_real : (5 * R) ^ (-((d : ℝ) + 2 * s)) * (volume (ball (0 : Rd d) R)).toReal * ‖f‖ ^ 2 ≤
      ∫ z : Rd d, (∫ x : Rd d, ‖(f : Rd d → ℂ) (x + z) - (f : Rd d → ℂ) x‖ ^ 2) /
        ‖z‖ ^ ((d : ℝ) + 2 * s) :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z =>
      div_nonneg (integral_nonneg fun _ => sq_nonneg _)
        (Real.rpow_nonneg (norm_nonneg z) _))).mp h_ofReal_le
  have hc_pos := fractionalLaplacianConst_pos d hs0 hs1
  unfold fractionalPoincareConst
  have hmul := mul_le_mul_of_nonneg_left hle_real
    (by positivity : 0 ≤ fractionalLaplacianConst d s / 2)
  linarith

/-- Fourier-side fractional Laplacian `(-Δ)^s u(x) = 𝓕⁻ (ξ ↦ (2π‖ξ‖)^{2s} 𝓕 u(ξ)) x`. -/
def fracLaplacian {d : ℕ} (s : ℝ) (u : Rd d → ℂ) (x : Rd d) : ℂ :=
  𝓕⁻ (fun ξ : Rd d => (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * 𝓕 u ξ) x

/-- Off-support exterior singular integral of `(-Δ)^s u`:
$$\mathrm{fracLaplacianExt}\,d\,s\,u\,x
  = -c_{d,s} \int_{\mathbb{R}^d} \frac{u(y)}{\|x - y\|^{d + 2s}}\,dy.$$ -/
def fracLaplacianExt (d : ℕ) (s : ℝ) (u : Rd d → ℂ) (x : Rd d) : ℂ :=
  -(fractionalLaplacianConst d s : ℂ) *
    ∫ y : Rd d, u y / ((‖x - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ)

/-- **Exact Off-Support Singular Integral Representation of `(-Δ)^s u` (`∀ d ≥ 1`, `∀ 0 < s < 1`):**
if `u : Rd d → ℂ` is continuous, supported in a compact set `K`, with `Integrable (𝓕 u)` and
`Integrable (fun ξ => (2π‖ξ‖)^{2s} * ‖𝓕 u ξ‖)`, then for **EVERY `x ∉ K`**:
$$(-\Delta)^s u(x) = -c_{d,s} \int_{\mathbb{R}^d} \frac{u(y)}{\|x - y\|^{d + 2s}}\,dy.$$ -/
theorem fracLaplacian_eq_ext_integral_off_support (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {K : Set (Rd d)} (hK : IsCompact K) {u : Rd d → ℂ} (hcont : Continuous u)
    (hsupp : ∀ y, y ∉ K → u y = 0) (hFu : Integrable (𝓕 u) volume)
    (hF2s : Integrable (fun ξ : Rd d => (2 * π * ‖ξ‖) ^ (2 * s) * ‖𝓕 u ξ‖) volume)
    {x : Rd d} (hx : x ∉ K) :
    fracLaplacian s u x = fracLaplacianExt d s u x := by
  have hu_int : Integrable u volume :=
    (hcont.continuousOn.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero hsupp
  -- Since K is compact (hence closed) and x ∉ K, dist(x, K) > 0!
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl x hx
  have hdist_ge : ∀ y ∈ K, δ ≤ ‖x - y‖ := fun y hy => by
    by_contra hlt; push Not at hlt
    have hy_in : y ∈ ball x δ := by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt
    exact hδ_ball hy_in hy
  have hG1s : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (by linarith)
  -- Step 1: For every t > 0, heat-kernel Fourier identity gives:
  -- ∫ ξ, e^{2πi⟨x, ξ⟩} e^{-t (2π‖ξ‖)^2} 𝓕 u(ξ) dξ = ∫ y, (4πt)^{-d/2} e^{-‖x-y‖^2/(4t)} u(y) dy
  have hheat_eq : ∀ t : ℝ, 0 < t →
      ∫ ξ : Rd d, Real.fourierChar ⟪ξ, x⟫_ℝ •
          (((Real.exp (-t * (2 * π * ‖ξ‖) ^ 2) : ℝ) : ℂ) * 𝓕 u ξ) =
        ∫ y : Rd d, (((4 * π * t) ^ (-(d : ℝ) / 2) *
          Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) : ℝ) : ℂ) * u y := fun t ht => by
    have hprod_int : Integrable (fun p : Rd d × Rd d =>
        u p.2 * (((Real.exp (-t * (2 * π * ‖p.1‖) ^ 2) : ℝ) : ℂ) *
          Complex.exp (((2 * π * ⟪p.1, x - p.2⟫_ℝ : ℝ) : ℂ) * I))) (volume.prod volume) := by
      have hb : (0 : ℝ) < t * (2 * π) ^ 2 := by positivity
      have hdom : Integrable (fun p : Rd d × Rd d =>
          Real.exp (-(t * (2 * π) ^ 2) * ‖p.1‖ ^ 2) * ‖u p.2‖) (volume.prod volume) :=
        (integrable_rexp_neg_mul_sq_norm d hb).mul_prod hu_int.norm
      refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact ((hcont.comp continuous_snd).mul ((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul
            ((continuous_const.mul (continuous_norm.comp continuous_fst)).pow 2)))).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_inner.comp (continuous_fst.prodMk
              (continuous_const.sub continuous_snd))))).mul
                continuous_const)))).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]
        exact le_of_eq (by congr 2; ring)
    -- Evaluate LHS by expanding 𝓕 u(ξ) and swapping (ξ, y)!
    have hlhs : ∫ ξ : Rd d, Real.fourierChar ⟪ξ, x⟫_ℝ •
          (((Real.exp (-t * (2 * π * ‖ξ‖) ^ 2) : ℝ) : ℂ) * 𝓕 u ξ) =
        ∫ ξ : Rd d, ∫ y : Rd d, u y *
          (((Real.exp (-t * (2 * π * ‖ξ‖) ^ 2) : ℝ) : ℂ) *
            Complex.exp (((2 * π * ⟪ξ, x - y⟫_ℝ : ℝ) : ℂ) * I)) := by
      congr 1; funext ξ
      rw [Real.fourier_eq, Circle.smul_def, smul_eq_mul, ← mul_assoc, ← integral_const_mul]
      congr 1; funext y
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Real.fourierChar_apply]
      have hexp : Complex.exp (((2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * I) *
            Complex.exp (((2 * π * -⟪y, ξ⟫_ℝ : ℝ) : ℂ) * I) =
          Complex.exp (((2 * π * ⟪ξ, x - y⟫_ℝ : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add]; congr 1
        rw [inner_sub_right, real_inner_comm y ξ]; push_cast; ring
      calc Complex.exp (((2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * I) *
              ((Real.exp (-t * (2 * π * ‖ξ‖) ^ 2) : ℝ) : ℂ) *
              (Complex.exp (((2 * π * -⟪y, ξ⟫_ℝ : ℝ) : ℂ) * I) * u y)
          = u y * (((Real.exp (-t * (2 * π * ‖ξ‖) ^ 2) : ℝ) : ℂ) *
              (Complex.exp (((2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * I) *
                Complex.exp (((2 * π * -⟪y, ξ⟫_ℝ : ℝ) : ℂ) * I))) := by ring
        _ = u y * (((Real.exp (-t * (2 * π * ‖ξ‖) ^ 2) : ℝ) : ℂ) *
              Complex.exp (((2 * π * ⟪ξ, x - y⟫_ℝ : ℝ) : ℂ) * I)) := by rw [hexp]
    rw [hlhs, MeasureTheory.integral_integral_swap hprod_int]
    congr 1; funext y
    rw [integral_const_mul, mul_comm]
    congr 1
    have hbC : 0 < ((t * (2 * π) ^ 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
    have hG := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Rd d) hbC
      ((2 * π : ℂ) * I) (x - y)
    have heq_in : (fun ξ : Rd d => ((Real.exp (-t * (2 * π * ‖ξ‖) ^ 2) : ℝ) : ℂ) *
          Complex.exp (((2 * π * ⟪ξ, x - y⟫_ℝ : ℝ) : ℂ) * I)) =
        fun ξ : Rd d => Complex.exp (-((t * (2 * π) ^ 2 : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
          ((2 * π : ℂ) * I) * (⟪x - y, ξ⟫_ℝ : ℂ)) := by
      funext ξ
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; rw [real_inner_comm ξ (x - y)]; push_cast; ring
    rw [heq_in, hG]
    have hpow : ((π : ℂ) / ((t * (2 * π) ^ 2 : ℝ) : ℂ)) ^ ((Module.finrank ℝ (Rd d) : ℂ) / 2) =
        (((4 * π * t) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
      have hdiv : π / (t * (2 * π) ^ 2) = (4 * π * t)⁻¹ := by
        field_simp [ht.ne', Real.pi_pos.ne']; ring
      have hexp_dim : (Module.finrank ℝ (Rd d) : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) := by
        simp [Rd]
      rw [← Complex.ofReal_div, hdiv, hexp_dim, ← Complex.ofReal_cpow (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div]
    have hexp : ((2 * π : ℂ) * I) ^ 2 * (‖x - y‖ : ℂ) ^ 2 /
          (4 * ((t * (2 * π) ^ 2 : ℝ) : ℂ)) =
        ((-(‖x - y‖ ^ 2) / (4 * t) : ℝ) : ℂ) := by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      rw [mul_pow, Complex.I_sq]; push_cast; field_simp [htC, hpiC]
    rw [hpow, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  -- Step 2: Since u x = 0 (x ∉ K), Fourier inversion gives ∫ ξ, e^{2πi⟨ξ, x⟩} 𝓕 u(ξ) = 0!
  have hinv0 : ∫ ξ : Rd d, Real.fourierChar ⟪ξ, x⟫_ℝ • 𝓕 u ξ = 0 := by
    have h1 := hu_int.fourierInv_fourier_eq hFu (v := x) hcont.continuousAt
    rw [hsupp x hx, Real.fourierInv_eq] at h1
    exact h1
  have hdiff_t : ∀ t : ℝ, 0 < t →
      ∫ ξ : Rd d, Real.fourierChar ⟪ξ, x⟫_ℝ •
          ((((1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s) : ℝ) : ℂ) * 𝓕 u ξ) =
        -(∫ y : Rd d, (((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) *
          t ^ (-1 - s) : ℝ) : ℂ) * u y) := fun t ht => by
    have h1_int : Integrable (fun ξ : Rd d => Real.fourierChar ⟪ξ, x⟫_ℝ • 𝓕 u ξ) volume := by
      refine hFu.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
          (continuous_id.prodMk continuous_const))).aestronglyMeasurable).smul
          hFu.aestronglyMeasurable
      · rw [Circle.smul_def, smul_eq_mul, norm_mul,
          mem_sphere_zero_iff_norm.mp (Real.fourierChar ⟪ξ, x⟫_ℝ).2, one_mul]
    have h2_int : Integrable (fun ξ : Rd d => Real.fourierChar ⟪ξ, x⟫_ℝ •
        (((Real.exp (-t * (2 * π * ‖ξ‖) ^ 2) : ℝ) : ℂ) * 𝓕 u ξ)) volume := by
      refine hFu.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
          (continuous_id.prodMk continuous_const))).aestronglyMeasurable).smul
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul
              ((continuous_const.mul continuous_norm).pow 2)))).aestronglyMeasurable.mul
            hFu.aestronglyMeasurable)
      · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_mul,
          mem_sphere_zero_iff_norm.mp (Real.fourierChar ⟪ξ, x⟫_ℝ).2, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
            (sq_nonneg _)))
    have hrew_l : (fun ξ : Rd d => Real.fourierChar ⟪ξ, x⟫_ℝ •
          ((((1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s) : ℝ) : ℂ) * 𝓕 u ξ)) =
        fun ξ : Rd d => ((t ^ (-1 - s) : ℝ) : ℂ) *
          (Real.fourierChar ⟪ξ, x⟫_ℝ • 𝓕 u ξ -
            Real.fourierChar ⟪ξ, x⟫_ℝ •
              (((Real.exp (-t * (2 * π * ‖ξ‖) ^ 2) : ℝ) : ℂ) * 𝓕 u ξ)) := by
      funext ξ
      simp only [Circle.smul_def, smul_eq_mul]; push_cast; ring
    have hrew_r : (fun y : Rd d => (((4 * π * t) ^ (-(d : ℝ) / 2) *
            Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) * t ^ (-1 - s) : ℝ) : ℂ) * u y) =
        fun y : Rd d => ((t ^ (-1 - s) : ℝ) : ℂ) *
          ((((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) : ℝ) : ℂ) *
            u y) := by
      funext y; push_cast; ring
    rw [hrew_l, integral_const_mul, integral_sub h1_int h2_int, hinv0, zero_sub,
      hheat_eq t ht, hrew_r, integral_const_mul, mul_neg]
  -- Step 3: Integrate both sides over t ∈ Ioi 0 and apply Fubini on both LHS and RHS!
  have hlhs_fub : Integrable (fun p : ℝ × Rd d =>
      Real.fourierChar ⟪p.2, x⟫_ℝ •
        ((((1 - Real.exp (-p.1 * (2 * π * ‖p.2‖) ^ 2)) * p.1 ^ (-1 - s) : ℝ) : ℂ) * 𝓕 u p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff' (by
      exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
        (continuous_snd.prodMk continuous_const))).aestronglyMeasurable).smul
        (((Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((((continuous_const.sub (Real.continuous_exp.comp
            (continuous_fst.neg.mul ((continuous_const.mul
              (continuous_norm.comp continuous_snd)).pow 2)))).measurable.mul
            (measurable_fst.pow_const (-1 - s)))).aestronglyMeasurable)).mul
          hFu.aestronglyMeasurable.comp_snd)))]
    constructor
    · refine Eventually.of_forall fun ξ => ?_
      have hbal := balakrishnan_rpow_integral hs0 hs1 (sq_nonneg (2 * π * ‖ξ‖))
      have hint_t : IntegrableOn (fun t : ℝ =>
          (1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s)) (Ioi (0 : ℝ)) volume := by
        rcases eq_or_ne ξ 0 with rfl | hξ
        · simp [IntegrableOn]
        · by_contra hnot
          rw [integral_undef hnot] at hbal
          have hpos : 0 < Real.Gamma (1 - s) / s * ((2 * π * ‖ξ‖) ^ 2) ^ s := by
            have : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ; positivity
          linarith
      refine (hint_t.mul_const ‖𝓕 u ξ‖).mono' ?_ ?_
      · dsimp only
        exact (aestronglyMeasurable_const.smul
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable
            (((continuous_const.sub (Real.continuous_exp.comp
              (continuous_id.neg.mul continuous_const))).measurable.mul
              (measurable_id.pow_const (-1 - s))).aestronglyMeasurable)).mul
            aestronglyMeasurable_const))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_mul, Circle.norm_coe, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
            (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))))
            (Real.rpow_nonneg ht.le _))]
    · have heq_n : ∀ ξ : Rd d,
          ∫ t in Ioi (0 : ℝ), ‖Real.fourierChar ⟪ξ, x⟫_ℝ •
              ((((1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s) : ℝ) : ℂ) * 𝓕 u ξ)‖ =
            (Real.Gamma (1 - s) / s) * ((2 * π * ‖ξ‖) ^ (2 * s) * ‖𝓕 u ξ‖) := fun ξ => by
        have h1 : ∀ t ∈ Ioi (0 : ℝ),
            ‖Real.fourierChar ⟪ξ, x⟫_ℝ •
              ((((1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s) : ℝ) : ℂ) * 𝓕 u ξ)‖ =
            ((1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s)) * ‖𝓕 u ξ‖ :=
          fun t (ht : 0 < t) => by
            rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_mul, Circle.norm_coe, one_mul,
              Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
                (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))))
                (Real.rpow_nonneg ht.le _))]
        rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_mul_const,
          balakrishnan_rpow_integral hs0 hs1 (sq_nonneg (2 * π * ‖ξ‖))]
        have hpow : ((2 * π * ‖ξ‖) ^ 2) ^ s = (2 * π * ‖ξ‖) ^ (2 * s) := by
          rw [← Real.rpow_natCast (2 * π * ‖ξ‖) 2, ← Real.rpow_mul (by positivity)]; norm_cast
        rw [hpow]; ring
      simp_rw [heq_n]
      exact hF2s.const_mul _
  have hrhs_fub : Integrable (fun p : ℝ × Rd d =>
      (((4 * π * p.1) ^ (-(d : ℝ) / 2) * Real.exp (-(‖x - p.2‖ ^ 2) / (4 * p.1)) *
        p.1 ^ (-1 - s) : ℝ) : ℂ) * u p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff' (by
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((((measurable_const.mul measurable_fst).pow_const _).mul
          (Real.continuous_exp.measurable.comp
            (((continuous_norm.comp (continuous_const.sub continuous_snd)).pow 2).neg.measurable.div
              (measurable_const.mul measurable_fst)))).mul
          (measurable_fst.pow_const (-1 - s))).aestronglyMeasurable)).mul
        (hcont.comp continuous_snd).aestronglyMeasurable)]
    constructor
    · refine Eventually.of_forall fun y => ?_
      by_cases hyK : y ∈ K
      · have hne : x - y ≠ 0 := by
          intro h0; have := hdist_ge y hyK; rw [h0, norm_zero] at this; linarith
        have hgk := gagliardo_kernel_heat_integral d hs0 hs1 hne
        have hint_t : IntegrableOn (fun t : ℝ =>
            (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) *
              t ^ (-1 - s)) (Ioi (0 : ℝ)) volume := by
          by_contra hnot
          rw [integral_undef hnot] at hgk
          have hpos : 0 < (4 : ℝ) ^ s * Real.Gamma ((d : ℝ) / 2 + s) / π ^ ((d : ℝ) / 2) *
              ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) := by
            have hG : 0 < Real.Gamma ((d : ℝ) / 2 + s) := Real.Gamma_pos_of_pos (by positivity)
            have hnp : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
            positivity
          linarith
        refine (hint_t.mul_const ‖u y‖).mono' ?_ ?_
        · dsimp only
          exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (((((measurable_const.mul measurable_id).pow_const _).mul
              (Real.continuous_exp.measurable.comp (measurable_const.div
                (measurable_const.mul measurable_id)))).mul
              (measurable_id.pow_const (-1 - s))).aestronglyMeasurable)).mul
            aestronglyMeasurable_const
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (mul_nonneg
            (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) (Real.rpow_nonneg ht.le _))]
      · simp [hsupp y hyK]
    · have hdom_y : Integrable (fun y : Rd d =>
          ((4 : ℝ) ^ s * Real.Gamma ((d : ℝ) / 2 + s) / π ^ ((d : ℝ) / 2) *
            δ ^ (-((d : ℝ) + 2 * s))) * ‖u y‖) volume := hu_int.norm.const_mul _
      refine hdom_y.mono' ?_ (Eventually.of_forall fun y => ?_)
      · have hsm : StronglyMeasurable (fun p : ℝ × Rd d =>
            ‖(((4 * π * p.1) ^ (-(d : ℝ) / 2) * Real.exp (-(‖x - p.2‖ ^ 2) / (4 * p.1)) *
              p.1 ^ (-1 - s) : ℝ) : ℂ) * u p.2‖) :=
          (((Complex.continuous_ofReal.measurable.comp
            ((((measurable_const.mul measurable_fst).pow_const _).mul
              (Real.continuous_exp.measurable.comp
                (((continuous_norm.comp
                  (continuous_const.sub continuous_snd)).pow 2).neg.measurable.div
                  (measurable_const.mul measurable_fst)))).mul
              (measurable_fst.pow_const (-1 - s)))).mul
            (hcont.comp continuous_snd).measurable).norm).stronglyMeasurable
        exact hsm.integral_prod_left'.aestronglyMeasurable
      · by_cases hyK : y ∈ K
        · have hne : x - y ≠ 0 := by
            intro h0; have := hdist_ge y hyK; rw [h0, norm_zero] at this; linarith
          have h1 : ∀ t ∈ Ioi (0 : ℝ),
              ‖(((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) *
                  t ^ (-1 - s) : ℝ) : ℂ) * u y‖ =
                ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) *
                  t ^ (-1 - s)) * ‖u y‖ := fun t (ht : 0 < t) => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (mul_nonneg
              (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)
              (Real.rpow_nonneg ht.le _))]
          rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_mul_const,
            gagliardo_kernel_heat_integral d hs0 hs1 hne]
          have hnn : 0 ≤ (4 : ℝ) ^ s * Real.Gamma ((d : ℝ) / 2 + s) / π ^ ((d : ℝ) / 2) *
              ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) * ‖u y‖ := by
            have hG : 0 < Real.Gamma ((d : ℝ) / 2 + s) := Real.Gamma_pos_of_pos (by positivity)
            positivity
          rw [Real.norm_of_nonneg hnn]
          have hpow_le : ‖x - y‖ ^ (-((d : ℝ) + 2 * s)) ≤ δ ^ (-((d : ℝ) + 2 * s)) := by
            rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg hδ_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hδ_pos _)
              (Real.rpow_le_rpow hδ_pos.le (hdist_ge y hyK) (by positivity))
          have hA_nn : 0 ≤ (4 : ℝ) ^ s * Real.Gamma ((d : ℝ) / 2 + s) / π ^ ((d : ℝ) / 2) := by
            have hG : 0 < Real.Gamma ((d : ℝ) / 2 + s) := Real.Gamma_pos_of_pos (by positivity)
            positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hA_nn) (norm_nonneg _)
        · simp [hsupp y hyK]
  -- Equate the t-integrals and swap both sides!
  have hteq : ∫ t in Ioi (0 : ℝ), ∫ ξ : Rd d, Real.fourierChar ⟪ξ, x⟫_ℝ •
        ((((1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s) : ℝ) : ℂ) * 𝓕 u ξ) =
      -(∫ t in Ioi (0 : ℝ), ∫ y : Rd d,
        (((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) *
          t ^ (-1 - s) : ℝ) : ℂ) * u y) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => hdiff_t t ht
  have hlhs_sw := MeasureTheory.integral_integral_swap
    (f := fun t (ξ : Rd d) => Real.fourierChar ⟪ξ, x⟫_ℝ •
      ((((1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s) : ℝ) : ℂ) * 𝓕 u ξ)) hlhs_fub
  have hrhs_sw := MeasureTheory.integral_integral_swap
    (f := fun t (y : Rd d) => (((4 * π * t) ^ (-(d : ℝ) / 2) *
      Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) * t ^ (-1 - s) : ℝ) : ℂ) * u y) hrhs_fub
  rw [hlhs_sw, hrhs_sw] at hteq
  -- Evaluate the inner t-integrals on both sides!
  have hlhs_eval : ∫ ξ : Rd d, ∫ t in Ioi (0 : ℝ), Real.fourierChar ⟪ξ, x⟫_ℝ •
        ((((1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s) : ℝ) : ℂ) * 𝓕 u ξ) =
      ((Real.Gamma (1 - s) / s : ℝ) : ℂ) * fracLaplacian s u x := by
    unfold fracLaplacian
    rw [Real.fourierInv_eq, ← integral_const_mul]
    congr 1; funext ξ
    have hpull : (fun t : ℝ => Real.fourierChar ⟪ξ, x⟫_ℝ •
          ((((1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s) : ℝ) : ℂ) * 𝓕 u ξ)) =
        fun t : ℝ => (Real.fourierChar ⟪ξ, x⟫_ℝ • 𝓕 u ξ) *
          (((1 - Real.exp (-t * (2 * π * ‖ξ‖) ^ 2)) * t ^ (-1 - s) : ℝ) : ℂ) := by
      funext t; simp only [Circle.smul_def, smul_eq_mul]; ring
    rw [hpull, integral_const_mul, integral_complex_ofReal,
      balakrishnan_rpow_integral hs0 hs1 (sq_nonneg (2 * π * ‖ξ‖))]
    have hpow : ((2 * π * ‖ξ‖) ^ 2) ^ s = (2 * π * ‖ξ‖) ^ (2 * s) := by
      rw [← Real.rpow_natCast (2 * π * ‖ξ‖) 2, ← Real.rpow_mul (by positivity)]; norm_cast
    rw [hpow, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  have hrhs_eval : ∫ y : Rd d, ∫ t in Ioi (0 : ℝ),
        (((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) *
          t ^ (-1 - s) : ℝ) : ℂ) * u y =
      (((4 : ℝ) ^ s * Real.Gamma ((d : ℝ) / 2 + s) / π ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        ∫ y : Rd d, u y / ((‖x - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    congr 1; funext y
    by_cases hyK : y ∈ K
    · have hne : x - y ≠ 0 := by
        intro h0; have := hdist_ge y hyK; rw [h0, norm_zero] at this; linarith
      rw [integral_mul_const, integral_complex_ofReal,
        gagliardo_kernel_heat_integral d hs0 hs1 hne, Real.rpow_neg (norm_nonneg _)]
      push_cast; ring
    · simp [hsupp y hyK]
  rw [hlhs_eval, hrhs_eval] at hteq
  unfold fracLaplacianExt fractionalLaplacianConst
  have hG1sC : ((Real.Gamma (1 - s) / s : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos hG1s hs0).ne'
  have hres := congrArg (fun w => (((Real.Gamma (1 - s) / s : ℝ) : ℂ)⁻¹) * w) hteq
  rw [← mul_assoc, inv_mul_cancel₀ hG1sC, one_mul] at hres
  rw [hres]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hGC : (Real.Gamma (1 - s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG1s.ne'
  have hpiC : ((π ^ ((d : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  push_cast; field_simp [hsC, hGC, hpiC]

/-- **Exact Disjoint-Support Nonlocal Pairing for ALL `v ∈ H̃^s(Ω)` and ALL Schwartz `φ` supported
in `W ⊆ (closedBall 0 R)ᶜ`:**
$$\int_{\mathbb{R}^d} (2\pi \|\xi\|)^{2s}\,\mathcal{F}\varphi(\xi)\,\overline{v(\xi)}\,d\xi
  = \int_{\mathbb{R}^d} \varphi(x)\,
      \overline{\mathrm{fracLaplacianExt}\,d\,s\,(\mathrm{hsToL2}\,v)\,x}\,dx.$$ -/
theorem disjoint_support_hs_pairing (d : ℕ) {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (_hR : 0 ≤ R)
    {Ω : Set (Rd d)} (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {v : HsSpace d s} (hv : v ∈ Htilde d s Ω)
    {φ : 𝓢(Rd d, ℂ)} (hφ_supp : HasCompactSupport (φ : Rd d → ℂ))
    (hdisj : ∀ y ∈ closedBall (0 : Rd d) R, y ∉ tsupport (φ : Rd d → ℂ)) :
    ∫ ξ : Rd d, (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * 𝓕 (φ : Rd d → ℂ) ξ *
        conj ((v : Rd d → ℂ) ξ) =
      ∫ x : Rd d, φ x * conj (fracLaplacianExt d s (hsToL2 d s v : Rd d → ℂ) x) := by
  let f : Rd d → ℂ := (hsToL2 d s v : Rd d → ℂ)
  have hf_zero_ball : f =ᵐ[volume.restrict (closedBall (0 : Rd d) R)ᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hΩ_sub)
      ((mem_Htilde_iff d s Ω v).mp hv)
  -- Step 1: h_φ(ξ) = (2π‖ξ‖)^{2s} 𝓕 φ(ξ) lies in L¹ ∩ L², and 𝓕⁻ h_φ = fracLaplacian s φ ∈ L²!
  let h_φ : Rd d → ℂ := fun ξ => (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * 𝓕 (φ : Rd d → ℂ) ξ
  have hwt_bd : ∀ ξ : Rd d, (2 * π * ‖ξ‖) ^ (2 * s) ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := fun ξ => by
    by_cases hle : 2 * π * ‖ξ‖ ≤ 1
    · have := Real.rpow_le_one (by positivity) hle (by linarith : 0 ≤ 2 * s)
      nlinarith [sq_nonneg (2 * π * ‖ξ‖)]
    · push Not at hle
      have h2 : (2 * π * ‖ξ‖) ^ (2 * s) ≤ (2 * π * ‖ξ‖) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast (2 * π * ‖ξ‖) 2]
        exact Real.rpow_le_rpow_of_exponent_le hle.le (by norm_num; linarith)
      linarith [show (2 * π * ‖ξ‖) ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 by ring]
  let hFφ_S : 𝓢(Rd d, ℂ) := 𝓕 φ
  have hhF_eq : (hFφ_S : Rd d → ℂ) = 𝓕 (φ : Rd d → ℂ) := SchwartzMap.fourier_coe φ
  have hh_meas : AEStronglyMeasurable h_φ volume := by
    refine ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      (((measurable_const.mul continuous_norm.measurable).pow_const
        (2 * s)).aestronglyMeasurable)).mul
      ?_)
    rw [← hhF_eq]
    exact hFφ_S.continuous.aestronglyMeasurable
  have hh1 : Integrable h_φ volume := by
    have hdom : Integrable (fun ξ : Rd d =>
        ‖hFφ_S ξ‖ + (2 * π) ^ 2 * (‖ξ‖ ^ 2 * ‖hFφ_S ξ‖)) volume :=
      hFφ_S.integrable.norm.add ((hFφ_S.integrable_pow_mul volume 2).const_mul _)
    refine hdom.mono' hh_meas (Eventually.of_forall fun ξ => ?_)
    dsimp only [h_φ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← hhF_eq]
    have hbd := hwt_bd ξ
    nlinarith [norm_nonneg (hFφ_S ξ)]
  have hh2 : MemLp h_φ 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hh_meas]
    obtain ⟨C0, hC0⟩ := hFφ_S.decay' 0 0
    have hF_bd : ∀ ξ : Rd d, ‖hFφ_S ξ‖ ≤ C0 := fun ξ => by
      change ‖hFφ_S.toFun ξ‖ ≤ C0
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hC0 ξ
    have hC0_nn : 0 ≤ C0 := (norm_nonneg (hFφ_S 0)).trans (hF_bd 0)
    have hdom : Integrable (fun ξ : Rd d =>
        (2 * C0) * ‖hFφ_S ξ‖ + (2 * (2 * π) ^ 4 * C0) * (‖ξ‖ ^ 4 * ‖hFφ_S ξ‖)) volume :=
      (hFφ_S.integrable.norm.const_mul _).add ((hFφ_S.integrable_pow_mul volume 4).const_mul _)
    refine hdom.mono' (hh_meas.norm.pow 2) (Eventually.of_forall fun ξ => ?_)
    dsimp only [h_φ]
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow, ← hhF_eq]
    have hbd := hwt_bd ξ
    have hsq_wt : ((2 * π * ‖ξ‖) ^ (2 * s)) ^ 2 ≤ 2 + 2 * (2 * π) ^ 4 * ‖ξ‖ ^ 4 := by
      have hnn := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * ‖ξ‖) (2 * s)
      have h1 : ((2 * π * ‖ξ‖) ^ (2 * s)) ^ 2 ≤ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ hnn hbd 2
      have h2 : (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ 2 ≤ 2 + 2 * (2 * π) ^ 4 * ‖ξ‖ ^ 4 := by
        nlinarith [sq_nonneg (1 - (2 * π) ^ 2 * ‖ξ‖ ^ 2)]
      exact h1.trans h2
    have hsq_F : ‖hFφ_S ξ‖ ^ 2 ≤ C0 * ‖hFφ_S ξ‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hF_bd ξ) (norm_nonneg _)
    calc ((2 * π * ‖ξ‖) ^ (2 * s)) ^ 2 * ‖hFφ_S ξ‖ ^ 2
        ≤ (2 + 2 * (2 * π) ^ 4 * ‖ξ‖ ^ 4) * (C0 * ‖hFφ_S ξ‖) :=
          mul_le_mul hsq_wt hsq_F (sq_nonneg _) (by positivity)
      _ = (2 * C0) * ‖hFφ_S ξ‖ + (2 * (2 * π) ^ 4 * C0) * (‖ξ‖ ^ 4 * ‖hFφ_S ξ‖) := by ring
  -- Step 2: Plancherel turns LHS into ∫ y, (𝓕⁻_{L²} h_φ) y * conj (f y) dy!
  have hpl : ∫ ξ : Rd d, h_φ ξ * conj ((v : Rd d → ℂ) ξ) =
      ∫ y : Rd d, ((Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hh2.toLp h_φ) : Rd d → ℂ) y *
        conj (f y) := by
    have hinner := (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm.inner_map_map
      (hsToFreqL2 d s v) (hh2.toLp h_φ)
    have hl1 : ⟪hsToFreqL2 d s v, hh2.toLp h_φ⟫_ℂ =
        ∫ ξ : Rd d, h_φ ξ * conj ((v : Rd d → ℂ) ξ) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hsToFreqL2_coeFn d s v, hh2.coeFn_toLp] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply]
    have hr1 : ⟪(Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hsToFreqL2 d s v),
          (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hh2.toLp h_φ)⟫_ℂ =
        ∫ y : Rd d, ((Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hh2.toLp h_φ) : Rd d → ℂ) y *
          conj (f y) := by
      rw [L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [RCLike.inner_apply]; rfl
    rw [← hl1, ← hr1, hinner]
  -- Show ((Lp.fourierTransformₗᵢ).symm (hh2.toLp h_φ)) =ᵐ 𝓕⁻ h_φ = fracLaplacian s φ
  -- via real smooth compactly supported test functions (`ae_eq_of_integral_contDiff_smul_eq`)!
  have hinv_ae : ((Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hh2.toLp h_φ) : Rd d → ℂ) =ᵐ[volume]
      fracLaplacian s (φ : Rd d → ℂ) := by
    have hcont_fl : Continuous (fracLaplacian s (φ : Rd d → ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by
          have h1 : Continuous (fun p : Rd d × Rd d => -⟪p.1, p.2⟫_ℝ) :=
            (continuous_inner (𝕜 := ℝ)).neg
          simpa using h1) hh1
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp ((Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hh2.toLp h_φ))).locallyIntegrable
        (by norm_num))
      hcont_fl.locallyIntegrable fun g hg_smooth hg_supp => ?_
    let ψ : 𝓢(Rd d, ℂ) :=
      (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hg_smooth)
    have hψ_val : ∀ y : Rd d, ψ y = (g y : ℂ) := fun _ => rfl
    have hinner_l : ∫ y : Rd d, g y •
          ((Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hh2.toLp h_φ) : Rd d → ℂ) y =
        ⟪ψ.toLp 2, (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hh2.toLp h_φ)⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ψ.coeFn_toLp 2 (volume : Measure (Rd d))] with y hy
      rw [hy, hψ_val, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
    have hinner_pl : ⟪ψ.toLp 2, (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hh2.toLp h_φ)⟫_ℂ =
        ∫ ξ : Rd d, conj (𝓕 (ψ : Rd d → ℂ) ξ) * h_φ ξ := by
      have h1 := (Lp.fourierTransformₗᵢ (Rd d) ℂ).inner_map_map
        (ψ.toLp 2) ((Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hh2.toLp h_φ))
      rw [(Lp.fourierTransformₗᵢ (Rd d) ℂ).apply_symm_apply] at h1
      have h2 : (Lp.fourierTransformₗᵢ (Rd d) ℂ) (ψ.toLp 2) = (𝓕 ψ).toLp 2 :=
        SchwartzMap.toLp_fourier_eq ψ
      rw [h2] at h1
      rw [← h1, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(𝓕 ψ).coeFn_toLp 2 (volume : Measure (Rd d)), hh2.coeFn_toLp] with ξ a1 a2
      rw [a1, a2, RCLike.inner_apply, mul_comm, SchwartzMap.fourier_coe]
    rw [hinner_l, hinner_pl]
    have hprod_int : Integrable (fun p : Rd d × Rd d =>
        h_φ p.1 * (Real.fourierChar ⟪p.1, p.2⟫_ℝ • (g p.2 : ℂ))) (volume.prod volume) := by
      have hdom : Integrable (fun p : Rd d × Rd d => ‖h_φ p.1‖ * ‖ψ p.2‖) (volume.prod volume) :=
        hh1.norm.mul_prod ψ.integrable.norm
      refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact (hh_meas.comp_fst.mul ((Real.continuous_fourierChar.comp continuous_inner).smul
          (ψ.continuous.comp continuous_snd)).aestronglyMeasurable)
      · simp only [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, hψ_val]
        exact le_rfl
    calc ∫ ξ : Rd d, conj (𝓕 (ψ : Rd d → ℂ) ξ) * h_φ ξ
        = ∫ ξ : Rd d, ∫ y : Rd d, h_φ ξ * (Real.fourierChar ⟪ξ, y⟫_ℝ • (g y : ℂ)) := by
            congr 1; funext ξ
            rw [Real.fourier_eq, conj_integral
                (by
                  refine ψ.integrable.norm.mono' ?_ (Eventually.of_forall fun y => ?_)
                  · exact ((Real.continuous_fourierChar.comp
                      (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg).smul
                      ψ.continuous).aestronglyMeasurable
                  · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]),
              ← integral_mul_const]
            congr 1; funext y
            rw [hψ_val, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
              Real.fourierChar_apply, Real.fourierChar_apply, map_mul, Complex.conj_ofReal,
              ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
              real_inner_comm y ξ]
            have hneg : (((2 * π * -⟪y, ξ⟫_ℝ : ℝ) : ℂ) * -I) =
                (((2 * π * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * I) := by push_cast; ring
            rw [hneg]; ring
      _ = ∫ y : Rd d, ∫ ξ : Rd d, h_φ ξ * (Real.fourierChar ⟪ξ, y⟫_ℝ • (g y : ℂ)) :=
            MeasureTheory.integral_integral_swap hprod_int
      _ = ∫ y : Rd d, g y • fracLaplacian s (φ : Rd d → ℂ) y := by
            congr 1; funext y
            unfold fracLaplacian
            rw [Real.fourierInv_eq, Complex.real_smul, ← integral_const_mul]
            congr 1; funext ξ
            simp only [Circle.smul_def, smul_eq_mul]; ring
  -- Step 3: Restrict to closedBall 0 R, substitute fracLaplacian_eq_ext_integral_off_support,
  -- and swap Fubini between y ∈ closedBall 0 R and x ∈ tsupport φ!
  have hstep2 : ∫ y : Rd d,
        ((Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hh2.toLp h_φ) : Rd d → ℂ) y * conj (f y) =
      ∫ y in closedBall (0 : Rd d) R, fracLaplacian s (φ : Rd d → ℂ) y * conj (f y) := by
    have hcongr : ∫ y : Rd d,
          ((Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hh2.toLp h_φ) : Rd d → ℂ) y * conj (f y) =
        ∫ y : Rd d, fracLaplacian s (φ : Rd d → ℂ) y * conj (f y) := by
      refine integral_congr_ae ?_
      filter_upwards [hinv_ae] with y hy; rw [hy]
    rw [hcongr]
    rw [← integral_indicator isClosed_closedBall.measurableSet]
    refine integral_congr_ae ?_
    have hcompl : ∀ᵐ y : Rd d ∂volume, y ∈ (closedBall (0 : Rd d) R)ᶜ → f y = 0 :=
      (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mp hf_zero_ball
    filter_upwards [hcompl] with y hy
    by_cases hyB : y ∈ closedBall (0 : Rd d) R
    · rw [indicator_of_mem hyB]
    · rw [indicator_of_notMem hyB, hy hyB, map_zero, mul_zero]
  rw [hpl, hstep2]
  -- Handle empty support or empty ball trivially; otherwise extract positive distance δ > 0!
  by_cases hne : ((closedBall (0 : Rd d) R) ×ˢ tsupport (φ : Rd d → ℂ)).Nonempty
  · obtain ⟨⟨y₀, x₀⟩, ⟨hy₀, hx₀⟩, hmin⟩ := ((isCompact_closedBall (0 : Rd d) R).prod
      hφ_supp).exists_isMinOn hne
      (continuous_norm.comp (continuous_snd.sub continuous_fst)).continuousOn
    set δ : ℝ := ‖x₀ - y₀‖ with hδ_def
    have hδ_pos : 0 < δ := by
      rw [hδ_def, norm_pos_iff, sub_ne_zero]
      intro heq; rw [heq] at hx₀; exact hdisj y₀ hy₀ hx₀
    have hdist_ge : ∀ y ∈ closedBall (0 : Rd d) R, ∀ x ∈ tsupport (φ : Rd d → ℂ),
        δ ≤ ‖x - y‖ := fun y hy x hx => by
      have h1 : (fun p : Rd d × Rd d => ‖p.2 - p.1‖) (y₀, x₀) ≤
          (fun p : Rd d × Rd d => ‖p.2 - p.1‖) (y, x) := hmin (Set.mk_mem_prod hy hx)
      exact h1
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : Rd d) R)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (isCompact_closedBall (0 : Rd d) R).measure_lt_top⟩
    have hf_int_B : IntegrableOn f (closedBall (0 : Rd d) R) volume :=
      ((Lp.memLp (hsToL2 d s v)).mono_measure Measure.restrict_le_self).integrable one_le_two
    have hφ_int_K : IntegrableOn (φ : Rd d → ℂ) (tsupport (φ : Rd d → ℂ)) volume :=
      φ.integrable.integrableOn
    have hprod_int : Integrable (fun p : Rd d × Rd d =>
        φ p.2 * conj (f p.1) / ((‖p.2 - p.1‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ))
        ((volume.restrict (closedBall (0 : Rd d) R)).prod
          (volume.restrict (tsupport (φ : Rd d → ℂ)))) := by
      have hdom : Integrable (fun p : Rd d × Rd d =>
          (δ ^ (-((d : ℝ) + 2 * s)) * ‖f p.1‖) * ‖φ p.2‖)
          ((volume.restrict (closedBall (0 : Rd d) R)).prod
            (volume.restrict (tsupport (φ : Rd d → ℂ)))) :=
        (hf_int_B.norm.const_mul _).mul_prod hφ_int_K.norm
      refine hdom.mono' ?_ ?_
      · have hm1 : AEStronglyMeasurable (fun p : Rd d × Rd d => φ p.2 * conj (f p.1))
            ((volume.restrict (closedBall (0 : Rd d) R)).prod
              (volume.restrict (tsupport (φ : Rd d → ℂ)))) :=
          (φ.continuous.aestronglyMeasurable.comp_snd).mul
            ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable (hsToL2 d s v))).mono_measure
                Measure.restrict_le_self).comp_fst
        have hm2 : Measurable (fun p : Rd d × Rd d =>
            ((‖p.2 - p.1‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            ((continuous_norm.comp (continuous_snd.sub continuous_fst)).measurable.pow_const _)
        simp_rw [div_eq_mul_inv]
        exact hm1.mul hm2.inv.aestronglyMeasurable
      · have hae1 : ∀ᵐ p ∂((volume.restrict (closedBall (0 : Rd d) R)).prod
              (volume.restrict (tsupport (φ : Rd d → ℂ)))),
            p.1 ∈ closedBall (0 : Rd d) R ∧ p.2 ∈ tsupport (φ : Rd d → ℂ) :=
          (Measure.quasiMeasurePreserving_fst.ae
            (ae_restrict_mem isClosed_closedBall.measurableSet)).and
            (Measure.quasiMeasurePreserving_snd.ae
              (ae_restrict_mem (isClosed_tsupport _).measurableSet))
        filter_upwards [hae1] with p ⟨hp1, hp2⟩
        rw [norm_div, norm_mul, RCLike.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), div_eq_mul_inv,
          ← Real.rpow_neg (norm_nonneg _)]
        have hpow_le : ‖p.2 - p.1‖ ^ (-((d : ℝ) + 2 * s)) ≤ δ ^ (-((d : ℝ) + 2 * s)) := by
          rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg hδ_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hδ_pos _)
            (Real.rpow_le_rpow hδ_pos.le (hdist_ge p.1 hp1 p.2 hp2) (by positivity))
        calc ‖φ p.2‖ * ‖f p.1‖ * ‖p.2 - p.1‖ ^ (-((d : ℝ) + 2 * s))
            ≤ ‖φ p.2‖ * ‖f p.1‖ * δ ^ (-((d : ℝ) + 2 * s)) :=
              mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = δ ^ (-((d : ℝ) + 2 * s)) * ‖f p.1‖ * ‖φ p.2‖ := by ring
    -- Apply fracLaplacian_eq_ext_integral_off_support to φ on closedBall 0 R
    have hfl_eval : ∀ y ∈ closedBall (0 : Rd d) R,
        fracLaplacian s (φ : Rd d → ℂ) y * conj (f y) =
          -(fractionalLaplacianConst d s : ℂ) *
            ∫ x in tsupport (φ : Rd d → ℂ),
              φ x * conj (f y) / ((‖x - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ) := fun y hy => by
      have hF2s : Integrable (fun ξ : Rd d => (2 * π * ‖ξ‖) ^ (2 * s) * ‖𝓕 (φ : Rd d → ℂ) ξ‖)
          volume := by
        refine hh1.norm.congr (Eventually.of_forall fun ξ => ?_)
        dsimp only [h_φ]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hFφ_int : Integrable (𝓕 (φ : Rd d → ℂ)) volume := by
        rw [← hhF_eq]; exact hFφ_S.integrable
      rw [fracLaplacian_eq_ext_integral_off_support d hs0 hs1 hφ_supp φ.continuous
        (fun z hz => image_eq_zero_of_notMem_tsupport hz) hFφ_int hF2s (hdisj y hy)]
      unfold fracLaplacianExt
      rw [mul_assoc, ← integral_mul_const]
      congr 1
      rw [← integral_indicator (isClosed_tsupport _).measurableSet]
      congr 1; funext x
      by_cases hx : x ∈ tsupport (φ : Rd d → ℂ)
      · rw [indicator_of_mem hx, norm_sub_rev, div_mul_eq_mul_div]
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_div, zero_mul]
    have hsw := MeasureTheory.integral_integral_swap
      (f := fun (y x : Rd d) => φ x * conj (f y) / ((‖x - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ))
      hprod_int
    rw [setIntegral_congr_fun isClosed_closedBall.measurableSet hfl_eval, integral_const_mul,
      hsw, ← integral_const_mul]
    rw [← integral_indicator (isClosed_tsupport _).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ tsupport (φ : Rd d → ℂ)
    · rw [indicator_of_mem hx]
      unfold fracLaplacianExt
      rw [map_mul, map_neg, Complex.conj_ofReal]
      have hconj_int : conj (∫ y : Rd d, f y / ((‖x - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ)) =
          ∫ y in closedBall (0 : Rd d) R,
            conj (f y) / ((‖x - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ) := by
        have hf_ker_int : Integrable (fun y : Rd d =>
            f y / ((‖x - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ)) volume := by
          have h1 : IntegrableOn (fun y : Rd d =>
              f y / ((‖x - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ)) (closedBall (0 : Rd d) R) volume := by
            refine (hf_int_B.norm.const_mul (δ ^ (-((d : ℝ) + 2 * s)))).mono' ?_ ?_
            · simp_rw [div_eq_mul_inv]
              exact ((Lp.aestronglyMeasurable (hsToL2 d s v)).mono_measure
                Measure.restrict_le_self).mul
                (Complex.continuous_ofReal.measurable.comp
                  ((continuous_norm.comp
                    (continuous_const.sub continuous_id)).measurable.pow_const
                    _)).inv.aestronglyMeasurable
            · filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with y hy
              rw [norm_div, Complex.norm_real,
                Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), div_eq_mul_inv,
                ← Real.rpow_neg (norm_nonneg _), mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg hδ_pos.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos hδ_pos _)
                (Real.rpow_le_rpow hδ_pos.le (hdist_ge y hy x hx) (by positivity))
          rw [← integrable_indicator_iff isClosed_closedBall.measurableSet] at h1
          refine h1.congr ?_
          have hcompl : ∀ᵐ y : Rd d ∂volume, y ∈ (closedBall (0 : Rd d) R)ᶜ → f y = 0 :=
            (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mp hf_zero_ball
          filter_upwards [hcompl] with y hy
          by_cases hyB : y ∈ closedBall (0 : Rd d) R
          · rw [indicator_of_mem hyB]
          · rw [indicator_of_notMem hyB, hy hyB, zero_div]
        rw [conj_integral hf_ker_int, ← integral_indicator isClosed_closedBall.measurableSet]
        refine integral_congr_ae ?_
        have hcompl : ∀ᵐ y : Rd d ∂volume, y ∈ (closedBall (0 : Rd d) R)ᶜ → f y = 0 :=
          (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mp hf_zero_ball
        filter_upwards [hcompl] with y hy
        by_cases hyB : y ∈ closedBall (0 : Rd d) R
        · rw [indicator_of_mem hyB, map_div₀, Complex.conj_ofReal]
        · rw [indicator_of_notMem hyB, hy hyB, zero_div, map_zero]
      rw [hconj_int, ← mul_assoc, mul_comm (φ x), mul_assoc]
      congr 1
      rw [← integral_const_mul]
      refine setIntegral_congr_fun isClosed_closedBall.measurableSet fun y _ => by ring
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  · -- Empty product: either closedBall 0 R = ∅ or tsupport φ = ∅
    rw [Set.not_nonempty_iff_eq_empty, Set.prod_eq_empty_iff] at hne
    rcases hne with hB | hK
    · rw [hB, setIntegral_empty]
      have hf0 : f =ᵐ[volume] 0 := by
        have hc : (closedBall (0 : Rd d) R)ᶜ = univ := by rw [hB, compl_empty]
        rw [hc, Measure.restrict_univ] at hf_zero_ball
        exact hf_zero_ball
      have h0 : ∀ x : Rd d, fracLaplacianExt d s f x = 0 := fun x => by
        unfold fracLaplacianExt
        have hi0 : ∫ y : Rd d, f y / ((‖x - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ) = 0 := by
          have hae : (fun y : Rd d => f y / ((‖x - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ)) =ᵐ[volume]
              fun _ => 0 := by
            filter_upwards [hf0] with y hy; simp [hy]
          rw [integral_congr_ae hae, integral_zero]
        rw [hi0, mul_zero]
      change 0 = ∫ x : Rd d, φ x * conj (fracLaplacianExt d s f x)
      simp only [h0, map_zero, mul_zero, integral_zero]
    · have hφ0 : ∀ x : Rd d, φ x = 0 := fun x =>
        image_eq_zero_of_notMem_tsupport (by rw [hK]; exact notMem_empty x)
      have hfl0 : ∀ y : Rd d, fracLaplacian s (φ : Rd d → ℂ) y = 0 := fun y => by
        unfold fracLaplacian
        have hF0 : ∀ ξ : Rd d, 𝓕 (φ : Rd d → ℂ) ξ = 0 := fun ξ => by
          rw [Real.fourier_eq]; simp [hφ0]
        simp [Real.fourierInv_eq, hF0]
      simp [hφ0, hfl0]

end FractionalSobolevAndExteriorIntegral

/-! ### Section 3: Full Unrestricted Nonlocal Unique Continuation (`∀ d ≥ 1`, `∀ 0 < s < 1`)

We prove the full unrestricted nonlocal Unique Continuation Principle (UCP) of
Ghosh–Salo–Uhlmann (*Analysis & PDE* 2020) for **every dimension $d \ge 1$** and **every
fractional exponent $s \in (0, 1)$** (including $s = 1/2$), for ANY $L^1(\mathbb{R}^d)$ function
supported a.e. in $\overline{B(0, R)}$:

1. **`entire_fourier_slice`:** any compactly supported $u \in L^1(\mathbb{R}^d)$ has an entire
   1D Fourier slice $z \mapsto \int u(y) e^{-2\pi i z \langle y, \omega\rangle}\,dy$.
2. **`entire_eq_abs_rpow_mul_entire_eq_zero`:** if $g, h : \mathbb{C} \to \mathbb{C}$ are entire
   and $h(t) = (2\pi)^{2s} |t|^{2s} g(t)$ for all $t \in \mathbb{R}$ ($0 < s < 1$), then
   $g \equiv 0$
   (at $s = 1/2$, the left/right jump of $|t|$ forces $\tilde{h}(0) = \pm 2\pi\tilde{g}(0)$).
3. **`ext_integral_propagate_segment` & `ext_integral_zero_on_ball_implies_zero_outside`:**
   real-analytic continuation of the exterior kernel $\int u(y) \|x - y\|^{-(d+2s)}\,dy$ from any
   ball $B(a, \varepsilon) \subset \overline{B(0, R)}^c$ to the ENTIRE complement
   $\overline{B(0, R)}^c$, uniformly for ALL $d \ge 1$ (for $d = 1$, jumping across $\infty$ via the
   holomorphic disk $w \mapsto \int u(y)(1 - w \sigma y_0)^{-(1+2s)}\,dy$ on $B(0, (R+1)^{-1})$; for
   $d \ge 2$, routing through an orthogonal midpoint $M w \perp a$).
4. **`fractional_laplacian_ucp_L1` & `fractional_laplacian_ucp`:** mollification
   $w_\delta = u * \varphi_\delta$ reduces unrestricted $L^1$ data to continuous compactly supported
   data with $L^1$ symbol, forcing $\mathcal{F} u(\xi) \cdot \mathcal{F}\varphi_\delta(\xi) = 0$ and
   hence $u = 0$ a.e. -/

section NonlocalUCP

private lemma complex_measurable_cpow_const (c : ℂ) : Measurable (fun z : ℂ => z ^ c) := by
  have heq : (fun z : ℂ => z ^ c) =
      fun z : ℂ => if z = 0 then (if c = 0 then 1 else 0) else Complex.exp (Complex.log z * c) := by
    funext z; exact Complex.cpow_def z c
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (Complex.continuous_exp.measurable.comp
      (Complex.measurable_log.mul measurable_const))

/-- Any `u ∈ L¹(ℝᵈ)` vanishing a.e. outside `closedBall 0 R` has an entire 1D Fourier slice
`z ↦ ∫ y, exp (-2π i z ⟨y, ω⟩) * u y`. -/
lemma entire_fourier_slice (d : ℕ) {R : ℝ} (hR : 0 ≤ R) {u : Rd d → ℂ}
    (hu_int : Integrable u volume)
    (hu_supp : u =ᵐ[volume.restrict (closedBall (0 : Rd d) R)ᶜ] 0) (ω : Rd d) :
    Differentiable ℂ (fun z : ℂ =>
      ∫ y : Rd d, Complex.exp (-(2 * π : ℂ) * I * z * (⟪y, ω⟫_ℝ : ℂ)) * u y) := by
  intro z₀
  have hcompl : ∀ᵐ y : Rd d ∂volume, y ∈ (closedBall (0 : Rd d) R)ᶜ → u y = 0 :=
    (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mp hu_supp
  let F : ℂ → Rd d → ℂ := fun z y =>
    Complex.exp (-(2 * π : ℂ) * I * z * (⟪y, ω⟫_ℝ : ℂ)) * u y
  let F' : ℂ → Rd d → ℂ := fun z y =>
    (-(2 * π : ℂ) * I * (⟪y, ω⟫_ℝ : ℂ)) *
      Complex.exp (-(2 * π : ℂ) * I * z * (⟪y, ω⟫_ℝ : ℂ)) * u y
  let M : ℝ := (2 * π * (R * ‖ω‖)) * Real.exp (2 * π * (‖z₀‖ + 1) * (R * ‖ω‖))
  have hM_nonneg : 0 ≤ M := by positivity
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) volume := fun z =>
    ((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const))))).aestronglyMeasurable).mul
      hu_int.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
    have hc : Continuous (fun y : Rd d =>
        (-(2 * π : ℂ) * I * (⟪y, ω⟫_ℝ : ℂ)) *
          Complex.exp (-(2 * π : ℂ) * I * z₀ * (⟪y, ω⟫_ℝ : ℂ))) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_inner.comp (continuous_id.prodMk continuous_const)))))
    exact hc.aestronglyMeasurable.mul hu_int.aestronglyMeasurable
  have hF_int : Integrable (F z₀) volume := by
    refine (hu_int.norm.const_mul (Real.exp (2 * π * ‖z₀‖ * (R * ‖ω‖)))).mono' (hF_meas z₀) ?_
    filter_upwards [hcompl] with y hy
    by_cases hyB : y ∈ closedBall (0 : Rd d) R
    · rw [mem_closedBall, dist_zero_right] at hyB
      dsimp only [F]
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hre := Complex.re_le_norm (-(2 * π : ℂ) * I * z₀ * (⟪y, ω⟫_ℝ : ℂ))
      have hnorm : ‖-(2 * π : ℂ) * I * z₀ * (⟪y, ω⟫_ℝ : ℂ)‖ =
          2 * π * ‖z₀‖ * |⟪y, ω⟫_ℝ| := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
      have hin : |⟪y, ω⟫_ℝ| ≤ R * ‖ω‖ :=
        (abs_real_inner_le_norm y ω).trans (mul_le_mul_of_nonneg_right hyB (norm_nonneg ω))
      have hle : 2 * π * ‖z₀‖ * |⟪y, ω⟫_ℝ| ≤ 2 * π * ‖z₀‖ * (R * ‖ω‖) :=
        mul_le_mul_of_nonneg_left hin (by positivity)
      linarith
    · dsimp only [F]
      rw [hy hyB, mul_zero, norm_zero]
      positivity
  have h_bound : ∀ᵐ y : Rd d ∂volume, ∀ z ∈ ball z₀ 1, ‖F' z y‖ ≤ M * ‖u y‖ := by
    filter_upwards [hcompl] with y hy z hz
    by_cases hyB : y ∈ closedBall (0 : Rd d) R
    · rw [mem_closedBall, dist_zero_right] at hyB
      rw [mem_ball, dist_eq_norm] at hz
      have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have htri := norm_add_le (z - z₀) z₀
        have heq : (z - z₀) + z₀ = z := sub_add_cancel z z₀
        rw [heq] at htri; linarith
      have hin : |⟪y, ω⟫_ℝ| ≤ R * ‖ω‖ :=
        (abs_real_inner_le_norm y ω).trans (mul_le_mul_of_nonneg_right hyB (norm_nonneg ω))
      dsimp only [F', M]
      rw [norm_mul, norm_mul, Complex.norm_exp]
      have hpref : ‖-(2 * π : ℂ) * I * (⟪y, ω⟫_ℝ : ℂ)‖ ≤ 2 * π * (R * ‖ω‖) := by
        rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hin (by positivity)
      have hexp : Real.exp ((-(2 * π : ℂ) * I * z * (⟪y, ω⟫_ℝ : ℂ)).re) ≤
          Real.exp (2 * π * (‖z₀‖ + 1) * (R * ‖ω‖)) := by
        refine Real.exp_le_exp.mpr ?_
        have hre := Complex.re_le_norm (-(2 * π : ℂ) * I * z * (⟪y, ω⟫_ℝ : ℂ))
        have hnorm : ‖-(2 * π : ℂ) * I * z * (⟪y, ω⟫_ℝ : ℂ)‖ =
            2 * π * ‖z‖ * |⟪y, ω⟫_ℝ| := by
          rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
        have h1 : 2 * π * ‖z‖ * |⟪y, ω⟫_ℝ| ≤ 2 * π * (‖z₀‖ + 1) * (R * ‖ω‖) := by
          refine mul_le_mul ?_ hin (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hz_le (by positivity)
        linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)) (norm_nonneg _)
    · dsimp only [F']
      rw [hy hyB, mul_zero, norm_zero, mul_zero]
  have h_diff : ∀ᵐ y : Rd d ∂volume, ∀ z ∈ ball z₀ 1, HasDerivAt (F · y) (F' z y) z := by
    refine Eventually.of_forall fun y z _ => ?_
    have hlin : HasDerivAt (fun w : ℂ => -(2 * π : ℂ) * I * w * (⟪y, ω⟫_ℝ : ℂ))
        (-(2 * π : ℂ) * I * (⟪y, ω⟫_ℝ : ℂ)) z := by
      convert ((hasDerivAt_id z).const_mul (-(2 * π : ℂ) * I)).mul_const (⟪y, ω⟫_ℝ : ℂ) using 1
      · funext w; simp only [id_eq]
      · ring
    have hexp := hlin.cexp
    have hmul := hexp.mul_const (u y)
    convert hmul using 1
    dsimp only [F']; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (hu_int.norm.const_mul M)
    h_diff).2.differentiableAt

/-- **Paley–Wiener Antilocality Lemma (`∀ 0 < s < 1`, including `s = 1/2`):**
if `g, h : ℂ → ℂ` are entire and `h(t) = (2π)^{2s} |t|^{2s} g(t)` for all real `t`, then
`g ≡ 0` everywhere on `ℂ`. -/
lemma entire_eq_abs_rpow_mul_entire_eq_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {g h : ℂ → ℂ} (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (heq : ∀ t : ℝ, h (t : ℂ) = (((2 * π) ^ (2 * s) * |t| ^ (2 * s) : ℝ) : ℂ) * g (t : ℂ)) :
    ∀ z : ℂ, g z = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨z₁, hz₁⟩ := hne
  have hg_an : AnalyticOnNhd ℂ g univ := analyticOnNhd_univ_iff_differentiable.mpr hg
  have hh_an : AnalyticOnNhd ℂ h univ := analyticOnNhd_univ_iff_differentiable.mpr hh
  have hnot_g0 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
    intro h0
    have hzero := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ (0 : ℂ)) h0
    exact hz₁ (hzero (mem_univ z₁))
  obtain ⟨m, g', hg'_an, hg'0, hg_ev⟩ :=
    (hg_an 0 (mem_univ 0)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot_g0
  have hg_both : ∀ᶠ z in 𝓝 (0 : ℂ), g z = z ^ m * g' z ∧ g' z ≠ 0 := by
    filter_upwards [hg_ev, hg'_an.continuousAt.eventually_ne hg'0] with z h1 h2
    simp only [sub_zero, smul_eq_mul] at h1
    exact ⟨h1, h2⟩
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.eventually_nhds_iff.mp hg_both
  have hnot_h0 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0 := by
    intro h0
    obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := Metric.eventually_nhds_iff.mp h0
    set t : ℝ := min δ₁ δ₂ / 2
    have ht_pos : 0 < t := by positivity
    have ht1 : dist (t : ℂ) 0 < δ₁ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]; linarith [min_le_left δ₁ δ₂]
    have ht2 : dist (t : ℂ) 0 < δ₂ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]; linarith [min_le_right δ₁ δ₂]
    obtain ⟨hgt, hg't⟩ := hδ₁_prop ht1
    have hht := hδ₂_prop ht2
    rw [heq t, hgt] at hht
    have hc_ne : (((2 * π) ^ (2 * s) * |t| ^ (2 * s) : ℝ) : ℂ) ≠ 0 := by
      rw [abs_of_pos ht_pos]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have htm_ne : (t : ℂ) ^ m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht_pos.ne')
    exact mul_ne_zero hc_ne (mul_ne_zero htm_ne hg't) hht
  obtain ⟨n, h', hh'_an, hh'0, hh_ev⟩ :=
    (hh_an 0 (mem_univ 0)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot_h0
  have hh_both : ∀ᶠ z in 𝓝 (0 : ℂ), h z = z ^ n * h' z ∧ h' z ≠ 0 := by
    filter_upwards [hh_ev, hh'_an.continuousAt.eventually_ne hh'0] with z h1 h2
    simp only [sub_zero, smul_eq_mul] at h1
    exact ⟨h1, h2⟩
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := Metric.eventually_nhds_iff.mp hh_both
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  -- Helper ContinuousAt compositions at 0 : ℝ
  have hofReal0 : ContinuousAt (Complex.ofReal : ℝ → ℂ) (0 : ℝ) :=
    Complex.continuous_ofReal.continuousAt
  have hg'_cont0 : ContinuousAt (fun t : ℝ => g' (t : ℂ)) (0 : ℝ) :=
    ContinuousAt.comp (by simpa only [Complex.ofReal_zero] using hg'_an.continuousAt) hofReal0
  have hh'_cont0 : ContinuousAt (fun t : ℝ => h' (t : ℂ)) (0 : ℝ) :=
    ContinuousAt.comp (by simpa only [Complex.ofReal_zero] using hh'_an.continuousAt) hofReal0
  -- Compare vanishing order at 0 along t → 0⁺!
  set α : ℝ := (n : ℝ) - (m : ℝ) - 2 * s
  set L : ℝ := (2 * π) ^ (2 * s) * ‖g' 0‖ / ‖h' 0‖
  have hL_pos : 0 < L := by
    have h1 : 0 < ‖g' 0‖ := norm_pos_iff.mpr hg'0
    have h2 : 0 < ‖h' 0‖ := norm_pos_iff.mpr hh'0
    positivity
  have hpow_eq : ∀ t ∈ Ioo (0 : ℝ) δ,
      t ^ α = (2 * π) ^ (2 * s) * ‖g' (t : ℂ)‖ / ‖h' (t : ℂ)‖ := fun t ⟨ht0, htδ⟩ => by
    have htd1 : dist (t : ℂ) 0 < δ₁ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact lt_of_lt_of_le htδ (min_le_left _ _)
    have htd2 : dist (t : ℂ) 0 < δ₂ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact lt_of_lt_of_le htδ (min_le_right _ _)
    obtain ⟨hgt, _⟩ := hδ₁_prop htd1
    obtain ⟨hht, hh't⟩ := hδ₂_prop htd2
    have h_id := heq t
    rw [hgt, hht, abs_of_pos ht0] at h_id
    have hnorm_id := congrArg norm h_id
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) (2 * s)),
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le (2 * s))] at hnorm_id
    have hhh' : ‖h' (t : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hh't
    have hpow_t : t ^ α = t ^ n / (t ^ m * t ^ (2 * s)) := by
      dsimp only [α]
      rw [Real.rpow_sub ht0, Real.rpow_sub ht0, Real.rpow_natCast, Real.rpow_natCast, div_div]
    rw [hpow_t, div_eq_div_iff (by positivity) hhh']
    linear_combination hnorm_id
  have htend_rhs : Tendsto (fun t : ℝ => (2 * π) ^ (2 * s) * ‖g' (t : ℂ)‖ / ‖h' (t : ℂ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have hdiv : ContinuousAt (fun t : ℝ => (2 * π) ^ (2 * s) * ‖g' (t : ℂ)‖ / ‖h' (t : ℂ)‖) 0 :=
      (continuousAt_const.mul hg'_cont0.norm).div hh'_cont0.norm (norm_ne_zero_iff.mpr hh'0)
    have hval : (2 * π) ^ (2 * s) * ‖g' ((0 : ℝ) : ℂ)‖ / ‖h' ((0 : ℝ) : ℂ)‖ = L := by
      simp only [Complex.ofReal_zero]; rfl
    rw [← hval]
    exact hdiv.tendsto.mono_left nhdsWithin_le_nhds
  have htend_pow : Tendsto (fun t : ℝ => t ^ α) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    refine htend_rhs.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact (hpow_eq t ht).symm
  have hα_zero : α = 0 := by
    rcases lt_trichotomy α 0 with hα_neg | hα_eq | hα_pos
    · have htend_inv : Tendsto (fun t : ℝ => (t ^ α)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 L⁻¹) :=
        htend_pow.inv₀ hL_pos.ne'
      have htend_neg : Tendsto (fun t : ℝ => t ^ (-α)) (𝓝[>] (0 : ℝ)) (𝓝 L⁻¹) := by
        refine htend_inv.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (Real.rpow_neg (le_of_lt ht) α).symm
      have htend_zero : Tendsto (fun t : ℝ => t ^ (-α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ => t ^ (-α)) 0 :=
          Real.continuousAt_rpow_const 0 (-α) (Or.inr (by linarith))
        simpa only [Real.zero_rpow (by linarith : -α ≠ 0)] using
          hc.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : L⁻¹ = 0 := tendsto_nhds_unique htend_neg htend_zero
      exact absurd h0 (inv_ne_zero hL_pos.ne')
    · exact hα_eq
    · have htend_zero : Tendsto (fun t : ℝ => t ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ => t ^ α) 0 :=
          Real.continuousAt_rpow_const 0 α (Or.inr hα_pos.le)
        simpa only [Real.zero_rpow hα_pos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have h0 : L = 0 := tendsto_nhds_unique htend_pow htend_zero
      linarith
  -- From α = 0 and 0 < 2s < 2, force n = m + 1 and 2s = 1!
  have h2s_eq : (2 * s : ℝ) = ((n : ℤ) - (m : ℤ) : ℝ) := by
    dsimp only [α] at hα_zero; push_cast; linarith
  have hnm_int : (n : ℤ) - (m : ℤ) = 1 := by
    have hgt : (0 : ℝ) < ((n : ℤ) - (m : ℤ) : ℝ) := by linarith
    have hlt : ((n : ℤ) - (m : ℤ) : ℝ) < (2 : ℝ) := by linarith
    have hgtZ : (0 : ℤ) < (n : ℤ) - (m : ℤ) := by exact_mod_cast hgt
    have hltZ : (n : ℤ) - (m : ℤ) < 2 := by exact_mod_cast hlt
    omega
  have hn_eq : n = m + 1 := by omega
  have h2s_one : 2 * s = 1 := by
    have h1 : (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) = 1 := by exact_mod_cast hnm_int
    push_cast at h1; linarith
  -- Compare complex right-limit (t → 0⁺) and left-limit (t → 0⁻) of h' vs g'!
  have hright : ∀ t ∈ Ioo (0 : ℝ) δ, h' (t : ℂ) = ((2 * π : ℝ) : ℂ) * g' (t : ℂ) :=
    fun t ⟨ht0, htδ⟩ => by
      have htd1 : dist (t : ℂ) 0 < δ₁ := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        exact lt_of_lt_of_le htδ (min_le_left _ _)
      have htd2 : dist (t : ℂ) 0 < δ₂ := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        exact lt_of_lt_of_le htδ (min_le_right _ _)
      obtain ⟨hgt, _⟩ := hδ₁_prop htd1
      obtain ⟨hht, _⟩ := hδ₂_prop htd2
      have h_id := heq t
      rw [hgt, hht, hn_eq, h2s_one, Real.rpow_one, Real.rpow_one, abs_of_pos ht0] at h_id
      have htn_ne : (t : ℂ) ^ (m + 1) ≠ 0 :=
        pow_ne_zero (m + 1) (Complex.ofReal_ne_zero.mpr ht0.ne')
      apply mul_left_cancel₀ htn_ne
      rw [h_id, pow_succ]; push_cast; ring
  have hleft : ∀ t ∈ Ioo (-δ) (0 : ℝ), h' (t : ℂ) = -(((2 * π : ℝ) : ℂ) * g' (t : ℂ)) :=
    fun t ⟨htδ, ht0⟩ => by
      have htd1 : dist (t : ℂ) 0 < δ₁ := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_neg ht0]
        linarith [min_le_left δ₁ δ₂]
      have htd2 : dist (t : ℂ) 0 < δ₂ := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_neg ht0]
        linarith [min_le_right δ₁ δ₂]
      obtain ⟨hgt, _⟩ := hδ₁_prop htd1
      obtain ⟨hht, _⟩ := hδ₂_prop htd2
      have h_id := heq t
      rw [hgt, hht, hn_eq, h2s_one, Real.rpow_one, Real.rpow_one, abs_of_neg ht0] at h_id
      have htn_ne : (t : ℂ) ^ (m + 1) ≠ 0 :=
        pow_ne_zero (m + 1) (Complex.ofReal_ne_zero.mpr ht0.ne)
      apply mul_left_cancel₀ htn_ne
      rw [h_id, pow_succ]; push_cast; ring
  have hlim_r : h' 0 = ((2 * π : ℝ) : ℂ) * g' 0 := by
    have ht1 : Tendsto (fun t : ℝ => h' (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (h' 0)) := by
      simpa only [Complex.ofReal_zero] using hh'_cont0.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t : ℝ => ((2 * π : ℝ) : ℂ) * g' (t : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (((2 * π : ℝ) : ℂ) * g' 0)) := by
      have hg0 : Tendsto (fun t : ℝ => g' (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (g' 0)) := by
        simpa only [Complex.ofReal_zero] using hg'_cont0.tendsto.mono_left nhdsWithin_le_nhds
      exact hg0.const_mul ((2 * π : ℝ) : ℂ)
    exact tendsto_nhds_unique ht1
      (ht2.congr' (by filter_upwards [Ioo_mem_nhdsGT hδ] with t ht; exact (hright t ht).symm))
  have hlim_l : h' 0 = -(((2 * π : ℝ) : ℂ) * g' 0) := by
    have ht1 : Tendsto (fun t : ℝ => h' (t : ℂ)) (𝓝[<] (0 : ℝ)) (𝓝 (h' 0)) := by
      simpa only [Complex.ofReal_zero] using hh'_cont0.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t : ℝ => -(((2 * π : ℝ) : ℂ) * g' (t : ℂ))) (𝓝[<] (0 : ℝ))
        (𝓝 (-(((2 * π : ℝ) : ℂ) * g' 0))) := by
      have hg0 : Tendsto (fun t : ℝ => g' (t : ℂ)) (𝓝[<] (0 : ℝ)) (𝓝 (g' 0)) := by
        simpa only [Complex.ofReal_zero] using hg'_cont0.tendsto.mono_left nhdsWithin_le_nhds
      exact (hg0.const_mul ((2 * π : ℝ) : ℂ)).neg
    have hIoo : Ioo (-δ) (0 : ℝ) ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by linarith)
    exact tendsto_nhds_unique ht1
      (ht2.congr' (by filter_upwards [hIoo] with t ht; exact (hleft t ht).symm))
  have h2pi_g : ((2 * π : ℝ) : ℂ) * g' 0 = 0 := by
    have hadd : ((2 * π : ℝ) : ℂ) * g' 0 + ((2 * π : ℝ) : ℂ) * g' 0 = 0 := by
      have : ((2 * π : ℝ) : ℂ) * g' 0 = -(((2 * π : ℝ) : ℂ) * g' 0) := hlim_r.symm.trans hlim_l
      linear_combination this
    have h2 : (2 : ℂ) * (((2 * π : ℝ) : ℂ) * g' 0) = 0 := by linear_combination hadd
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have h2pi_ne : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact hg'0 ((mul_eq_zero.mp h2pi_g).resolve_left h2pi_ne)

/-- Real-analytic continuation of the exterior singular integral `fracLaplacianExt d s u` along any
line segment `[p, q]` staying at distance strictly greater than `R` from the origin. -/
lemma ext_integral_propagate_segment (d : ℕ) {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hR : 0 ≤ R) {u : Rd d → ℂ} (hu_int : Integrable u volume)
    (hu_supp : u =ᵐ[volume.restrict (closedBall (0 : Rd d) R)ᶜ] 0)
    {p q : Rd d} {ρ : ℝ} (hρ : R < ρ)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ρ ≤ ‖(1 - t) • p + t • q‖)
    {δ : ℝ} (hδ : 0 < δ)
    (hzero : ∀ x ∈ ball p δ, fracLaplacianExt d s u x = 0) :
    fracLaplacianExt d s u q = 0 := by
  have hcompl : ∀ᵐ y : Rd d ∂volume, y ∈ (closedBall (0 : Rd d) R)ᶜ → u y = 0 :=
    (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mp hu_supp
  set v : Rd d := q - p
  set η₀ : ℝ := ρ - R
  have hη₀ : 0 < η₀ := sub_pos.mpr hρ
  set M : ℝ := ‖v‖ + 1
  have hM : 0 < M := by positivity
  set ε₁ : ℝ := min (η₀ / (4 * M)) (1 / 2)
  set ε₂ : ℝ := η₀ / (4 * M)
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₂ : 0 < ε₂ := by positivity
  let U : Set ℂ := {z : ℂ | z.re ∈ Ioo (-ε₁) (1 + ε₁) ∧ z.im ∈ Ioo (-ε₂) ε₂}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hU_conv : Convex ℝ U := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    rcases hz₁ with ⟨⟨h1l, h1u⟩, ⟨h1il, h1iu⟩⟩
    rcases hz₂ with ⟨⟨h2l, h2u⟩, ⟨h2il, h2iu⟩⟩
    have hab_pos : 0 < a ∨ 0 < b := by
      by_contra h; push Not at h; linarith
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases hab_pos with ha' | hb' <;> nlinarith
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases hab_pos with ha' | hb' <;> nlinarith
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases hab_pos with ha' | hb' <;> nlinarith
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases hab_pos with ha' | hb' <;> nlinarith
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  let Q : Rd d → ℂ → ℂ := fun y z =>
    ∑ i : Fin d, (((p i - y i : ℝ) : ℂ) + z * ((v i : ℝ) : ℂ)) ^ 2
  let Q' : Rd d → ℂ → ℂ := fun y z =>
    ∑ i : Fin d, 2 * (((p i - y i : ℝ) : ℂ) + z * ((v i : ℝ) : ℂ)) * ((v i : ℝ) : ℂ)
  -- Exact real part formula: (Q y z).re = ‖(p + z.re • v) - y‖^2 - z.im^2 * ‖v‖^2!
  have hQ_re : ∀ y : Rd d, ∀ z : ℂ,
      (Q y z).re = ‖(p + z.re • v) - y‖ ^ 2 - z.im ^ 2 * ‖v‖ ^ 2 := fun y z => by
    dsimp only [Q]
    rw [Complex.re_sum, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [sq (((p i - y i : ℝ) : ℂ) + z * ((v i : ℝ) : ℂ))]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hQ_re_lb : ∀ z ∈ U, ∀ y ∈ closedBall (0 : Rd d) R, η₀ ^ 2 / 2 ≤ (Q y z).re :=
    fun z hz y hy => by
      rw [hQ_re]
      rw [mem_closedBall, dist_zero_right] at hy
      rcases hz with ⟨⟨hzrl, hzru⟩, ⟨hzil, hziu⟩⟩
      set t₀ : ℝ := max 0 (min 1 z.re)
      have ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact le_max_left 0 _
        · exact max_le (by norm_num) (min_le_left 1 z.re)
      have hre_diff : |z.re - t₀| ≤ ε₁ := by
        dsimp only [t₀]
        rw [abs_le]
        by_cases h0 : z.re ≤ 0
        · have hmin : min 1 z.re = z.re := min_eq_right (by linarith)
          rw [hmin, max_eq_left h0]; constructor <;> linarith
        · push Not at h0
          by_cases h1 : z.re ≤ 1
          · have hmin : min 1 z.re = z.re := min_eq_right h1
            rw [hmin, max_eq_right h0.le]; constructor <;> linarith
          · push Not at h1
            have hmin : min 1 z.re = 1 := min_eq_left h1.le
            rw [hmin, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
            constructor <;> linarith
      have hseg_t₀ : ρ ≤ ‖p + t₀ • v‖ := by
        have h := hseg t₀ ht₀_mem
        have heq : (1 - t₀) • p + t₀ • q = p + t₀ • v := by
          dsimp only [v]; module
        rwa [heq] at h
      have hε₁_le : ε₁ ≤ η₀ / (4 * M) := min_le_left _ _
      have hshift_le : ‖(z.re - t₀) • v‖ ≤ η₀ / 4 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |z.re - t₀| * ‖v‖ ≤ ε₁ * ‖v‖ := mul_le_mul_of_nonneg_right hre_diff (norm_nonneg v)
          _ ≤ (η₀ / (4 * M)) * M :=
              mul_le_mul hε₁_le (by dsimp only [M]; linarith) (norm_nonneg v) (by positivity)
          _ = η₀ / 4 := by field_simp [hM.ne']
      have hdist_lb : (3 / 4) * η₀ ≤ ‖(p + z.re • v) - y‖ := by
        have h1 : ‖p + t₀ • v‖ ≤ ‖(p + z.re • v) - y‖ + ‖y‖ + ‖(z.re - t₀) • v‖ := by
          have heq : p + t₀ • v = ((p + z.re • v) - y) + y + (-(z.re - t₀)) • v := by module
          calc ‖p + t₀ • v‖
              = ‖((p + z.re • v) - y) + y + (-(z.re - t₀)) • v‖ := by rw [heq]
            _ ≤ ‖((p + z.re • v) - y) + y‖ + ‖(-(z.re - t₀)) • v‖ := norm_add_le _ _
            _ ≤ (‖(p + z.re • v) - y‖ + ‖y‖) + ‖(-(z.re - t₀)) • v‖ := by
                gcongr; exact norm_add_le _ _
            _ = ‖(p + z.re • v) - y‖ + ‖y‖ + ‖(z.re - t₀) • v‖ := by
                rw [neg_smul, norm_neg]
        dsimp only [η₀] at *; linarith
      have him_le : |z.im| * ‖v‖ ≤ η₀ / 4 := by
        have habs : |z.im| ≤ ε₂ := (abs_le.mpr ⟨hzil.le, hziu.le⟩)
        calc |z.im| * ‖v‖ ≤ ε₂ * M :=
              mul_le_mul habs (by dsimp only [M]; linarith) (norm_nonneg v) hε₂.le
          _ = η₀ / 4 := by dsimp only [ε₂]; field_simp [hM.ne']
      have hsq1 : ((3 / 4) * η₀) ^ 2 ≤ ‖(p + z.re • v) - y‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg ((p + z.re • v) - y)]) hdist_lb
      have hsq2 : z.im ^ 2 * ‖v‖ ^ 2 ≤ (η₀ / 4) ^ 2 := by
        have heq : z.im ^ 2 * ‖v‖ ^ 2 = (|z.im| * ‖v‖) ^ 2 := by
          rw [mul_pow, sq_abs]
        rw [heq]
        exact sq_le_sq' (by linarith [mul_nonneg (abs_nonneg z.im) (norm_nonneg v)]) him_le
      nlinarith
  have hQ_slit : ∀ z ∈ U, ∀ y ∈ closedBall (0 : Rd d) R, Q y z ∈ Complex.slitPlane :=
    fun z hz y hy => Complex.mem_slitPlane_iff.mpr (Or.inl (by
      have := hQ_re_lb z hz y hy
      have hpos : 0 < η₀ ^ 2 / 2 := by positivity
      linarith))
  have hQ_norm_lb : ∀ z ∈ U, ∀ y ∈ closedBall (0 : Rd d) R, η₀ ^ 2 / 2 ≤ ‖Q y z‖ :=
    fun z hz y hy => (hQ_re_lb z hz y hy).trans (Complex.re_le_norm (Q y z))
  -- Define the holomorphic integral F(z) = ∫ y, u y * (Q y z)^α with α = -(d + 2s)/2!
  set α : ℝ := -(((d : ℝ) + 2 * s) / 2)
  have hα_neg : α < 0 := by
    dsimp only [α]
    have hpos : (0 : ℝ) < ((d : ℝ) + 2 * s) / 2 := by positivity
    linarith
  let F : ℂ → ℂ := fun z => ∫ y : Rd d, u y * (Q y z) ^ (α : ℂ)
  let G : ℂ → Rd d → ℂ := fun z y => u y * (Q y z) ^ (α : ℂ)
  let G' : ℂ → Rd d → ℂ := fun z y =>
    u y * ((α : ℂ) * (Q y z) ^ ((α : ℂ) - 1) * Q' y z)
  have hQ_cont : ∀ z : ℂ, Continuous (fun y : Rd d => Q y z) := fun z => by
    dsimp only [Q]; fun_prop
  have hQ'_cont : ∀ z : ℂ, Continuous (fun y : Rd d => Q' y z) := fun z => by
    dsimp only [Q']; fun_prop
  have hQ_pow_meas : ∀ z : ℂ, ∀ c : ℂ,
      Measurable (fun y : Rd d => (Q y z) ^ c) := fun z c =>
    (complex_measurable_cpow_const c).comp (hQ_cont z).measurable
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z₀ hz₀
    set B_z : ℝ := 1 + ε₁ + ε₂
    set B_Q' : ℝ := (d : ℝ) * (2 * (‖p‖ + R + B_z * ‖v‖) * ‖v‖)
    set C_der : ℝ := |α| * (η₀ ^ 2 / 2) ^ (α - 1) * B_Q'
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := G') (bound := fun y => C_der * ‖u y‖)
      (hU_open.mem_nhds hz₀)
      (Eventually.of_forall fun z =>
        hu_int.aestronglyMeasurable.mul (hQ_pow_meas z (α : ℂ)).aestronglyMeasurable)
      (by
        refine (hu_int.norm.const_mul ((η₀ ^ 2 / 2) ^ α)).mono'
          (hu_int.aestronglyMeasurable.mul (hQ_pow_meas z₀ (α : ℂ)).aestronglyMeasurable) ?_
        filter_upwards [hcompl] with y hy
        by_cases hyB : y ∈ closedBall (0 : Rd d) R
        · dsimp only [G]
          rw [norm_mul, Complex.norm_cpow_real, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (hQ_norm_lb z₀ hz₀ y hyB) hα_neg.le
        · dsimp only [G]; rw [hy hyB, zero_mul, norm_zero]; positivity)
      (hu_int.aestronglyMeasurable.mul
        ((continuous_const.aestronglyMeasurable.mul
          (hQ_pow_meas z₀ ((α : ℂ) - 1)).aestronglyMeasurable).mul
          (hQ'_cont z₀).aestronglyMeasurable))
      (by
        filter_upwards [hcompl] with y hy z hz
        by_cases hyB : y ∈ closedBall (0 : Rd d) R
        · have hyB_norm : ‖y‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hyB
          have hz_norm : ‖z‖ ≤ B_z := by
            rcases hz with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
            have hre : |z.re| ≤ 1 + ε₁ := abs_le.mpr ⟨by linarith, by linarith⟩
            have him : |z.im| ≤ ε₂ := abs_le.mpr ⟨by linarith, by linarith⟩
            calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
              _ ≤ (1 + ε₁) + ε₂ := add_le_add hre him
              _ = B_z := rfl
          have hQ'_bd : ‖Q' y z‖ ≤ B_Q' := by
            dsimp only [Q', B_Q']
            calc ‖∑ i : Fin d, 2 * (((p i - y i : ℝ) : ℂ) + z * ((v i : ℝ) : ℂ)) *
                    ((v i : ℝ) : ℂ)‖
                ≤ ∑ i : Fin d, ‖2 * (((p i - y i : ℝ) : ℂ) + z * ((v i : ℝ) : ℂ)) *
                    ((v i : ℝ) : ℂ)‖ := norm_sum_le _ _
              _ ≤ ∑ _i : Fin d, (2 * (‖p‖ + R + B_z * ‖v‖) * ‖v‖) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
                  have hpi : |p i| ≤ ‖p‖ := PiLp.norm_apply_le p i
                  have hyi : |y i| ≤ R := (PiLp.norm_apply_le y i).trans hyB_norm
                  have hvi : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
                  have hterm : ‖((p i - y i : ℝ) : ℂ) + z * ((v i : ℝ) : ℂ)‖ ≤
                      ‖p‖ + R + B_z * ‖v‖ := by
                    calc ‖((p i - y i : ℝ) : ℂ) + z * ((v i : ℝ) : ℂ)‖
                        ≤ ‖((p i - y i : ℝ) : ℂ)‖ + ‖z * ((v i : ℝ) : ℂ)‖ := norm_add_le _ _
                      _ = |p i - y i| + ‖z‖ * |v i| := by
                          rw [norm_mul, Complex.norm_real, Complex.norm_real,
                            Real.norm_eq_abs, Real.norm_eq_abs]
                      _ ≤ (|p i| + |y i|) + B_z * ‖v‖ :=
                          add_le_add (abs_sub _ _)
                            (mul_le_mul hz_norm hvi (abs_nonneg _) (by positivity))
                      _ ≤ ‖p‖ + R + B_z * ‖v‖ := by linarith
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hterm (by norm_num)) hvi
                    (abs_nonneg _) (by positivity)
              _ = (d : ℝ) * (2 * (‖p‖ + R + B_z * ‖v‖) * ‖v‖) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [G', C_der]
          have hα1 : (α : ℂ) - 1 = ((α - 1 : ℝ) : ℂ) := by push_cast; ring
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hα1,
            Complex.norm_cpow_real, mul_comm ‖u y‖]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hpow_bd : ‖Q y z‖ ^ (α - 1) ≤ (η₀ ^ 2 / 2) ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (hQ_norm_lb z hz y hyB) (by linarith)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_bd (abs_nonneg _)) hQ'_bd
            (norm_nonneg _) (by positivity)
        · dsimp only [G']; rw [hy hyB, zero_mul, norm_zero, mul_zero])
      (hu_int.norm.const_mul C_der)
      (by
        filter_upwards [hcompl] with y hy z hz
        by_cases hyB : y ∈ closedBall (0 : Rd d) R
        · have hQ_d : HasDerivAt (Q y) (Q' y z) z := by
            dsimp only [Q, Q']
            have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
                HasDerivAt (fun w : ℂ => (((p i - y i : ℝ) : ℂ) + w * ((v i : ℝ) : ℂ)) ^ 2)
                  (2 * (((p i - y i : ℝ) : ℂ) + z * ((v i : ℝ) : ℂ)) * ((v i : ℝ) : ℂ)) z := by
              intro i _
              have hl : HasDerivAt (fun w : ℂ => ((p i - y i : ℝ) : ℂ) + w * ((v i : ℝ) : ℂ))
                  ((v i : ℝ) : ℂ) z := by
                convert (((hasDerivAt_id z).mul_const ((v i : ℝ) : ℂ)).const_add
                  ((p i - y i : ℝ) : ℂ)) using 1
                · funext w; simp only [id_eq]
                · ring
              convert hl.pow 2 using 1
              simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
            simpa using HasDerivAt.fun_sum hterm
          have hcpow := (Complex.hasStrictDerivAt_cpow_const (c := (α : ℂ))
            (hQ_slit z hz y hyB)).hasDerivAt.comp z hQ_d
          exact hcpow.const_mul (u y)
        · have hzero_G : (G · y) = fun _ => 0 := by
            funext w; dsimp only [G]; rw [hy hyB, zero_mul]
          have hzero_G' : G' z y = 0 := by dsimp only [G']; rw [hy hyB, zero_mul]
          rw [hzero_G, hzero_G']; exact hasDerivAt_const z (0 : ℂ))
    exact hdiff.2.differentiableAt.differentiableWithinAt
  -- Relate F(t) to fracLaplacianExt d s u ((1 - t) • p + t • q) for real t ∈ [0, 1]!
  have hF_real : ∀ t ∈ Icc (0 : ℝ) 1,
      fracLaplacianExt d s u ((1 - t) • p + t • q) =
        -((fractionalLaplacianConst d s : ℝ) : ℂ) * F (t : ℂ) := fun t ht => by
    unfold fracLaplacianExt
    dsimp only [F]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hcompl] with y hy
    by_cases hyB : y ∈ closedBall (0 : Rd d) R
    · have hQ_t : Q y (t : ℂ) = ((‖((1 - t) • p + t • q) - y‖ ^ 2 : ℝ) : ℂ) := by
        have hpt : (1 - t) • p + t • q = p + t • v := by dsimp only [v]; module
        rw [hpt, EuclideanSpace.norm_sq_eq]
        dsimp only [Q]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        push_cast; ring
      have hdist_pos : 0 < ‖((1 - t) • p + t • q) - y‖ := by
        rw [mem_closedBall, dist_zero_right] at hyB
        linarith [hseg t ht, norm_sub_norm_le ((1 - t) • p + t • q) y]
      rw [hQ_t, ← Complex.ofReal_cpow (sq_nonneg _) α]
      have hrpow : (‖((1 - t) • p + t • q) - y‖ ^ 2) ^ α =
          (‖((1 - t) • p + t • q) - y‖ ^ ((d : ℝ) + 2 * s))⁻¹ := by
        rw [← Real.rpow_natCast ‖((1 - t) • p + t • q) - y‖ 2,
          ← Real.rpow_mul hdist_pos.le, ← Real.rpow_neg hdist_pos.le]
        congr 1; dsimp only [α]; push_cast; ring
      rw [hrpow, Complex.ofReal_inv, div_eq_mul_inv]
    · rw [hy hyB, zero_div, zero_mul]
  -- F vanishes on (0, min 1 (δ / M)), hence frequently in 𝓝[≠] 0!
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 := by
    rw [Filter.frequently_iff]
    intro S hS
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hS
    set t : ℝ := min (r / 2) (min 1 (δ / M) / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_le1 : t ≤ 1 := by
      calc t ≤ min 1 (δ / M) / 2 := min_le_right _ _
        _ ≤ 1 / 2 := by linarith [min_le_left (1 : ℝ) (δ / M)]
        _ ≤ 1 := by norm_num
    have ht_lt_dM : t < δ / M := by
      calc t ≤ min 1 (δ / M) / 2 := min_le_right _ _
        _ ≤ (δ / M) / 2 := by linarith [min_le_right (1 : ℝ) (δ / M)]
        _ < δ / M := by linarith [div_pos hδ hM]
    have ht_in : (t : ℂ) ∈ S := hball ⟨by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]; linarith [min_le_left (r / 2) (min 1 (δ / M) / 2)],
      Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩
    refine ⟨(t : ℂ), ht_in, ?_⟩
    have hmem : (1 - t) • p + t • q ∈ ball p δ := by
      rw [mem_ball, dist_eq_norm]
      have heq : ((1 - t) • p + t • q) - p = t • v := by dsimp only [v]; module
      rw [heq, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖v‖ < (δ / M) * M :=
            mul_lt_mul' ht_lt_dM.le (by dsimp only [M]; linarith) (norm_nonneg v)
              (by positivity)
        _ = δ := div_mul_cancel₀ δ hM.ne'
    have hz := hzero _ hmem
    rw [hF_real t ⟨ht_pos.le, ht_le1⟩] at hz
    have hc_ne : -((fractionalLaplacianConst d s : ℝ) : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (fractionalLaplacianConst_pos d hs0 hs1).ne')
    exact (mul_eq_zero.mp hz).resolve_left hc_ne
  have h0_mem : (0 : ℂ) ∈ U := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith
  have h1_mem : (1 : ℂ) ∈ U := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Complex.one_re, Complex.one_im] <;> linarith
  have hF1 : F 1 = 0 :=
    (hF_diff.analyticOnNhd hU_open).eqOn_zero_of_preconnected_of_frequently_eq_zero
      hU_conn h0_mem hfreq h1_mem
  have hq := hF_real 1 ⟨by norm_num, le_rfl⟩
  simp only [sub_self, zero_smul, one_smul, zero_add, Complex.ofReal_one] at hq
  rw [hq, hF1, mul_zero]

/-- Dimension `d = 1` exterior propagation across `∞` via holomorphic disk
`w ↦ ∫ u(y) (1 - w σ y₀)^{-(1+2s)} dy` on `ball 0 (1 / (R + 1))`. -/
private lemma ext_integral_zero_on_ball_dim1 {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hR : 0 ≤ R) {u : Rd 1 → ℂ} (hu_int : Integrable u volume)
    (hu_supp : u =ᵐ[volume.restrict (closedBall (0 : Rd 1) R)ᶜ] 0)
    {a : Rd 1} {ε : ℝ} (hε : 0 < ε) (ha : R + ε ≤ ‖a‖)
    (hzero : ∀ x ∈ ball a ε, fracLaplacianExt 1 s u x = 0) :
    ∀ x : Rd 1, R < ‖x‖ → fracLaplacianExt 1 s u x = 0 := by
  have hnorm1 : ∀ v : Rd 1, ‖v‖ = |v 0| := fun v => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  have hcompl : ∀ᵐ y : Rd 1 ∂volume, y ∈ (closedBall (0 : Rd 1) R)ᶜ → u y = 0 :=
    (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mp hu_supp
  set σ : ℝ := if 0 < a 0 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσa : σ * a 0 = ‖a‖ := by
    rw [hnorm1]; dsimp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · push Not at h; rw [neg_one_mul, abs_of_nonpos h]
  have hhalf1 : ∀ x : Rd 1, R < σ * x 0 → fracLaplacianExt 1 s u x = 0 := fun x hx => by
    set ρ := min (σ * a 0) (σ * x 0)
    have hρ : R < ρ := lt_min (by linarith) hx
    refine ext_integral_propagate_segment 1 hs0 hs1 hR hu_int hu_supp hρ ?_ hε hzero
    intro t ⟨ht0, ht1⟩
    rw [hnorm1]
    have hlin : σ * (((1 - t) • a + t • x) 0) = (1 - t) * (σ * a 0) + t * (σ * x 0) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hlb : ρ ≤ σ * (((1 - t) • a + t • x) 0) := by
      rw [hlin]
      have h1 : (1 - t) * ρ ≤ (1 - t) * (σ * a 0) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      have h2 : t * ρ ≤ t * (σ * x 0) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      linarith
    calc ρ ≤ σ * (((1 - t) • a + t • x) 0) := hlb
      _ ≤ |σ * (((1 - t) • a + t • x) 0)| := le_abs_self _
      _ = |((1 - t) • a + t • x) 0| := by rw [abs_mul, hσ_abs, one_mul]
  set r₀ : ℝ := 1 / (R + 1)
  have hr₀ : 0 < r₀ := by positivity
  let D : Set ℂ := ball (0 : ℂ) r₀
  set β : ℝ := -(1 + 2 * s)
  have hβ_neg : β < 0 := by dsimp only [β]; linarith
  let L : Rd 1 → ℂ → ℂ := fun y w => 1 - w * ((σ * y 0 : ℝ) : ℂ)
  have hL_re_lb : ∀ w ∈ D, ∀ y ∈ closedBall (0 : Rd 1) R, r₀ ≤ (L y w).re :=
    fun w hw y hy => by
      rw [mem_closedBall, dist_zero_right, hnorm1] at hy
      rw [mem_ball, dist_zero_right] at hw
      dsimp only [L]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      have habs : |w.re * (σ * y 0)| ≤ r₀ * R := by
        rw [abs_mul, abs_mul, hσ_abs, one_mul]
        exact mul_le_mul ((Complex.abs_re_le_norm w).trans hw.le) hy (abs_nonneg _) hr₀.le
      have h1 : w.re * (σ * y 0) ≤ r₀ * R := (le_abs_self _).trans habs
      have h2 : 1 - r₀ * R = r₀ := by
        dsimp only [r₀]; field_simp [show R + 1 ≠ 0 by linarith]; ring
      linarith
  have hL_slit : ∀ w ∈ D, ∀ y ∈ closedBall (0 : Rd 1) R, L y w ∈ Complex.slitPlane :=
    fun w hw y hy =>
      Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le hr₀ (hL_re_lb w hw y hy)))
  have hL_norm_lb : ∀ w ∈ D, ∀ y ∈ closedBall (0 : Rd 1) R, r₀ ≤ ‖L y w‖ :=
    fun w hw y hy => (hL_re_lb w hw y hy).trans (Complex.re_le_norm _)
  let H : ℂ → ℂ := fun w => ∫ y : Rd 1, u y * (L y w) ^ (β : ℂ)
  let H_ig : ℂ → Rd 1 → ℂ := fun w y => u y * (L y w) ^ (β : ℂ)
  let H_ig' : ℂ → Rd 1 → ℂ := fun w y =>
    u y * ((β : ℂ) * (L y w) ^ ((β : ℂ) - 1) * (-((σ * y 0 : ℝ) : ℂ)))
  have hL_cont : ∀ w : ℂ, Continuous (fun y : Rd 1 => L y w) := fun w => by
    dsimp only [L]; fun_prop
  have hH_diff : DifferentiableOn ℂ H D := by
    intro w₀ hw₀
    set C_H : ℝ := |β| * r₀ ^ (β - 1) * R
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := H_ig) (F' := H_ig') (bound := fun y => C_H * ‖u y‖)
      (isOpen_ball.mem_nhds hw₀)
      (Eventually.of_forall fun w => hu_int.aestronglyMeasurable.mul
        ((complex_measurable_cpow_const (β : ℂ)).comp
          (hL_cont w).measurable).aestronglyMeasurable)
      (by
        refine (hu_int.norm.const_mul (r₀ ^ β)).mono' (hu_int.aestronglyMeasurable.mul
          ((complex_measurable_cpow_const (β : ℂ)).comp
            (hL_cont w₀).measurable).aestronglyMeasurable) ?_
        filter_upwards [hcompl] with y hy
        by_cases hyB : y ∈ closedBall (0 : Rd 1) R
        · dsimp only [H_ig]; rw [norm_mul, Complex.norm_cpow_real, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hr₀ (hL_norm_lb w₀ hw₀ y hyB) hβ_neg.le) (norm_nonneg _)
        · dsimp only [H_ig]; rw [hy hyB, zero_mul, norm_zero]; positivity)
      (hu_int.aestronglyMeasurable.mul
        ((continuous_const.aestronglyMeasurable.mul
          ((complex_measurable_cpow_const ((β : ℂ) - 1)).comp
            (hL_cont w₀).measurable).aestronglyMeasurable).mul
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).neg).aestronglyMeasurable))
      (by
        filter_upwards [hcompl] with y hy w hw
        by_cases hyB : y ∈ closedBall (0 : Rd 1) R
        · have hyB_abs : |y 0| ≤ R := by
            simpa only [mem_closedBall, dist_zero_right, hnorm1] using hyB
          have hβ1 : (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) := by push_cast; ring
          dsimp only [H_ig', C_H]
          rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, hβ1, Complex.norm_cpow_real, abs_mul, hσ_abs,
            one_mul, mul_comm ‖u y‖]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hp : ‖L y w‖ ^ (β - 1) ≤ r₀ ^ (β - 1) :=
            Real.rpow_le_rpow_of_nonpos hr₀ (hL_norm_lb w hw y hyB) (by linarith)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hp (abs_nonneg _)) hyB_abs
            (abs_nonneg _) (by positivity)
        · dsimp only [H_ig']; rw [hy hyB, zero_mul, norm_zero, mul_zero])
      (hu_int.norm.const_mul C_H)
      (by
        filter_upwards [hcompl] with y hy w hw
        by_cases hyB : y ∈ closedBall (0 : Rd 1) R
        · have hl : HasDerivAt (L y) (-((σ * y 0 : ℝ) : ℂ)) w := by
            dsimp only [L]
            convert (hasDerivAt_const w (1 : ℂ)).sub
              ((hasDerivAt_id w).mul_const ((σ * y 0 : ℝ) : ℂ)) using 1
            · funext t; simp only [Pi.sub_apply, id_eq]
            · ring
          exact ((Complex.hasStrictDerivAt_cpow_const
            (hL_slit w hw y hyB)).hasDerivAt.comp w hl).const_mul (u y)
        · have h0 : (H_ig · y) = fun _ => 0 := by
            funext w; dsimp only [H_ig]; rw [hy hyB, zero_mul]
          have h0' : H_ig' w y = 0 := by dsimp only [H_ig']; rw [hy hyB, zero_mul]
          rw [h0, h0']; exact hasDerivAt_const w (0 : ℂ))
    exact hdiff.2.differentiableAt.differentiableWithinAt
  have hH_real : ∀ w : ℝ, w ≠ 0 → |w| < r₀ →
      fracLaplacianExt 1 s u ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => σ / w)) =
        -((fractionalLaplacianConst 1 s : ℝ) : ℂ) * (((|w| ^ (1 + 2 * s) : ℝ) : ℂ)) *
          H (w : ℂ) := fun w hw0 hwr => by
    set xw : Rd 1 := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => σ / w)
    unfold fracLaplacianExt
    dsimp only [H]
    rw [mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hcompl] with y hy
    by_cases hyB : y ∈ closedBall (0 : Rd 1) R
    · rw [mem_closedBall, dist_zero_right, hnorm1] at hyB
      have hpos : 0 < 1 - w * (σ * y 0) := by
        have habs : |w * (σ * y 0)| < 1 := by
          rw [abs_mul, abs_mul, hσ_abs, one_mul]
          calc |w| * |y 0| ≤ |w| * R := mul_le_mul_of_nonneg_left hyB (abs_nonneg _)
            _ < r₀ * (R + 1) := by
                have h1 : |w| * R ≤ |w| * (R + 1) := by nlinarith [abs_nonneg w]
                have h2 : |w| * (R + 1) < r₀ * (R + 1) :=
                  mul_lt_mul_of_pos_right hwr (by linarith)
                linarith
            _ = 1 := by dsimp only [r₀]; field_simp [show R + 1 ≠ 0 by linarith]
        linarith [le_abs_self (w * (σ * y 0)), habs]
      have hdist : ‖xw - y‖ = (1 - w * (σ * y 0)) / |w| := by
        rw [hnorm1]
        have hcoord : (xw - y) 0 = (σ / w) * (1 - w * (σ * y 0)) := by
          simp only [PiLp.sub_apply, xw, WithLp.equiv_symm_apply]
          calc σ / w - y 0 = σ / w - σ ^ 2 * y 0 := by rw [hσ_sq, one_mul]
            _ = (σ / w) * (1 - w * (σ * y 0)) := by field_simp [hw0]
        rw [hcoord, abs_mul, abs_div, hσ_abs, abs_of_pos hpos, one_div, mul_comm, div_eq_mul_inv]
      have hL_eq : L y (w : ℂ) = ((1 - w * (σ * y 0) : ℝ) : ℂ) := by
        dsimp only [L]; norm_cast
      rw [hL_eq, ← Complex.ofReal_cpow hpos.le β, hdist]
      have heq_r : (|w| ^ (1 + 2 * s)) * ((1 - w * (σ * y 0)) ^ β) =
          (((1 - w * (σ * y 0)) / |w|) ^ ((1 : ℝ) + 2 * s))⁻¹ := by
        rw [Real.div_rpow hpos.le (abs_nonneg w), inv_div, div_eq_mul_inv,
          ← Real.rpow_neg hpos.le]
      have h1cast : ((1 : ℕ) : ℝ) = 1 := by norm_num
      rw [h1cast, div_eq_mul_inv, ← Complex.ofReal_inv, ← heq_r, Complex.ofReal_mul]
      ring
    · rw [hy hyB, zero_div, zero_mul, mul_zero]
  have hH_zero : ∀ w ∈ D, H w = 0 := by
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), H w = 0 := by
      rw [Filter.frequently_iff]
      intro S hS
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hS
      set w : ℝ := min (r / 2) (r₀ / 2)
      have hw_pos : 0 < w := lt_min (by positivity) (by positivity)
      have hwr : |w| < r₀ := by
        rw [abs_of_pos hw_pos]; dsimp only [w]; linarith [min_le_right (r / 2) (r₀ / 2)]
      have hw_in : (w : ℂ) ∈ S := hball ⟨by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
        dsimp only [w]; linarith [min_le_left (r / 2) (r₀ / 2)],
        Complex.ofReal_ne_zero.mpr hw_pos.ne'⟩
      refine ⟨(w : ℂ), hw_in, ?_⟩
      set xw : Rd 1 := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => σ / w)
      have hσxw : R < σ * xw 0 := by
        have hcoord : σ * xw 0 = 1 / w := by
          simp only [xw, WithLp.equiv_symm_apply]
          rw [mul_div_assoc', ← sq, hσ_sq]
        rw [hcoord, lt_div_iff₀ hw_pos]
        have hw_lt : w < r₀ := by dsimp only [w]; linarith [min_le_right (r / 2) (r₀ / 2)]
        have h1 : R * w < R * r₀ + r₀ := by nlinarith
        have h2 : R * r₀ + r₀ = 1 := by
          dsimp only [r₀]; field_simp [show R + 1 ≠ 0 by linarith]
        linarith
      have hz := hhalf1 xw hσxw
      rw [hH_real w hw_pos.ne' hwr] at hz
      have hpref_ne : -((fractionalLaplacianConst 1 s : ℝ) : ℂ) *
          (((|w| ^ (1 + 2 * s) : ℝ) : ℂ)) ≠ 0 := by
        refine mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
          (fractionalLaplacianConst_pos 1 hs0 hs1).ne')) ?_
        exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hw_pos.ne') _).ne'
      exact (mul_eq_zero.mp hz).resolve_left hpref_ne
    exact (hH_diff.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) r₀).isPreconnected (mem_ball_self hr₀) hfreq
  set b : Rd 1 := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => -σ * (2 * (R + 2)))
  have hb_zero : ∀ x ∈ ball b 1, fracLaplacianExt 1 s u x = 0 := fun x hx => by
    rw [mem_ball, dist_eq_norm, hnorm1] at hx
    have hσx : σ * x 0 < -(R + 1) := by
      have hdiff : |(x - b) 0| < 1 := hx
      have hcoord : σ * x 0 - (-2 * (R + 2)) = σ * (x - b) 0 := by
        simp only [PiLp.sub_apply, b, WithLp.equiv_symm_apply]
        have h1 : σ * σ = 1 := by linear_combination hσ_sq
        linear_combination -(2 * (R + 2)) * h1
      have habs : |σ * x 0 - (-2 * (R + 2))| < 1 := by
        rw [hcoord, abs_mul, hσ_abs, one_mul]; exact hdiff
      linarith [(abs_lt.mp habs).2]
    set w : ℝ := 1 / (σ * x 0)
    have hw_neg : w < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
    have hwr : |w| < r₀ := by
      dsimp only [w, r₀]
      rw [abs_div, abs_one, abs_of_neg (by linarith : σ * x 0 < 0)]
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have hx_eq : x = (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => σ / w) := by
      ext i; fin_cases i
      simp only [WithLp.equiv_symm_apply, w, one_div, div_inv_eq_mul]
      rw [← mul_assoc, ← sq, hσ_sq, one_mul]; rfl
    rw [hx_eq, hH_real w hw_neg.ne hwr]
    have hwD : (w : ℂ) ∈ D := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hwr
    rw [hH_zero (w : ℂ) hwD, mul_zero]
  intro x hx
  rw [hnorm1] at hx
  by_cases hpos : 0 < σ * x 0
  · refine hhalf1 x ?_
    have habs : |σ * x 0| = |x 0| := by rw [abs_mul, hσ_abs, one_mul]
    rwa [← abs_of_pos hpos, habs]
  · push Not at hpos
    have hneg_gt : R < (-σ) * x 0 := by
      have habs : |σ * x 0| = |x 0| := by rw [abs_mul, hσ_abs, one_mul]
      have h1 : |σ * x 0| = -(σ * x 0) := abs_of_nonpos hpos
      linarith
    have hb_gt : R < (-σ) * b 0 := by
      have h1 : (-σ) * b 0 = 2 * (R + 2) := by
        simp only [b, WithLp.equiv_symm_apply]
        linear_combination (2 * (R + 2)) * hσ_sq
      linarith
    set ρ := min ((-σ) * b 0) ((-σ) * x 0)
    have hρ : R < ρ := lt_min hb_gt hneg_gt
    refine ext_integral_propagate_segment 1 hs0 hs1 hR hu_int hu_supp hρ ?_ one_pos hb_zero
    intro t ⟨ht0, ht1⟩
    rw [hnorm1]
    have hlin : (-σ) * (((1 - t) • b + t • x) 0) =
        (1 - t) * ((-σ) * b 0) + t * ((-σ) * x 0) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hlb : ρ ≤ (-σ) * (((1 - t) • b + t • x) 0) := by
      rw [hlin]
      have h1 : (1 - t) * ρ ≤ (1 - t) * ((-σ) * b 0) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      have h2 : t * ρ ≤ t * ((-σ) * x 0) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      linarith
    calc ρ ≤ (-σ) * (((1 - t) • b + t • x) 0) := hlb
      _ ≤ |(-σ) * (((1 - t) • b + t • x) 0)| := le_abs_self _
      _ = |((1 - t) • b + t • x) 0| := by rw [abs_mul, abs_neg, hσ_abs, one_mul]

/-- Dimension `d ≥ 2` exterior propagation via an orthogonal midpoint `m = M • w`
(`w ⊥ a`, `0 ≤ ⟪x, w⟫_ℝ`). -/
private lemma ext_integral_zero_on_ball_dim_ge2 (d : ℕ) (hd2 : 2 ≤ d)
    {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 ≤ R) {u : Rd d → ℂ}
    (hu_int : Integrable u volume)
    (hu_supp : u =ᵐ[volume.restrict (closedBall (0 : Rd d) R)ᶜ] 0)
    {a : Rd d} {ε : ℝ} (hε : 0 < ε) (ha : R + ε ≤ ‖a‖)
    (hzero : ∀ x ∈ ball a ε, fracLaplacianExt d s u x = 0) :
    ∀ x : Rd d, R < ‖x‖ → fracLaplacianExt d s u x = 0 := by
  intro x hx
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let e0 : Rd d := (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => if i = i0 then 1 else 0)
  let e1 : Rd d := (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => if i = i1 then 1 else 0)
  have hinner_e : ∀ (z : Rd d) (k : Fin d),
      ⟪z, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => if i = k then 1 else 0)⟫_ℝ = z k :=
    fun z k => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, WithLp.equiv_symm_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hnorm_e0 : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin d, ‖e0 i‖ ^ 2 = 1 := by
      have hterm : ∀ i : Fin d, ‖e0 i‖ ^ 2 = if i = i0 then 1 else 0 := fun i => by
        dsimp only [e0]; rw [WithLp.equiv_symm_apply]
        by_cases h : i = i0 <;> simp [h]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, Real.sqrt_one]
  -- Construct unit w ⊥ a with 0 ≤ ⟨x, w⟩!
  have hex_w : ∃ w : Rd d, ‖w‖ = 1 ∧ ⟪a, w⟫_ℝ = 0 ∧ 0 ≤ ⟪x, w⟫_ℝ := by
    have hex_w0 : ∃ w₀ : Rd d, w₀ ≠ 0 ∧ ⟪a, w₀⟫_ℝ = 0 := by
      by_cases ha0 : a i0 = 0
      · refine ⟨e0, ?_, ?_⟩
        · intro h0; rw [h0, norm_zero] at hnorm_e0; norm_num at hnorm_e0
        · rw [hinner_e a i0, ha0]
      · refine ⟨(-(a i1)) • e0 + (a i0) • e1, ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun v : Rd d => v i1) h0
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
            e0, e1, WithLp.equiv_symm_apply, ite_eq_right_iff.mpr fun h => absurd h hi01.symm,
            ↓reduceIte, mul_zero, zero_add, mul_one] at h1
          exact ha0 h1
        · rw [inner_add_right, inner_smul_right, inner_smul_right,
            hinner_e a i0, hinner_e a i1]; ring
    obtain ⟨w₀, hw₀_ne, hw₀_orth⟩ := hex_w0
    have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    let w₁ : Rd d := ‖w₀‖⁻¹ • w₀
    have hw₁_norm : ‖w₁‖ = 1 := by
      dsimp only [w₁]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw₀_pos.le), inv_mul_cancel₀ hw₀_pos.ne']
    have hw₁_orth : ⟪a, w₁⟫_ℝ = 0 := by
      dsimp only [w₁]; rw [inner_smul_right, hw₀_orth, mul_zero]
    by_cases hxw : 0 ≤ ⟪x, w₁⟫_ℝ
    · exact ⟨w₁, hw₁_norm, hw₁_orth, hxw⟩
    · refine ⟨-w₁, by rw [norm_neg, hw₁_norm], by rw [inner_neg_right, hw₁_orth, neg_zero], ?_⟩
      rw [inner_neg_right]; linarith
  obtain ⟨w, hw_norm, haw, hxw⟩ := hex_w
  let ρ₀ : ℝ := min ‖a‖ ‖x‖
  have hρ₀ : R < ρ₀ := lt_min (by linarith) hx
  let ρ₁ : ℝ := (R + ρ₀) / 2
  have hR_lt_ρ₁ : R < ρ₁ := by dsimp only [ρ₁]; linarith
  have hρ₁_lt_ρ₀ : ρ₁ < ρ₀ := by dsimp only [ρ₁]; linarith
  have hρ₁_pos : 0 < ρ₁ := lt_of_le_of_lt hR hR_lt_ρ₁
  have hρdiff_pos : 0 < ρ₀ - ρ₁ := sub_pos.mpr hρ₁_lt_ρ₀
  let M : ℝ := 1 + (R + 1) + ρ₁ * (‖a‖ + ‖x‖ + 1) / (ρ₀ - ρ₁)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let m : Rd d := M • w
  -- Key elementary norm bound: segment [p, m] stays at distance ≥ ρ₁!
  have hseg_orth : ∀ p : Rd d, ρ₀ ≤ ‖p‖ → 0 ≤ ⟪p, w⟫_ℝ → ‖p‖ ≤ ‖a‖ + ‖x‖ + 1 →
      ∀ t ∈ Icc (0 : ℝ) 1, ρ₁ ≤ ‖(1 - t) • p + t • m‖ := fun p hp hpw hp_ub t ⟨ht0, ht1⟩ => by
    have hnorm_sq : ‖(1 - t) • p + t • m‖ ^ 2 =
        (1 - t) ^ 2 * ‖p‖ ^ 2 + 2 * (1 - t) * t * M * ⟪p, w⟫_ℝ + t ^ 2 * M ^ 2 := by
      dsimp only [m]
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg ht0, Real.norm_of_nonneg hM_pos.le, hw_norm, mul_one,
        inner_smul_left, inner_smul_right, inner_smul_right, RCLike.conj_to_real]
      ring
    have hcross : 0 ≤ 2 * (1 - t) * t * M * ⟪p, w⟫_ℝ := by
      have h1 : 0 ≤ 1 - t := by linarith
      positivity
    have hdiff_lb : (ρ₀ - ρ₁) ^ 2 ≤ ‖p‖ ^ 2 - ρ₁ ^ 2 := by
      have h1 : ρ₀ - ρ₁ ≤ ‖p‖ - ρ₁ := by linarith
      have h2 : ρ₀ - ρ₁ ≤ ‖p‖ + ρ₁ := by linarith
      have h3 : (ρ₀ - ρ₁) * (ρ₀ - ρ₁) ≤ (‖p‖ - ρ₁) * (‖p‖ + ρ₁) :=
        mul_le_mul h1 h2 hρdiff_pos.le (by linarith)
      linarith
    have hM_lb : ρ₁ * ‖p‖ ≤ M * (ρ₀ - ρ₁) := by
      have h1 : ρ₁ * ‖p‖ / (ρ₀ - ρ₁) ≤ ρ₁ * (‖a‖ + ‖x‖ + 1) / (ρ₀ - ρ₁) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp_ub hρ₁_pos.le) hρdiff_pos.le
      have h2 : ρ₁ * ‖p‖ / (ρ₀ - ρ₁) ≤ M := by dsimp only [M]; linarith
      exact (div_le_iff₀ hρdiff_pos).mp h2
    have hM_sq : ρ₁ ^ 2 * ‖p‖ ^ 2 ≤ M ^ 2 * (‖p‖ ^ 2 - ρ₁ ^ 2) := by
      have h1 : (ρ₁ * ‖p‖) ^ 2 ≤ (M * (ρ₀ - ρ₁)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hρ₁_pos.le (norm_nonneg p)) hM_lb 2
      have h2 : M ^ 2 * (ρ₀ - ρ₁) ^ 2 ≤ M ^ 2 * (‖p‖ ^ 2 - ρ₁ ^ 2) :=
        mul_le_mul_of_nonneg_left hdiff_lb (sq_nonneg M)
      calc ρ₁ ^ 2 * ‖p‖ ^ 2 = (ρ₁ * ‖p‖) ^ 2 := by ring
        _ ≤ (M * (ρ₀ - ρ₁)) ^ 2 := h1
        _ = M ^ 2 * (ρ₀ - ρ₁) ^ 2 := by ring
        _ ≤ M ^ 2 * (‖p‖ ^ 2 - ρ₁ ^ 2) := h2
    have hkey : ρ₁ ^ 2 * (‖p‖ ^ 2 + M ^ 2) ≤ ‖p‖ ^ 2 * M ^ 2 := by linarith
    have hquad : ‖p‖ ^ 2 * M ^ 2 ≤
        (‖p‖ ^ 2 + M ^ 2) * ((1 - t) ^ 2 * ‖p‖ ^ 2 + t ^ 2 * M ^ 2) := by
      have hsq : 0 ≤ (t * (‖p‖ ^ 2 + M ^ 2) - ‖p‖ ^ 2) ^ 2 := sq_nonneg _
      linarith
    have hpm_pos : 0 < ‖p‖ ^ 2 + M ^ 2 := by positivity
    have hsum_ge : ρ₁ ^ 2 ≤ (1 - t) ^ 2 * ‖p‖ ^ 2 + t ^ 2 * M ^ 2 :=
      le_of_mul_le_mul_left (by linarith : (‖p‖ ^ 2 + M ^ 2) * ρ₁ ^ 2 ≤
        (‖p‖ ^ 2 + M ^ 2) * ((1 - t) ^ 2 * ‖p‖ ^ 2 + t ^ 2 * M ^ 2)) hpm_pos
    have hsq : ρ₁ ^ 2 ≤ ‖(1 - t) • p + t • m‖ ^ 2 := by linarith
    nlinarith [norm_nonneg ((1 - t) • p + t • m)]
  -- Step 1: Propagate from ball a ε to every q ∈ ball m δ_m!
  let δ_m : ℝ := (ρ₁ - R) / 2
  have hδ_m : 0 < δ_m := by dsimp only [δ_m]; linarith
  have hm_zero : ∀ q ∈ ball m δ_m, fracLaplacianExt d s u q = 0 := fun q hq => by
    rw [mem_ball, dist_eq_norm] at hq
    let ρ₂ : ℝ := (R + ρ₁) / 2
    have hρ₂ : R < ρ₂ := by dsimp only [ρ₂]; linarith
    refine ext_integral_propagate_segment d hs0 hs1 hR hu_int hu_supp hρ₂ ?_ hε hzero
    intro t ⟨ht0, ht1⟩
    have hbase := hseg_orth a (min_le_left _ _) haw.ge (by linarith [norm_nonneg x]) t ⟨ht0, ht1⟩
    have hpert : ‖t • (q - m)‖ ≤ δ_m := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      calc t * ‖q - m‖ ≤ 1 * δ_m := mul_le_mul ht1 hq.le (norm_nonneg _) zero_le_one
        _ = δ_m := one_mul _
    have heq : (1 - t) • a + t • q = ((1 - t) • a + t • m) + t • (q - m) := by module
    rw [heq]
    have htri := norm_sub_norm_le ((1 - t) • a + t • m) (-(t • (q - m)))
    rw [sub_neg_eq_add, norm_neg] at htri
    dsimp only [ρ₂, δ_m] at *; linarith
  -- Step 2: Propagate from ball m δ_m to x along segment [m, x]!
  refine ext_integral_propagate_segment d hs0 hs1 hR hu_int hu_supp hR_lt_ρ₁ ?_ hδ_m hm_zero
  intro t ⟨ht0, ht1⟩
  have hrev : (1 - t) • m + t • x = (1 - (1 - t)) • x + (1 - t) • m := by module
  rw [hrev]
  exact hseg_orth x (min_le_right _ _) hxw (by linarith [norm_nonneg a]) (1 - t)
    ⟨by linarith, by linarith⟩

/-- **Global Exterior Propagation (`∀ d ≥ 1`, `∀ 0 < s < 1`):**
if `u ∈ L¹(ℝᵈ)` vanishes a.e. outside `closedBall 0 R` and `fracLaplacianExt d s u = 0` on a ball
`ball a ε ⊆ (closedBall 0 R)ᶜ`, then `fracLaplacianExt d s u x = 0` for **EVERY** `x` with
`‖x‖ > R`. -/
theorem ext_integral_zero_on_ball_implies_zero_outside (d : ℕ) (hd : 1 ≤ d)
    {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 ≤ R) {u : Rd d → ℂ}
    (hu_int : Integrable u volume)
    (hu_supp : u =ᵐ[volume.restrict (closedBall (0 : Rd d) R)ᶜ] 0)
    {a : Rd d} {ε : ℝ} (hε : 0 < ε) (ha : R + ε ≤ ‖a‖)
    (hzero : ∀ x ∈ ball a ε, fracLaplacianExt d s u x = 0) :
    ∀ x : Rd d, R < ‖x‖ → fracLaplacianExt d s u x = 0 := by
  by_cases hd1 : d = 1
  · subst hd1
    exact ext_integral_zero_on_ball_dim1 hs0 hs1 hR hu_int hu_supp hε ha hzero
  · exact ext_integral_zero_on_ball_dim_ge2 d (by omega) hs0 hs1 hR hu_int hu_supp hε ha hzero

/-- Helper for `fractional_laplacian_ucp_L1`: if `u ∈ L¹` vanishes a.e. outside `closedBall 0 R`
with `fracLaplacianExt d s u = 0` outside `closedBall 0 R`, and `φ ∈ C_c(closedBall 0 δ)`, then
`fracLaplacianExt d s (u ⋆ φ) = 0` outside `closedBall 0 (R + δ)`. -/
private lemma ext_integral_conv_zero_outside (d : ℕ) {s R δ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u φ : Rd d → ℂ} (hu_int : Integrable u volume)
    (hu_supp : u =ᵐ[volume.restrict (closedBall (0 : Rd d) R)ᶜ] 0)
    (hφ_int : Integrable φ volume) (hφ_cont : Continuous φ)
    (hφ_tsupp : ∀ y ∉ closedBall (0 : Rd d) δ, φ y = 0)
    (hzero_all : ∀ x : Rd d, R < ‖x‖ → fracLaplacianExt d s u x = 0)
    (hw_supp_pt : ∀ y ∉ closedBall (0 : Rd d) (R + δ),
      MeasureTheory.convolution u φ (ContinuousLinearMap.mul ℝ ℂ) volume y = 0)
    {x : Rd d} (hx : x ∉ closedBall (0 : Rd d) (R + δ)) :
    fracLaplacianExt d s (MeasureTheory.convolution u φ (ContinuousLinearMap.mul ℝ ℂ) volume) x =
      0 := by
  let w : Rd d → ℂ := MeasureTheory.convolution u φ (ContinuousLinearMap.mul ℝ ℂ) volume
  have hcompl : ∀ᵐ y : Rd d ∂volume, y ∈ (closedBall (0 : Rd d) R)ᶜ → u y = 0 :=
    (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mp hu_supp
  rw [mem_closedBall, dist_zero_right, not_le] at hx
  set η : ℝ := ‖x‖ - (R + δ)
  have hη : 0 < η := sub_pos.mpr hx
  unfold fracLaplacianExt
  suffices hint0 : ∫ y' : Rd d, w y' / ((‖x - y'‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ) = 0 by
    change -((fractionalLaplacianConst d s : ℝ) : ℂ) * _ = 0
    rw [hint0, mul_zero]
  have hrest : ∫ y' : Rd d, w y' / ((‖x - y'‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ) =
      ∫ y' in closedBall (0 : Rd d) (R + δ),
        w y' / ((‖x - y'‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ) := by
    rw [← integral_indicator isClosed_closedBall.measurableSet]
    congr 1; funext y'
    by_cases hy' : y' ∈ closedBall (0 : Rd d) (R + δ)
    · rw [indicator_of_mem hy']
    · rw [indicator_of_notMem hy']; dsimp only [w]; rw [hw_supp_pt y' hy', zero_div]
  rw [hrest]
  have hw_flip : ∀ y' : Rd d, w y' = ∫ z : Rd d, u (y' - z) * φ z := fun y' => by
    dsimp only [w]
    rw [MeasureTheory.convolution_def]
    have hsub := integral_sub_left_eq_self (fun z : Rd d => u z * φ (y' - z)) volume y'
    simpa only [ContinuousLinearMap.mul_apply', sub_sub_cancel] using hsub.symm
  have hprod_int : Integrable (fun p : Rd d × Rd d =>
      u (p.1 - p.2) * φ p.2 / ((‖x - p.1‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ))
      ((volume.restrict (closedBall (0 : Rd d) (R + δ))).prod (volume : Measure (Rd d))) := by
    let e_shear : (Rd d × Rd d) ≃ᵐ (Rd d × Rd d) :=
      Homeomorph.toMeasurableEquiv
        { toFun := fun p : Rd d × Rd d => (p.1 + p.2, p.2)
          invFun := fun p : Rd d × Rd d => (p.1 - p.2, p.2)
          left_inv := fun p => by ext <;> simp
          right_inv := fun p => by ext <;> simp
          continuous_toFun := (continuous_fst.add continuous_snd).prodMk continuous_snd
          continuous_invFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd }
    have he_mp : MeasurePreserving e_shear (volume.prod volume) (volume.prod volume) :=
      measurePreserving_add_prod (volume : Measure (Rd d)) volume
    have hmp : MeasurePreserving (fun p : Rd d × Rd d => (p.1 - p.2, p.2))
        (volume.prod volume) (volume.prod volume) := he_mp.symm
    have hdom_all : Integrable (fun p : Rd d × Rd d =>
        η ^ (-((d : ℝ) + 2 * s)) * (‖u (p.1 - p.2)‖ * ‖φ p.2‖))
        (volume.prod volume) := by
      have h1 : Integrable (fun p : Rd d × Rd d => ‖u p.1‖ * ‖φ p.2‖) (volume.prod volume) :=
        hu_int.norm.mul_prod hφ_int.norm
      have hcomp : Integrable (fun p : Rd d × Rd d => ‖u (p.1 - p.2)‖ * ‖φ p.2‖)
          (volume.prod volume) :=
        (hmp.integrable_comp_emb e_shear.symm.measurableEmbedding).mpr h1
      exact hcomp.const_mul _
    have hmeas_le : (volume.restrict (closedBall (0 : Rd d) (R + δ))).prod
          (volume : Measure (Rd d)) ≤
        (volume : Measure (Rd d)).prod volume :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    refine (hdom_all.mono_measure hmeas_le).mono' ?_ ?_
    · have hm_u : AEStronglyMeasurable (fun p : Rd d × Rd d => u (p.1 - p.2))
          (volume.prod volume) :=
        hu_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp hmp.quasiMeasurePreserving)
      have hm1 : AEStronglyMeasurable (fun p : Rd d × Rd d => u (p.1 - p.2) * φ p.2)
          ((volume.restrict (closedBall (0 : Rd d) (R + δ))).prod (volume : Measure (Rd d))) :=
        (hm_u.mono_measure hmeas_le).mul (hφ_cont.aestronglyMeasurable.comp_snd)
      have hm2 : Measurable (fun p : Rd d × Rd d =>
          ((‖x - p.1‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((continuous_norm.comp
            (continuous_const.sub continuous_fst)).measurable.pow_const _)
      simp_rw [div_eq_mul_inv]
      exact hm1.mul hm2.inv.aestronglyMeasurable
    · have hae1 : ∀ᵐ p ∂((volume.restrict (closedBall (0 : Rd d) (R + δ))).prod
            (volume : Measure (Rd d))),
          p.1 ∈ closedBall (0 : Rd d) (R + δ) :=
        Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem isClosed_closedBall.measurableSet)
      filter_upwards [hae1] with p hp1
      rw [mem_closedBall, dist_zero_right] at hp1
      have hdist : η ≤ ‖x - p.1‖ := by
        dsimp only [η]; linarith [norm_sub_norm_le x p.1]
      rw [norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), div_eq_mul_inv,
        ← Real.rpow_neg (norm_nonneg _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg hη.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hη _)
        (Real.rpow_le_rpow hη.le hdist (by positivity))
  have hrewrite : ∫ y' in closedBall (0 : Rd d) (R + δ),
        w y' / ((‖x - y'‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ) =
      ∫ y' in closedBall (0 : Rd d) (R + δ), ∫ z : Rd d,
        u (y' - z) * φ z / ((‖x - y'‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun isClosed_closedBall.measurableSet fun y' _ => ?_
    rw [hw_flip y', ← integral_div]
  rw [hrewrite, MeasureTheory.integral_integral_swap
    (f := fun (y' z : Rd d) =>
      u (y' - z) * φ z / ((‖x - y'‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ)) hprod_int]
  have hinner0 : ∀ z : Rd d, ∫ y' in closedBall (0 : Rd d) (R + δ),
      u (y' - z) * φ z / ((‖x - y'‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ) = 0 := fun z => by
    by_cases hz : z ∈ closedBall (0 : Rd d) δ
    · rw [mem_closedBall, dist_zero_right] at hz
      have hfull : ∫ y' in closedBall (0 : Rd d) (R + δ),
            u (y' - z) * φ z / ((‖x - y'‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ) =
          φ z * ∫ y' : Rd d, u (y' - z) / ((‖x - y'‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ) := by
        rw [← integral_indicator isClosed_closedBall.measurableSet, ← integral_const_mul]
        refine integral_congr_ae ?_
        have hsub_ae :=
          (measurePreserving_sub_right (volume : Measure (Rd d)) z).quasiMeasurePreserving.ae
            hcompl
        filter_upwards [hsub_ae] with y' hy'
        by_cases hy'B : y' ∈ closedBall (0 : Rd d) (R + δ)
        · rw [indicator_of_mem hy'B]; ring
        · rw [mem_closedBall, dist_zero_right, not_le] at hy'B
          have hyz_out : y' - z ∈ (closedBall (0 : Rd d) R)ᶜ := by
            rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
            linarith [norm_sub_norm_le y' z]
          rw [indicator_of_notMem (by
            rw [mem_closedBall, dist_zero_right, not_le]; exact hy'B),
            hy' hyz_out, zero_div, mul_zero]
      rw [hfull]
      have hshift : ∫ y' : Rd d, u (y' - z) / ((‖x - y'‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ) =
          ∫ y : Rd d, u y / ((‖(x - z) - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ) := by
        have h1 := integral_sub_right_eq_self (μ := (volume : Measure (Rd d)))
          (fun y : Rd d => u y / ((‖(x - z) - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ)) z
        refine Eq.trans ?_ h1
        congr 1; funext y'
        have heq : (x - z) - (y' - z) = x - y' := by abel
        rw [heq]
      rw [hshift]
      have hxz_gt : R < ‖x - z‖ := by linarith [norm_sub_norm_le x z]
      have hz_ext := hzero_all (x - z) hxz_gt
      unfold fracLaplacianExt at hz_ext
      have hc_ne : -((fractionalLaplacianConst d s : ℝ) : ℂ) ≠ 0 :=
        neg_ne_zero.mpr
          (Complex.ofReal_ne_zero.mpr (fractionalLaplacianConst_pos d hs0 hs1).ne')
      rw [(mul_eq_zero.mp hz_ext).resolve_left hc_ne, mul_zero]
    · have h0 : φ z = 0 := hφ_tsupp z hz
      simp only [h0, mul_zero, zero_div, integral_zero]
  simp only [hinner0, integral_zero]

/-- **FULL UNRESTRICTED NONLOCAL UNIQUE CONTINUATION PRINCIPLE (`∀ d ≥ 1`, `∀ 0 < s < 1`,
ALL `u ∈ L¹(ℝᵈ)` supported a.e. in `closedBall 0 R`, ZERO smoothness or `H^s` restriction):**
if `u ∈ L¹(ℝᵈ)` vanishes a.e. outside `closedBall 0 R` and its exterior fractional Laplacian
`fracLaplacianExt d s u` vanishes on ANY nonempty ball `ball a ε ⊆ (closedBall 0 R)ᶜ`, then
`u = 0` almost everywhere on `ℝᵈ`! -/
theorem fractional_laplacian_ucp_L1 (d : ℕ) (hd : 1 ≤ d)
    {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 ≤ R) {u : Rd d → ℂ}
    (hu_int : Integrable u volume)
    (hu_supp : u =ᵐ[volume.restrict (closedBall (0 : Rd d) R)ᶜ] 0)
    {a : Rd d} {ε : ℝ} (hε : 0 < ε) (ha : R + ε ≤ ‖a‖)
    (hzero : ∀ x ∈ ball a ε, fracLaplacianExt d s u x = 0) :
    u =ᵐ[volume] 0 := by
  have hzero_all : ∀ x : Rd d, R < ‖x‖ → fracLaplacianExt d s u x = 0 :=
    ext_integral_zero_on_ball_implies_zero_outside d hd hs0 hs1 hR hu_int hu_supp hε ha hzero
  have hcompl : ∀ᵐ y : Rd d ∂volume, y ∈ (closedBall (0 : Rd d) R)ᶜ → u y = 0 :=
    (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mp hu_supp
  -- Step 1: Show 𝓕 u ξ₀ = 0 for EVERY ξ₀ : Rd d by mollifying u at scale δ = (4π(‖ξ₀‖ + 1))⁻¹!
  have hFu_zero : ∀ ξ₀ : Rd d, 𝓕 u ξ₀ = 0 := fun ξ₀ => by
    set δ : ℝ := (4 * π * (‖ξ₀‖ + 1))⁻¹
    have hδ_pos : 0 < δ := by positivity
    let b : ContDiffBump (0 : Rd d) :=
      { rIn := δ / 2
        rOut := δ
        rIn_pos := by positivity
        rIn_lt_rOut := by linarith }
    let φ : Rd d → ℂ := fun y => (b.normed volume y : ℂ)
    have hφ_supp : HasCompactSupport φ :=
      b.hasCompactSupport_normed.comp_left Complex.ofReal_zero
    have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
      Complex.ofRealCLM.contDiff.comp b.contDiff_normed
    let φ_S : 𝓢(Rd d, ℂ) := hφ_supp.toSchwartzMap hφ_smooth
    have hφ_tsupp : ∀ y : Rd d, y ∉ closedBall (0 : Rd d) δ → φ y = 0 := fun y hy => by
      dsimp only [φ]
      have hnot : y ∉ tsupport (b.normed volume) := by
        rw [b.tsupport_normed_eq]; exact hy
      rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero]
    let w : Rd d → ℂ := u ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ
    have hw_cont : Continuous w :=
      hφ_supp.continuous_convolution_right (ContinuousLinearMap.mul ℂ ℂ)
        hu_int.locallyIntegrable (Complex.continuous_ofReal.comp b.continuous_normed)
    have hw_int : Integrable w volume :=
      hu_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) φ_S.integrable
    have hw_supp_pt : ∀ x : Rd d, x ∉ closedBall (0 : Rd d) (R + δ) → w x = 0 := fun x hx => by
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      dsimp only [w]
      rw [MeasureTheory.convolution_def]
      have hae : (fun y : Rd d => u y * φ (x - y)) =ᵐ[volume] fun _ => 0 := by
        filter_upwards [hcompl] with y hy
        by_cases hyB : y ∈ closedBall (0 : Rd d) R
        · rw [mem_closedBall, dist_zero_right] at hyB
          have hxy : x - y ∉ closedBall (0 : Rd d) δ := by
            rw [mem_closedBall, dist_zero_right, not_le]
            linarith [norm_sub_norm_le x y]
          rw [hφ_tsupp (x - y) hxy, mul_zero]
        · rw [hy hyB, zero_mul]
      change ∫ y : Rd d, u y * φ (x - y) = 0
      rw [integral_congr_ae hae, integral_zero]
    have hFw_eq : ∀ ξ : Rd d, 𝓕 w ξ = 𝓕 u ξ * 𝓕 φ ξ :=
      Real.fourier_mul_convolution_eq hu_int φ_S.integrable
    have hFu_bd : ∀ ξ : Rd d, ‖𝓕 u ξ‖ ≤ ∫ y : Rd d, ‖u y‖ := fun ξ => by
      rw [Real.fourier_eq]
      calc ‖∫ y : Rd d, Real.fourierChar (-⟪y, ξ⟫_ℝ) • u y‖
          ≤ ∫ y : Rd d, ‖Real.fourierChar (-⟪y, ξ⟫_ℝ) • u y‖ := norm_integral_le_integral_norm _
        _ = ∫ y : Rd d, ‖u y‖ := by
            congr 1; funext y
            rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    set Cu : ℝ := ∫ y : Rd d, ‖u y‖
    have hCu_nn : 0 ≤ Cu := integral_nonneg fun _ => norm_nonneg _
    have hFw_cont : Continuous (𝓕 w) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hw_int
    have hFw_int : Integrable (𝓕 w) volume := by
      have hFφ_eq : ((𝓕 φ_S : 𝓢(Rd d, ℂ)) : Rd d → ℂ) = 𝓕 φ := SchwartzMap.fourier_coe φ_S
      have hFφ_int : Integrable (𝓕 φ) volume := by rw [← hFφ_eq]; exact (𝓕 φ_S).integrable
      refine (hFφ_int.norm.const_mul Cu).mono' hFw_cont.aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [hFw_eq ξ, norm_mul]
      exact mul_le_mul_of_nonneg_right (hFu_bd ξ) (norm_nonneg _)
    have hF2s_int : Integrable (fun ξ : Rd d => (2 * π * ‖ξ‖) ^ (2 * s) * ‖𝓕 w ξ‖) volume := by
      have hwt_bd : ∀ ξ : Rd d, (2 * π * ‖ξ‖) ^ (2 * s) ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := fun ξ => by
        by_cases h1 : 2 * π * ‖ξ‖ ≤ 1
        · calc (2 * π * ‖ξ‖) ^ (2 * s) ≤ 1 ^ (2 * s) :=
                Real.rpow_le_rpow (by positivity) h1 (by positivity)
            _ = 1 := Real.one_rpow _
            _ ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by
                linarith [show 0 ≤ (2 * π) ^ 2 * ‖ξ‖ ^ 2 by positivity]
        · push Not at h1
          calc (2 * π * ‖ξ‖) ^ (2 * s) ≤ (2 * π * ‖ξ‖) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
            _ = (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by rw [Real.rpow_two]; ring
            _ ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by linarith
      let hFφ_S : 𝓢(Rd d, ℂ) := 𝓕 φ_S
      have hFφ_eq : (hFφ_S : Rd d → ℂ) = 𝓕 φ := SchwartzMap.fourier_coe φ_S
      have hdom1 : Integrable (fun ξ : Rd d => (1 + ‖ξ‖) ^ (-((d : ℝ) + 3))) volume :=
        integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)
      obtain ⟨C0, hC0⟩ := hFφ_S.decay' 0 0
      obtain ⟨CN, hCN⟩ := hFφ_S.decay' (d + 5) 0
      set C_big : ℝ := max (max C0 CN) 0
      have hFφ_dec : ∀ ξ : Rd d,
          (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖𝓕 φ ξ‖ ≤
            (1 + (2 * π) ^ 2) * (2 ^ (d + 5) * C_big) * (1 + ‖ξ‖) ^ (-((d : ℝ) + 3)) := fun ξ => by
        have h0 : ‖𝓕 φ ξ‖ ≤ C_big := by
          rw [← hFφ_eq]
          have := hC0 ξ
          simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
          exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
        have hN : ‖ξ‖ ^ (d + 5) * ‖𝓕 φ ξ‖ ≤ C_big := by
          rw [← hFφ_eq]
          have := hCN ξ
          simp only [norm_iteratedFDeriv_zero] at this
          exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
        have hpow_le : (1 + ‖ξ‖) ^ (d + 5) * ‖𝓕 φ ξ‖ ≤ 2 ^ (d + 5) * C_big := by
          by_cases hξ1 : ‖ξ‖ ≤ 1
          · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) h0 (norm_nonneg _)
              (by positivity)
          · push Not at hξ1
            calc (1 + ‖ξ‖) ^ (d + 5) * ‖𝓕 φ ξ‖
                ≤ (2 * ‖ξ‖) ^ (d + 5) * ‖𝓕 φ ξ‖ :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
              _ = 2 ^ (d + 5) * (‖ξ‖ ^ (d + 5) * ‖𝓕 φ ξ‖) := by rw [mul_pow]; ring
              _ ≤ 2 ^ (d + 5) * C_big := mul_le_mul_of_nonneg_left hN (by positivity)
        have h1pos : (0 : ℝ) < 1 + ‖ξ‖ := by positivity
        have hpoly : 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 ≤ (1 + (2 * π) ^ 2) * (1 + ‖ξ‖) ^ 2 := by
          have hsq : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
          have h1le : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
          nlinarith [sq_nonneg (2 * π)]
        have hsplit : (1 + ‖ξ‖) ^ (2 : ℝ) * (1 + ‖ξ‖) ^ ((d : ℝ) + 3) =
            (1 + ‖ξ‖) ^ (d + 5) := by
          rw [← Real.rpow_add h1pos, ← Real.rpow_natCast]; congr 1; push_cast; ring
        have hinv : (1 + ‖ξ‖) ^ (-((d : ℝ) + 3)) = ((1 + ‖ξ‖) ^ ((d : ℝ) + 3))⁻¹ :=
          Real.rpow_neg h1pos.le _
        rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1pos _)]
        calc (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖𝓕 φ ξ‖ * (1 + ‖ξ‖) ^ ((d : ℝ) + 3)
            ≤ ((1 + (2 * π) ^ 2) * (1 + ‖ξ‖) ^ 2) * ‖𝓕 φ ξ‖ * (1 + ‖ξ‖) ^ ((d : ℝ) + 3) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly (norm_nonneg _))
                (Real.rpow_nonneg h1pos.le _)
          _ = (1 + (2 * π) ^ 2) *
                (((1 + ‖ξ‖) ^ (2 : ℝ) * (1 + ‖ξ‖) ^ ((d : ℝ) + 3)) * ‖𝓕 φ ξ‖) := by
              rw [Real.rpow_two]; ring
          _ = (1 + (2 * π) ^ 2) * ((1 + ‖ξ‖) ^ (d + 5) * ‖𝓕 φ ξ‖) := by rw [hsplit]
          _ ≤ (1 + (2 * π) ^ 2) * (2 ^ (d + 5) * C_big) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
      refine (hdom1.const_mul (Cu * ((1 + (2 * π) ^ 2) * (2 ^ (d + 5) * C_big)))).mono' ?_
        (Eventually.of_forall fun ξ => ?_)
      · exact (((measurable_const.mul continuous_norm.measurable).pow_const
          (2 * s)).aestronglyMeasurable).mul hFw_int.norm.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)),
          hFw_eq ξ, norm_mul]
        calc (2 * π * ‖ξ‖) ^ (2 * s) * (‖𝓕 u ξ‖ * ‖𝓕 φ ξ‖)
            ≤ (1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * (Cu * ‖𝓕 φ ξ‖) :=
              mul_le_mul (hwt_bd ξ) (mul_le_mul_of_nonneg_right (hFu_bd ξ) (norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
          _ = Cu * ((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) * ‖𝓕 φ ξ‖) := by ring
          _ ≤ Cu * ((1 + (2 * π) ^ 2) * (2 ^ (d + 5) * C_big) * (1 + ‖ξ‖) ^ (-((d : ℝ) + 3))) :=
              mul_le_mul_of_nonneg_left (hFφ_dec ξ) hCu_nn
          _ = Cu * ((1 + (2 * π) ^ 2) * (2 ^ (d + 5) * C_big)) *
                (1 + ‖ξ‖) ^ (-((d : ℝ) + 3)) := by ring
    -- Step 1b: For every x ∉ closedBall 0 (R + δ), fracLaplacianExt d s w x = 0 via Fubini!
    have hw_ext_zero : ∀ x : Rd d, x ∉ closedBall (0 : Rd d) (R + δ) →
        fracLaplacianExt d s w x = 0 := fun x hx =>
      ext_integral_conv_zero_outside d hs0 hs1 hu_int hu_supp φ_S.integrable φ_S.continuous
        hφ_tsupp hzero_all hw_supp_pt hx
    -- Step 1c: v := fracLaplacian s w is continuous and supported in closedBall 0 (R + δ)!
    let v : Rd d → ℂ := fracLaplacian s w
    have hv_zero_out : ∀ x : Rd d, x ∉ closedBall (0 : Rd d) (R + δ) → v x = 0 := fun x hx => by
      dsimp only [v]
      rw [fracLaplacian_eq_ext_integral_off_support d hs0 hs1
        (isCompact_closedBall (0 : Rd d) (R + δ)) hw_cont hw_supp_pt hFw_int hF2s_int hx]
      exact hw_ext_zero x hx
    have hG_int : Integrable (fun ξ : Rd d =>
        (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * 𝓕 w ξ) volume := by
      refine hF2s_int.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · exact ((Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul continuous_norm.measurable).pow_const
            (2 * s))).aestronglyMeasurable).mul hFw_int.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hv_cont : Continuous v := by
      dsimp only [v, fracLaplacian]
      exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂.neg hG_int
    have hv_int : Integrable v volume :=
      hv_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Rd d) (R + δ))
          fun x hx => by by_contra hnot; exact hx (hv_zero_out x hnot))
    have hFv_eq : ∀ ξ : Rd d, 𝓕 v ξ = (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * 𝓕 w ξ := by
      let G : Rd d → ℂ := fun ξ => (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * 𝓕 w ξ
      have hG_cont : Continuous G :=
        (Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_norm).rpow_const fun _ => Or.inr (by positivity))).mul
          hFw_cont
      have hFG_int : Integrable (𝓕 G) volume := by
        have heq : 𝓕 G = fun x : Rd d => v (-x) := by
          funext x
          dsimp only [v, fracLaplacian, G]
          rw [Real.fourier_eq, Real.fourierInv_eq]
          congr 1; funext ξ
          rw [inner_neg_right]
        rw [heq]
        exact hv_int.comp_neg
      have hinv := Continuous.fourier_fourierInv_eq hG_cont hG_int hFG_int
      intro ξ
      exact congrFun hinv ξ
    -- Step 1d: Paley–Wiener antilocality on the line through ξ₀ forces 𝓕 w ξ₀ = 0!
    have hFw_ξ0 : 𝓕 w ξ₀ = 0 := by
      have hex_unit : ∃ ω : Rd d, ‖ω‖ = 1 ∧ ∃ t₀ : ℝ, t₀ • ω = ξ₀ := by
        by_cases h0 : ξ₀ = 0
        · let e0 : Rd d := (WithLp.equiv 2 (Fin d → ℝ)).symm
            (fun i => if i = ⟨0, hd⟩ then 1 else 0)
          have he0 : ‖e0‖ = 1 := by
            rw [EuclideanSpace.norm_eq]
            have hsum : ∑ i : Fin d, ‖e0 i‖ ^ 2 = 1 := by
              have hterm : ∀ i : Fin d, ‖e0 i‖ ^ 2 = if i = ⟨0, hd⟩ then 1 else 0 := fun i => by
                dsimp only [e0]; rw [WithLp.equiv_symm_apply]
                by_cases h : i = ⟨0, hd⟩ <;> simp [h]
              simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hsum, Real.sqrt_one]
          exact ⟨e0, he0, 0, by rw [zero_smul, h0]⟩
        · have hpos : 0 < ‖ξ₀‖ := norm_pos_iff.mpr h0
          refine ⟨‖ξ₀‖⁻¹ • ξ₀, ?_, ‖ξ₀‖, ?_⟩
          · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
          · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      obtain ⟨ω, hω_norm, t₀, ht₀⟩ := hex_unit
      have hw_supp_ae : w =ᵐ[volume.restrict (closedBall (0 : Rd d) (R + δ))ᶜ] 0 := by
        rw [Filter.EventuallyEq, ae_restrict_iff' isClosed_closedBall.measurableSet.compl]
        exact Eventually.of_forall fun x hx => hw_supp_pt x hx
      have hv_supp_ae : v =ᵐ[volume.restrict (closedBall (0 : Rd d) (R + δ))ᶜ] 0 := by
        rw [Filter.EventuallyEq, ae_restrict_iff' isClosed_closedBall.measurableSet.compl]
        exact Eventually.of_forall fun x hx => hv_zero_out x hx
      have hg_diff := entire_fourier_slice d (by positivity : 0 ≤ R + δ) hw_int hw_supp_ae ω
      have hh_diff := entire_fourier_slice d (by positivity : 0 ≤ R + δ) hv_int hv_supp_ae ω
      have heq_line : ∀ t : ℝ,
          (∫ y : Rd d, Complex.exp (-(2 * π : ℂ) * I * (t : ℂ) * (⟪y, ω⟫_ℝ : ℂ)) * v y) =
            (((2 * π) ^ (2 * s) * |t| ^ (2 * s) : ℝ) : ℂ) *
              (∫ y : Rd d, Complex.exp (-(2 * π : ℂ) * I * (t : ℂ) * (⟪y, ω⟫_ℝ : ℂ)) * w y) :=
        fun t => by
          have hl : (∫ y : Rd d,
              Complex.exp (-(2 * π : ℂ) * I * (t : ℂ) * (⟪y, ω⟫_ℝ : ℂ)) * v y) =
              𝓕 v (t • ω) := by
            rw [Real.fourier_eq]
            congr 1; funext y
            rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, inner_smul_right]
            congr 2; push_cast; ring
          have hr : (∫ y : Rd d,
              Complex.exp (-(2 * π : ℂ) * I * (t : ℂ) * (⟪y, ω⟫_ℝ : ℂ)) * w y) =
              𝓕 w (t • ω) := by
            rw [Real.fourier_eq]
            congr 1; funext y
            rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, inner_smul_right]
            congr 2; push_cast; ring
          rw [hl, hr, hFv_eq (t • ω), norm_smul, Real.norm_eq_abs, hω_norm, mul_one,
            Real.mul_rpow (by positivity) (abs_nonneg t)]
      have hall0 := entire_eq_abs_rpow_mul_entire_eq_zero hs0 hs1 hg_diff hh_diff heq_line
      have h0 := hall0 (t₀ : ℂ)
      have hr : (∫ y : Rd d,
          Complex.exp (-(2 * π : ℂ) * I * (t₀ : ℂ) * (⟪y, ω⟫_ℝ : ℂ)) * w y) =
          𝓕 w (t₀ • ω) := by
        rw [Real.fourier_eq]
        congr 1; funext y
        rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, inner_smul_right]
        congr 2; push_cast; ring
      rw [hr, ht₀] at h0
      exact h0
    -- Step 1e: Show 𝓕 φ ξ₀ ≠ 0 (since ‖𝓕 φ ξ₀ - 1‖ ≤ 1/2), hence 𝓕 u ξ₀ = 0!
    have hFφ_ne : 𝓕 φ ξ₀ ≠ 0 := by
      have hint1 : ∫ y : Rd d, φ y = (1 : ℂ) := by
        dsimp only [φ]
        rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]
      have hdiff : 𝓕 φ ξ₀ - 1 =
          ∫ y : Rd d, (Complex.exp (I * ((-(2 * π * ⟪y, ξ₀⟫_ℝ) : ℝ) : ℂ)) - 1) * φ y := by
        have hint_char : Integrable
            (fun y : Rd d => Real.fourierChar (-⟪y, ξ₀⟫_ℝ) • φ y) volume := by
          refine φ_S.integrable.norm.mono' ?_ (Eventually.of_forall fun y => ?_)
          · exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
              (continuous_id.prodMk continuous_const)).neg).smul
              φ_S.continuous).aestronglyMeasurable
          · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
            exact le_rfl
        calc 𝓕 φ ξ₀ - 1
            = (∫ y : Rd d, Real.fourierChar (-⟪y, ξ₀⟫_ℝ) • φ y) - ∫ y : Rd d, φ y := by
                rw [Real.fourier_eq, hint1]
          _ = ∫ y : Rd d, (Real.fourierChar (-⟪y, ξ₀⟫_ℝ) • φ y - φ y) :=
                (integral_sub hint_char φ_S.integrable).symm
          _ = ∫ y : Rd d, (Complex.exp (I * ((-(2 * π * ⟪y, ξ₀⟫_ℝ) : ℝ) : ℂ)) - 1) * φ y := by
                congr 1; funext y
                rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, sub_mul, one_mul]
                congr 3; push_cast; ring
      have hnorm_lt : ‖𝓕 φ ξ₀ - 1‖ ≤ 1 / 2 := by
        rw [hdiff]
        calc ‖∫ y : Rd d,
                (Complex.exp (I * ((-(2 * π * ⟪y, ξ₀⟫_ℝ) : ℝ) : ℂ)) - 1) * φ y‖
            ≤ ∫ y : Rd d,
                ‖(Complex.exp (I * ((-(2 * π * ⟪y, ξ₀⟫_ℝ) : ℝ) : ℂ)) - 1) * φ y‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ y : Rd d, (1 / 2 : ℝ) * b.normed volume y := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                (b.integrable_normed.const_mul (1 / 2)) (Eventually.of_forall fun y => ?_)
              dsimp only
              by_cases hy : y ∈ closedBall (0 : Rd d) δ
              · rw [mem_closedBall, dist_zero_right] at hy
                dsimp only [φ]
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (b.nonneg_normed y)]
                refine mul_le_mul_of_nonneg_right ?_ (b.nonneg_normed y)
                have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(2 * π * ⟪y, ξ₀⟫_ℝ))
                rw [Real.norm_eq_abs, abs_neg, abs_mul,
                  abs_of_pos (by positivity : 0 < 2 * π)] at h1
                have h2 : |⟪y, ξ₀⟫_ℝ| ≤ δ * ‖ξ₀‖ :=
                  (abs_real_inner_le_norm y ξ₀).trans
                    (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
                have h3 : 2 * π * (δ * ‖ξ₀‖) ≤ 1 / 2 := by
                  dsimp only [δ]
                  have hpos : 0 < 4 * π * (‖ξ₀‖ + 1) := by positivity
                  rw [← mul_assoc, mul_comm (2 * π), mul_assoc, inv_mul_eq_div, div_le_iff₀ hpos]
                  nlinarith [Real.pi_pos, norm_nonneg ξ₀]
                nlinarith [Real.pi_pos]
              · rw [hφ_tsupp y hy, mul_zero, norm_zero]
                exact mul_nonneg (by norm_num) (b.nonneg_normed y)
          _ = 1 / 2 := by rw [integral_const_mul, b.integral_normed, mul_one]
      intro h0
      rw [h0, zero_sub, norm_neg, norm_one] at hnorm_lt
      norm_num at hnorm_lt
    rw [hFw_eq ξ₀] at hFw_ξ0
    exact (mul_eq_zero.mp hFw_ξ0).resolve_right hFφ_ne
  -- Step 2: Deduce u =ᵐ 0 from ∀ ξ, 𝓕 u ξ = 0 by testing against C_c^∞(ℝᵈ, ℝ)!
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hu_int.locallyIntegrable
    fun g hg_smooth hg_supp => ?_
  let ψ : 𝓢(Rd d, ℂ) :=
    (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg_smooth)
  have hψ_val : ∀ x : Rd d, (g x : ℂ) = 𝓕 ((𝓕⁻ ψ : 𝓢(Rd d, ℂ)) : Rd d → ℂ) x := fun x => by
    have h1 : 𝓕 (𝓕⁻ ψ) = ψ := FourierTransform.fourier_fourierInv_eq ψ
    have h2 := congrArg (fun f : 𝓢(Rd d, ℂ) => f x) h1
    rw [SchwartzMap.fourier_coe] at h2
    exact h2.symm
  have hprod_int : Integrable (fun p : Rd d × Rd d =>
      (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) • ((𝓕⁻ ψ : 𝓢(Rd d, ℂ)) p.2)) * u p.1)
      (volume.prod volume) := by
    have hdom : Integrable (fun p : Rd d × Rd d =>
        ‖u p.1‖ * ‖((𝓕⁻ ψ : 𝓢(Rd d, ℂ)) p.2)‖) (volume.prod volume) :=
      hu_int.norm.mul_prod (𝓕⁻ ψ).integrable.norm
    refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (((Real.continuous_fourierChar.comp (continuous_inner.comp
        (continuous_snd.prodMk continuous_fst)).neg).smul
        ((𝓕⁻ ψ).continuous.comp continuous_snd)).aestronglyMeasurable).mul
        hu_int.aestronglyMeasurable.comp_fst
    · rw [norm_mul, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, mul_comm]
  calc ∫ x : Rd d, g x • u x
      = ∫ x : Rd d, 𝓕 ((𝓕⁻ ψ : 𝓢(Rd d, ℂ)) : Rd d → ℂ) x * u x := by
          congr 1; funext x; rw [Complex.real_smul, hψ_val x]
    _ = ∫ x : Rd d, ∫ ξ : Rd d,
          (Real.fourierChar (-⟪ξ, x⟫_ℝ) • ((𝓕⁻ ψ : 𝓢(Rd d, ℂ)) ξ)) * u x := by
          congr 1; funext x; rw [Real.fourier_eq, ← integral_mul_const]
    _ = ∫ ξ : Rd d, ∫ x : Rd d,
          (Real.fourierChar (-⟪ξ, x⟫_ℝ) • ((𝓕⁻ ψ : 𝓢(Rd d, ℂ)) ξ)) * u x :=
          MeasureTheory.integral_integral_swap hprod_int
    _ = ∫ ξ : Rd d, ((𝓕⁻ ψ : 𝓢(Rd d, ℂ)) ξ) * 𝓕 u ξ := by
          congr 1; funext ξ
          rw [Real.fourier_eq, ← integral_const_mul]
          congr 1; funext x
          rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, real_inner_comm ξ x]
          ring
    _ = 0 := by simp only [hFu_zero, mul_zero, integral_zero]

/-- **Corollary — Nonlocal UCP for Fourier-side `fracLaplacian s u`:**
if `u` is continuous, vanishes outside `closedBall 0 R`, has `𝓕 u ∈ L¹` and
`(2π‖ξ‖)^{2s} ‖𝓕 u ξ‖ ∈ L¹`, and `fracLaplacian s u = 0` on ANY nonempty open set
`W ⊆ (closedBall 0 R)ᶜ`, then `u ≡ 0` everywhere on `ℝᵈ`! -/
theorem fractional_laplacian_ucp (d : ℕ) (hd : 1 ≤ d)
    {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 ≤ R) {u : Rd d → ℂ}
    (hcont : Continuous u)
    (hsupp : ∀ x ∉ closedBall (0 : Rd d) R, u x = 0)
    (hFu : Integrable (𝓕 u) volume)
    (hF2s : Integrable (fun ξ : Rd d => (2 * π * ‖ξ‖) ^ (2 * s) * ‖𝓕 u ξ‖) volume)
    {W : Set (Rd d)} (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    (hW_disj : W ⊆ (closedBall (0 : Rd d) R)ᶜ)
    (hzero : ∀ x ∈ W, fracLaplacian s u x = 0) :
    ∀ x : Rd d, u x = 0 := by
  obtain ⟨a, haW⟩ := hW_ne
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp hW_open a haW
  have ha_out : R < ‖a‖ := by
    have h := hW_disj haW
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at h
    exact h
  set ε : ℝ := min ε₀ ((‖a‖ - R) / 2)
  have hε : 0 < ε := lt_min hε₀ (by linarith)
  have ha_ge : R + ε ≤ ‖a‖ := by linarith [min_le_right ε₀ ((‖a‖ - R) / 2)]
  have hu_int : Integrable u volume :=
    hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Rd d) R)
        fun x hx => by by_contra hnot; exact hx (hsupp x hnot))
  have hu_supp : u =ᵐ[volume.restrict (closedBall (0 : Rd d) R)ᶜ] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' isClosed_closedBall.measurableSet.compl]
    exact Eventually.of_forall fun x hx => hsupp x hx
  have hext_zero : ∀ x ∈ ball a ε, fracLaplacianExt d s u x = 0 := fun x hx => by
    have hxW : x ∈ W := hball₀ (Metric.ball_subset_ball (min_le_left _ _) hx)
    have hx_out : x ∉ closedBall (0 : Rd d) R := hW_disj hxW
    rw [← fracLaplacian_eq_ext_integral_off_support d hs0 hs1
      (isCompact_closedBall (0 : Rd d) R) hcont hsupp hFu hF2s hx_out]
    exact hzero x hxW
  have hae0 := fractional_laplacian_ucp_L1 d hd hs0 hs1 hR hu_int hu_supp hε ha_ge hext_zero
  intro x
  exact congrFun (hcont.ae_eq_iff_eq volume continuous_const |>.mp hae0) x

end NonlocalUCP

/-! ### Section 4: Fractional Calderón Problem — Well-Posedness, Runge Density & Global Uniqueness

We assemble the complete Ghosh–Salo–Uhlmann (*Analysis & PDE* 2020) solution of the
Fractional Calderón Problem for **every dimension $d \ge 1$** and **every fractional order
$s \in (0, 1)$** (including $s = 1/2$):

1. **Complex Lax–Milgram Theorem (`laxMilgramEquiv`)**: pure Hilbert-space proof using only
   `HasOrthogonalProjection.ofCompleteSpace` and `Submodule.orthogonal_eq_bot_iff`.
2. **Fractional Schrödinger Sesquilinear Form & Coercivity**: bounded, coercive sesquilinear
   form $B_q(u, v) = \int (2\pi\|\xi\|)^{2s} \hat u \overline{\hat v}
   + \int_\Omega q u \overline{v}$
   with explicit coercivity constant $c_0 = C_P / (1 + C_P) > 0$.
3. **Dirichlet / Poisson Well-Posedness (`fractional_dirichlet_wellposed`)** and **Exact
   Alessandrini Identity (`fractional_alessandrini_identity`)** for complex bounded potentials
   with $\operatorname{Re} q \ge 0$ a.e. on $\Omega$.
4. **Nonlocal Runge Approximation Density (`nonlocal_runge_approximation_density`)**: for ANY
   nonempty open exterior set $W \subseteq (\overline{B(0, R)})^c$, the Poisson solutions
   $\{u_\varphi|_\Omega : \varphi \in C_c^\infty(W)\}$ are **dense in $L^2(\Omega)$**.
5. **Global GSU Uniqueness (`fractional_calderon_gsu_global_uniqueness`)**: equality of
   partial exterior Dirichlet-to-Neumann forms on ANY two nonempty open exterior sets
   $W_1, W_2 \subseteq (\overline{B(0, R)})^c$ forces $q_1 = q_2$ a.e. on $\Omega$ (and
   everywhere on $\Omega$ when continuous).
6. **Harrach–Lin Exact Monotonicity & Single-Measurement Lipschitz Stability**: exact two-sided
   monotonicity inequalities for real bounded $q_1, q_2 \ge 0$, non-vanishing interior norm
   $\|u_g\|_{L^2(\Omega)} > 0$ via `fractional_laplacian_ucp`, and explicit single-measurement
   Lipschitz stability for constant potentials from a single exterior bump source. -/

section FractionalCalderonGSU

/-- **Complex Lax–Milgram Isomorphism:** any bounded linear operator `A : H →L[ℂ] H` on a complex
Hilbert space satisfying `c * ‖u‖ ^ 2 ≤ (⟪A u, u⟫_ℂ).re` (`c > 0`) is a continuous linear
equivalence `H ≃L[ℂ] H` with `‖A⁻¹ y‖ ≤ c⁻¹ * ‖y‖`. -/
def laxMilgramEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ u : H, c * ‖u‖ ^ 2 ≤ (⟪A u, u⟫_ℂ).re) : H ≃L[ℂ] H := by
  have hnorm_lb : ∀ u : H, c * ‖u‖ ≤ ‖A u‖ := fun u => by
    by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have h1 : c * ‖u‖ ^ 2 ≤ ‖A u‖ * ‖u‖ := calc
        c * ‖u‖ ^ 2 ≤ (⟪A u, u⟫_ℂ).re := hcoerc u
        _ ≤ ‖⟪A u, u⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖A u‖ * ‖u‖ := norm_inner_le_norm (A u) u
      nlinarith
  have hinj : Function.Injective A.toLinearMap := fun u v huv => by
    have h0 : A (u - v) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr huv
    have hle : c * ‖u - v‖ ≤ 0 := by simpa [h0] using hnorm_lb (u - v)
    have hn0 : ‖u - v‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  let K : Submodule ℂ H := LinearMap.range A.toLinearMap
  have hclosed : IsClosed (K : Set H) := by
    refine IsSeqClosed.isClosed fun y y₀ hy hlim => ?_
    have hex : ∀ n : ℕ, ∃ x : H, A x = y n := fun n => hy n
    choose x hx using hex
    have hx_cauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have h1 : c * ‖x m - x n‖ ≤ ‖y m - y n‖ := by
        simpa only [map_sub, hx] using hnorm_lb (x m - x n)
      have h2 : ‖y m - y n‖ < c * ε := by simpa only [dist_eq_norm] using hN m hm n hn
      nlinarith
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    have hAx₀ : Tendsto (fun n => A (x n)) atTop (𝓝 (A x₀)) :=
      (A.continuous.tendsto x₀).comp hx₀
    have hy_eq : (fun n => A (x n)) = y := funext hx
    rw [hy_eq] at hAx₀
    exact ⟨x₀, tendsto_nhds_unique hAx₀ hlim⟩
  have hsurj : Function.Surjective A.toLinearMap := by
    have : CompleteSpace K := hclosed.completeSpace_coe
    have htop : K = ⊤ := Submodule.orthogonal_eq_bot_iff.mp <|
      Submodule.eq_bot_iff Kᗮ |>.mpr fun z hz => by
        have hAz_mem : A z ∈ K := ⟨z, rfl⟩
        have hinner0 : ⟪A z, z⟫_ℂ = 0 := (Submodule.mem_orthogonal K z).mp hz (A z) hAz_mem
        have hle : c * ‖z‖ ^ 2 ≤ 0 := by simpa [hinner0] using hcoerc z
        have hsq0 : ‖z‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    intro y
    have hy : y ∈ K := by rw [htop]; trivial
    exact hy
  let e : H ≃ₗ[ℂ] H := LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩
  have hinv_bd : ∀ y : H, ‖e.symm y‖ ≤ c⁻¹ * ‖y‖ := fun y => by
    have h1 : c * ‖e.symm y‖ ≤ ‖A (e.symm y)‖ := hnorm_lb (e.symm y)
    have h2 : A (e.symm y) = y := e.apply_symm_apply y
    rw [h2] at h1
    calc ‖e.symm y‖ = c⁻¹ * (c * ‖e.symm y‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
  exact
    { toLinearEquiv := e
      continuous_toFun := A.continuous
      continuous_invFun := (e.symm.toLinearMap.mkContinuous c⁻¹ hinv_bd).continuous }

lemma laxMilgramEquiv_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ u : H, c * ‖u‖ ^ 2 ≤ (⟪A u, u⟫_ℂ).re) (u : H) :
    laxMilgramEquiv A hc hcoerc u = A u := rfl

lemma laxMilgramEquiv_symm_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ u : H, c * ‖u‖ ^ 2 ≤ (⟪A u, u⟫_ℂ).re) (y : H) :
    ‖(laxMilgramEquiv A hc hcoerc).symm y‖ ≤ c⁻¹ * ‖y‖ := by
  set u := (laxMilgramEquiv A hc hcoerc).symm y
  have hAu : A u = y := (laxMilgramEquiv A hc hcoerc).apply_symm_apply y
  by_cases hu : u = 0
  · simp only [hu, norm_zero]; positivity
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have h1 : c * ‖u‖ ^ 2 ≤ ‖y‖ * ‖u‖ := calc
      c * ‖u‖ ^ 2 ≤ (⟪A u, u⟫_ℂ).re := hcoerc u
      _ ≤ ‖⟪A u, u⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖A u‖ * ‖u‖ := norm_inner_le_norm (A u) u
      _ = ‖y‖ * ‖u‖ := by rw [hAu]
    have h2 : c * ‖u‖ ≤ ‖y‖ := by nlinarith
    calc ‖u‖ = c⁻¹ * (c * ‖u‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc.le)

lemma lpMulOp_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : α → ℂ} {M : ℝ}
    (hm_meas : AEStronglyMeasurable m μ) (hm_bd : ∀ᵐ x ∂μ, ‖m x‖ ≤ M) (f : Lp ℂ 2 μ) :
    MemLp (fun x => m x * (f : α → ℂ) x) 2 μ := by
  refine MemLp.mono' ((Lp.memLp f).norm.const_mul M)
    (hm_meas.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [hm_bd] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Bounded measurable pointwise multiplication operator on `Lp ℂ 2 μ`. -/
def lpMulOp {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : α → ℂ} {M : ℝ}
    (hm_meas : AEStronglyMeasurable m μ) (hm_bd : ∀ᵐ x ∂μ, ‖m x‖ ≤ M) (hM : 0 ≤ M) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (lpMulOp_memLp hm_meas hm_bd f).toLp (fun x => m x * (f : α → ℂ) x)
      map_add' := fun f₁ f₂ => by
        apply Lp.ext
        filter_upwards [(lpMulOp_memLp hm_meas hm_bd (f₁ + f₂)).coeFn_toLp,
          (lpMulOp_memLp hm_meas hm_bd f₁).coeFn_toLp,
          (lpMulOp_memLp hm_meas hm_bd f₂).coeFn_toLp, Lp.coeFn_add f₁ f₂,
          Lp.coeFn_add ((lpMulOp_memLp hm_meas hm_bd f₁).toLp _)
            ((lpMulOp_memLp hm_meas hm_bd f₂).toLp _)] with x a1 a2 a3 a4 a5
        rw [a1, a5, Pi.add_apply, a2, a3, a4, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(lpMulOp_memLp hm_meas hm_bd (c • f)).coeFn_toLp,
          (lpMulOp_memLp hm_meas hm_bd f).coeFn_toLp,
          Lp.coeFn_smul c f, Lp.coeFn_smul c ((lpMulOp_memLp hm_meas hm_bd f).toLp _)]
          with x a1 a2 a3 a4
        rw [a1, RingHom.id_apply, a4, Pi.smul_apply, a2, a3, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
        ring }
    M (fun f => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hm_f := hm_meas.mul (Lp.aestronglyMeasurable f)
      have hle : eLpNorm (fun x => m x * (f : α → ℂ) x) 2 μ ≤
          ENNReal.ofReal M * eLpNorm (f : α → ℂ) 2 μ := by
        calc eLpNorm (fun x => m x * (f : α → ℂ) x) 2 μ
            ≤ eLpNorm (M • fun x => ‖(f : α → ℂ) x‖) 2 μ := by
              refine eLpNorm_mono_ae hm_f ?_
              filter_upwards [hm_bd] with x hx
              simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
                abs_of_nonneg hM, abs_of_nonneg (norm_nonneg ((f : α → ℂ) x))]
              exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
          _ = ENNReal.ofReal M * eLpNorm (fun x => ‖(f : α → ℂ) x‖) 2 μ := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM]
          _ = ENNReal.ofReal M * eLpNorm (f : α → ℂ) 2 μ := by
              rw [eLpNorm_norm (f : α → ℂ) (Lp.aestronglyMeasurable f)]
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hto
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (lpMulOp_memLp hm_meas hm_bd f).coeFn_toLp]
      exact hto)

lemma lpMulOp_coeFn {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : α → ℂ} {M : ℝ}
    (hm_meas : AEStronglyMeasurable m μ) (hm_bd : ∀ᵐ x ∂μ, ‖m x‖ ≤ M) (hM : 0 ≤ M)
    (f : Lp ℂ 2 μ) :
    (lpMulOp hm_meas hm_bd hM f : α → ℂ) =ᵐ[μ] fun x => m x * (f : α → ℂ) x :=
  (lpMulOp_memLp hm_meas hm_bd f).coeFn_toLp

lemma lpMulOp_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : α → ℂ} {M : ℝ}
    (hm_meas : AEStronglyMeasurable m μ) (hm_bd : ∀ᵐ x ∂μ, ‖m x‖ ≤ M) (hM : 0 ≤ M)
    (f : Lp ℂ 2 μ) :
    ‖lpMulOp hm_meas hm_bd hM f‖ ≤ M * ‖f‖ :=
  ((lpMulOp hm_meas hm_bd hM).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hM _) (norm_nonneg f))

lemma lpRestrict_norm_le (d : ℕ) (S : Set (Rd d)) (f : Lp ℂ 2 (volume : Measure (Rd d))) :
    ‖lpRestrict d S f‖ ≤ ‖f‖ := by
  have h := ((lpRestrict d S).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg f))
  simpa only [one_mul] using h

lemma inner_lpMulOp {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : α → ℂ} {M : ℝ}
    (hm_meas : AEStronglyMeasurable m μ) (hm_bd : ∀ᵐ x ∂μ, ‖m x‖ ≤ M) (hM : 0 ≤ M)
    (f g : Lp ℂ 2 μ) :
    ⟪g, lpMulOp hm_meas hm_bd hM f⟫_ℂ =
      ∫ x, m x * (f : α → ℂ) x * conj ((g : α → ℂ) x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lpMulOp_coeFn hm_meas hm_bd hM f] with x hx
  rw [hx, RCLike.inner_apply]

lemma integral_hsMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (s : ℝ) (f : Rd d → E) :
    ∫ ξ : Rd d, f ξ ∂(hsMeasure d s) = ∫ ξ : Rd d, hsWeight d s ξ • f ξ := by
  unfold hsMeasure
  change ∫ ξ : Rd d, f ξ ∂(volume.withDensity (ENNReal.ofReal ∘ hsWeight d s)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp (measurable_hsWeight d s))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (le_trans zero_le_one (hsWeight_ge_one d s ξ))]

lemma integrable_hsMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (s : ℝ) (f : Rd d → E) :
    Integrable f (hsMeasure d s) ↔ Integrable (fun ξ : Rd d => hsWeight d s ξ • f ξ) volume := by
  unfold hsMeasure
  change Integrable f (volume.withDensity (ENNReal.ofReal ∘ hsWeight d s)) ↔ _
  rw [integrable_withDensity_iff_integrable_smul₀'
    (ENNReal.measurable_ofReal.comp (measurable_hsWeight d s)).aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun ξ => ?_)
  simp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (le_trans zero_le_one (hsWeight_ge_one d s ξ))]

/-- Contractive self-adjoint Fourier multiplier operator on `HsSpace d s` representing the
nonlocal form `((2π‖ξ‖)^{2s} / (1 + (2π‖ξ‖)^{2s}))`. -/
def nonlocalMulOp (d : ℕ) (s : ℝ) : HsSpace d s →L[ℂ] HsSpace d s :=
  lpMulOp
    (m := fun ξ : Rd d => (((2 * π * ‖ξ‖) ^ (2 * s) / hsWeight d s ξ : ℝ) : ℂ))
    (M := 1)
    (Complex.continuous_ofReal.measurable.comp
      (((measurable_const.mul continuous_norm.measurable).pow_const (2 * s)).div
        (measurable_hsWeight d s))).aestronglyMeasurable
    (Eventually.of_forall fun ξ => by
      rw [Complex.norm_real, Real.norm_of_nonneg
        (div_nonneg (Real.rpow_nonneg (by positivity) _)
          (le_trans zero_le_one (hsWeight_ge_one d s ξ)))]
      rw [div_le_one (lt_of_lt_of_le zero_lt_one (hsWeight_ge_one d s ξ))]
      unfold hsWeight; linarith)
    zero_le_one

lemma nonlocalMulOp_norm_le (d : ℕ) (s : ℝ) (u : HsSpace d s) :
    ‖nonlocalMulOp d s u‖ ≤ ‖u‖ := by
  unfold nonlocalMulOp
  simpa only [one_mul] using lpMulOp_norm_le _ _ zero_le_one u

lemma inner_nonlocalMulOp (d : ℕ) (s : ℝ) (u v : HsSpace d s) :
    ⟪v, nonlocalMulOp d s u⟫_ℂ =
      ∫ ξ : Rd d, (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * (u : Rd d → ℂ) ξ *
        conj ((v : Rd d → ℂ) ξ) := by
  unfold nonlocalMulOp
  rw [inner_lpMulOp, integral_hsMeasure]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hw_pos : 0 < hsWeight d s ξ := lt_of_lt_of_le zero_lt_one (hsWeight_ge_one d s ξ)
  dsimp only
  rw [Complex.real_smul]
  have hcancel : (hsWeight d s ξ : ℂ) *
      (((2 * π * ‖ξ‖) ^ (2 * s) / hsWeight d s ξ : ℝ) : ℂ) =
      (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hw_pos.ne']
  calc (hsWeight d s ξ : ℂ) *
        ((((2 * π * ‖ξ‖) ^ (2 * s) / hsWeight d s ξ : ℝ) : ℂ) * (u : Rd d → ℂ) ξ *
          conj ((v : Rd d → ℂ) ξ))
      = ((hsWeight d s ξ : ℂ) *
          (((2 * π * ‖ξ‖) ^ (2 * s) / hsWeight d s ξ : ℝ) : ℂ)) * (u : Rd d → ℂ) ξ *
          conj ((v : Rd d → ℂ) ξ) := by ring
    _ = (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * (u : Rd d → ℂ) ξ *
          conj ((v : Rd d → ℂ) ξ) := by rw [hcancel]

/-- Exact splitting of the `H^s(ℝᵈ)` norm squared into the `L²` part plus the fractional
Gagliardo/Fourier seminorm squared. -/
lemma hs_norm_sq_split (d : ℕ) (s : ℝ) (u : HsSpace d s) :
    ‖u‖ ^ 2 = ‖hsToL2 d s u‖ ^ 2 +
      ∫ ξ : Rd d, (2 * π * ‖ξ‖) ^ (2 * s) * ‖(u : Rd d → ℂ) ξ‖ ^ 2 := by
  have hu_hs : Integrable (fun ξ : Rd d => hsWeight d s ξ * ‖(u : Rd d → ℂ) ξ‖ ^ 2) volume := by
    have h1 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    rw [integrable_hsMeasure_iff] at h1
    simpa only [smul_eq_mul] using h1
  have hu_l2 : Integrable (fun ξ : Rd d => ‖(u : Rd d → ℂ) ξ‖ ^ 2) volume := by
    refine hu_hs.mono'
      (((Lp.aestronglyMeasurable u).mono_ac
        (volume_absolutelyContinuous_hsMeasure d s)).norm.pow 2)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := hsWeight_ge_one d s ξ
    nlinarith [sq_nonneg ‖(u : Rd d → ℂ) ξ‖]
  have hu_2s : Integrable (fun ξ : Rd d => (2 * π * ‖ξ‖) ^ (2 * s) * ‖(u : Rd d → ℂ) ξ‖ ^ 2)
      volume := by
    refine hu_hs.mono'
      (((measurable_const.mul continuous_norm.measurable).pow_const
          (2 * s)).aestronglyMeasurable.mul
        (((Lp.aestronglyMeasurable u).mono_ac
          (volume_absolutelyContinuous_hsMeasure d s)).norm.pow 2))
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))]
    have hle : (2 * π * ‖ξ‖) ^ (2 * s) ≤ hsWeight d s ξ := by unfold hsWeight; linarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hl2_eq : ‖hsToL2 d s u‖ ^ 2 = ∫ ξ : Rd d, ‖(u : Rd d → ℂ) ξ‖ ^ 2 := by
    have hnorm : ‖hsToL2 d s u‖ = ‖hsToFreqL2 d s u‖ := by
      unfold hsToL2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
    rw [hnorm, l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hsToFreqL2_coeFn d s u] with ξ hξ; rw [hξ]
  rw [l2_norm_sq_eq_integral, integral_hsMeasure]
  have hsplit : (fun ξ : Rd d => hsWeight d s ξ • ‖(u : Rd d → ℂ) ξ‖ ^ 2) =
      fun ξ : Rd d => ‖(u : Rd d → ℂ) ξ‖ ^ 2 +
        (2 * π * ‖ξ‖) ^ (2 * s) * ‖(u : Rd d → ℂ) ξ‖ ^ 2 := by
    funext ξ; rw [smul_eq_mul]; unfold hsWeight; ring
  rw [hsplit, integral_add hu_l2 hu_2s, hl2_eq]

lemma hsToL2_injective (d : ℕ) (s : ℝ) : Function.Injective (hsToL2 d s) := by
  intro u v huv
  have hf : hsToFreqL2 d s u = hsToFreqL2 d s v := by
    have h1 := congrArg (Lp.fourierTransformₗᵢ (Rd d) ℂ) huv
    rwa [fourier_hsToL2, fourier_hsToL2] at h1
  apply Lp.ext
  have hae_vol : (u : Rd d → ℂ) =ᵐ[volume] (v : Rd d → ℂ) := by
    have h1 := hsToFreqL2_coeFn d s u
    have h2 := hsToFreqL2_coeFn d s v
    rw [hf] at h1
    exact h1.symm.trans h2
  exact (hsMeasure_absolutelyContinuous_volume d s).ae_eq hae_vol

/-- The fractional Schrödinger sesquilinear form
$$B_q(u, v) = \int_{\mathbb{R}^d} (2\pi\|\xi\|)^{2s}\,\hat u(\xi)\,\overline{\hat v(\xi)}\,d\xi
  + \int_\Omega q(x)\,u(x)\,\overline{v(x)}\,dx$$
on `HsSpace d s` (ℂ-linear in `u`, conjugate-linear in `v`). -/
def fracSesqForm (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) (q : Rd d → ℂ) (u v : HsSpace d s) : ℂ :=
  (∫ ξ : Rd d, (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * (u : Rd d → ℂ) ξ *
    conj ((v : Rd d → ℂ) ξ)) +
  (∫ x in Ω, q x * (hsToL2 d s u : Rd d → ℂ) x * conj ((hsToL2 d s v : Rd d → ℂ) x))

lemma fracSesqForm_eq_inner (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (u v : HsSpace d s) :
    fracSesqForm d s Ω q u v =
      ⟪v, nonlocalMulOp d s u⟫_ℂ +
      ⟪lpRestrict d Ω (hsToL2 d s v),
        lpMulOp hq_meas hq_bd hM_nn (lpRestrict d Ω (hsToL2 d s u))⟫_ℂ := by
  unfold fracSesqForm
  rw [inner_nonlocalMulOp, inner_lpMulOp]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [lpRestrict_coeFn d Ω (hsToL2 d s u), lpRestrict_coeFn d Ω (hsToL2 d s v)]
    with x hu hv
  rw [hu, hv]

lemma fracSesqForm_add_left (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (u₁ u₂ v : HsSpace d s) :
    fracSesqForm d s Ω q (u₁ + u₂) v =
      fracSesqForm d s Ω q u₁ v + fracSesqForm d s Ω q u₂ v := by
  simp only [fracSesqForm_eq_inner d s Ω hq_meas hq_bd hM_nn, map_add, inner_add_right]
  ring

lemma fracSesqForm_smul_left (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (c : ℂ) (u v : HsSpace d s) :
    fracSesqForm d s Ω q (c • u) v = c * fracSesqForm d s Ω q u v := by
  simp only [fracSesqForm_eq_inner d s Ω hq_meas hq_bd hM_nn, map_smul, inner_smul_right]
  ring

lemma fracSesqForm_add_right (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (u v₁ v₂ : HsSpace d s) :
    fracSesqForm d s Ω q u (v₁ + v₂) =
      fracSesqForm d s Ω q u v₁ + fracSesqForm d s Ω q u v₂ := by
  simp only [fracSesqForm_eq_inner d s Ω hq_meas hq_bd hM_nn, map_add, inner_add_left]
  ring

lemma fracSesqForm_smul_right (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (c : ℂ) (u v : HsSpace d s) :
    fracSesqForm d s Ω q u (c • v) = conj c * fracSesqForm d s Ω q u v := by
  simp only [fracSesqForm_eq_inner d s Ω hq_meas hq_bd hM_nn, map_smul, inner_smul_left]
  ring

lemma fracSesqForm_sub_left (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (u₁ u₂ v : HsSpace d s) :
    fracSesqForm d s Ω q (u₁ - u₂) v =
      fracSesqForm d s Ω q u₁ v - fracSesqForm d s Ω q u₂ v := by
  simp only [fracSesqForm_eq_inner d s Ω hq_meas hq_bd hM_nn, map_sub, inner_sub_right]
  ring

lemma fracSesqForm_sub_right (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (u v₁ v₂ : HsSpace d s) :
    fracSesqForm d s Ω q u (v₁ - v₂) =
      fracSesqForm d s Ω q u v₁ - fracSesqForm d s Ω q u v₂ := by
  simp only [fracSesqForm_eq_inner d s Ω hq_meas hq_bd hM_nn, map_sub, inner_sub_left]
  ring

lemma fracSesqForm_norm_le (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (u v : HsSpace d s) :
    ‖fracSesqForm d s Ω q u v‖ ≤ (1 + M_q) * ‖u‖ * ‖v‖ := by
  rw [fracSesqForm_eq_inner d s Ω hq_meas hq_bd hM_nn]
  have h1 : ‖⟪v, nonlocalMulOp d s u⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := calc
    ‖⟪v, nonlocalMulOp d s u⟫_ℂ‖ ≤ ‖v‖ * ‖nonlocalMulOp d s u‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * ‖u‖ := mul_le_mul_of_nonneg_left (nonlocalMulOp_norm_le d s u) (norm_nonneg _)
    _ = ‖u‖ * ‖v‖ := mul_comm _ _
  have hres_le : ∀ w : HsSpace d s, ‖lpRestrict d Ω (hsToL2 d s w)‖ ≤ ‖w‖ := fun w =>
    (lpRestrict_norm_le d Ω (hsToL2 d s w)).trans (hsToL2_norm_le d s w)
  have h2 : ‖⟪lpRestrict d Ω (hsToL2 d s v),
        lpMulOp hq_meas hq_bd hM_nn (lpRestrict d Ω (hsToL2 d s u))⟫_ℂ‖ ≤
      M_q * ‖u‖ * ‖v‖ := calc
    ‖⟪lpRestrict d Ω (hsToL2 d s v),
        lpMulOp hq_meas hq_bd hM_nn (lpRestrict d Ω (hsToL2 d s u))⟫_ℂ‖
      ≤ ‖lpRestrict d Ω (hsToL2 d s v)‖ *
          ‖lpMulOp hq_meas hq_bd hM_nn (lpRestrict d Ω (hsToL2 d s u))‖ :=
          norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (M_q * ‖u‖) :=
          mul_le_mul (hres_le v)
            ((lpMulOp_norm_le hq_meas hq_bd hM_nn _).trans
              (mul_le_mul_of_nonneg_left (hres_le u) hM_nn))
            (norm_nonneg _) (norm_nonneg _)
    _ = M_q * ‖u‖ * ‖v‖ := by ring
  calc ‖⟪v, nonlocalMulOp d s u⟫_ℂ +
          ⟪lpRestrict d Ω (hsToL2 d s v),
            lpMulOp hq_meas hq_bd hM_nn (lpRestrict d Ω (hsToL2 d s u))⟫_ℂ‖
      ≤ ‖⟪v, nonlocalMulOp d s u⟫_ℂ‖ +
          ‖⟪lpRestrict d Ω (hsToL2 d s v),
            lpMulOp hq_meas hq_bd hM_nn (lpRestrict d Ω (hsToL2 d s u))⟫_ℂ‖ :=
          norm_add_le _ _
    _ ≤ ‖u‖ * ‖v‖ + M_q * ‖u‖ * ‖v‖ := add_le_add h1 h2
    _ = (1 + M_q) * ‖u‖ * ‖v‖ := by ring

lemma fracSesqForm_conj (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (u v : HsSpace d s) :
    conj (fracSesqForm d s Ω q u v) = fracSesqForm d s Ω (fun x => conj (q x)) v u := by
  have hq'_meas : AEStronglyMeasurable (fun x => conj (q x)) (volume.restrict Ω) :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable hq_meas
  have hq'_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖conj (q x)‖ ≤ M_q := by
    filter_upwards [hq_bd] with x hx; rwa [RCLike.norm_conj]
  rw [fracSesqForm_eq_inner d s Ω hq_meas hq_bd hM_nn,
    fracSesqForm_eq_inner d s Ω hq'_meas hq'_bd hM_nn, map_add]
  congr 1
  · rw [inner_nonlocalMulOp, inner_nonlocalMulOp]
    have hint : Integrable (fun ξ : Rd d =>
        (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * (u : Rd d → ℂ) ξ *
          conj ((v : Rd d → ℂ) ξ)) volume := by
      have h1 : Integrable (fun ξ : Rd d =>
          ⟪(v : Rd d → ℂ) ξ, (nonlocalMulOp d s u : Rd d → ℂ) ξ⟫_ℂ) (hsMeasure d s) :=
        L2.integrable_inner (𝕜 := ℂ) v (nonlocalMulOp d s u)
      rw [integrable_hsMeasure_iff] at h1
      refine h1.congr ?_
      filter_upwards [(volume_absolutelyContinuous_hsMeasure d s).ae_eq
        (lpMulOp_coeFn _ _ _ u)] with ξ hξ
      have hw_pos : 0 < hsWeight d s ξ := lt_of_lt_of_le zero_lt_one (hsWeight_ge_one d s ξ)
      rw [RCLike.inner_apply, Complex.real_smul]
      change (hsWeight d s ξ : ℂ) * ((nonlocalMulOp d s u : Rd d → ℂ) ξ * conj ((v : Rd d → ℂ) ξ)) =
        _
      rw [show (nonlocalMulOp d s u : Rd d → ℂ) ξ =
        (((2 * π * ‖ξ‖) ^ (2 * s) / hsWeight d s ξ : ℝ) : ℂ) * (u : Rd d → ℂ) ξ from hξ]
      have hcancel : (hsWeight d s ξ : ℂ) *
          (((2 * π * ‖ξ‖) ^ (2 * s) / hsWeight d s ξ : ℝ) : ℂ) =
          (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hw_pos.ne']
      calc (hsWeight d s ξ : ℂ) *
            ((((2 * π * ‖ξ‖) ^ (2 * s) / hsWeight d s ξ : ℝ) : ℂ) * (u : Rd d → ℂ) ξ *
              conj ((v : Rd d → ℂ) ξ))
          = ((hsWeight d s ξ : ℂ) *
              (((2 * π * ‖ξ‖) ^ (2 * s) / hsWeight d s ξ : ℝ) : ℂ)) * (u : Rd d → ℂ) ξ *
              conj ((v : Rd d → ℂ) ξ) := by ring
        _ = (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * (u : Rd d → ℂ) ξ *
              conj ((v : Rd d → ℂ) ξ) := by rw [hcancel]
    rw [conj_integral hint]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
  · rw [inner_lpMulOp, inner_lpMulOp]
    have hint : Integrable (fun x : Rd d =>
        q x * (lpRestrict d Ω (hsToL2 d s u) : Rd d → ℂ) x *
          conj ((lpRestrict d Ω (hsToL2 d s v) : Rd d → ℂ) x)) (volume.restrict Ω) := by
      refine (L2.integrable_inner (𝕜 := ℂ) (lpRestrict d Ω (hsToL2 d s v))
        (lpMulOp hq_meas hq_bd hM_nn (lpRestrict d Ω (hsToL2 d s u)))).congr ?_
      filter_upwards [lpMulOp_coeFn hq_meas hq_bd hM_nn
        (lpRestrict d Ω (hsToL2 d s u))] with x hx
      rw [RCLike.inner_apply, hx]
    rw [conj_integral hint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_conj]; ring

/-- **Explicit Coercivity of `fracSesqForm` on `H̃^s(Ω)` (`∀ d ≥ 1`, `∀ 0 < s < 1`):**
when `0 ≤ (q x).re` a.e. on `Ω ⊆ closedBall 0 R` (`R > 0`),
$$\frac{C_P}{1 + C_P}\,\|v\|_{H^s}^2 \le \operatorname{Re}\,B_q(v, v) \qquad
  \forall v \in \widetilde{H}^s(\Omega).$$ -/
theorem fracSesqForm_diag_re_ge (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {Ω : Set (Rd d)}
    (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re)
    {v : HsSpace d s} (hv : v ∈ Htilde d s Ω) :
    (fractionalPoincareConst d s R / (1 + fractionalPoincareConst d s R)) * ‖v‖ ^ 2 ≤
      (fracSesqForm d s Ω q v v).re := by
  rw [fracSesqForm_eq_inner d s Ω hq_meas hq_bd hM_nn, Complex.add_re]
  -- Nonlocal term real part equals ∫ (2π‖ξ‖)^{2s} ‖v ξ‖² dξ
  have hnl_re : (⟪v, nonlocalMulOp d s v⟫_ℂ).re =
      ∫ ξ : Rd d, (2 * π * ‖ξ‖) ^ (2 * s) * ‖(v : Rd d → ℂ) ξ‖ ^ 2 := by
    rw [inner_nonlocalMulOp]
    have hint_c : Integrable (fun ξ : Rd d =>
        (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * (v : Rd d → ℂ) ξ *
          conj ((v : Rd d → ℂ) ξ)) volume := by
      have h1 : Integrable (fun ξ : Rd d =>
          ⟪(v : Rd d → ℂ) ξ, (nonlocalMulOp d s v : Rd d → ℂ) ξ⟫_ℂ) (hsMeasure d s) :=
        L2.integrable_inner (𝕜 := ℂ) v (nonlocalMulOp d s v)
      rw [integrable_hsMeasure_iff] at h1
      refine h1.congr ?_
      filter_upwards [(volume_absolutelyContinuous_hsMeasure d s).ae_eq
        (lpMulOp_coeFn _ _ _ v)] with ξ hξ
      have hw_pos : 0 < hsWeight d s ξ := lt_of_lt_of_le zero_lt_one (hsWeight_ge_one d s ξ)
      rw [RCLike.inner_apply, Complex.real_smul]
      change (hsWeight d s ξ : ℂ) * ((nonlocalMulOp d s v : Rd d → ℂ) ξ * conj ((v : Rd d → ℂ) ξ)) =
        _
      rw [show (nonlocalMulOp d s v : Rd d → ℂ) ξ =
        (((2 * π * ‖ξ‖) ^ (2 * s) / hsWeight d s ξ : ℝ) : ℂ) * (v : Rd d → ℂ) ξ from hξ]
      have hcancel : (hsWeight d s ξ : ℂ) *
          (((2 * π * ‖ξ‖) ^ (2 * s) / hsWeight d s ξ : ℝ) : ℂ) =
          (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hw_pos.ne']
      calc (hsWeight d s ξ : ℂ) *
            ((((2 * π * ‖ξ‖) ^ (2 * s) / hsWeight d s ξ : ℝ) : ℂ) * (v : Rd d → ℂ) ξ *
              conj ((v : Rd d → ℂ) ξ))
          = ((hsWeight d s ξ : ℂ) *
              (((2 * π * ‖ξ‖) ^ (2 * s) / hsWeight d s ξ : ℝ) : ℂ)) * (v : Rd d → ℂ) ξ *
              conj ((v : Rd d → ℂ) ξ) := by ring
        _ = (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * (v : Rd d → ℂ) ξ *
              conj ((v : Rd d → ℂ) ξ) := by rw [hcancel]
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Complex.reCLM_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  -- Potential term real part is ≥ 0
  have hpot_nn : 0 ≤ (⟪lpRestrict d Ω (hsToL2 d s v),
      lpMulOp hq_meas hq_bd hM_nn (lpRestrict d Ω (hsToL2 d s v))⟫_ℂ).re := by
    rw [inner_lpMulOp]
    have hint_p : Integrable (fun x : Rd d =>
        q x * (lpRestrict d Ω (hsToL2 d s v) : Rd d → ℂ) x *
          conj ((lpRestrict d Ω (hsToL2 d s v) : Rd d → ℂ) x)) (volume.restrict Ω) := by
      refine (L2.integrable_inner (𝕜 := ℂ) (lpRestrict d Ω (hsToL2 d s v))
        (lpMulOp hq_meas hq_bd hM_nn (lpRestrict d Ω (hsToL2 d s v)))).congr ?_
      filter_upwards [lpMulOp_coeFn hq_meas hq_bd hM_nn
        (lpRestrict d Ω (hsToL2 d s v))] with x hx
      rw [RCLike.inner_apply, hx]
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_p]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hq_re] with x hx
    rw [Complex.reCLM_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg hx (sq_nonneg _)
  -- Combine with fractional Poincaré inequality!
  set C_P := fractionalPoincareConst d s R
  have hCP_pos : 0 < C_P := fractionalPoincareConst_pos d hs0 hs1 hR
  have hpoinc := fractional_poincare_on_Htilde d hd hs0 hs1 hR hΩ_sub hv
  have hsplit := hs_norm_sq_split d s v
  have hnl_ge : (C_P / (1 + C_P)) * ‖v‖ ^ 2 ≤
      ∫ ξ : Rd d, (2 * π * ‖ξ‖) ^ (2 * s) * ‖(v : Rd d → ℂ) ξ‖ ^ 2 := by
    rw [hsplit]
    have hdenom : 0 < 1 + C_P := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenom]
    nlinarith
  linarith

/-- Bounded coercive Riesz operator `A_q : H̃^s(Ω) →L[ℂ] H̃^s(Ω)` satisfying
`⟪A_q v, w⟫_ℂ = fracSesqForm d s Ω q w.1 v.1` for all `v, w : Htilde d s Ω`. -/
def fracOperator (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q) :
    Htilde d s Ω →L[ℂ] Htilde d s Ω :=
  let dualMap : Htilde d s Ω → StrongDual ℂ (Htilde d s Ω) := fun v =>
    LinearMap.mkContinuous
      { toFun := fun w => fracSesqForm d s Ω q w.1 v.1
        map_add' := fun w₁ w₂ => by
          simpa only [Submodule.coe_add] using
            fracSesqForm_add_left d s Ω hq_meas hq_bd hM_nn w₁.1 w₂.1 v.1
        map_smul' := fun c w => by
          simpa only [SetLike.val_smul, RingHom.id_apply, smul_eq_mul] using
            fracSesqForm_smul_left d s Ω hq_meas hq_bd hM_nn c w.1 v.1 }
      ((1 + M_q) * ‖v‖)
      (fun w => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have h := fracSesqForm_norm_le d s Ω hq_meas hq_bd hM_nn w.1 v.1
        have hn1 : ‖w.1‖ = ‖w‖ := rfl
        have hn2 : ‖v.1‖ = ‖v‖ := rfl
        rw [hn1, hn2] at h
        calc ‖fracSesqForm d s Ω q w.1 v.1‖ ≤ (1 + M_q) * ‖w‖ * ‖v‖ := h
          _ = (1 + M_q) * ‖v‖ * ‖w‖ := by ring)
  LinearMap.mkContinuous
    { toFun := fun v => (InnerProductSpace.toDual ℂ (Htilde d s Ω)).symm (dualMap v)
      map_add' := fun v₁ v₂ => by
        have hadd : dualMap (v₁ + v₂) = dualMap v₁ + dualMap v₂ := by
          ext w
          change fracSesqForm d s Ω q w.1 (v₁ + v₂).1 =
            fracSesqForm d s Ω q w.1 v₁.1 + fracSesqForm d s Ω q w.1 v₂.1
          rw [Submodule.coe_add]
          exact fracSesqForm_add_right d s Ω hq_meas hq_bd hM_nn w.1 v₁.1 v₂.1
        rw [hadd, map_add]
      map_smul' := fun c v => by
        have hsm : dualMap (c • v) = (conj c) • dualMap v := by
          ext w
          change fracSesqForm d s Ω q w.1 (c • v).1 = conj c * fracSesqForm d s Ω q w.1 v.1
          rw [SetLike.val_smul]
          exact fracSesqForm_smul_right d s Ω hq_meas hq_bd hM_nn c w.1 v.1
        rw [hsm, map_smulₛₗ, Complex.conj_conj, RingHom.id_apply] }
    (1 + M_q)
    (fun v => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [(InnerProductSpace.toDual ℂ (Htilde d s Ω)).symm.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => by
        have h := fracSesqForm_norm_le d s Ω hq_meas hq_bd hM_nn w.1 v.1
        have hn1 : ‖w.1‖ = ‖w‖ := rfl
        have hn2 : ‖v.1‖ = ‖v‖ := rfl
        rw [hn1, hn2] at h
        calc ‖dualMap v w‖ ≤ (1 + M_q) * ‖w‖ * ‖v‖ := h
          _ = (1 + M_q) * ‖v‖ * ‖w‖ := by ring)

lemma inner_fracOperator (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (v w : Htilde d s Ω) :
    ⟪fracOperator d s Ω hq_meas hq_bd hM_nn v, w⟫_ℂ = fracSesqForm d s Ω q w.1 v.1 := by
  change ⟪(InnerProductSpace.toDual ℂ (Htilde d s Ω)).symm _, w⟫_ℂ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- Continuous linear isomorphism `H̃^s(Ω) ≃L[ℂ] H̃^s(Ω)` for the coercive fractional Schrödinger
operator `A_q`. -/
def fracEquiv (d : ℕ) (hd : 1 ≤ d) {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re) :
    Htilde d s Ω ≃L[ℂ] Htilde d s Ω :=
  laxMilgramEquiv (fracOperator d s Ω hq_meas hq_bd hM_nn)
    (c := fractionalPoincareConst d s R / (1 + fractionalPoincareConst d s R))
    (by
      have hCP := fractionalPoincareConst_pos d hs0 hs1 hR
      positivity)
    (fun v => by
      rw [inner_fracOperator]
      exact fracSesqForm_diag_re_ge d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re v.2)

/-- **Adjoint interior solver:** for any `f : Lp ℂ 2 (volume.restrict Ω)`, returns the unique
`v_f ∈ H̃^s(Ω)` satisfying `∀ w ∈ H̃^s(Ω), B_q(w, v_f) = ⟪f, w|_Ω⟫_{L²(Ω)}`. -/
def adjointSol (d : ℕ) (hd : 1 ≤ d) {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re)
    (f : Lp ℂ 2 (volume.restrict Ω)) : Htilde d s Ω :=
  let ℓ : StrongDual ℂ (Htilde d s Ω) :=
    LinearMap.mkContinuous
      { toFun := fun w => ⟪f, lpRestrict d Ω (hsToL2 d s w.1)⟫_ℂ
        map_add' := fun w₁ w₂ => by simp only [Submodule.coe_add, map_add, inner_add_right]
        map_smul' := fun c w => by
          simp only [SetLike.val_smul, map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      ‖f‖
      (fun w => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        calc ‖⟪f, lpRestrict d Ω (hsToL2 d s w.1)⟫_ℂ‖
            ≤ ‖f‖ * ‖lpRestrict d Ω (hsToL2 d s w.1)‖ := norm_inner_le_norm _ _
          _ ≤ ‖f‖ * ‖w‖ := mul_le_mul_of_nonneg_left
              ((lpRestrict_norm_le d Ω (hsToL2 d s w.1)).trans (hsToL2_norm_le d s w.1))
              (norm_nonneg _))
  (fracEquiv d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re).symm
    ((InnerProductSpace.toDual ℂ (Htilde d s Ω)).symm ℓ)

lemma adjointSol_weak (d : ℕ) (hd : 1 ≤ d) {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re)
    (f : Lp ℂ 2 (volume.restrict Ω)) (w : Htilde d s Ω) :
    fracSesqForm d s Ω q w.1
        (adjointSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re f).1 =
      ⟪f, lpRestrict d Ω (hsToL2 d s w.1)⟫_ℂ := by
  rw [← inner_fracOperator d s Ω hq_meas hq_bd hM_nn]
  have hfe : fracOperator d s Ω hq_meas hq_bd hM_nn
      (adjointSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re f) =
      (fracEquiv d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re)
      (adjointSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re f) := rfl
  rw [hfe]
  unfold adjointSol
  rw [ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  rfl

/-- **Fractional Dirichlet / Poisson Solution Operator:** for any exterior boundary datum
`g : HsSpace d s`, returns the unique `u ∈ HsSpace d s` satisfying `u - g ∈ H̃^s(Ω)` and
`∀ w ∈ H̃^s(Ω), B_q(u, w) = 0`. -/
def poissonSol (d : ℕ) (hd : 1 ≤ d) {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re) (g : HsSpace d s) : HsSpace d s :=
  have hq'_meas : AEStronglyMeasurable (fun x => conj (q x)) (volume.restrict Ω) :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable hq_meas
  have hq'_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖conj (q x)‖ ≤ M_q := by
    filter_upwards [hq_bd] with x hx; rwa [RCLike.norm_conj]
  have hq'_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (conj (q x)).re := by
    filter_upwards [hq_re] with x hx; simpa only [Complex.conj_re] using hx
  let ℓ_g : StrongDual ℂ (Htilde d s Ω) :=
    LinearMap.mkContinuous
      { toFun := fun w => -fracSesqForm d s Ω (fun x => conj (q x)) w.1 g
        map_add' := fun w₁ w₂ => by
          rw [Submodule.coe_add,
            fracSesqForm_add_left d s Ω hq'_meas hq'_bd hM_nn w₁.1 w₂.1 g]; ring
        map_smul' := fun c w => by
          simp only [SetLike.val_smul,
            fracSesqForm_smul_left d s Ω hq'_meas hq'_bd hM_nn c w.1 g,
            RingHom.id_apply, smul_eq_mul]; ring }
      ((1 + M_q) * ‖g‖)
      (fun w => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_neg]
        have h := fracSesqForm_norm_le d s Ω hq'_meas hq'_bd hM_nn w.1 g
        have hn : ‖w.1‖ = ‖w‖ := rfl
        rw [hn] at h
        calc ‖fracSesqForm d s Ω (fun x => conj (q x)) w.1 g‖
            ≤ (1 + M_q) * ‖w‖ * ‖g‖ := h
          _ = (1 + M_q) * ‖g‖ * ‖w‖ := by ring)
  let u₀ : Htilde d s Ω :=
    (fracEquiv d hd hs0 hs1 hR hΩ_sub hq'_meas hq'_bd hM_nn hq'_re).symm
      ((InnerProductSpace.toDual ℂ (Htilde d s Ω)).symm ℓ_g)
  g + u₀.1

lemma poissonSol_sub_mem (d : ℕ) (hd : 1 ≤ d) {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re) (g : HsSpace d s) :
    poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g - g ∈ Htilde d s Ω := by
  unfold poissonSol
  rw [add_sub_cancel_left]
  exact SetLike.mem_coe.mp (Subtype.coe_prop _)

lemma poissonSol_weak (d : ℕ) (hd : 1 ≤ d) {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re) (g : HsSpace d s)
    {w : HsSpace d s} (hw : w ∈ Htilde d s Ω) :
    fracSesqForm d s Ω q (poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g) w = 0 := by
  have hq'_meas : AEStronglyMeasurable (fun x => conj (q x)) (volume.restrict Ω) :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable hq_meas
  have hq'_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖conj (q x)‖ ≤ M_q := by
    filter_upwards [hq_bd] with x hx; rwa [RCLike.norm_conj]
  have hq'_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (conj (q x)).re := by
    filter_upwards [hq_re] with x hx; simpa only [Complex.conj_re] using hx
  apply (starRingEnd ℂ).injective
  rw [map_zero, fracSesqForm_conj d s Ω hq_meas hq_bd hM_nn]
  unfold poissonSol
  rw [fracSesqForm_add_right d s Ω hq'_meas hq'_bd hM_nn]
  let w' : Htilde d s Ω := ⟨w, hw⟩
  have hinner : ∀ u : Htilde d s Ω,
      fracSesqForm d s Ω (fun x => conj (q x)) w u.1 =
      ⟪fracEquiv d hd hs0 hs1 hR hΩ_sub hq'_meas hq'_bd hM_nn hq'_re u, w'⟫_ℂ :=
    fun u => (inner_fracOperator d s Ω hq'_meas hq'_bd hM_nn u w').symm
  rw [hinner, ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
  exact add_neg_cancel _

lemma poissonSol_unique (d : ℕ) (hd : 1 ≤ d) {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re) (g u : HsSpace d s)
    (hsub : u - g ∈ Htilde d s Ω)
    (hweak : ∀ w ∈ Htilde d s Ω, fracSesqForm d s Ω q u w = 0) :
    u = poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g := by
  set u₀ := poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g
  have hdiff_mem : u - u₀ ∈ Htilde d s Ω := by
    have heq : u - u₀ = (u - g) - (u₀ - g) := by abel
    rw [heq]
    exact (Htilde d s Ω).sub_mem hsub
      (poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g)
  have hzero : fracSesqForm d s Ω q (u - u₀) (u - u₀) = 0 := by
    rw [fracSesqForm_sub_left d s Ω hq_meas hq_bd hM_nn, hweak _ hdiff_mem,
      poissonSol_weak d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g hdiff_mem, sub_self]
  have hcoerc := fracSesqForm_diag_re_ge d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re hdiff_mem
  rw [hzero, Complex.zero_re] at hcoerc
  have hc_pos : 0 < fractionalPoincareConst d s R / (1 + fractionalPoincareConst d s R) := by
    have hCP := fractionalPoincareConst_pos d hs0 hs1 hR; positivity
  have hsq0 : ‖u - u₀‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

lemma poissonSol_norm_le (d : ℕ) (hd : 1 ≤ d) {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re) (g : HsSpace d s) :
    ‖poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g‖ ≤
      (1 + (1 + M_q) * (1 + fractionalPoincareConst d s R) / fractionalPoincareConst d s R) *
        ‖g‖ := by
  set u := poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g
  set v := u - g
  have hv_mem : v ∈ Htilde d s Ω :=
    poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g
  have hCP := fractionalPoincareConst_pos d hs0 hs1 hR
  set c₀ := fractionalPoincareConst d s R / (1 + fractionalPoincareConst d s R)
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hBvv : fracSesqForm d s Ω q v v = -fracSesqForm d s Ω q g v := by
    have h0 : fracSesqForm d s Ω q u v = 0 :=
      poissonSol_weak d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g hv_mem
    have hsplit : u = g + v := by dsimp only [v]; abel
    rw [hsplit, fracSesqForm_add_left d s Ω hq_meas hq_bd hM_nn] at h0
    linear_combination h0
  have hv_le : c₀ * ‖v‖ ≤ (1 + M_q) * ‖g‖ := by
    by_cases hv0 : v = 0
    · simp only [hv0, norm_zero, mul_zero]; positivity
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have h1 : c₀ * ‖v‖ ^ 2 ≤ (1 + M_q) * ‖g‖ * ‖v‖ := calc
        c₀ * ‖v‖ ^ 2 ≤ (fracSesqForm d s Ω q v v).re :=
          fracSesqForm_diag_re_ge d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re hv_mem
        _ ≤ ‖fracSesqForm d s Ω q v v‖ := Complex.re_le_norm _
        _ = ‖fracSesqForm d s Ω q g v‖ := by rw [hBvv, norm_neg]
        _ ≤ (1 + M_q) * ‖g‖ * ‖v‖ := fracSesqForm_norm_le d s Ω hq_meas hq_bd hM_nn g v
      nlinarith
  have hv_bd : ‖v‖ ≤
      ((1 + M_q) * (1 + fractionalPoincareConst d s R) / fractionalPoincareConst d s R) * ‖g‖ := by
    have h1 : ‖v‖ ≤ c₀⁻¹ * ((1 + M_q) * ‖g‖) := by
      calc ‖v‖ = c₀⁻¹ * (c₀ * ‖v‖) := by field_simp [hc₀.ne']
        _ ≤ c₀⁻¹ * ((1 + M_q) * ‖g‖) := mul_le_mul_of_nonneg_left hv_le (inv_nonneg.mpr hc₀.le)
    have h2 : c₀⁻¹ * ((1 + M_q) * ‖g‖) =
        ((1 + M_q) * (1 + fractionalPoincareConst d s R) / fractionalPoincareConst d s R) *
          ‖g‖ := by
      dsimp only [c₀]; field_simp [hCP.ne']
    linarith
  have hu_eq : u = g + v := by dsimp only [v]; abel
  calc ‖u‖ = ‖g + v‖ := by rw [hu_eq]
    _ ≤ ‖g‖ + ‖v‖ := norm_add_le _ _
    _ ≤ ‖g‖ +
        ((1 + M_q) * (1 + fractionalPoincareConst d s R) / fractionalPoincareConst d s R) *
          ‖g‖ := by linarith
    _ = (1 + (1 + M_q) * (1 + fractionalPoincareConst d s R) / fractionalPoincareConst d s R) *
          ‖g‖ := by ring

/-- **Fractional Dirichlet Problem Well-Posedness (`∀ d ≥ 1`, `∀ 0 < s < 1`):**
for every exterior datum `g : HsSpace d s`, there exists a UNIQUE weak solution `u : HsSpace d s`
with `u - g ∈ H̃^s(Ω)` and `∀ w ∈ H̃^s(Ω), B_q(u, w) = 0`, satisfying the a priori bound. -/
theorem fractional_dirichlet_wellposed (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {Ω : Set (Rd d)}
    (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re) (g : HsSpace d s) :
    ∃! u : HsSpace d s,
      u - g ∈ Htilde d s Ω ∧
      (∀ w ∈ Htilde d s Ω, fracSesqForm d s Ω q u w = 0) ∧
      ‖u‖ ≤ (1 + (1 + M_q) * (1 + fractionalPoincareConst d s R) /
        fractionalPoincareConst d s R) * ‖g‖ := by
  refine ⟨poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g,
    ⟨poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g,
     fun w hw => poissonSol_weak d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g hw,
     poissonSol_norm_le d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g⟩, ?_⟩
  rintro u ⟨hsub, hweak, _⟩
  exact poissonSol_unique d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g u hsub hweak

/-- Exterior Dirichlet-to-Neumann (DtN) sesquilinear form
`Λ_q(g₁, g₂) := B_q(u_{g₁}, g₂)` on `HsSpace d s × HsSpace d s`. -/
def dnForm (d : ℕ) (hd : 1 ≤ d) {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R) {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re) (g₁ g₂ : HsSpace d s) : ℂ :=
  fracSesqForm d s Ω q (poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g₁) g₂

/-- **Exact Fractional Alessandrini Identity (`∀ d ≥ 1`, `∀ 0 < s < 1`, complex `q₁, q₂`):**
$$\Lambda_{q_1}(g_1, g_2) - \Lambda_{q_2}(g_1, g_2)
  = \int_\Omega (q_1(x) - q_2(x))\,u_1(x)\,\overline{u_2^{\mathrm{adj}}(x)}\,dx,$$
where `u₁ = poissonSol q₁ g₁` and `u₂_adj = poissonSol (conj ∘ q₂) g₂`. -/
theorem fractional_alessandrini_identity (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {Ω : Set (Rd d)}
    (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {q₁ q₂ : Rd d → ℂ} {M₁ M₂ : ℝ}
    (hq₁_meas : AEStronglyMeasurable q₁ (volume.restrict Ω))
    (hq₁_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q₁ x‖ ≤ M₁) (hM₁ : 0 ≤ M₁)
    (hq₁_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q₁ x).re)
    (hq₂_meas : AEStronglyMeasurable q₂ (volume.restrict Ω))
    (hq₂_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q₂ x‖ ≤ M₂) (hM₂ : 0 ≤ M₂)
    (hq₂_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q₂ x).re)
    (g₁ g₂ : HsSpace d s) :
    have hq₂'_m : AEStronglyMeasurable (fun x => conj (q₂ x)) (volume.restrict Ω) :=
      Complex.conjCLE.continuous.comp_aestronglyMeasurable hq₂_meas
    have hq₂'_b : ∀ᵐ x ∂(volume.restrict Ω), ‖conj (q₂ x)‖ ≤ M₂ := by
      filter_upwards [hq₂_bd] with x hx; rwa [RCLike.norm_conj]
    have hq₂'_r : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (conj (q₂ x)).re := by
      filter_upwards [hq₂_re] with x hx; simpa only [Complex.conj_re] using hx
    dnForm d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re g₁ g₂ -
      dnForm d hd hs0 hs1 hR hΩ_sub hq₂_meas hq₂_bd hM₂ hq₂_re g₁ g₂ =
      ∫ x in Ω, (q₁ x - q₂ x) *
        (hsToL2 d s (poissonSol d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re g₁) :
          Rd d → ℂ) x *
        conj ((hsToL2 d s (poissonSol d hd hs0 hs1 hR hΩ_sub
          hq₂'_m hq₂'_b hM₂ hq₂'_r g₂) : Rd d → ℂ) x) := by
  intro hq₂'_meas hq₂'_bd hq₂'_re
  set u₁ := poissonSol d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re g₁
  set u₂_dir := poissonSol d hd hs0 hs1 hR hΩ_sub hq₂_meas hq₂_bd hM₂ hq₂_re g₁
  set u₂_adj := poissonSol d hd hs0 hs1 hR hΩ_sub hq₂'_meas hq₂'_bd hM₂ hq₂'_re g₂
  have hu₂_sub : u₂_adj - g₂ ∈ Htilde d s Ω :=
    poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hq₂'_meas hq₂'_bd hM₂ hq₂'_re g₂
  have hdn1 : dnForm d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re g₁ g₂ =
      fracSesqForm d s Ω q₁ u₁ u₂_adj := by
    unfold dnForm
    have h0 := poissonSol_weak d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re g₁ hu₂_sub
    rw [fracSesqForm_sub_right d s Ω hq₁_meas hq₁_bd hM₁] at h0
    exact (sub_eq_zero.mp h0).symm
  have hdn2 : dnForm d hd hs0 hs1 hR hΩ_sub hq₂_meas hq₂_bd hM₂ hq₂_re g₁ g₂ =
      fracSesqForm d s Ω q₂ u₁ u₂_adj := by
    unfold dnForm
    have h0 : fracSesqForm d s Ω q₂ u₂_dir (u₂_adj - g₂) = 0 :=
      poissonSol_weak d hd hs0 hs1 hR hΩ_sub hq₂_meas hq₂_bd hM₂ hq₂_re g₁ hu₂_sub
    rw [fracSesqForm_sub_right d s Ω hq₂_meas hq₂_bd hM₂] at h0
    have hstep1 : fracSesqForm d s Ω q₂ u₂_dir g₂ = fracSesqForm d s Ω q₂ u₂_dir u₂_adj :=
      (sub_eq_zero.mp h0).symm
    have hdiff_mem : u₁ - u₂_dir ∈ Htilde d s Ω := by
      have heq : u₁ - u₂_dir = (u₁ - g₁) - (u₂_dir - g₁) := by abel
      rw [heq]
      exact (Htilde d s Ω).sub_mem
        (poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re g₁)
        (poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hq₂_meas hq₂_bd hM₂ hq₂_re g₁)
    have hstep2 : fracSesqForm d s Ω q₂ (u₁ - u₂_dir) u₂_adj = 0 := by
      apply (starRingEnd ℂ).injective
      rw [map_zero, fracSesqForm_conj d s Ω hq₂_meas hq₂_bd hM₂]
      exact poissonSol_weak d hd hs0 hs1 hR hΩ_sub hq₂'_meas hq₂'_bd hM₂ hq₂'_re g₂ hdiff_mem
    rw [fracSesqForm_sub_left d s Ω hq₂_meas hq₂_bd hM₂] at hstep2
    exact hstep1.trans (sub_eq_zero.mp hstep2).symm
  rw [hdn1, hdn2, fracSesqForm_eq_inner d s Ω hq₁_meas hq₁_bd hM₁,
    fracSesqForm_eq_inner d s Ω hq₂_meas hq₂_bd hM₂]
  have hcancel :
      (⟪u₂_adj, nonlocalMulOp d s u₁⟫_ℂ +
        ⟪lpRestrict d Ω (hsToL2 d s u₂_adj),
          lpMulOp hq₁_meas hq₁_bd hM₁ (lpRestrict d Ω (hsToL2 d s u₁))⟫_ℂ) -
      (⟪u₂_adj, nonlocalMulOp d s u₁⟫_ℂ +
        ⟪lpRestrict d Ω (hsToL2 d s u₂_adj),
          lpMulOp hq₂_meas hq₂_bd hM₂ (lpRestrict d Ω (hsToL2 d s u₁))⟫_ℂ) =
      ⟪lpRestrict d Ω (hsToL2 d s u₂_adj),
        lpMulOp hq₁_meas hq₁_bd hM₁ (lpRestrict d Ω (hsToL2 d s u₁)) -
        lpMulOp hq₂_meas hq₂_bd hM₂ (lpRestrict d Ω (hsToL2 d s u₁))⟫_ℂ := by
    rw [inner_sub_right]; ring
  rw [hcancel, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub
      (lpMulOp hq₁_meas hq₁_bd hM₁ (lpRestrict d Ω (hsToL2 d s u₁)))
      (lpMulOp hq₂_meas hq₂_bd hM₂ (lpRestrict d Ω (hsToL2 d s u₁))),
    lpMulOp_coeFn hq₁_meas hq₁_bd hM₁ (lpRestrict d Ω (hsToL2 d s u₁)),
    lpMulOp_coeFn hq₂_meas hq₂_bd hM₂ (lpRestrict d Ω (hsToL2 d s u₁)),
    lpRestrict_coeFn d Ω (hsToL2 d s u₁),
    lpRestrict_coeFn d Ω (hsToL2 d s u₂_adj)] with x hs h1 h2 hu1 hu2
  rw [RCLike.inner_apply, hs, Pi.sub_apply, h1, h2, hu1, hu2]
  dsimp only [u₁, u₂_adj]
  ring

/-- Continuity of the exterior fractional Laplacian `fracLaplacianExt d s f` on any exterior ball
`ball a (ε / 2)` with `R + ε ≤ ‖a‖` when `f ∈ L¹(ℝᵈ)` vanishes a.e. outside `closedBall 0 R`. -/
lemma fracLaplacianExt_continuousOn (d : ℕ) {s R : ℝ} (hs0 : 0 < s) (_hs1 : s < 1)
    {f : Rd d → ℂ} (hf_int : Integrable f volume)
    (hf_supp : f =ᵐ[volume.restrict (closedBall (0 : Rd d) R)ᶜ] 0)
    {a : Rd d} {ε : ℝ} (hε : 0 < ε) (ha : R + ε ≤ ‖a‖) :
    ContinuousOn (fracLaplacianExt d s f) (ball a (ε / 2)) := by
  unfold fracLaplacianExt
  refine continuousOn_const.mul ?_
  have hcompl : ∀ᵐ y : Rd d ∂volume, y ∈ (closedBall (0 : Rd d) R)ᶜ → f y = 0 :=
    (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mp hf_supp
  have hdist_lb : ∀ x ∈ ball a (ε / 2), ∀ y ∈ closedBall (0 : Rd d) R, ε / 2 ≤ ‖x - y‖ := by
    intro x hx y hy
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_closedBall, dist_zero_right] at hy
    have h1 := norm_sub_norm_le a x
    rw [norm_sub_rev] at h1
    have h2 := norm_sub_norm_le x y
    linarith
  refine continuousOn_of_dominated
    (F := fun x y => f y / ((‖x - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ))
    (bound := fun y => (ε / 2) ^ (-((d : ℝ) + 2 * s)) * ‖f y‖) ?_ ?_
    (hf_int.norm.const_mul _) ?_
  · intro x _
    simp_rw [div_eq_mul_inv]
    exact hf_int.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_norm.comp (continuous_const.sub continuous_id)).measurable.pow_const
          _)).inv.aestronglyMeasurable
  · intro x hx
    filter_upwards [hcompl] with y hy
    by_cases hyB : y ∈ closedBall (0 : Rd d) R
    · rw [norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), div_eq_mul_inv,
        ← Real.rpow_neg (norm_nonneg _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (by linarith : (0 : ℝ) ≤ ε / 2)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) (hdist_lb x hx y hyB) (by positivity))
    · rw [hy hyB, zero_div, norm_zero]; positivity
  · filter_upwards [hcompl] with y hy
    by_cases hyB : y ∈ closedBall (0 : Rd d) R
    · refine continuousOn_const.div ?_ fun x hx => ?_
      · exact (Complex.continuous_ofReal.comp
          ((continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const
            fun _ => Or.inr (by positivity))).continuousOn
      · have hd_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (by linarith) (hdist_lb x hx y hyB)
        exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hd_pos _).ne'
    · have hzero : (fun x => f y / ((‖x - y‖ ^ ((d : ℝ) + 2 * s) : ℝ) : ℂ)) = fun _ => 0 := by
        funext x; rw [hy hyB, zero_div]
      rw [hzero]; exact continuousOn_const

/-- Disjoint-support formula for `fracSesqForm`: when `v ∈ H̃^s(Ω)` (`Ω ⊆ closedBall 0 R`) and
`φ : 𝓢(Rd d, ℂ)` has compact support disjoint from `closedBall 0 R`,
$$B_q(\varphi, v)
  = \int_{\mathbb{R}^d} \varphi(x)\,\overline{(-\Delta)^s_{\mathrm{ext}}(v)(x)}\,dx.$$ -/
lemma fracSesqForm_schwartz_disjoint (d : ℕ) {s R : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 ≤ R)
    {Ω : Set (Rd d)} (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R) {q : Rd d → ℂ}
    {v : HsSpace d s} (hv : v ∈ Htilde d s Ω)
    {φ : 𝓢(Rd d, ℂ)} (hφ_supp : HasCompactSupport (φ : Rd d → ℂ))
    (hdisj : ∀ y ∈ closedBall (0 : Rd d) R, y ∉ tsupport (φ : Rd d → ℂ)) :
    fracSesqForm d s Ω q (schwartzToHs d hs0 hs1 φ) v =
      ∫ x : Rd d, φ x * conj (fracLaplacianExt d s (hsToL2 d s v : Rd d → ℂ) x) := by
  unfold fracSesqForm
  have hpot0 : ∫ x in Ω, q x * (hsToL2 d s (schwartzToHs d hs0 hs1 φ) : Rd d → ℂ) x *
      conj ((hsToL2 d s v : Rd d → ℂ) x) = 0 := by
    have hae : (fun x => q x * (hsToL2 d s (schwartzToHs d hs0 hs1 φ) : Rd d → ℂ) x *
        conj ((hsToL2 d s v : Rd d → ℂ) x)) =ᵐ[volume.restrict Ω] 0 := by
      rw [hsToL2_schwartzToHs]
      have h1 := ae_restrict_of_ae (s := Ω) (φ.coeFn_toLp 2 (volume : Measure (Rd d)))
      have hB : ∀ᵐ x : Rd d ∂(volume.restrict Ω), x ∈ closedBall (0 : Rd d) R :=
        ae_restrict_of_ae_restrict_of_subset hΩ_sub
          (ae_restrict_mem isClosed_closedBall.measurableSet)
      filter_upwards [h1, hB] with x hx hxB
      rw [hx, image_eq_zero_of_notMem_tsupport (hdisj x hxB), mul_zero, zero_mul]
      rfl
    rw [integral_congr_ae hae]
    simp only [Pi.zero_apply, integral_zero]
  have hnl : ∫ ξ : Rd d, (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) *
        (schwartzToHs d hs0 hs1 φ : Rd d → ℂ) ξ * conj ((v : Rd d → ℂ) ξ) =
      ∫ x : Rd d, φ x * conj (fracLaplacianExt d s (hsToL2 d s v : Rd d → ℂ) x) := by
    rw [← disjoint_support_hs_pairing d hs0 hs1 hR hΩ_sub hv hφ_supp hdisj]
    refine integral_congr_ae ?_
    filter_upwards [(volume_absolutelyContinuous_hsMeasure d s).ae_eq
      (schwartzToHs_memLp d hs0 hs1 φ).coeFn_toLp] with ξ hξ
    unfold schwartzToHs
    rw [hξ, SchwartzMap.fourier_coe]
  rw [hnl, hpot0, add_zero]

/-- **Nonlocal Runge Approximation Density (`∀ d ≥ 1`, `∀ 0 < s < 1`, GSU *Analysis & PDE* 2020):**
for ANY nonempty open bounded `Ω ⊆ closedBall 0 R` (`R > 0`) and ANY nonempty open exterior set
`W ⊆ (closedBall 0 R)ᶜ`, the `L²(Ω)` restrictions of Poisson solutions
`{u_φ|_Ω : φ ∈ C_c^∞(W)}` form a **dense** subspace of `Lp ℂ 2 (volume.restrict Ω)`. -/
theorem nonlocal_runge_approximation_density (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_open : IsOpen Ω) (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re)
    {W : Set (Rd d)} (hW_open : IsOpen W) (hW_ne : W.Nonempty)
    (hW_disj : W ⊆ (closedBall (0 : Rd d) R)ᶜ) :
    (Submodule.span ℂ
      {h : Lp ℂ 2 (volume.restrict Ω) |
        ∃ φ : 𝓢(Rd d, ℂ), HasCompactSupport (φ : Rd d → ℂ) ∧
          tsupport (φ : Rd d → ℂ) ⊆ W ∧
          h = lpRestrict d Ω (hsToL2 d s
            (poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re
              (schwartzToHs d hs0 hs1 φ)))}).topologicalClosure = ⊤ := by
  set S : Submodule ℂ (Lp ℂ 2 (volume.restrict Ω)) := Submodule.span ℂ
    {h : Lp ℂ 2 (volume.restrict Ω) |
      ∃ φ : 𝓢(Rd d, ℂ), HasCompactSupport (φ : Rd d → ℂ) ∧
        tsupport (φ : Rd d → ℂ) ⊆ W ∧
        h = lpRestrict d Ω (hsToL2 d s
          (poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re
            (schwartzToHs d hs0 hs1 φ)))}
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf_orth
  -- Step 1: Let v_f := adjointSol q f ∈ H̃^s(Ω). Show B_q(g, v_f) = 0 for every φ ∈ C_c^∞(W)!
  set v_f := adjointSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re f
  have hB_zero : ∀ φ : 𝓢(Rd d, ℂ), HasCompactSupport (φ : Rd d → ℂ) →
      tsupport (φ : Rd d → ℂ) ⊆ W →
      ∫ x : Rd d, φ x * conj (fracLaplacianExt d s (hsToL2 d s v_f.1 : Rd d → ℂ) x) = 0 := by
    intro φ hφ_supp hφ_subW
    have hdisj : ∀ y ∈ closedBall (0 : Rd d) R, y ∉ tsupport (φ : Rd d → ℂ) := fun y hy hyK =>
      hW_disj (hφ_subW hyK) hy
    set g := schwartzToHs d hs0 hs1 φ
    set u := poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g
    have hu_memS : lpRestrict d Ω (hsToL2 d s u) ∈ S :=
      Submodule.subset_span ⟨φ, hφ_supp, hφ_subW, rfl⟩
    have hinner_u : ⟪f, lpRestrict d Ω (hsToL2 d s u)⟫_ℂ = 0 := by
      have h1 := (Submodule.mem_orthogonal S f).mp hf_orth (lpRestrict d Ω (hsToL2 d s u)) hu_memS
      have h2 := congrArg conj h1
      rwa [inner_conj_symm, map_zero] at h2
    have hg_res0 : lpRestrict d Ω (hsToL2 d s g) = 0 := by
      apply Lp.ext
      dsimp only [g]
      rw [hsToL2_schwartzToHs]
      have h1 := lpRestrict_coeFn d Ω (φ.toLp 2 (volume : Measure (Rd d)))
      have h2 := ae_restrict_of_ae (s := Ω) (φ.coeFn_toLp 2 (volume : Measure (Rd d)))
      filter_upwards [h1, h2, ae_restrict_mem hΩ_open.measurableSet,
        Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx1 hx2 hxΩ hx0
      rw [hx1, hx2, hx0]
      exact image_eq_zero_of_notMem_tsupport (hdisj x (hΩ_sub hxΩ))
    have hinner_sub : ⟪f, lpRestrict d Ω (hsToL2 d s (u - g))⟫_ℂ = 0 := by
      rw [map_sub, map_sub, hg_res0, sub_zero]; exact hinner_u
    have hsub_mem : u - g ∈ Htilde d s Ω :=
      poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g
    have hB_sub : fracSesqForm d s Ω q (u - g) v_f.1 = 0 := by
      simpa only [hinner_sub] using
        adjointSol_weak d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re f ⟨u - g, hsub_mem⟩
    have hB_u : fracSesqForm d s Ω q u v_f.1 = 0 :=
      poissonSol_weak d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g v_f.2
    have hB_g : fracSesqForm d s Ω q g v_f.1 = 0 := by
      rw [fracSesqForm_sub_left d s Ω hq_meas hq_bd hM_nn, hB_u, zero_sub, neg_eq_zero] at hB_sub
      exact hB_sub
    rw [← fracSesqForm_schwartz_disjoint d hs0 hs1 hR.le hΩ_sub v_f.2 hφ_supp hdisj]
    exact hB_g
  -- Step 2: Deduce fracLaplacianExt (hsToL2 v_f) = 0 on ball a (ε / 2) ⊆ W!
  obtain ⟨a, haW⟩ := hW_ne
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp hW_open a haW
  have ha_out : R < ‖a‖ := by
    have h := hW_disj haW
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at h
    exact h
  set ε : ℝ := min ε₀ ((‖a‖ - R) / 2)
  have hε : 0 < ε := lt_min hε₀ (by linarith)
  have ha_ge : R + ε ≤ ‖a‖ := by linarith [min_le_right ε₀ ((‖a‖ - R) / 2)]
  have hball_subW : ball a (ε / 2) ⊆ W :=
    (Metric.ball_subset_ball (by linarith : ε / 2 ≤ ε)).trans
      ((Metric.ball_subset_ball (min_le_left _ _)).trans hball₀)
  have hv_supp : (hsToL2 d s v_f.1 : Rd d → ℂ) =ᵐ[volume.restrict (closedBall (0 : Rd d) R)ᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hΩ_sub)
      ((mem_Htilde_iff d s Ω v_f.1).mp v_f.2)
  have hv_int : Integrable (hsToL2 d s v_f.1 : Rd d → ℂ) volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : Rd d) R)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (isCompact_closedBall (0 : Rd d) R).measure_lt_top⟩
    have h1 : IntegrableOn (hsToL2 d s v_f.1 : Rd d → ℂ) (closedBall (0 : Rd d) R) volume :=
      ((Lp.memLp (hsToL2 d s v_f.1)).mono_measure Measure.restrict_le_self).integrable one_le_two
    rw [← integrable_indicator_iff isClosed_closedBall.measurableSet] at h1
    refine h1.congr ?_
    have hcompl : ∀ᵐ y : Rd d ∂volume,
        y ∈ (closedBall (0 : Rd d) R)ᶜ → (hsToL2 d s v_f.1 : Rd d → ℂ) y = 0 :=
      (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mp hv_supp
    filter_upwards [hcompl] with y hy
    by_cases hyB : y ∈ closedBall (0 : Rd d) R
    · rw [indicator_of_mem hyB]
    · rw [indicator_of_notMem hyB, hy hyB]
  have hcont_ext : ContinuousOn (fun x => conj (fracLaplacianExt d s
      (hsToL2 d s v_f.1 : Rd d → ℂ) x)) (ball a (ε / 2)) :=
    Complex.conjCLE.continuous.comp_continuousOn
      (fracLaplacianExt_continuousOn d hs0 hs1 hv_int hv_supp hε ha_ge)
  have hae_ext0 : ∀ᵐ x : Rd d ∂volume, x ∈ ball a (ε / 2) →
      conj (fracLaplacianExt d s (hsToL2 d s v_f.1 : Rd d → ℂ) x) = 0 := by
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hcont_ext.locallyIntegrableOn isOpen_ball.measurableSet) fun ψ hψ_sm hψ_supp hψ_sub => ?_
    let φ : 𝓢(Rd d, ℂ) :=
      (hψ_supp.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hψ_sm)
    have hφ_tsupp : tsupport (φ : Rd d → ℂ) ⊆ W := by
      refine (tsupport_comp_subset Complex.ofReal_zero ψ).trans (hψ_sub.trans hball_subW)
    have h0 := hB_zero φ (hψ_supp.comp_left Complex.ofReal_zero) hφ_tsupp
    rw [← h0]; congr 1
  have hext_zero : ∀ x ∈ ball a (ε / 2),
      fracLaplacianExt d s (hsToL2 d s v_f.1 : Rd d → ℂ) x = 0 := by
    intro x₀ hx₀
    by_contra hne
    have hne_conj : conj (fracLaplacianExt d s (hsToL2 d s v_f.1 : Rd d → ℂ) x₀) ≠ 0 := by
      intro h; exact hne ((starRingEnd ℂ).injective (by rwa [map_zero]))
    let V : Set (Rd d) := ball a (ε / 2) ∩
      (fun x => conj (fracLaplacianExt d s (hsToL2 d s v_f.1 : Rd d → ℂ) x)) ⁻¹' {0}ᶜ
    have hV_open : IsOpen V := hcont_ext.isOpen_inter_preimage isOpen_ball isOpen_ne
    have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨x₀, hx₀, hne_conj⟩
    have hV_zero : volume V = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hae_ext0)
      exact fun himp => hx.2 (himp hx.1)
    rw [hV_zero] at hV_pos
    exact lt_irrefl 0 hV_pos
  -- Step 3: Nonlocal UCP forces v_f = 0!
  have hv_ae0 := fractional_laplacian_ucp_L1 d hd hs0 hs1 hR.le hv_int hv_supp
    (by linarith : 0 < ε / 2) (by linarith : R + ε / 2 ≤ ‖a‖) hext_zero
  have hv_zero : v_f.1 = 0 := by
    apply hsToL2_injective d s
    rw [map_zero]
    apply Lp.ext
    exact hv_ae0.trans (Lp.coeFn_zero ℂ 2 volume).symm
  -- Step 4: Plug v_f = 0 into adjointSol_weak and test against ψ ∈ C_c^∞(Ω) to get f = 0!
  have htest_Ω : ∀ ψ : Rd d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → ∫ x : Rd d, ψ x • conj ((f : Rd d → ℂ) x) = 0 := by
    intro ψ hψ_sm hψ_supp hψ_sub
    let φ : 𝓢(Rd d, ℂ) :=
      (hψ_supp.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hψ_sm)
    have hφ_mem : schwartzToHs d hs0 hs1 φ ∈ Htilde d s Ω :=
      schwartzToHs_mem_Htilde d hs0 hs1 hΩ_open.measurableSet fun x hx => by
        have hnot : x ∉ tsupport ψ := fun h => hx (hψ_sub h)
        change ((ψ x : ℝ) : ℂ) = 0
        rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero]
    have h0 := adjointSol_weak d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re f
      ⟨schwartzToHs d hs0 hs1 φ, hφ_mem⟩
    have hB0 : fracSesqForm d s Ω q (schwartzToHs d hs0 hs1 φ) v_f.1 = 0 := by
      rw [hv_zero, fracSesqForm_eq_inner d s Ω hq_meas hq_bd hM_nn, map_zero, map_zero,
        inner_zero_left, inner_zero_left, add_zero]
    rw [hB0] at h0
    have hinner0 : ⟪f, lpRestrict d Ω (hsToL2 d s (schwartzToHs d hs0 hs1 φ))⟫_ℂ = 0 := h0.symm
    rw [hsToL2_schwartzToHs, L2.inner_def] at hinner0
    have hset_eq : ∫ x in Ω, ψ x • conj ((f : Rd d → ℂ) x) = 0 := by
      rw [← hinner0]
      refine integral_congr_ae ?_
      have h1 := lpRestrict_coeFn d Ω (φ.toLp 2 (volume : Measure (Rd d)))
      have h2 := ae_restrict_of_ae (s := Ω) (φ.coeFn_toLp 2 (volume : Measure (Rd d)))
      filter_upwards [h1, h2] with x hx1 hx2
      rw [RCLike.inner_apply, hx1, hx2, Complex.real_smul]; rfl
    rw [← hset_eq, ← integral_indicator hΩ_open.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hnot : x ∉ tsupport ψ := fun h => hx (hψ_sub h)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
  have hf_loc : LocallyIntegrableOn (fun x => conj ((f : Rd d → ℂ) x)) Ω volume := by
    have : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono hΩ_sub)
          (isCompact_closedBall (0 : Rd d) R).measure_lt_top⟩
    have hint : IntegrableOn (fun x => conj ((f : Rd d → ℂ) x)) Ω volume :=
      ((Lp.memLp f).integrable one_le_two).norm.mono'
        (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
        (Eventually.of_forall fun x => by rw [RCLike.norm_conj])
    exact hint.locallyIntegrableOn
  have hae_f0 : ∀ᵐ x : Rd d ∂volume, x ∈ Ω → conj ((f : Rd d → ℂ) x) = 0 :=
    hΩ_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf_loc htest_Ω
  apply Lp.ext
  have hae_res : (f : Rd d → ℂ) =ᵐ[volume.restrict Ω] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩ_open.measurableSet]
    filter_upwards [hae_f0] with x hx hxΩ
    exact (starRingEnd ℂ).injective (by rw [Pi.zero_apply, map_zero]; exact hx hxΩ)
  exact hae_res.trans (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).symm

/-- **Global Uniqueness for the Fractional Calderón Problem (Ghosh–Salo–Uhlmann, *Analysis &
PDE* 2020, `∀ d ≥ 1`, `∀ 0 < s < 1`):**
let `Ω ⊆ closedBall 0 R` (`R > 0`) be any nonempty open bounded set and let
`W₁, W₂ ⊆ (closedBall 0 R)ᶜ` be ANY two nonempty open exterior measurement sets (arbitrarily
small and arbitrarily located, possibly disjoint). If two bounded measurable complex potentials
`q₁, q₂` with `0 ≤ (qⱼ x).re` a.e. on `Ω` have identical exterior Dirichlet-to-Neumann forms
$$\Lambda_{q_1}(\varphi_1, \varphi_2) = \Lambda_{q_2}(\varphi_1, \varphi_2) \qquad
  \forall \varphi_1 \in C_c^\infty(W_1),\; \varphi_2 \in C_c^\infty(W_2),$$
then `q₁ =ᵐ[volume.restrict Ω] q₂`! -/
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
    (hdn_eq : ∀ (φ₁ φ₂ : 𝓢(Rd d, ℂ)),
      HasCompactSupport (φ₁ : Rd d → ℂ) → tsupport (φ₁ : Rd d → ℂ) ⊆ W₁ →
      HasCompactSupport (φ₂ : Rd d → ℂ) → tsupport (φ₂ : Rd d → ℂ) ⊆ W₂ →
      dnForm d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re
        (schwartzToHs d hs0 hs1 φ₁) (schwartzToHs d hs0 hs1 φ₂) =
      dnForm d hd hs0 hs1 hR hΩ_sub hq₂_meas hq₂_bd hM₂ hq₂_re
        (schwartzToHs d hs0 hs1 φ₁) (schwartzToHs d hs0 hs1 φ₂)) :
    q₁ =ᵐ[volume.restrict Ω] q₂ := by
  have hq₂'_meas : AEStronglyMeasurable (fun x => conj (q₂ x)) (volume.restrict Ω) :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable hq₂_meas
  have hq₂'_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖conj (q₂ x)‖ ≤ M₂ := by
    filter_upwards [hq₂_bd] with x hx; rwa [RCLike.norm_conj]
  have hq₂'_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (conj (q₂ x)).re := by
    filter_upwards [hq₂_re] with x hx; simpa only [Complex.conj_re] using hx
  have hdiff_meas : AEStronglyMeasurable (fun x => q₁ x - q₂ x) (volume.restrict Ω) :=
    hq₁_meas.sub hq₂_meas
  have hdiff_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q₁ x - q₂ x‖ ≤ M₁ + M₂ := by
    filter_upwards [hq₁_bd, hq₂_bd] with x h1 h2
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  let M_diff : Lp ℂ 2 (volume.restrict Ω) →L[ℂ] Lp ℂ 2 (volume.restrict Ω) :=
    lpMulOp hdiff_meas hdiff_bd (add_nonneg hM₁ hM₂)
  -- Step 1: By Alessandrini, ⟪u₂_adj|_Ω, M_diff (u₁|_Ω)⟫ = 0 for all φ₁ ∈ C_c^∞(W₁), φ₂ ∈ C_c^∞(W₂)
  have hpair0 : ∀ (φ₁ φ₂ : 𝓢(Rd d, ℂ)),
      HasCompactSupport (φ₁ : Rd d → ℂ) → tsupport (φ₁ : Rd d → ℂ) ⊆ W₁ →
      HasCompactSupport (φ₂ : Rd d → ℂ) → tsupport (φ₂ : Rd d → ℂ) ⊆ W₂ →
      ⟪lpRestrict d Ω (hsToL2 d s
          (poissonSol d hd hs0 hs1 hR hΩ_sub hq₂'_meas hq₂'_bd hM₂ hq₂'_re
            (schwartzToHs d hs0 hs1 φ₂))),
        M_diff (lpRestrict d Ω (hsToL2 d s
          (poissonSol d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re
            (schwartzToHs d hs0 hs1 φ₁))))⟫_ℂ = 0 := by
    intro φ₁ φ₂ h1s h1w h2s h2w
    have hal := fractional_alessandrini_identity d hd hs0 hs1 hR hΩ_sub
      hq₁_meas hq₁_bd hM₁ hq₁_re hq₂_meas hq₂_bd hM₂ hq₂_re
      (schwartzToHs d hs0 hs1 φ₁) (schwartzToHs d hs0 hs1 φ₂)
    rw [hdn_eq φ₁ φ₂ h1s h1w h2s h2w, sub_self] at hal
    dsimp only [M_diff]
    dsimp only at hal
    rw [inner_lpMulOp]
    trans (∫ x in Ω, (q₁ x - q₂ x) *
      (hsToL2 d s (poissonSol d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re
        (schwartzToHs d hs0 hs1 φ₁)) : Rd d → ℂ) x *
      conj ((hsToL2 d s (poissonSol d hd hs0 hs1 hR hΩ_sub hq₂'_meas hq₂'_bd hM₂ hq₂'_re
        (schwartzToHs d hs0 hs1 φ₂)) : Rd d → ℂ) x))
    · refine integral_congr_ae ?_
      filter_upwards [lpRestrict_coeFn d Ω (hsToL2 d s _),
        lpRestrict_coeFn d Ω (hsToL2 d s _)] with x hx1 hx2
      rw [hx1, hx2]
    · exact hal.symm
  -- Step 2: Runge density on W₂ (for conj ∘ q₂) kills M_diff (u₁|_Ω) for every φ₁ ∈ C_c^∞(W₁)!
  have hdense2 := nonlocal_runge_approximation_density d hd hs0 hs1 hR hΩ_open hΩ_sub
    hq₂'_meas hq₂'_bd hM₂ hq₂'_re hW₂_open hW₂_ne hW₂_disj
  have hM_u1_zero : ∀ φ₁ : 𝓢(Rd d, ℂ),
      HasCompactSupport (φ₁ : Rd d → ℂ) → tsupport (φ₁ : Rd d → ℂ) ⊆ W₁ →
      M_diff (lpRestrict d Ω (hsToL2 d s
        (poissonSol d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re
          (schwartzToHs d hs0 hs1 φ₁)))) = 0 := by
    intro φ₁ h1s h1w
    set w := M_diff (lpRestrict d Ω (hsToL2 d s
      (poissonSol d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re
        (schwartzToHs d hs0 hs1 φ₁))))
    have hw_orth : w ∈ (Submodule.span ℂ
        {h : Lp ℂ 2 (volume.restrict Ω) |
          ∃ φ₂ : 𝓢(Rd d, ℂ), HasCompactSupport (φ₂ : Rd d → ℂ) ∧
            tsupport (φ₂ : Rd d → ℂ) ⊆ W₂ ∧
            h = lpRestrict d Ω (hsToL2 d s
              (poissonSol d hd hs0 hs1 hR hΩ_sub hq₂'_meas hq₂'_bd hM₂ hq₂'_re
                (schwartzToHs d hs0 hs1 φ₂)))})ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      refine Submodule.span_induction ?_ (inner_zero_left w)
        (fun x₁ x₂ _ _ ih1 ih2 => by rw [inner_add_left, ih1, ih2, add_zero])
        (fun c x _ ih => by rw [inner_smul_left, ih, mul_zero]) hy
      rintro _ ⟨φ₂, h2s, h2w, rfl⟩
      exact hpair0 φ₁ φ₂ h1s h1w h2s h2w
    have hbot := Submodule.topologicalClosure_eq_top_iff.mp hdense2
    rw [hbot] at hw_orth
    exact (Submodule.mem_bot ℂ).mp hw_orth
  -- Step 3: Runge density on W₁ (for q₁) kills M_diff h for EVERY h ∈ L²(Ω)!
  have hdense1 := nonlocal_runge_approximation_density d hd hs0 hs1 hR hΩ_open hΩ_sub
    hq₁_meas hq₁_bd hM₁ hq₁_re hW₁_open hW₁_ne hW₁_disj
  have hM_all_zero : ∀ h : Lp ℂ 2 (volume.restrict Ω), M_diff h = 0 := by
    set S₁ := Submodule.span ℂ
      {h : Lp ℂ 2 (volume.restrict Ω) |
        ∃ φ₁ : 𝓢(Rd d, ℂ), HasCompactSupport (φ₁ : Rd d → ℂ) ∧
          tsupport (φ₁ : Rd d → ℂ) ⊆ W₁ ∧
          h = lpRestrict d Ω (hsToL2 d s
            (poissonSol d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re
              (schwartzToHs d hs0 hs1 φ₁)))}
    have hsub_ker : S₁ ≤ LinearMap.ker M_diff.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨φ₁, h1s, h1w, rfl⟩
      exact hM_u1_zero φ₁ h1s h1w
    have hker_closed :
        IsClosed (LinearMap.ker M_diff.toLinearMap : Set (Lp ℂ 2 (volume.restrict Ω))) :=
      M_diff.isClosed_ker
    have hclos_sub : (S₁.topologicalClosure : Set (Lp ℂ 2 (volume.restrict Ω))) ⊆
        (LinearMap.ker M_diff.toLinearMap : Set (Lp ℂ 2 (volume.restrict Ω))) :=
      closure_minimal hsub_ker hker_closed
    intro h
    have hh : h ∈ (S₁.topologicalClosure : Set _) := by rw [hdense1]; trivial
    exact hclos_sub hh
  -- Step 4: Plug h := 1_Ω ∈ L²(Ω) into M_diff h = 0 to conclude q₁ =ᵐ[volume.restrict Ω] q₂!
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono hΩ_sub) (isCompact_closedBall (0 : Rd d) R).measure_lt_top⟩
  have hone_mem : MemLp (fun _ : Rd d => (1 : ℂ)) 2 (volume.restrict Ω) := memLp_const (1 : ℂ)
  have hM1 : M_diff (hone_mem.toLp (fun _ => (1 : ℂ))) = 0 := hM_all_zero _
  have hae_sub0 : (fun x => q₁ x - q₂ x) =ᵐ[volume.restrict Ω] 0 := by
    have h1 := lpMulOp_coeFn hdiff_meas hdiff_bd (add_nonneg hM₁ hM₂)
      (hone_mem.toLp (fun _ => (1 : ℂ)))
    rw [show lpMulOp hdiff_meas hdiff_bd (add_nonneg hM₁ hM₂)
      (hone_mem.toLp (fun _ => (1 : ℂ))) = 0 from hM1] at h1
    filter_upwards [h1, hone_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume.restrict Ω)]
      with x hx1 hx2 hx0
    rw [hx0, hx2, mul_one] at hx1
    exact hx1.symm
  filter_upwards [hae_sub0] with x hx
  exact sub_eq_zero.mp hx

/-- **Pointwise Global Uniqueness Corollary:** if `q₁, q₂` are additionally continuous on the open
set `Ω`, then `q₁ x = q₂ x` for EVERY `x ∈ Ω`. -/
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
    (hdn_eq : ∀ (φ₁ φ₂ : 𝓢(Rd d, ℂ)),
      HasCompactSupport (φ₁ : Rd d → ℂ) → tsupport (φ₁ : Rd d → ℂ) ⊆ W₁ →
      HasCompactSupport (φ₂ : Rd d → ℂ) → tsupport (φ₂ : Rd d → ℂ) ⊆ W₂ →
      dnForm d hd hs0 hs1 hR hΩ_sub
        (hq₁_cont.aestronglyMeasurable hΩ_open.measurableSet) hq₁_bd hM₁ hq₁_re
        (schwartzToHs d hs0 hs1 φ₁) (schwartzToHs d hs0 hs1 φ₂) =
      dnForm d hd hs0 hs1 hR hΩ_sub
        (hq₂_cont.aestronglyMeasurable hΩ_open.measurableSet) hq₂_bd hM₂ hq₂_re
        (schwartzToHs d hs0 hs1 φ₁) (schwartzToHs d hs0 hs1 φ₂)) :
    ∀ x ∈ Ω, q₁ x = q₂ x := by
  have hae := fractional_calderon_gsu_global_uniqueness d hd hs0 hs1 hR hΩ_open hΩ_sub
    hW₁_open hW₁_ne hW₁_disj hW₂_open hW₂_ne hW₂_disj
    (hq₁_cont.aestronglyMeasurable hΩ_open.measurableSet) hq₁_bd hM₁ hq₁_re
    (hq₂_cont.aestronglyMeasurable hΩ_open.measurableSet) hq₂_bd hM₂ hq₂_re hdn_eq
  intro x₀ hx₀
  by_contra hne
  let V : Set (Rd d) := Ω ∩ (fun x => q₁ x - q₂ x) ⁻¹' {0}ᶜ
  have hV_open : IsOpen V := (hq₁_cont.sub hq₂_cont).isOpen_inter_preimage hΩ_open isOpen_ne
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨x₀, hx₀, sub_ne_zero.mpr hne⟩
  have hV_zero : volume V = 0 := by
    have hae' : ∀ᵐ x : Rd d ∂volume, x ∈ Ω → q₁ x = q₂ x :=
      (ae_restrict_iff' hΩ_open.measurableSet).mp hae
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hae')
    exact fun himp => hx.2 (sub_eq_zero.mpr (himp hx.1))
  rw [hV_zero] at hV_pos
  exact lt_irrefl 0 hV_pos

/-- **Exact Harrach–Lin Monotonicity Inequalities (`∀ d ≥ 1`, `∀ 0 < s < 1`):**
for any two real-valued nonnegative bounded measurable potentials `q₁, q₂` on `Ω ⊆ closedBall 0 R`
and ANY exterior datum `g : HsSpace d s`, with `uⱼ = poissonSol qⱼ g`:
$$\int_\Omega (q_1 - q_2)\,\|u_1\|^2
  \le \operatorname{Re}\bigl(\Lambda_{q_1}(g, g) - \Lambda_{q_2}(g, g)\bigr)
  \le \int_\Omega (q_1 - q_2)\,\|u_2\|^2.$$ -/
theorem fractional_calderon_monotonicity (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R) {Ω : Set (Rd d)}
    (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {q₁ q₂ : Rd d → ℝ} {M₁ M₂ : ℝ}
    (hq₁_meas : AEStronglyMeasurable q₁ (volume.restrict Ω))
    (hq₁_bd : ∀ᵐ x ∂(volume.restrict Ω), |q₁ x| ≤ M₁) (hM₁ : 0 ≤ M₁)
    (hq₁_nn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ q₁ x)
    (hq₂_meas : AEStronglyMeasurable q₂ (volume.restrict Ω))
    (hq₂_bd : ∀ᵐ x ∂(volume.restrict Ω), |q₂ x| ≤ M₂) (hM₂ : 0 ≤ M₂)
    (hq₂_nn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ q₂ x)
    (g : HsSpace d s) :
    let q₁C : Rd d → ℂ := fun x => (q₁ x : ℂ)
    let q₂C : Rd d → ℂ := fun x => (q₂ x : ℂ)
    have hq₁C_m : AEStronglyMeasurable q₁C (volume.restrict Ω) :=
      Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hq₁_meas
    have hq₁C_b : ∀ᵐ x ∂(volume.restrict Ω), ‖q₁C x‖ ≤ M₁ := by
      filter_upwards [hq₁_bd] with x hx; simpa [q₁C] using hx
    have hq₁C_r : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q₁C x).re := by
      filter_upwards [hq₁_nn] with x hx; simpa [q₁C] using hx
    have hq₂C_m : AEStronglyMeasurable q₂C (volume.restrict Ω) :=
      Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hq₂_meas
    have hq₂C_b : ∀ᵐ x ∂(volume.restrict Ω), ‖q₂C x‖ ≤ M₂ := by
      filter_upwards [hq₂_bd] with x hx; simpa [q₂C] using hx
    have hq₂C_r : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q₂C x).re := by
      filter_upwards [hq₂_nn] with x hx; simpa [q₂C] using hx
    let u₁ := poissonSol d hd hs0 hs1 hR hΩ_sub hq₁C_m hq₁C_b hM₁ hq₁C_r g
    let u₂ := poissonSol d hd hs0 hs1 hR hΩ_sub hq₂C_m hq₂C_b hM₂ hq₂C_r g
    (∫ x in Ω, (q₁ x - q₂ x) * ‖(hsToL2 d s u₁ : Rd d → ℂ) x‖ ^ 2) ≤
      (dnForm d hd hs0 hs1 hR hΩ_sub hq₁C_m hq₁C_b hM₁ hq₁C_r g g -
       dnForm d hd hs0 hs1 hR hΩ_sub hq₂C_m hq₂C_b hM₂ hq₂C_r g g).re ∧
    (dnForm d hd hs0 hs1 hR hΩ_sub hq₁C_m hq₁C_b hM₁ hq₁C_r g g -
     dnForm d hd hs0 hs1 hR hΩ_sub hq₂C_m hq₂C_b hM₂ hq₂C_r g g).re ≤
      ∫ x in Ω, (q₁ x - q₂ x) * ‖(hsToL2 d s u₂ : Rd d → ℂ) x‖ ^ 2 := by
  intro q₁C q₂C hq₁C_m hq₁C_b hq₁C_r hq₂C_m hq₂C_b hq₂C_r u₁ u₂
  have hupper : ∀ (p₁ p₂ : Rd d → ℝ) {N₁ N₂ : ℝ}
      (hp₁_m : AEStronglyMeasurable p₁ (volume.restrict Ω))
      (hp₁_b : ∀ᵐ x ∂(volume.restrict Ω), |p₁ x| ≤ N₁) (hN₁ : 0 ≤ N₁)
      (hp₁_n : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ p₁ x)
      (hp₂_m : AEStronglyMeasurable p₂ (volume.restrict Ω))
      (hp₂_b : ∀ᵐ x ∂(volume.restrict Ω), |p₂ x| ≤ N₂) (hN₂ : 0 ≤ N₂)
      (hp₂_n : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ p₂ x),
      let p₁C : Rd d → ℂ := fun x => (p₁ x : ℂ)
      let p₂C : Rd d → ℂ := fun x => (p₂ x : ℂ)
      have hp₁C_m : AEStronglyMeasurable p₁C (volume.restrict Ω) :=
        Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hp₁_m
      have hp₁C_b : ∀ᵐ x ∂(volume.restrict Ω), ‖p₁C x‖ ≤ N₁ := by
        filter_upwards [hp₁_b] with x hx; simpa [p₁C] using hx
      have hp₁C_r : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (p₁C x).re := by
        filter_upwards [hp₁_n] with x hx; simpa [p₁C] using hx
      have hp₂C_m : AEStronglyMeasurable p₂C (volume.restrict Ω) :=
        Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hp₂_m
      have hp₂C_b : ∀ᵐ x ∂(volume.restrict Ω), ‖p₂C x‖ ≤ N₂ := by
        filter_upwards [hp₂_b] with x hx; simpa [p₂C] using hx
      have hp₂C_r : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (p₂C x).re := by
        filter_upwards [hp₂_n] with x hx; simpa [p₂C] using hx
      let v₂ := poissonSol d hd hs0 hs1 hR hΩ_sub hp₂C_m hp₂C_b hN₂ hp₂C_r g
      (dnForm d hd hs0 hs1 hR hΩ_sub hp₁C_m hp₁C_b hN₁ hp₁C_r g g -
       dnForm d hd hs0 hs1 hR hΩ_sub hp₂C_m hp₂C_b hN₂ hp₂C_r g g).re ≤
        ∫ x in Ω, (p₁ x - p₂ x) * ‖(hsToL2 d s v₂ : Rd d → ℂ) x‖ ^ 2 := by
    intro p₁ p₂ N₁ N₂ hp₁_m hp₁_b hN₁ hp₁_n hp₂_m hp₂_b hN₂ hp₂_n
      p₁C p₂C hp₁C_m hp₁C_b hp₁C_r hp₂C_m hp₂C_b hp₂C_r v₂
    set v₁ := poissonSol d hd hs0 hs1 hR hΩ_sub hp₁C_m hp₁C_b hN₁ hp₁C_r g
    set w := v₁ - v₂
    have hw_mem : w ∈ Htilde d s Ω := by
      have heq : w = (v₁ - g) - (v₂ - g) := by dsimp only [w]; abel
      rw [heq]
      exact (Htilde d s Ω).sub_mem
        (poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hp₁C_m hp₁C_b hN₁ hp₁C_r g)
        (poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hp₂C_m hp₂C_b hN₂ hp₂C_r g)
    have hdn1 : dnForm d hd hs0 hs1 hR hΩ_sub hp₁C_m hp₁C_b hN₁ hp₁C_r g g =
        fracSesqForm d s Ω p₁C v₁ v₁ := by
      unfold dnForm
      have h0 := poissonSol_weak d hd hs0 hs1 hR hΩ_sub hp₁C_m hp₁C_b hN₁ hp₁C_r g
        (poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hp₁C_m hp₁C_b hN₁ hp₁C_r g)
      rw [fracSesqForm_sub_right d s Ω hp₁C_m hp₁C_b hN₁] at h0
      exact (sub_eq_zero.mp h0).symm
    have hdn2 : dnForm d hd hs0 hs1 hR hΩ_sub hp₂C_m hp₂C_b hN₂ hp₂C_r g g =
        fracSesqForm d s Ω p₂C v₂ v₂ := by
      unfold dnForm
      have h0 := poissonSol_weak d hd hs0 hs1 hR hΩ_sub hp₂C_m hp₂C_b hN₂ hp₂C_r g
        (poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hp₂C_m hp₂C_b hN₂ hp₂C_r g)
      rw [fracSesqForm_sub_right d s Ω hp₂C_m hp₂C_b hN₂] at h0
      exact (sub_eq_zero.mp h0).symm
    have hBw1 : fracSesqForm d s Ω p₁C v₁ w = 0 :=
      poissonSol_weak d hd hs0 hs1 hR hΩ_sub hp₁C_m hp₁C_b hN₁ hp₁C_r g hw_mem
    have hBw2 : fracSesqForm d s Ω p₁C w v₁ = 0 := by
      apply (starRingEnd ℂ).injective
      rw [map_zero, fracSesqForm_conj d s Ω hp₁C_m hp₁C_b hN₁]
      have hconj_eq : (fun x => conj (p₁C x)) = p₁C := by
        funext x; exact Complex.conj_ofReal (p₁ x)
      rw [hconj_eq]; exact hBw1
    have hexpand : fracSesqForm d s Ω p₁C v₂ v₂ =
        fracSesqForm d s Ω p₁C v₁ v₁ + fracSesqForm d s Ω p₁C w w := by
      have hv2_eq : v₂ = v₁ - w := by dsimp only [w]; abel
      conv_lhs => rw [hv2_eq]
      rw [fracSesqForm_sub_left d s Ω hp₁C_m hp₁C_b hN₁ v₁ w (v₁ - w),
        fracSesqForm_sub_right d s Ω hp₁C_m hp₁C_b hN₁ v₁ v₁ w,
        fracSesqForm_sub_right d s Ω hp₁C_m hp₁C_b hN₁ w v₁ w, hBw1, hBw2]
      ring
    have hBww_nn : 0 ≤ (fracSesqForm d s Ω p₁C w w).re := by
      have h := fracSesqForm_diag_re_ge d hd hs0 hs1 hR hΩ_sub hp₁C_m hp₁C_b hN₁ hp₁C_r hw_mem
      have hCP := fractionalPoincareConst_pos d hs0 hs1 hR
      have hnn : 0 ≤ (fractionalPoincareConst d s R / (1 + fractionalPoincareConst d s R)) *
          ‖w‖ ^ 2 := by positivity
      linarith
    have hdiff_eq : (fracSesqForm d s Ω p₁C v₂ v₂ - fracSesqForm d s Ω p₂C v₂ v₂).re =
        ∫ x in Ω, (p₁ x - p₂ x) * ‖(hsToL2 d s v₂ : Rd d → ℂ) x‖ ^ 2 := by
      rw [fracSesqForm_eq_inner d s Ω hp₁C_m hp₁C_b hN₁,
        fracSesqForm_eq_inner d s Ω hp₂C_m hp₂C_b hN₂]
      have hc : (⟪v₂, nonlocalMulOp d s v₂⟫_ℂ +
          ⟪lpRestrict d Ω (hsToL2 d s v₂),
            lpMulOp hp₁C_m hp₁C_b hN₁ (lpRestrict d Ω (hsToL2 d s v₂))⟫_ℂ) -
        (⟪v₂, nonlocalMulOp d s v₂⟫_ℂ +
          ⟪lpRestrict d Ω (hsToL2 d s v₂),
            lpMulOp hp₂C_m hp₂C_b hN₂ (lpRestrict d Ω (hsToL2 d s v₂))⟫_ℂ) =
        ⟪lpRestrict d Ω (hsToL2 d s v₂),
          lpMulOp hp₁C_m hp₁C_b hN₁ (lpRestrict d Ω (hsToL2 d s v₂)) -
          lpMulOp hp₂C_m hp₂C_b hN₂ (lpRestrict d Ω (hsToL2 d s v₂))⟫_ℂ := by
        rw [inner_sub_right]; ring
      rw [hc, L2.inner_def, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
          (lpMulOp hp₁C_m hp₁C_b hN₁ (lpRestrict d Ω (hsToL2 d s v₂)))
          (lpMulOp hp₂C_m hp₂C_b hN₂ (lpRestrict d Ω (hsToL2 d s v₂))),
        lpMulOp_coeFn hp₁C_m hp₁C_b hN₁ (lpRestrict d Ω (hsToL2 d s v₂)),
        lpMulOp_coeFn hp₂C_m hp₂C_b hN₂ (lpRestrict d Ω (hsToL2 d s v₂)),
        lpRestrict_coeFn d Ω (hsToL2 d s v₂)] with x hs h1 h2 hv2
      rw [Complex.reCLM_apply, RCLike.inner_apply, hs, Pi.sub_apply, h1, h2, hv2]
      have hfactor : (p₁C x * (hsToL2 d s v₂ : Rd d → ℂ) x -
          p₂C x * (hsToL2 d s v₂ : Rd d → ℂ) x) * conj ((hsToL2 d s v₂ : Rd d → ℂ) x) =
          (((p₁ x - p₂ x) * ‖(hsToL2 d s v₂ : Rd d → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
        have hmc := Complex.mul_conj' ((hsToL2 d s v₂ : Rd d → ℂ) x)
        calc (p₁C x * (hsToL2 d s v₂ : Rd d → ℂ) x -
              p₂C x * (hsToL2 d s v₂ : Rd d → ℂ) x) * conj ((hsToL2 d s v₂ : Rd d → ℂ) x)
            = (p₁C x - p₂C x) * ((hsToL2 d s v₂ : Rd d → ℂ) x *
                conj ((hsToL2 d s v₂ : Rd d → ℂ) x)) := by ring
          _ = (((p₁ x - p₂ x : ℝ) : ℂ)) * (((‖(hsToL2 d s v₂ : Rd d → ℂ) x‖ ^ 2 : ℝ) : ℂ)) := by
              rw [hmc]; dsimp only [p₁C, p₂C]; push_cast; ring
          _ = (((p₁ x - p₂ x) * ‖(hsToL2 d s v₂ : Rd d → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul]
      rw [hfactor, Complex.ofReal_re]
    rw [hdn1, hdn2]
    have hre_sub : (fracSesqForm d s Ω p₁C v₁ v₁ - fracSesqForm d s Ω p₂C v₂ v₂).re =
        (fracSesqForm d s Ω p₁C v₂ v₂ - fracSesqForm d s Ω p₂C v₂ v₂).re -
        (fracSesqForm d s Ω p₁C w w).re := by
      have h1 : fracSesqForm d s Ω p₁C v₁ v₁ - fracSesqForm d s Ω p₂C v₂ v₂ =
          (fracSesqForm d s Ω p₁C v₂ v₂ - fracSesqForm d s Ω p₂C v₂ v₂) -
          fracSesqForm d s Ω p₁C w w := by linear_combination -hexpand
      rw [h1, Complex.sub_re]
    linarith
  refine ⟨?_, hupper q₁ q₂ hq₁_meas hq₁_bd hM₁ hq₁_nn hq₂_meas hq₂_bd hM₂ hq₂_nn⟩
  have hrev := hupper q₂ q₁ hq₂_meas hq₂_bd hM₂ hq₂_nn hq₁_meas hq₁_bd hM₁ hq₁_nn
  have hneg_int : ∫ x in Ω, (q₂ x - q₁ x) * ‖(hsToL2 d s u₁ : Rd d → ℂ) x‖ ^ 2 =
      -(∫ x in Ω, (q₁ x - q₂ x) * ‖(hsToL2 d s u₁ : Rd d → ℂ) x‖ ^ 2) := by
    rw [← integral_neg]; congr 1; funext x; ring
  have hneg_re : (dnForm d hd hs0 hs1 hR hΩ_sub hq₂C_m hq₂C_b hM₂ hq₂C_r g g -
      dnForm d hd hs0 hs1 hR hΩ_sub hq₁C_m hq₁C_b hM₁ hq₁C_r g g).re =
      -(dnForm d hd hs0 hs1 hR hΩ_sub hq₁C_m hq₁C_b hM₁ hq₁C_r g g -
        dnForm d hd hs0 hs1 hR hΩ_sub hq₂C_m hq₂C_b hM₂ hq₂C_r g g).re := by
    rw [← Complex.neg_re, neg_sub]
  linarith

/-- Exact nonlocal pairing between ANY two Schwartz functions `φ, ψ : 𝓢(Rd d, ℂ)`:
$$\int_{\mathbb{R}^d} (2\pi\|\xi\|)^{2s}\,\mathcal{F}\varphi(\xi)\,\overline{\mathcal{F}\psi(\xi)}
    \,d\xi
  = \int_{\mathbb{R}^d} (-\Delta)^s \varphi(x)\,\overline{\psi(x)}\,dx.$$ -/
lemma schwartz_hs_nonlocal_pairing (d : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (φ ψ : 𝓢(Rd d, ℂ)) :
    ∫ ξ : Rd d, (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * 𝓕 (φ : Rd d → ℂ) ξ *
        conj (𝓕 (ψ : Rd d → ℂ) ξ) =
      ∫ x : Rd d, fracLaplacian s (φ : Rd d → ℂ) x * conj (ψ x) := by
  let hFφ_S : 𝓢(Rd d, ℂ) := 𝓕 φ
  have hhF_eq : (hFφ_S : Rd d → ℂ) = 𝓕 (φ : Rd d → ℂ) := SchwartzMap.fourier_coe φ
  let h_φ : Rd d → ℂ := fun ξ => (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * 𝓕 (φ : Rd d → ℂ) ξ
  have hh_int : Integrable h_φ volume := by
    have hwt_bd : ∀ ξ : Rd d, (2 * π * ‖ξ‖) ^ (2 * s) ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := fun ξ => by
      by_cases hle : 2 * π * ‖ξ‖ ≤ 1
      · have := Real.rpow_le_one (by positivity) hle (by linarith : 0 ≤ 2 * s)
        nlinarith [sq_nonneg (2 * π * ‖ξ‖)]
      · push Not at hle
        have h2 : (2 * π * ‖ξ‖) ^ (2 * s) ≤ (2 * π * ‖ξ‖) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast (2 * π * ‖ξ‖) 2]
          exact Real.rpow_le_rpow_of_exponent_le hle.le (by norm_num; linarith)
        linarith [show (2 * π * ‖ξ‖) ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 by ring]
    have hdom : Integrable (fun ξ : Rd d =>
        ‖hFφ_S ξ‖ + (2 * π) ^ 2 * (‖ξ‖ ^ 2 * ‖hFφ_S ξ‖)) volume :=
      hFφ_S.integrable.norm.add ((hFφ_S.integrable_pow_mul volume 2).const_mul _)
    refine hdom.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · refine ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((measurable_const.mul continuous_norm.measurable).pow_const
          (2 * s)).aestronglyMeasurable)).mul ?_)
      rw [← hhF_eq]; exact hFφ_S.continuous.aestronglyMeasurable
    · dsimp only [h_φ]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← hhF_eq]
      nlinarith [hwt_bd ξ, norm_nonneg (hFφ_S ξ)]
  have hprod_int : Integrable (fun p : Rd d × Rd d =>
      (Real.fourierChar ⟪p.2, p.1⟫_ℝ • h_φ p.2) * conj (ψ p.1)) (volume.prod volume) := by
    have hdom : Integrable (fun p : Rd d × Rd d => ‖ψ p.1‖ * ‖h_φ p.2‖) (volume.prod volume) :=
      ψ.integrable.norm.mul_prod hh_int.norm
    refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (((Real.continuous_fourierChar.comp (continuous_inner.comp
        (continuous_snd.prodMk continuous_fst))).aestronglyMeasurable).smul
        hh_int.aestronglyMeasurable.comp_snd).mul
        (Complex.conjCLE.continuous.comp (ψ.continuous.comp continuous_fst)).aestronglyMeasurable
    · rw [norm_mul, RCLike.norm_conj, Circle.smul_def, smul_eq_mul, norm_mul,
        Circle.norm_coe, one_mul, mul_comm]
  symm
  calc ∫ x : Rd d, fracLaplacian s (φ : Rd d → ℂ) x * conj (ψ x)
      = ∫ x : Rd d, ∫ ξ : Rd d, (Real.fourierChar ⟪ξ, x⟫_ℝ • h_φ ξ) * conj (ψ x) := by
          congr 1; funext x; unfold fracLaplacian; rw [Real.fourierInv_eq, ← integral_mul_const]
    _ = ∫ ξ : Rd d, ∫ x : Rd d, (Real.fourierChar ⟪ξ, x⟫_ℝ • h_φ ξ) * conj (ψ x) :=
          MeasureTheory.integral_integral_swap hprod_int
    _ = ∫ ξ : Rd d, h_φ ξ * conj (𝓕 (ψ : Rd d → ℂ) ξ) := by
          congr 1; funext ξ
          have hchar_int : Integrable (fun x : Rd d =>
              Real.fourierChar (-⟪x, ξ⟫_ℝ) • ψ x) volume := by
            refine ψ.integrable.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
            · exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
                (continuous_id.prodMk continuous_const)).neg).smul
                ψ.continuous).aestronglyMeasurable
            · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
          rw [Real.fourier_eq, conj_integral hchar_int, ← integral_const_mul]
          congr 1; funext x
          rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
            Real.fourierChar_apply, Real.fourierChar_apply, map_mul, ← Complex.exp_conj,
            map_mul, Complex.conj_ofReal, Complex.conj_I, real_inner_comm ξ x]
          have hneg : (((2 * π * -⟪ξ, x⟫_ℝ : ℝ) : ℂ) * -I) =
              (((2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * I) := by push_cast; ring
          rw [hneg]; ring

/-- **Non-Vanishing Interior Field via Nonlocal UCP (`∀ d ≥ 1`, `∀ 0 < s < 1`):**
if `Ω ⊆ closedBall 0 R` (`R > 0`) is open & nonempty, `b : Rd d`, `r > 0` with `R + r < ‖b‖`,
and `φ : 𝓢(Rd d, ℂ)` is ANY nonzero smooth function supported in `closedBall b r`, then the
Poisson solution `u = poissonSol q (schwartzToHs φ)` has strictly positive interior `L²(Ω)` norm:
$$0 < \|u|_{L^2(\Omega)}\|.$$ -/
theorem poissonSol_restrict_ne_zero_of_ne_zero (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {q : Rd d → ℂ} {M_q : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict Ω))
    (hq_bd : ∀ᵐ x ∂(volume.restrict Ω), ‖q x‖ ≤ M_q) (hM_nn : 0 ≤ M_q)
    (hq_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q x).re)
    {b : Rd d} {r : ℝ} (hr : 0 < r) (hbr : R + r < ‖b‖)
    {φ : 𝓢(Rd d, ℂ)} (hφ_sub : tsupport (φ : Rd d → ℂ) ⊆ closedBall b r)
    {x₀ : Rd d} (hx₀ : φ x₀ ≠ 0) :
    0 < ‖lpRestrict d Ω (hsToL2 d s
      (poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re
        (schwartzToHs d hs0 hs1 φ)))‖ := by
  set g := schwartzToHs d hs0 hs1 φ
  set u := poissonSol d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g
  by_contra hle
  push Not at hle
  have hres0 : lpRestrict d Ω (hsToL2 d s u) = 0 :=
    norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  -- Step 1: Show u = g (since u|_Ω = 0 = g|_Ω and u - g ∈ H̃^s(Ω))!
  have hdisj : ∀ y ∈ closedBall (0 : Rd d) R, y ∉ tsupport (φ : Rd d → ℂ) := by
    intro y hy hyK
    have hyb := hφ_sub hyK
    rw [mem_closedBall, dist_zero_right] at hy
    rw [mem_closedBall, dist_eq_norm] at hyb
    have htri := norm_sub_norm_le b y
    rw [norm_sub_rev] at htri
    linarith
  have hu_eq_g : u = g := by
    apply hsToL2_injective d s
    apply Lp.ext
    have h_on_Ω : (hsToL2 d s u : Rd d → ℂ) =ᵐ[volume.restrict Ω] (hsToL2 d s g : Rd d → ℂ) := by
      have h1 := lpRestrict_coeFn d Ω (hsToL2 d s u)
      rw [hres0] at h1
      have h2 := ae_restrict_of_ae (s := Ω) (φ.coeFn_toLp 2 (volume : Measure (Rd d)))
      dsimp only [g]
      rw [hsToL2_schwartzToHs]
      filter_upwards [h1, h2, ae_restrict_mem hΩ_open.measurableSet,
        Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x hx1 hx2 hxΩ hx0
      rw [← hx1, hx0, Pi.zero_apply, hx2,
        image_eq_zero_of_notMem_tsupport (hdisj x (hΩ_sub hxΩ))]
    have h_on_compl : (hsToL2 d s u : Rd d → ℂ) =ᵐ[volume.restrict Ωᶜ]
        (hsToL2 d s g : Rd d → ℂ) := by
      have hsub := (mem_Htilde_iff d s Ω (u - g)).mp
        (poissonSol_sub_mem d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g)
      rw [map_sub] at hsub
      filter_upwards [ae_restrict_of_ae (s := Ωᶜ) (Lp.coeFn_sub (hsToL2 d s u) (hsToL2 d s g)),
        hsub] with x h1 h2
      rw [h1, Pi.sub_apply] at h2
      exact sub_eq_zero.mp h2
    have h1 := (ae_restrict_iff' hΩ_open.measurableSet).mp h_on_Ω
    have h2 := (ae_restrict_iff' hΩ_open.measurableSet.compl).mp h_on_compl
    filter_upwards [h1, h2] with x hx1 hx2
    by_cases hxΩ : x ∈ Ω
    · exact hx1 hxΩ
    · exact hx2 hxΩ
  -- Step 2: Hence fracLaplacian s φ = 0 on Ω!
  have hfl_cont : Continuous (fracLaplacian s (φ : Rd d → ℂ)) := by
    let hFφ_S : 𝓢(Rd d, ℂ) := 𝓕 φ
    have hhF_eq : (hFφ_S : Rd d → ℂ) = 𝓕 (φ : Rd d → ℂ) := SchwartzMap.fourier_coe φ
    have hh_int : Integrable (fun ξ : Rd d =>
        (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * 𝓕 (φ : Rd d → ℂ) ξ) volume := by
      have hwt_bd : ∀ ξ : Rd d, (2 * π * ‖ξ‖) ^ (2 * s) ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := fun ξ => by
        by_cases hle : 2 * π * ‖ξ‖ ≤ 1
        · have := Real.rpow_le_one (by positivity) hle (by linarith : 0 ≤ 2 * s)
          nlinarith [sq_nonneg (2 * π * ‖ξ‖)]
        · push Not at hle
          have h2 : (2 * π * ‖ξ‖) ^ (2 * s) ≤ (2 * π * ‖ξ‖) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast (2 * π * ‖ξ‖) 2]
            exact Real.rpow_le_rpow_of_exponent_le hle.le (by norm_num; linarith)
          linarith [show (2 * π * ‖ξ‖) ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 by ring]
      have hdom : Integrable (fun ξ : Rd d =>
          ‖hFφ_S ξ‖ + (2 * π) ^ 2 * (‖ξ‖ ^ 2 * ‖hFφ_S ξ‖)) volume :=
        hFφ_S.integrable.norm.add ((hFφ_S.integrable_pow_mul volume 2).const_mul _)
      refine hdom.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · refine ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (((measurable_const.mul continuous_norm.measurable).pow_const
            (2 * s)).aestronglyMeasurable)).mul ?_)
        rw [← hhF_eq]; exact hFφ_S.continuous.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← hhF_eq]
        nlinarith [hwt_bd ξ, norm_nonneg (hFφ_S ξ)]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by
        have h1 : Continuous (fun p : Rd d × Rd d => -⟪p.1, p.2⟫_ℝ) :=
          (continuous_inner (𝕜 := ℝ)).neg
        simpa using h1) hh_int
  have hae_fl0 : ∀ᵐ x : Rd d ∂volume, x ∈ Ω → fracLaplacian s (φ : Rd d → ℂ) x = 0 := by
    refine hΩ_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hfl_cont.locallyIntegrable.locallyIntegrableOn Ω)
      fun ψ hψ_sm hψ_supp hψ_sub => ?_
    let ψ_S : 𝓢(Rd d, ℂ) :=
      (hψ_supp.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hψ_sm)
    have hψ_mem : schwartzToHs d hs0 hs1 ψ_S ∈ Htilde d s Ω :=
      schwartzToHs_mem_Htilde d hs0 hs1 hΩ_open.measurableSet fun x hx => by
        change ((ψ x : ℝ) : ℂ) = 0
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψ_sub h)), Complex.ofReal_zero]
    have h0 : fracSesqForm d s Ω q u (schwartzToHs d hs0 hs1 ψ_S) = 0 :=
      poissonSol_weak d hd hs0 hs1 hR hΩ_sub hq_meas hq_bd hM_nn hq_re g hψ_mem
    rw [hu_eq_g] at h0
    unfold fracSesqForm at h0
    have hpot0 : ∫ x in Ω, q x * (hsToL2 d s g : Rd d → ℂ) x *
        conj ((hsToL2 d s (schwartzToHs d hs0 hs1 ψ_S) : Rd d → ℂ) x) = 0 := by
      have hae : (fun x => q x * (hsToL2 d s g : Rd d → ℂ) x *
          conj ((hsToL2 d s (schwartzToHs d hs0 hs1 ψ_S) : Rd d → ℂ) x)) =ᵐ[volume.restrict Ω]
          0 := by
        dsimp only [g]
        rw [hsToL2_schwartzToHs]
        have h1 := ae_restrict_of_ae (s := Ω) (φ.coeFn_toLp 2 (volume : Measure (Rd d)))
        filter_upwards [h1, ae_restrict_mem hΩ_open.measurableSet] with x hx hxΩ
        rw [hx, image_eq_zero_of_notMem_tsupport (hdisj x (hΩ_sub hxΩ)), mul_zero, zero_mul]
        rfl
      rw [integral_congr_ae hae]
      simp only [Pi.zero_apply, integral_zero]
    rw [hpot0, add_zero] at h0
    have hnl : ∫ ξ : Rd d, (((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) *
          (g : Rd d → ℂ) ξ * conj ((schwartzToHs d hs0 hs1 ψ_S : Rd d → ℂ) ξ) =
        ∫ x : Rd d, fracLaplacian s (φ : Rd d → ℂ) x * conj (ψ_S x) := by
      rw [← schwartz_hs_nonlocal_pairing d hs0 hs1 φ ψ_S]
      refine integral_congr_ae ?_
      filter_upwards [(volume_absolutelyContinuous_hsMeasure d s).ae_eq
          (schwartzToHs_memLp d hs0 hs1 φ).coeFn_toLp,
        (volume_absolutelyContinuous_hsMeasure d s).ae_eq
          (schwartzToHs_memLp d hs0 hs1 ψ_S).coeFn_toLp] with ξ h1 h2
      dsimp only [g]
      unfold schwartzToHs
      rw [h1, h2, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    rw [hnl] at h0
    convert h0 using 1
    congr 1; funext x
    change ψ x • fracLaplacian s (φ : Rd d → ℂ) x =
      fracLaplacian s (φ : Rd d → ℂ) x * conj ((ψ x : ℝ) : ℂ)
    rw [Complex.conj_ofReal, Complex.real_smul, mul_comm]
  have hfl_zero_Ω : ∀ x ∈ Ω, fracLaplacian s (φ : Rd d → ℂ) x = 0 := by
    intro x hx
    by_contra hne
    let V : Set (Rd d) := Ω ∩ (fracLaplacian s (φ : Rd d → ℂ)) ⁻¹' {0}ᶜ
    have hV_open : IsOpen V := hfl_cont.continuousOn.isOpen_inter_preimage hΩ_open isOpen_ne
    have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨x, hx, hne⟩
    have hV_zero : volume V = 0 := by
      refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hae_fl0)
      exact fun himp => hy.2 (himp hy.1)
    rw [hV_zero] at hV_pos
    exact lt_irrefl 0 hV_pos
  -- Step 3: Translate φ̃(y) := φ(y + b) (supported in closedBall 0 r) and apply UCP on Ω - b!
  let φ_tr : Rd d → ℂ := fun y => φ (y + b)
  have hφ_tr_cont : Continuous φ_tr := φ.continuous.comp (continuous_id.add continuous_const)
  have hφ_tr_supp : ∀ y ∉ closedBall (0 : Rd d) r, φ_tr y = 0 := fun y hy => by
    dsimp only [φ_tr]
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := hφ_sub hmem
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right] at h1
    exact hy (by rwa [mem_closedBall, dist_zero_right])
  have hF_tr : ∀ ξ : Rd d, 𝓕 φ_tr ξ =
      Real.fourierChar ⟪b, ξ⟫_ℝ • 𝓕 (φ : Rd d → ℂ) ξ := fun ξ =>
    congrFun (VectorFourier.fourierIntegral_comp_add_right
      Real.fourierChar (volume : Measure (Rd d)) (innerₗ (Rd d)) (φ : Rd d → ℂ) b) ξ
  have hF_tr_norm : ∀ ξ : Rd d, ‖𝓕 φ_tr ξ‖ = ‖𝓕 (φ : Rd d → ℂ) ξ‖ := fun ξ => by
    rw [hF_tr ξ, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  let hFφ_S : 𝓢(Rd d, ℂ) := 𝓕 φ
  have hhF_eq : (hFφ_S : Rd d → ℂ) = 𝓕 (φ : Rd d → ℂ) := SchwartzMap.fourier_coe φ
  have hF_tr_int : Integrable (𝓕 φ_tr) volume := by
    refine hFφ_S.integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by
          have h1 : Continuous (fun p : Rd d × Rd d => -⟪p.1, p.2⟫_ℝ) :=
            (continuous_inner (𝕜 := ℝ)).neg
          simpa using h1)
        (φ.integrable.comp_add_right b)).aestronglyMeasurable
    · rw [hF_tr_norm ξ, ← hhF_eq]
  have hF2s_tr_int : Integrable (fun ξ : Rd d => (2 * π * ‖ξ‖) ^ (2 * s) * ‖𝓕 φ_tr ξ‖) volume := by
    have hwt_bd : ∀ ξ : Rd d, (2 * π * ‖ξ‖) ^ (2 * s) ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := fun ξ => by
      by_cases hle : 2 * π * ‖ξ‖ ≤ 1
      · have := Real.rpow_le_one (by positivity) hle (by linarith : 0 ≤ 2 * s)
        nlinarith [sq_nonneg (2 * π * ‖ξ‖)]
      · push Not at hle
        have h2 : (2 * π * ‖ξ‖) ^ (2 * s) ≤ (2 * π * ‖ξ‖) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast (2 * π * ‖ξ‖) 2]
          exact Real.rpow_le_rpow_of_exponent_le hle.le (by norm_num; linarith)
        linarith [show (2 * π * ‖ξ‖) ^ 2 = (2 * π) ^ 2 * ‖ξ‖ ^ 2 by ring]
    have hdom : Integrable (fun ξ : Rd d =>
        ‖hFφ_S ξ‖ + (2 * π) ^ 2 * (‖ξ‖ ^ 2 * ‖hFφ_S ξ‖)) volume :=
      hFφ_S.integrable.norm.add ((hFφ_S.integrable_pow_mul volume 2).const_mul _)
    refine hdom.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((measurable_const.mul continuous_norm.measurable).pow_const
        (2 * s)).aestronglyMeasurable.mul hF_tr_int.norm.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)),
        hF_tr_norm ξ, ← hhF_eq]
      nlinarith [hwt_bd ξ, norm_nonneg (hFφ_S ξ)]
  have hfl_tr : ∀ x : Rd d, fracLaplacian s φ_tr x = fracLaplacian s (φ : Rd d → ℂ) (x + b) := by
    intro x
    unfold fracLaplacian
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    congr 1; funext ξ
    rw [hF_tr ξ, Circle.smul_def, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply]
    have hexp : Complex.exp (((2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * I) *
        Complex.exp (((2 * π * ⟪b, ξ⟫_ℝ : ℝ) : ℂ) * I) =
        Complex.exp (((2 * π * ⟪ξ, x + b⟫_ℝ : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, inner_add_right, real_inner_comm b ξ]
      congr 1; push_cast; ring
    calc Complex.exp (((2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * I) *
          ((((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) *
            (Complex.exp (((2 * π * ⟪b, ξ⟫_ℝ : ℝ) : ℂ) * I) * 𝓕 (φ : Rd d → ℂ) ξ))
        = (Complex.exp (((2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * I) *
            Complex.exp (((2 * π * ⟪b, ξ⟫_ℝ : ℝ) : ℂ) * I)) *
          ((((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * 𝓕 (φ : Rd d → ℂ) ξ) := by ring
      _ = Complex.exp (((2 * π * ⟪ξ, x + b⟫_ℝ : ℝ) : ℂ) * I) *
          ((((2 * π * ‖ξ‖) ^ (2 * s) : ℝ) : ℂ) * 𝓕 (φ : Rd d → ℂ) ξ) := by rw [hexp]
  let W' : Set (Rd d) := (fun x => x + b) ⁻¹' Ω
  have hW'_open : IsOpen W' := hΩ_open.preimage (continuous_id.add continuous_const)
  have hW'_ne : W'.Nonempty := by
    obtain ⟨y, hy⟩ := hΩ_ne
    exact ⟨y - b, by simp [W', hy]⟩
  have hW'_disj : W' ⊆ (closedBall (0 : Rd d) r)ᶜ := by
    intro x hx
    have hxb : x + b ∈ closedBall (0 : Rd d) R := hΩ_sub hx
    rw [mem_closedBall, dist_zero_right] at hxb
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    have htri : ‖b‖ - ‖x + b‖ ≤ ‖x‖ := by
      have h := norm_sub_norm_le b (x + b)
      have heq : b - (x + b) = -x := by abel
      rw [heq, norm_neg] at h
      exact h
    linarith
  have hfl_tr_zero : ∀ x ∈ W', fracLaplacian s φ_tr x = 0 := fun x hx => by
    rw [hfl_tr x]; exact hfl_zero_Ω (x + b) hx
  have hφ_tr_zero := fractional_laplacian_ucp d hd hs0 hs1 hr.le hφ_tr_cont hφ_tr_supp
    hF_tr_int hF2s_tr_int hW'_open hW'_ne hW'_disj hfl_tr_zero
  have h0 := hφ_tr_zero (x₀ - b)
  simp only [φ_tr, sub_add_cancel] at h0
  exact hx₀ h0

/-- **Single-Measurement Explicit Lipschitz Stability for Constant Potentials (`∀ d ≥ 1`,
`∀ 0 < s < 1`):**
given ANY single nonzero exterior source `φ ∈ C_c^∞(closedBall b r)` (`R + r < ‖b‖`) and ANY two
real constant potentials `c₁, c₂ ≥ 0` on a nonempty open bounded `Ω ⊆ closedBall 0 R`, let
`g = schwartzToHs φ` and `uⱼ = poissonSol cⱼ g`. Then
`m := min ‖u₁|_{L²(Ω)}‖² ‖u₂|_{L²(Ω)}‖² > 0` and
$$|c_1 - c_2| \le m^{-1}\,\|\Lambda_{c_1}(g, g) - \Lambda_{c_2}(g, g)\|.$$ -/
theorem fractional_calderon_single_measurement_stability (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
    {b : Rd d} {r : ℝ} (hr : 0 < r) (hbr : R + r < ‖b‖)
    {φ : 𝓢(Rd d, ℂ)} (hφ_sub : tsupport (φ : Rd d → ℂ) ⊆ closedBall b r)
    {x₀ : Rd d} (hx₀ : φ x₀ ≠ 0)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    let g := schwartzToHs d hs0 hs1 φ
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
    let u₁ := poissonSol d hd hs0 hs1 hR hΩ_sub h1m h1b hc₁ h1r g
    let u₂ := poissonSol d hd hs0 hs1 hR hΩ_sub h2m h2b hc₂ h2r g
    let m := min (‖lpRestrict d Ω (hsToL2 d s u₁)‖ ^ 2) (‖lpRestrict d Ω (hsToL2 d s u₂)‖ ^ 2)
    0 < m ∧
      |c₁ - c₂| ≤ m⁻¹ *
        ‖dnForm d hd hs0 hs1 hR hΩ_sub h1m h1b hc₁ h1r g g -
         dnForm d hd hs0 hs1 hR hΩ_sub h2m h2b hc₂ h2r g g‖ := by
  intro g h1m h1b h1r h2m h2b h2r u₁ u₂ m
  have hu₁_pos : 0 < ‖lpRestrict d Ω (hsToL2 d s u₁)‖ :=
    poissonSol_restrict_ne_zero_of_ne_zero d hd hs0 hs1 hR hΩ_open hΩ_ne hΩ_sub
      h1m h1b hc₁ h1r hr hbr hφ_sub hx₀
  have hu₂_pos : 0 < ‖lpRestrict d Ω (hsToL2 d s u₂)‖ :=
    poissonSol_restrict_ne_zero_of_ne_zero d hd hs0 hs1 hR hΩ_open hΩ_ne hΩ_sub
      h2m h2b hc₂ h2r hr hbr hφ_sub hx₀
  have hm_pos : 0 < m := lt_min (sq_pos_of_pos hu₁_pos) (sq_pos_of_pos hu₂_pos)
  refine ⟨hm_pos, ?_⟩
  have hmono := fractional_calderon_monotonicity d hd hs0 hs1 hR hΩ_sub
    (q₁ := fun _ => c₁) (q₂ := fun _ => c₂) (M₁ := c₁) (M₂ := c₂)
    aestronglyMeasurable_const
    (Eventually.of_forall fun _ => by rw [abs_of_nonneg hc₁]) hc₁
    (Eventually.of_forall fun _ => hc₁)
    aestronglyMeasurable_const
    (Eventually.of_forall fun _ => by rw [abs_of_nonneg hc₂]) hc₂
    (Eventually.of_forall fun _ => hc₂)
    g
  have hnorm_sq_eq : ∀ w : HsSpace d s,
      ∫ x in Ω, ‖(hsToL2 d s w : Rd d → ℂ) x‖ ^ 2 = ‖lpRestrict d Ω (hsToL2 d s w)‖ ^ 2 := by
    intro w
    rw [l2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [lpRestrict_coeFn d Ω (hsToL2 d s w)] with x hx; rw [hx]
  have hint1 : ∫ x in Ω, (c₁ - c₂) * ‖(hsToL2 d s u₁ : Rd d → ℂ) x‖ ^ 2 =
      (c₁ - c₂) * ‖lpRestrict d Ω (hsToL2 d s u₁)‖ ^ 2 := by
    rw [integral_const_mul, hnorm_sq_eq]
  have hint2 : ∫ x in Ω, (c₁ - c₂) * ‖(hsToL2 d s u₂ : Rd d → ℂ) x‖ ^ 2 =
      (c₁ - c₂) * ‖lpRestrict d Ω (hsToL2 d s u₂)‖ ^ 2 := by
    rw [integral_const_mul, hnorm_sq_eq]
  set Δ := dnForm d hd hs0 hs1 hR hΩ_sub h1m h1b hc₁ h1r g g -
    dnForm d hd hs0 hs1 hR hΩ_sub h2m h2b hc₂ h2r g g
  have hlb : (c₁ - c₂) * ‖lpRestrict d Ω (hsToL2 d s u₁)‖ ^ 2 ≤ Δ.re := by
    rw [← hint1]; exact hmono.1
  have hub : Δ.re ≤ (c₁ - c₂) * ‖lpRestrict d Ω (hsToL2 d s u₂)‖ ^ 2 := by
    rw [← hint2]; exact hmono.2
  have hprod_le : m * |c₁ - c₂| ≤ ‖Δ‖ := by
    rcases le_total c₂ c₁ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      calc m * (c₁ - c₂) ≤ ‖lpRestrict d Ω (hsToL2 d s u₁)‖ ^ 2 * (c₁ - c₂) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr hle)
        _ = (c₁ - c₂) * ‖lpRestrict d Ω (hsToL2 d s u₁)‖ ^ 2 := mul_comm _ _
        _ ≤ Δ.re := hlb
        _ ≤ ‖Δ‖ := Complex.re_le_norm Δ
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      calc m * (c₂ - c₁) ≤ ‖lpRestrict d Ω (hsToL2 d s u₂)‖ ^ 2 * (c₂ - c₁) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hle)
        _ = -((c₁ - c₂) * ‖lpRestrict d Ω (hsToL2 d s u₂)‖ ^ 2) := by ring
        _ ≤ -Δ.re := neg_le_neg hub
        _ = (-Δ).re := (Complex.neg_re Δ).symm
        _ ≤ ‖-Δ‖ := Complex.re_le_norm (-Δ)
        _ = ‖Δ‖ := norm_neg Δ
  calc |c₁ - c₂| = m⁻¹ * (m * |c₁ - c₂|) := by field_simp [hm_pos.ne']
    _ ≤ m⁻¹ * ‖Δ‖ := mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hm_pos.le)

/-- **Master Capstone — Fractional Calderón Problem (Ghosh–Salo–Uhlmann, *Analysis & PDE* 2020)
for ALL `d ≥ 1` and ALL `0 < s < 1`:**
packages all five pillars in one unified theorem:
1. Exact Fourier–Heat–Gagliardo symbol equivalence and explicit Fractional Poincaré on `H̃^s(Ω)`.
2. Unrestricted Nonlocal Unique Continuation Principle (`fractional_laplacian_ucp`).
3. Fractional Dirichlet well-posedness and exact Alessandrini identity.
4. Nonlocal Runge approximation density in `L²(Ω)` from any nonempty open exterior `W₁`.
5. Global GSU uniqueness (`q₁ =ᵐ[volume.restrict Ω] q₂`) from ANY two nonempty open exterior
   sets `W₁, W₂ ⊆ (closedBall 0 R)ᶜ`, PLUS explicit existence of a single bump source in `W₁`
   giving single-measurement Lipschitz stability for all nonnegative constant potentials. -/
theorem fractional_calderon_gsu_capstone (d : ℕ) (hd : 1 ≤ d) {s R : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hR : 0 < R)
    {Ω : Set (Rd d)} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_sub : Ω ⊆ closedBall (0 : Rd d) R)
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
    (hq₂_re : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ (q₂ x).re) :
    -- (1) Explicit Fractional Poincaré on H̃^s(Ω)
    (∀ u ∈ Htilde d s Ω,
      fractionalPoincareConst d s R * ‖hsToL2 d s u‖ ^ 2 ≤
        ∫ ξ : Rd d, (2 * π * ‖ξ‖) ^ (2 * s) * ‖(u : Rd d → ℂ) ξ‖ ^ 2) ∧
    -- (2) Fractional Dirichlet well-posedness for q₁
    (∀ g : HsSpace d s, ∃! u : HsSpace d s,
      u - g ∈ Htilde d s Ω ∧
      (∀ w ∈ Htilde d s Ω, fracSesqForm d s Ω q₁ u w = 0) ∧
      ‖u‖ ≤ (1 + (1 + M₁) * (1 + fractionalPoincareConst d s R) /
        fractionalPoincareConst d s R) * ‖g‖) ∧
    -- (3) Nonlocal Runge density from W₁ into L²(Ω)
    ((Submodule.span ℂ
      {h : Lp ℂ 2 (volume.restrict Ω) |
        ∃ φ : 𝓢(Rd d, ℂ), HasCompactSupport (φ : Rd d → ℂ) ∧
          tsupport (φ : Rd d → ℂ) ⊆ W₁ ∧
          h = lpRestrict d Ω (hsToL2 d s
            (poissonSol d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re
              (schwartzToHs d hs0 hs1 φ)))}).topologicalClosure = ⊤) ∧
    -- (4) Global GSU uniqueness from partial exterior data on W₁ × W₂
    ((∀ (φ₁ φ₂ : 𝓢(Rd d, ℂ)),
        HasCompactSupport (φ₁ : Rd d → ℂ) → tsupport (φ₁ : Rd d → ℂ) ⊆ W₁ →
        HasCompactSupport (φ₂ : Rd d → ℂ) → tsupport (φ₂ : Rd d → ℂ) ⊆ W₂ →
        dnForm d hd hs0 hs1 hR hΩ_sub hq₁_meas hq₁_bd hM₁ hq₁_re
          (schwartzToHs d hs0 hs1 φ₁) (schwartzToHs d hs0 hs1 φ₂) =
        dnForm d hd hs0 hs1 hR hΩ_sub hq₂_meas hq₂_bd hM₂ hq₂_re
          (schwartzToHs d hs0 hs1 φ₁) (schwartzToHs d hs0 hs1 φ₂)) →
      q₁ =ᵐ[volume.restrict Ω] q₂) ∧
    -- (5) Explicit single exterior bump source in W₁ for single-measurement stability
    (∃ φ : 𝓢(Rd d, ℂ), HasCompactSupport (φ : Rd d → ℂ) ∧ tsupport (φ : Rd d → ℂ) ⊆ W₁ ∧
      ∀ (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂),
        let g := schwartzToHs d hs0 hs1 φ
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
        let u₁ := poissonSol d hd hs0 hs1 hR hΩ_sub h1m h1b hc₁ h1r g
        let u₂ := poissonSol d hd hs0 hs1 hR hΩ_sub h2m h2b hc₂ h2r g
        let m := min (‖lpRestrict d Ω (hsToL2 d s u₁)‖ ^ 2)
          (‖lpRestrict d Ω (hsToL2 d s u₂)‖ ^ 2)
        0 < m ∧
          |c₁ - c₂| ≤ m⁻¹ *
            ‖dnForm d hd hs0 hs1 hR hΩ_sub h1m h1b hc₁ h1r g g -
             dnForm d hd hs0 hs1 hR hΩ_sub h2m h2b hc₂ h2r g g‖) := by
  refine ⟨fun u hu => fractional_poincare_on_Htilde d hd hs0 hs1 hR hΩ_sub hu,
    fun g => fractional_dirichlet_wellposed d hd hs0 hs1 hR hΩ_sub
      hq₁_meas hq₁_bd hM₁ hq₁_re g,
    nonlocal_runge_approximation_density d hd hs0 hs1 hR hΩ_open hΩ_sub
      hq₁_meas hq₁_bd hM₁ hq₁_re hW₁_open hW₁_ne hW₁_disj,
    fun hdn => fractional_calderon_gsu_global_uniqueness d hd hs0 hs1 hR hΩ_open hΩ_sub
      hW₁_open hW₁_ne hW₁_disj hW₂_open hW₂_ne hW₂_disj
      hq₁_meas hq₁_bd hM₁ hq₁_re hq₂_meas hq₂_bd hM₂ hq₂_re hdn, ?_⟩
  -- Construct an explicit ContDiffBump source φ supported inside ball b r ⊆ W₁
  obtain ⟨b, hbW⟩ := hW₁_ne
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp hW₁_open b hbW
  have hb_out : R < ‖b‖ := by
    have h := hW₁_disj hbW
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at h
    exact h
  set r : ℝ := min (ε₀ / 2) ((‖b‖ - R) / 2)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hbr : R + r < ‖b‖ := by linarith [min_le_right (ε₀ / 2) ((‖b‖ - R) / 2)]
  have hcb_sub : closedBall b r ⊆ W₁ :=
    (Metric.closedBall_subset_ball (by linarith [min_le_left (ε₀ / 2) ((‖b‖ - R) / 2)])).trans
      hball₀
  let cb : ContDiffBump b := ⟨r / 2, r, by linarith, by linarith⟩
  let φ : 𝓢(Rd d, ℂ) :=
    (cb.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp cb.contDiff)
  have hφ_tsupp_cb : tsupport (φ : Rd d → ℂ) ⊆ closedBall b r := by
    have h1 := tsupport_comp_subset Complex.ofReal_zero (cb : Rd d → ℝ)
    rw [cb.tsupport_eq] at h1
    exact h1
  have hφ_b : φ b ≠ 0 := by
    change ((cb b : ℝ) : ℂ) ≠ 0
    rw [cb.one_of_mem_closedBall (Metric.mem_closedBall_self (by linarith : (0 : ℝ) ≤ r / 2))]
    norm_num
  refine ⟨φ, cb.hasCompactSupport.comp_left Complex.ofReal_zero, hφ_tsupp_cb.trans hcb_sub,
    fun c₁ c₂ hc₁ hc₂ => ?_⟩
  exact fractional_calderon_single_measurement_stability d hd hs0 hs1 hR hΩ_open hΩ_ne hΩ_sub
    hr hbr hφ_tsupp_cb hφ_b hc₁ hc₂

end FractionalCalderonGSU

end FractionalCalderonGSU


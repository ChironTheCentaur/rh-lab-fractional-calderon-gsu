# Fractional Calderón Problem (Ghosh–Salo–Uhlmann 2020 & Harrach–Lin 2019) in Lean 4

Standalone, Mathlib-only Lean 4 (`v4.36.0`) end-to-end formalization of the **Fractional Calderón
Problem** for the nonlocal Schrödinger equation

$$(-\Delta)^s u + q\,u = 0 \quad \text{in } \Omega \subset \mathbb{R}^d, \qquad u = g \quad \text{in } \mathbb{R}^d \setminus \Omega$$

for **every dimension $d \ge 1$** and **every fractional exponent $0 < s < 1$** (including the
half-Laplacian $s = 1/2$), with zero `sorry`, zero black-box PDE hypotheses, and strictly standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Test-Space Notes

- **Sobolev test space:** Lean defines $\widetilde{H}^s_{\mathrm{ae}}(\Omega) = \{u \in H^s(\mathbb{R}^d) : u = 0 \text{ a.e. on } \Omega^c\}$ (`IsHtilde`). On **bounded Lipschitz (or smooth) open domains $\Omega$**, $C_c^\infty(\Omega)$ is dense in $\widetilde{H}^s_{\mathrm{ae}}(\Omega)$, so this coincides identically with the closure $\overline{C_c^\infty(\Omega)}^{H^s(\mathbb{R}^d)}$ used in Ghosh–Salo–Uhlmann (2020) and Harrach–Lin (2019). On irregular domains with measure-zero interior slits (when $s > 1/2$), $\widetilde{H}^s_{\mathrm{ae}}(\Omega)$ can be strictly larger than $\overline{C_c^\infty(\Omega)}^{H^s(\mathbb{R}^d)}$.
- **Measurability & exterior geometry:** All theorems require $\Omega \subseteq \overline{B(0, R)}$ to be measurable (or open). Runge density and global/pointwise uniqueness require the nonempty open exterior measurement sets $W, W_1, W_2 \subseteq (\overline{B(0, R)})^c$ to lie outside the enclosing ball $\overline{B(0, R)}$ (excluding exterior cavities inside $\overline{B(0, R)}$).
- **Single-measurement stability:** `fractional_calderon_single_measurement_stability` specializes Harrach–Lin's two-sided monotonicity inequalities to two nonnegative constant potentials $c_1, c_2 \ge 0$, yielding a pair-dependent floor $m = \min(\int_\Omega |u_1|^2, \int_\Omega |u_2|^2) > 0$ for any **nonzero smooth compactly supported (Schwartz) exterior source** $\varphi \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$ supported in a closed ball $\overline{B(b, r)}$ strictly separated from the enclosing ball $\overline{B(0, R)}$ by $R + r < \|b\|$.

## Main Theorems (`Palomar/Challenge.lean`)

1. `fractional_poincare_inequality` — Explicit fractional Poincaré inequality on $\widetilde{H}^s_{\mathrm{ae}}(\Omega)$ for measurable $\Omega \subseteq \overline{B_R}$.
2. `fractional_dirichlet_wellposed` — Unique weak Lax–Milgram well-posedness for measurable $\Omega \subseteq \overline{B_R}$ and all bounded measurable accretive potentials $q \in L^\infty(\Omega, \mathbb{C})$ ($\operatorname{Re} q \ge 0$).
3. `nonlocal_runge_approximation_density` — Ghosh–Salo–Uhlmann (*Analysis & PDE* 2020) nonlocal Runge approximation density in $L^2(\Omega)$ from nonempty open exterior sets $W \subseteq \overline{B_R}^c$ outside the enclosing ball, using smooth compactly supported Schwartz exterior sources.
4. `fractional_calderon_gsu_global_uniqueness` — Global $L^\infty(\Omega)$ uniqueness $q_1 = q_2$ a.e. from exterior Dirichlet-to-Neumann forms on nonempty open exterior sets $W_1, W_2 \subseteq \overline{B_R}^c$ outside the enclosing ball.
5. `fractional_calderon_gsu_pointwise_uniqueness` — Pointwise uniqueness $q_1(x) = q_2(x)$ for all $x \in \Omega$ when $q_1, q_2$ are continuous on open $\Omega \subseteq \overline{B_R}$.
6. `fractional_calderon_monotonicity` — Harrach–Lin (2019) exact two-sided monotonicity inequalities for real nonnegative bounded measurable potentials on measurable $\Omega \subseteq \overline{B_R}$.
7. `fractional_calderon_single_measurement_stability` — Constant-potential specialization of Harrach–Lin (2019) monotonicity: for any nonzero smooth compactly supported (Schwartz) exterior source $\varphi \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$ supported in $\overline{B(b, r)}$ with $R + r < \|b\|$ and nonnegative constants $c_1, c_2 \ge 0$, the pair-dependent floor $m = \min(\int_\Omega |u_1|^2, \int_\Omega |u_2|^2) > 0$ satisfies $|c_1 - c_2| \le m^{-1} \|B_{c_1}(u_1, \varphi) - B_{c_2}(u_2, \varphi)\|$.

## Verification

```bash
lake exe cache get
python3 check.py
lake build Palomar.Challenge
```

## References

1. T. Ghosh, M. Salo, and G. Uhlmann, *The Calderón problem for the fractional Schrödinger equation*,
   Analysis & PDE **13** (2020), no. 2, 455–475,
   [doi:10.2140/apde.2020.13.455](https://doi.org/10.2140/apde.2020.13.455).
2. B. Harrach and Y.-H. Lin, *Monotonicity-based inversion of the fractional Schrödinger equation I.
   Positive potentials*, SIAM J. Math. Anal. **51** (2019), no. 4, 3092–3111,
   [doi:10.1137/18M1166298](https://doi.org/10.1137/18M1166298).

## License

Apache License 2.0 (see `LICENSE` and `NOTICE`). Author: Skyler Niedzielski.

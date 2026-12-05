# Conformal L^p Non-Rigidity, Twisted Mobius Concentration, and Bounded-Degree Torus Dichotomy on Closed Riemannian Manifolds

This repository contains a complete, self-contained Lean 4 (`v4.35.0-rc2` /
Mathlib) negative resolution of MathOverflow Question 292695 (*"Conformal $L^p$
rigidity of Riemannian manifolds"*, posed by Asaf Shachar on February 11, 2018),
together with a companion 26-page AMS LaTeX paper
(`paper/mathoverflow_292695.tex` and `paper/mathoverflow_292695.pdf`).

## Main Results

Let $(\mathcal{M}, \mathfrak{g})$ and $(\mathcal{N}, \mathfrak{h})$ be compact,
connected, oriented, smooth $d$-dimensional Riemannian manifolds (possibly with
boundary) with $d \ge 2$, and consider the conformal $L^p$ distortion energy
$E_p(f) = \int_{\mathcal{M}} \mathrm{dist}^p(df_x, \mathrm{CO}(\mathfrak{g}_x, \mathfrak{h}_{f(x)}))\,\mathrm{dVol}_{\mathfrak{g}}$
over smooth immersions $f \in \mathcal{F}$. MathOverflow Question 292695 asks
whether $\inf_{f \in \mathcal{F}} E_p(f) = 0$ for supercritical $p > d$ implies
the existence of a smooth conformal immersion $\mathcal{M} \to \mathcal{N}$. We
prove that conformal $L^p$ rigidity fails even on closed (compact, boundaryless)
connected oriented manifolds in every dimension $d \ge 2$ and for every exponent
$p > 0$:

1. **Fiberwise conformal distance, signed-SVD formula, and 2D convexity**
   (`distToCO_chart_invariant` at `#L240`, `distToCO_basic_properties` at
   `#L325`, `distToCO_euclidean_sq_eq_signed_svd` at `#L763`,
   `distToCO_fin_two_sq_and_convex` at `#L875`, and
   `pointwiseDistortion_eq_chart` at `#L967`): intrinsic chart invariance,
   $1$-Lipschitz continuity, positive $1$-homogeneity, zero locus
   $\{0\} \cup \mathrm{CO}(G, H)$, exact all-dimension signed-SVD formula
   $\mathrm{dist}^2(A, \mathrm{CO}(I_d, I_d)) = \|A\|_{\mathrm{F}}^2 - \tau_+(A)^2 / d$,
   and global convexity of $A \mapsto \mathrm{dist}^p(A, \mathrm{CO}(I_2, I_2))$
   for all $p \ge 1$.
2. **Weyl and Cotton obstructions, logarithmic-whitening twisted Mobius decay,
   and closed-sphere diffeomorphism disproof**
   (`weylTensor_weylObstructionMetric_zero` at `#L1608`,
   `not_localConformalImmersion_weylObstruction` at `#L1668`,
   `cottonTensor_cottonObstructionMetric_zero` at `#L2023`,
   `not_localConformalImmersion_cottonObstruction` at `#L2049`,
   `mobiusDilation_isSmoothOrientedDiffeo` at `#L4848`,
   `closed_sphere_universal_diffeo_energy_decay` at `#L4864`,
   `closed_sphere_universal_diffeo_inf_zero` at `#L4883`, and
   `closed_sphere_diffeo_disproof_all_dim` at `#L4895`): for every stereographic
   metric $\mathfrak{g}$ on $\mathbb{S}^d$ ($d \ge 2$), twisting the Mobius
   dilations $\psi_\lambda$ by a global orientation-preserving Hadamard
   logarithmic-whitening diffeomorphism $\Phi \in \mathrm{Diff}_+^\infty(\mathbb{S}^d)$
   yields $E_p(\psi_\lambda \circ \Phi) = O(\lambda^{-d})$ ($p > d$),
   $O(\lambda^{-d} \log \lambda)$ ($p = d$), and $O(\lambda^{-p})$ ($0 < p < d$),
   while explicit Cotton ($d = 3$, $C_{001}(0) = -1/12$) and Weyl ($d \ge 4$,
   $W_{0202}(0) = -(d - 3)/(2(d - 1))$) curvature obstructions prevent any local
   conformal immersion into the round sphere.
3. **Exact three-regime untwisted Mobius Beta asymptotics**
   (`integral_one_add_norm_sq_rpow` at `#L2494`, `roundSphere_volume` at
   `#L7557`, `untwisted_mobius_superhalf_limit` at `#L7568`,
   `untwisted_mobius_critical_half_limit` at `#L7588`,
   `untwisted_mobius_subhalf_limit` at `#L7605`,
   `untwisted_mobius_tendsto_zero_iff` at `#L7619`, and
   `deformedSphere_southPole_invariants_and_divergence` at `#L7633`): answering
   the follow-up question of `C M`, we evaluate the exact limits of
   $E_p(\psi_\lambda)$ for $p > d/2$, $p = d/2$, and $0 < p < d/2$, proving
   $E_p(\psi_\lambda) \to 0$ if and only if $p < d$ or $\delta_S = 0$, and
   $E_p(\psi_\lambda) \sim c_{d,p}\,\delta_S^p\,\rho_S\,\lambda^{p-d} \to +\infty$
   when $p > d$ and $\delta_S > 0$.
4. **Closed flat two-torus dichotomy, bounded-degree rigidity, and unified
   disproof** (`flatTorus_conformalImmersion_iff` at `#L6344`,
   `flatTorus_universal_covering_inf_zero` at `#L6356`,
   `flatTorus_pell_disproof` at `#L6369`, `flatTorus_diffeo_energy_isLeast` at
   `#L6392`, `flatTorus_bounded_degree_rigidity` at `#L6405`,
   `mathoverflow_292695_closed_all_dim` at `#L7671`, and
   `mathoverflow_292695_disproof` at `#L7706`): on rectangular flat tori
   $\mathbb{T}(L_1) \to \mathbb{T}(L_2)$, a conformal immersion exists iff
   $L_2 / L_1 \in \mathbb{Q}$ or $L_1 L_2 \in \mathbb{Q}$, unbounded-degree
   Diophantine and Pell coverings drive $E_p \to 0$ for all $p > 0$, yet for all
   $p \ge 1$ the exact minimum is attained over $\mathrm{Diff}_+^\infty$ and over
   every bounded-degree class $\{|\deg f| \le D\}$, restoring strict conformal
   $L^p$ rigidity at bounded degree.

## Repository Layout

- `Mathoverflow292695.lean` -- complete Lean 4 proof (7,726 lines, 7 public
  Mathlib imports, 45 public definitions, 27 exported theorems, and 442 private
  helper declarations; zero `sorry`, zero `decide` or `native_decide`, zero
  heartbeat overrides, standard axioms `propext`, `Classical.choice`, and
  `Quot.sound` only).
- `Challenge.lean` and `Solution.lean` -- comparator challenge (verbatim public
  definitions and 27 theorem statements) and solution entry point, configured in
  `comparator.json`.
- `paper/mathoverflow_292695.tex` and `paper/mathoverflow_292695.pdf` --
  26-page AMS LaTeX exposition with declaration-to-line index.
- `formalization.yaml` -- project metadata and 27-theorem alignment manifest
  (`v0.4` schema).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, and `docbuild/` --
  Lake package and documentation build configuration (`leanprover/lean4:v4.35.0-rc2`).
- `scripts/`, `test/`, and `.github/workflows/` -- source, metadata, and
  comparator verification tooling.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py Mathoverflow292695.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under
the Apache License 2.0 (see `LICENSE`).

## Registry

Prepared for submission via https://submit.palomar-registry.org/.

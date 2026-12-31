# KawasakiLean

Lean 4 proofs accompanying Qi Zhang’s [*Stochastic Cahn–Hilliard Equation and Canonical Φ⁴₂ Gibbs Measure from Two-Dimensional Ising–Kac–Kawasaki Dynamics*](paper/Kawasaki_T2_dynamical_proof.tex).

The project studies the scaling limit of the spin field at fixed magnetization. The critical regime leads to the renormalized stochastic Cahn–Hilliard equation. In the stable Gaussian regime the limiting equation is linear.

[Proof map](ProofMap.md) · [Main theorem](Kawasaki/Manuscript.lean#L32) · [Critical estimates](Kawasaki/CriticalStatic.lean#L66) · [Verification log](verification.log)

## Reproduce the checks

Use Git, Bash and [Lean with Elan](https://lean-lang.org/install/). Run the commands from the directory containing `lakefile.toml`. The [toolchain](lean-toolchain) selects Lean 4.28.0. The [manifest](lake-manifest.json) pins mathlib v4.28.0 at `8f9d9cff6bd728b17a24e163c9402775d9e6a365` and records the remaining dependency revisions.

```sh
lake exe cache get
bash verify.sh
```

The first command downloads the [mathlib build cache](https://leanprover-community.github.io/install/project.html). Keep the manifest unchanged and the manuscript in place so the audit can check the source links. The [verification script](verify.sh) stops on the first failed command. A successful run ends with the following line.

```text
Project audit and fresh Lean kernel replay passed.
```

For a shorter check during development, run the first two steps below. The last step replays the imported declarations, including dependencies, in a fresh environment using Lean’s own kernel.

```sh
lake build Kawasaki
lake env lean Audit.lean
lake env leanchecker --fresh -v Kawasaki
```

## Read the proofs

The [proof map](ProofMap.md) covers 4 theorems, 12 propositions, 34 lemmas and 2 corollaries. It links each statement to its source lines and the relevant Lean declarations. Some arguments use a different proof from the one in the paper.

| Result | Lean entry point |
| --- | --- |
| Theorem 1.1 in both temperature regimes | [`Kawasaki.thm_main`](Kawasaki/Manuscript.lean#L32) |
| Critical case with the paper’s normalization | [`Kawasaki.CriticalProfile.thm_main`](Kawasaki/NormalizedMain.lean#L18) |
| Proposition 4.1 at criticality | [`Kawasaki.RadialProfile.critical_estimates`](Kawasaki/CriticalStatic.lean#L66) |
| Convergence on finite windows in the two Skorokhod spaces | [`MicroscopicLimit`](Kawasaki/MicroscopicLimit.lean#L22) |
| Equilibrium and general initial laws | [`EquilibriumConclusion`](Kawasaki/EquilibriumConclusion.lean#L33) and [`InitialConclusion`](Kawasaki/InitialConclusion.lean#L22) |
| Martingale solutions, path regularity and the conserved mean | [`def_martingale_iff`](Kawasaki/MartingaleDefinition.lean#L16) |

### Hypotheses of the main theorem

The inputs specify a smooth radial kernel, a cutoff, diverging grid sizes, positive scaling parameters, admissible magnetization sectors with a limiting rescaled mean, the sampled Kac kernels and the [temperature regime](Kawasaki/DynamicalLimit.lean#L21). For nonequilibrium initial laws the theorem assumes convergence of the initial fields and a uniform relative entropy bound.

With the paper’s normalization, $b=1/2$ gives $\nu=1/(4a)$ and $\chi=d^2/(6a)$. The stable regime requires $1/2<b<1$ and $A<4\pi^2\nu$, with the corresponding temperature asymptotics. The project constructs examples satisfying the assumptions in the [critical](Kawasaki/CriticalInstance.lean#L17) and [stable](Kawasaki/StableInstance.lean#L13) regimes.

### Critical moments and Wick approximation

For $s>0$ and $1\le p<\infty$, the [critical estimates](Kawasaki/CriticalStatic.lean#L66) give uniform $p$-th moments in $\mathcal C^{-s}$ for the field and the lattice Wick powers through degree three under the canonical law. The cutoff error tends to zero for both smooth and sharp cutoffs. First take the limit superior as the mesh tends to zero, then let the real cutoff radius tend to infinity.

The proof starts with the auxiliary stationary dynamics. Generator identities and Gaussian comparison control the stochastic convolution. Energy and regularity estimates control the remainder. The Hermite shift formula restores the mean and the lattice counterterm before passage to the spin marginal. See the [steps of the proof](ProofMap.md#proof-of-the-critical-estimates).

## Scope of verification

[Audit.lean](Audit.lean) checks that the root imports every project module, verifies the manuscript labels and line ranges, and matches the proof links to Lean theorem declarations. It audits the transitive dependencies of the critical estimates and main theorems. In particular, it checks that the microscopic cutoff estimate does not use the subsequent identification of the equilibrium limit.

The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. A proof using `sorry` fails this audit. The kernel checks the formal statements and proofs. The mathematical correspondence between the manuscript and the Lean statements requires separate review. The [verification log](verification.log) identifies the manuscript by its SHA-256 digest and records the checks for this version.

## Citation

The [citation metadata](CITATION.cff) describes KawasakiLean version 0.1.0. Please cite the accompanying paper for the mathematical results and this version of the software for the formal proofs.

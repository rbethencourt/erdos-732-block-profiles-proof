# Erdős Problem #732 Part (ii) — Lower Bound on Block-Compatible PBD Size Profiles

A complete, self-contained Lean 4 (`v4.36.0`) formalization of `Erdos732.erdos_732.parts.ii` from `google-deepmind/formal-conjectures` (pinned commit `7c03ccd3839e2bf74d90a25d7d20090a5e538640`):

$$\exists c > 0,\ \forall^\infty n,\ \exp\!\bigl(c \sqrt{n} \log n\bigr) \le \bigl|\operatorname{blockSizeProfiles}(n)\bigr|,$$

proved with the explicit constant $c = \tfrac{1}{12}$ for all $n \ge 400$.

**Authors:** Ryan Bethencourt, with Gemini's assistance (Antigravity agent).

## Proof Outline

For any $n \ge 400$, let $m = \lfloor\sqrt{n}\rfloor \ge 20$.

1. **Bertrand's postulate:** There exists a prime $p$ with $m / 2 < p \le 2(m / 2) \le m$, so $p \ge 11$, $p^2 \le n$, and $\sqrt{n} \le 2p$.
2. **Affine plane $\mathrm{AG}(2, p)$:** Embed $\mathbb{Z}_p \times \mathbb{Z}_p$ into $\operatorname{Fin} n$ via $(x, y) \mapsto x p + y$. The lines $\{y = m x + b\}$ and $\{x = b\}$ each have size $p$, and every pair of distinct points in the plane lies on a unique line.
3. **Independent line shrinking:** Given any vector $a : \operatorname{Fin}(p - 3) \to \operatorname{Fin} p$, for each slope index $r \in \{0, \dots, p - 4\}$ shrink the first $a(r)$ lines of slope $r$ to size $r + 3$, replacing each omitted pair on that line with a size-$2$ block (`shrinkBlocks`). Leave all remaining lines at size $p$, and add all size-$2$ pairs containing at least one vertex outside the embedded plane. Because distinct lines intersect in at most one point, the resulting hypergraph $H_a$ is a pairwise balanced design on $\operatorname{Fin} n$.
4. **Injectivity via block-size counts:** For each $r \in \{0, \dots, p - 4\}$, the target size $r + 3$ lies strictly between $2$ and $p$, so the multiplicity of $r + 3$ in `H_a.blockSizeProfile` equals exactly $a(r)$. Hence $a \mapsto H_a.\mathrm{blockSizeProfile}$ is injective, yielding
   $$p^{p - 3} \le \bigl|\operatorname{blockSizeProfiles}(n)\bigr|.$$
5. **Analytic bound:** Since $p \ge 11$ and $\sqrt{n} \le 2p$, we have $\sqrt{n}/3 \le p - 3$ and $n \le 4p^2 \le p^4$ (hence $\log n / 4 \le \log p$), so
   $$\exp\!\left(\tfrac{1}{12}\sqrt{n}\log n\right) \le \exp\!\bigl((p - 3)\log p\bigr) = p^{p - 3} \le \bigl|\operatorname{blockSizeProfiles}(n)\bigr|.$$

## Build & Verification

```bash
lake exe cache get
lake build
```

All files start with `module`. The proof uses zero `sorry`, zero `native_decide`, no weakened hypotheses, and only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

# The Waldschmidt constant of the Klein configuration

**Daniel Cahill** · [Preprint](https://hexagonmath.org/2612.12674v2) · [Statement](Challenge.lean) · [Proof](Solution.lean)

For the 49 Klein points the numerical test for all coded curves is nonnegative, the Waldschmidt constant is 13/2 and the asymptotic resurgence is 16/13.

## What the proof covers

The first assertion uses the numerical model of exceptional curves and strict transforms of irreducible homogeneous plane curves. Construction of the blowup as a scheme and its abstract intersection product lie outside this formalization. The other assertions use the actual point ideals, a limit and the eventual noncontainment supremum. The algebraic proof in version two differs from the earlier analytic argument.

- `Klein49.Nef.JetTransfer.klein49_manuscript_assertions` — Numerical curve criterion and the two asymptotic invariants

## Proof outline

The proof encodes point representatives and multiplicities, verifies the characteristic-thirteen certificate and transfers the resulting estimates to characteristic zero. It then applies the numerical inequalities and ideal containments to the two invariants.

## Sources and earlier work

- [Negative curves on symmetric blowups of the projective plane, resurgences, and Waldschmidt constants](https://doi.org/10.1093/imrn/rnx329). Bauer and coauthors proposed the numerical class and connected it to the invariants.
- [Bounded negativity and arrangements of lines](https://doi.org/10.1093/imrn/rnu236). Bauer and coauthors give the arrangement and coordinate background.
- [Earlier Lean work](https://hexagonmath.org/src/2612.12674v2). The Lean 4.19.0 source was combined into one public module and ported to Lean 4.37.1. The source is the proof closure of NefFinal in the full v2 reproduction archive, SHA-256 f99adda430a674efca0aff9990023257927b6f824c31bd3929a9f51ec77fbc3b. The port updates coefficient and height APIs. Separate audits and additional corollaries are excluded.

## Reproduction

Lean 4.37.1 with Mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. Use the pinned toolchain and committed Lake manifest. With Lean installed, run the following from the repository root on Linux with bubblewrap available.

```sh
lake build
lake comparator --config comparator.json
```

The theorem statements in `Challenge.lean` use deliberate proof placeholders. It imports no project code. The separate `Solution.lean` supplies complete proofs and prints their axiom dependencies. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

Local builds and Comparator checks passed with the Lean and Nanoda kernels on macOS, where the Linux sandbox was unavailable. The [Comparator configuration](comparator.json) lists the claims being compared. Local checks do not constitute Palomar registration.

## Authorship and licence

The preprint describes AI assistance with the mathematics, formalization and writing under human direction. It does not specify the original model version. OpenAI Codex (GPT-6) packaged the proof for Lean 4.37.1, prepared the standalone statement and ran local checks. Daniel Cahill directed the research. No independent human peer review or priority determination is claimed.

[MIT](LICENSE), copyright 2026 Daniel Cahill. Cited works and dependencies retain their own licences.

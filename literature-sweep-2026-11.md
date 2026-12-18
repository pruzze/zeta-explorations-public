# Literature sweep, 15 November 2026

First sweep since 6 September. "Source" means the paper or record itself
was read; "API" means the arXiv export API or the record's own page;
"secondary" means press or third-party summaries only. Items marked
secondary are not to be cited in the article before a source read.

| Item | Date | Content | Bears on | Status |
|---|---|---|---|---|
| N. Johns, doi:10.5281/zenodo.23070759, github nic410/dirichlet-critical-zeros @ 42c1fda | 30 Sep (v1.0.0), 8 Oct | 0.9322 − ε unconditionally, weighted conductor-averaged family, polylogarithmic height; > 0.6725 at every polynomial height; Lean for Theorems 1.1 and 1.4(a). Not on arXiv. Cites our 2.4.1 deposit. | Part II; Section 9–10 | Source, rebuilt and audited: `johns-assessment/README.md` |
| Hua–Yang, arXiv:2609.27808v1 (companion) | stamp 18 Aug; public late Sep | C_MT at every T = (log q)^A, A > 1, fixed prime modulus | Part I positioning | Source: `hua-yang-companion-assessment.md` |
| Hua–Yang, arXiv:2608.16034 | v2, 24 Aug | unchanged since our read of 25 Aug; no v3 | — | API |
| Alpöge–Furman, arXiv:2608.13637 | v2, 19 Aug | unchanged; no v3 | — | API |
| Y. Lamzouri, arXiv:2609.02882v2 | 2 and 8 Sep | new proof of the ζ theorem (0.6725 simple on the line, 0.8362 distinct) by one Hilbert-space inequality in place of the matrix compression, with the pair-correlation theorem of Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh; two further estimates (88.76% simple or on the line). ζ only. | exposition of the certificate; not the family | API abstract only |
| Y. Lamzouri, arXiv:2610.26841v2 | 19 and 26 Oct | isolated zeros of ζ; ≥ 31% of zeros of a linear combination of two primitive Dirichlet L-functions on the line with odd multiplicity | none directly | API abstract only |
| B. Wang, arXiv:2609.24167v2 | 21 Sep, 6 Oct | ζ: 0.6725 + 6.66·10⁻⁸ by refining Lamzouri's inequality | none | API metadata; described from Johns's §8.3 |
| B. Wang, arXiv:2609.07918v2 | 7 Sep, 6 Oct | ζ in short intervals (T, T + T^θ] | none | API metadata |
| G. Fabbian, doi:10.5281/zenodo.23025218 | 29 Sep | weight-2 newforms of prime level, harmonic average, 0.6725 at bandwidth ≤ 1, no GRH | another family port of the method | from Johns's bibliography only; not read |
| OpenAI, github openai/math | 6 Oct | claims a zero-free half-plane Re s > 7/8 (30 Sep manuscript, reported as formalised) and Re s > 11/12 (5 Oct manuscript, under specialist reading) for ζ and Dirichlet L-functions | the hypothesis ZFS of Theorem S | secondary only (Quanta, 19 Oct; MathWorld, updated 14 Nov: no complete independent verification reported as of 25 Oct) |
| X. Ji, arXiv:2605.09282 | withdrawn 5 Jun | — | none | API: withdrawn by the author |
| D. Ye, doi:10.5281/zenodo.24052963 (added 16 Nov) | 8 Nov | sharp local density of quadratically weighted Farey fractions: sup_t t² Σ_{k<1/t} φ(k)(1 − kt)² = 8/125 at t = 2/5 (Theorem 3.1); the large-sieve constant 16π²/125 for the weights (1 − q/Q)² (6.2), identified with the 1.2633… of Alpöge–Furman's Remark 7.2; a fixed-support model at support 3/2 (§7). Unrefereed, AI-assisted. | Remark 7.2 of AF26; our scouting note `af-remark-72-scouting.md`, whose constant it anticipates | Source: deposited PDF read (md5 99645f1f…), not kept in the repository |
| O. D'Souza, github Oliverds321/simple-zeros, release v1.0 (added 16 Nov) | 3–5 Oct | unweighted family of primitive characters of modulus q ≤ Q, T a power of log Q: 0.7235 simple and on the line with no hypothesis (Theorem 1.1), 0.9059 given two published zero-density estimates stated as hypotheses (Theorem 1.2); polynomial profiles with exact rational values, Lean development (ZetaShell). Successor of a 0.7212 preprint of 18 Aug. AI-produced by its own statement. No arXiv or Zenodo identifier seen. Cites Sono and AF26; does not cite Johns, Hua–Yang or this project. | Part II (the natural-weight family, where Johns has 0.72–0.74); prior-work section of the arXiv edition | Assessed 17 Nov: `dsouza-assessment/README.md` (the family paper's TeX read in full at tag v1.0, commit c8fee8e; both constants recomputed in exact arithmetic; Lean by static reading). No error found that touches either theorem. Its kernels are Johns's F_C (Theorem 1.1) and min(alpha, 1) up to 2497/1500 with a constant beyond (Theorem 1.2), not min(alpha, 1) throughout. Not rebuilt; the predecessor's proof sections not read; the assessment has had one reader |

Our own public record: the concept DOI 10.5281/zenodo.21980224 resolves
to 2.4.1-draft (23 Aug); 126 views and 101 downloads over all versions
on 15 Nov. No arXiv endorsement has arrived; no reply in any expert
thread since 28 Aug.

Searches run: arXiv identifiers by API (2608.16034, 2608.13637,
2609.27808, 2609.24167, 2609.07918); web searches on the family
statement, on the method's keywords for October–November 2026, on our
DOIs and name, on the Johns record. The sweep is targeted, not
exhaustive; nothing after 28 September in the Dirichlet-family cell
beyond the items above was found.

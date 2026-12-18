# Sanctioned statement edits — queued for the restructured paper

Statement-level changes both external reviews requested. They break
the 2.4.2 math freeze, so they are NOT executed in the style pass;
each needs an explicit decision when the restructured paper is
drafted.

1. **X < q/2 into the off-diagonal lemma's hypotheses** (both
   reviews; round 2 defect 20). Currently discussed in prose after
   the lemma; it is load-bearing for the same-sign diagonal
   subargument.
2. **Examples q = 5, 17, 41 out of the off-diagonal lemma's
   statement** (round 2, strike 10): statements carry the phenomenon
   and the bound; examples move to a remark.
3. **The off-diagonal lemma's statement-side miniature proof of the
   same-sign diagonal** (round 1): statement keeps phenomenon and
   bound, proof keeps the explanation.
4. **Argument (b) of case (iv)** (round 2, strike 15): unavailable at
   the final lambda(q); demote to a remark or delete in the
   restructured paper.

Round-3 additions (27 Aug 2026, from the round-2 referee report;
found statement-frozen during the round-3 pass):

5. **The $\mathcal T_q$ notation parenthetical out of lem:trace's
   statement** (round 2, strike 1): notation management belongs at
   the symbol's first global definition, not inside a lemma
   statement.
6. **The final sentence of lem:offdiag's statement** ("the
   standalone $(\log qX)^3$-term carried by case (iv) in the
   endgame regime …") (round 2, strike 11): jargon and repetition of
   the scope discussion; also carries two "standalone" and one
   "endgame" occurrences unreachable by the vocabulary sweep while
   the statement is frozen.

## Executed in Version 2.4.3 (2026-09-04 23:32; audit-242/PHASE1-statements.md)

Items 1–6 above are executed in the 2.4.3 baseline: 1 (X < q/2 and q
prime in Lemma 4.4's hypotheses), 2 and 3 (examples and the same-sign
diagonal explanation to Remark 4.5(i)), 4 (argument (b) of case (iv) to
Remark 4.5(ii)), 5 (the 𝒯_q parenthetical after Lemma 4.1), 6 (Lemma 4.4's
last sentence removed; its surviving content is in the scope paragraph).
Added and executed in the same baseline, from the Phase 1 hygiene table:
N2 (the status paragraph out of Theorem 1.1's statement), N3 (Lemma 3.4
carries 1 ≤ D₀ ≤ T/4; condition A6 := D₀ ≤ T/4; the j > T block re-proved),
N4 (g defined in Lemma 4.3's statement), M9 (the main theorem numbered;
Corollary 1.1 → 1.2, Remark 1.2 → 1.3). The 2.4.3 text is the new frozen
baseline for any further style work.

## Executed in Version 2.4.4 (5 September 2026; audit-242/PHASE2-adjudication.md)

Lemma 4.4: the weight sentence names both opposite-sign classes
(m ≡ ±n); the display is ≪ (log qX)³ (the two vacuous terms dropped —
what the retained proof gives); cases (i)–(iii), vacuous under the
hypothesis and partly wrong for general X, removed and replaced by the
emptiness argument; case (iv) with one representative per residue
class, the diagonal labelled (a) with its residue enumeration restored;
Remark 4.5(iii) records the hostilely verified bound 4πbL(L+2) without
recomputing §1's thresholds (v2.5 decision). No other statement changed;
proof-level and citation fixes listed in the adjudication file.

## Executed in Version 2.4.5 (5 September 2026; audit-242/PHASE2-adjudication.md)

From the two blind hostile readings of 2.4.4: §1 defines the window's
support and flat top, the transform convention, f_k := φ(u)e^{iτ_k u}
and the Gram matrix G_χ by a display (the one SERIOUS finding); s₂
means multiplicity ≥ 2, with S₁, S₂ and the pair count p defined; the
explicit error display carries (2/3 − H(λ(q))) and the buffer 4D₀/T;
Lemma 3.4's density hypothesis is for t ≥ 0; Lemma 4.2's
parity-resolved identity is exact; Lemma 4.3's display carries the
error terms in its own normalisation and attributes only λ/3 to the
prime diagonal; Lemma F(iv) states its constants with thresholds and
its downstream uses read l²/4. Proof-level: the (k+1)-fold
integration-by-parts shape of Lemma 3.3/A.3; the pull-back bound cited;
the repository-draft citations replaced by standard references and
item (G3)(b); B.6's envelope inputs stated as consumed.

## Queued from the 2.4.6 prose pass and referee round (6 September 2026)

Sources: audit-242/prose246/NOTES-A..G.md (sanctioned-edit candidates
of the seven units) and REFEREE-R1/R2/R3.md with
REFEREE-ADJUDICATION.md. Statement-level, not executed in 2.4.6:

- Theorem 1.1's title "[family-averaged Theorem E]": "Theorem E" is the
  preprint's label, undefined at the statement (R1 C5). Mirrored env —
  edit family-theorem.tex and review-package.tex together.
- Lemma 4.4's statement: delete ", m ≠ n," from the same-sign clause;
  the fixed points m² ≡ ±1 carry the same weight and the proof now
  says so (R1 F2). Mirrored env (lemOD).
- Lemma 4.4's statement embeds a proof step in a parenthetical; Lemma
  4.3's 72-word statement carries downstream bookkeeping (R1 F14,
  NOTES-C).
- The "Remark" and "Scope" paragraphs after Lemma 4.4 become numbered
  remarks (R1 F9) — renumbers Remark 4.5; update the checker anchors.
- Lemma 3.1's 61-word statement wants a full stop before "Hence";
  Corollary 3.5's statement restates its first sentence; Lemma 3.2's
  statement ends with roadmap material (NOTES-D; lemRT mirrored).
- "the source paper's Proposition 4.1" in Lemma 3.1's statement with
  no \cite (R1 E16).
- Proposition 7.2's 56-word statement splits at "; in particular"
  (R2 cross-cutting).
- Lemma F(iii)'s em dash and example material inside the statement
  (NOTES-F); A.5 as a two-column table (NOTES-F, R3 A-7).
- Theorem S: hypothesis management and the capitalized "AND"
  conclusion (NOTES-E); the strictness gloss B > 2+ε₀ outside
  Definition ZFS; §9's "modular theorem"/P(λ) as prose (NOTES-E).
- Table 1's A5 cell and the remaining em dashes inside frozen blocks
  (Theorem 1.1-MT, Table 3) (NOTES-G).
- Appendix B: ψ is the envelope in B.6 and Chebyshev's function in B.7
  (R3 B-15) — rename one.
- The constant 2π² carried from the weight bound into A8 and the
  crossovers (R1 F8) — a mathematics change, hostile verification
  first.

Proof/structure-level, deferred to the restructure: compress Step 1 of
Lemma 3.2 to a citation (U2, R1 E7; classification (b) decision);
relocate the proportional-taper numerics of §1 to Appendices E/D
(R1 C10); one citation per source statement (R1 E6, R2 C-9); the
bibliography pass for the inline journal references (R3 B-10, R1 E15);
Appendix E's T-completeness enumerated in the paper (R3 E-8 option 2);
the repository-proved statements of §9–10 as numbered conditional
propositions with proofs, or moved out with the Part II split (R2
S9-5/S10-1).

## Executed in Version 2.4.7 (6 September 2026; external-review/openai-critique-v246.md)

- Theorem S (Section 10, not mirrored): the clause "under ZFS(2−ε, δ, B)
  for each ε: at least 11/12 − o(1)" replaced by "If ZFS(2−ε, δ, B)
  holds for every fixed ε > 0, then liminf avg N₀^s/avg N ≥ 11/12" —
  the previous wording was false for fixed ε (H₂(2−ε) = 11/12 − ε/12 +
  O(ε²)); "AND" → "and".
- Section 1 definitions: N_{d,χ}(I), avg_χ and avg N defined at the
  zero counts (prose, not a statement).

## Queued 6 September 2026 (from the hostile verification of 2.4.7's buffer charge)

- A sharper buffer accounting (mathematics change; hostile
  verification first): keep Step 3 of Lemma 3.2's proof in the form
  s₁(I′) ≥ 4 tr Â − 2 tr P₁ − 4(s₂+p) − ‖Â‖² and insert
  tr P₁ ≤ s₁(I) + ε_B with ε_B ≪ l (a buffer zero at distance δ ≥ 1
  from I enters tr P₁ with weight ≤ 8/L² + 4/(πLδ)); then
  N^s_{0,χ}(I) ≥ 4 tr Â − 2N_χ(I′) − ‖Â‖² + s₁(B) − 2ε_B, the return
  is absorbed, and the buffer costs 4D₀/T + O(1/T) again — by a
  mechanism the present text does not contain. Would restore the
  pre-2.4.7 A8 roots and crossovers. Not executed; 6D₀/T is the honest
  number for the argument as written.

## Queued 7 September 2026 (from the chain audits, audit-247/)

- Lemma 4.4's statement (mirrored lemOD): "which is $o(Tl)$ as soon as
  $T/\log q \to \infty$" compares the bound with the wrong scale (true
  but not the relevant comparison); say "negligible against the main
  term $\bar M \asymp (b/2\pi)LTl^2$ of the reduced second moment".
- Condition A3 ($L \ge 4$) is weaker than the source's (2.11) at $w = 1$
  ($L \ge 8w$), under which Remark 5.9 and (2.16)–(2.18) are imported;
  raise A3 to $L \ge 8$ (immaterial at every threshold). Table 1 row.
- Theorem 1.1's distinct clause (mirrored thmE): bind it to the
  notation, "the same bound holds with $N_{d,\chi}(T,2T)$ in place of
  $N^s_{0,\chi}(T,2T)$ and $5/6$ in place of $2/3$".
- Theorem hierarchy (second external review): the Montgomery–Taylor
  theorem of Appendix D as a theorem of Section 1 (Theorem 1.2), or as
  the main theorem — Fredrik's decision for the restructured paper.
- From the cold referee reading (audit-247/COLD-READ.md): Lemma 3.1 is
  stated by pointer to the source's Proposition 4.1 with P_χ, Q_χ
  undefined on the page — state it in full (its F4); the three weights
  πbL, bL/π, 2πbL for one pair — state the derived one once (F18, with
  R1 F8); the process residue of Section 8, A.5, footnotes and Remark
  4.5(iii) (F10/F16) — the restructure; the version stamp and the
  provenance note as a data-availability statement (F33).

## Queued 21 November 2026 (from the cold read of 2.6-draft, audit-25/COLD-READ-26.md)

- Corollary 1.2's statement (mirrored corbridge), last sentence: an
  asymptotic statement carries "requires $Q > q_0(\varepsilon_0)$"
  with a $q_0$ that Section 1 and Appendix E call nominal. Proposed
  (both files; the package has `\ref{sec:stmt}`): "Throughout,
  $\varepsilon_0$ and $C$ of Section~\ref{sec:setup} are fixed and
  enter via $T_q$ and $\lambda$; the implied constants depend only on
  them." The two threshold facts stay in the proof and in Appendix E.
  Checked true by the second reader of the batch
  (audit-25/REVIEW-26-BATCH.md, mandate 10). Not executed.
- Resolved differently, 21 November: the entry of 7 September on
  condition A3. The second reader read the source's Sections 2-6 and
  7.1 in full: the upper bound $w \le L/8$ of its (2.11) is named at
  two places and used silently at a third ($a \ge 1/2$ in its
  Proposition 4.2), and all three hold for $L \ge 4$ at $w = 1$. A3
  stays $L \ge 4$; the reason is now in the proof of Lemma 4.3. The
  raise to $L \ge 8$ is not needed and would have touched ten sites.
- Executed in the batch of 21 November (statement-level, not
  mirrored): Lemma 3.4's statement writes the local zero count as
  $N_\chi(t, t+1)$ (the one-argument $N_\chi(t)$ was undefined); the
  last sentence of the Montgomery--Taylor theorem names the constants
  that change (D.1(v), D.4, D.5, D.7) in place of "with one change";
  Table 3 loses the row of Appendix C.


# Note on the extremal constants: draft and prior-art record

STATUS (16 November 2026, 12:06): WORKING PAPER, not for deposit.
Fredrik's decision: the note is not deposited as a record of its own;
Theorem 1 and Proposition 3 are communicated in the letter to N. Johns
and this directory is the working behind that letter.

Hostile verification (Fable, 16 November, report `REVIEW-1.md`):
Theorem 1 survives, with every step re-derived and the value of
M(beta) reproduced at 14 supports by two methods that do not use the
closed form; the conditional proposition follows from Johns's
statements as he states them; no fatal finding. Ten findings (one
wrong equation number for Johns, one word wrongly attributed to Ye,
an incomplete list of the assumed statements, a one-line gap in the
remark on Sono, six cosmetic) were applied at 12:24, together with the
three overfull boxes. Round 2 (same report): the referee re-read
every corrected passage and the text of the letter; no fatal finding;
three small findings on the note (the converse direction in the
remark on Sono; Corollary 6.8 belongs with the unformalised results;
the truncated family in the sentence on Johns's Theorem 1.2) were
applied at 12:30 in the referee's own wording and have not been read
a third time. The PDF attached to the letter draft is the build of
that state (md5 86b1b085...).

Numbering in the compiled document: Theorem 1 (closed form), Remark 2,
Theorem 3 (Ye's 8/125), Proposition 4 (conditional), Lemmas 5 to 8;
equations (1) to (13). Where this file or earlier log entries say
"Proposition 3" or "Lemma 6", Proposition 4 and Lemma 8 are meant.

`extremal-note.tex` (8 pages, builds without warnings).

## What survives the prior-art check, and what does not

The note was opened on the premise that two results of the night of
16 November on N. Johns's paper (doi:10.5281/zenodo.23070759) were
new. A check made while drafting found otherwise for most of it.

1. **Two-sided bound for p(2; F_1): not new.** K. Sono, Bull. Aust.
   Math. Soc. 93 (2016) 19-30, Theorem 1.1 and Remark 1.2(2), has the
   exact value 0.93228262... of this extremal problem with a proof of
   optimality (reproducing kernel; class: g >= 0, g(0) = 1, Fourier
   support in [-2, 2]). Johns cites it and says the constant is not
   new. Read here in the journal PDF (md5 fc4099cb...).
2. **sup_t t^2 sum phi(k)(1-kt)^2 = 8/125, R_w = 16 pi^2/125: not
   new.** Di Ye, doi:10.5281/zenodo.24052963, deposited 8 November
   2026 (unrefereed, AI-assisted), Theorem 3.1 and (6.2), with the
   identification of the constant of Alpoge-Furman's Remark 7.2.
   Its (6.3) is the 16 pi^4/750 = 8 pi^4/375 of our scouting note, and
   its (6.4) proves the pi^4/48 that the scouting note marked
   conjectural. Read here in the deposited PDF (md5 99645f1f...).
   Our proof (16 November) is independent and is kept in the note as a
   check of that source.
3. **Closed form of p(beta; F_1) for 1 < beta < 2: not found in the
   literature.** Theorem 1 of the note. End points: Montgomery-Taylor
   (beta = 1) and Sono (beta = 2, for which the note's formula
   4/3 - cot(1/2)/4 + tan(sqrt3/2)/(12 sqrt3) is a shorter form of
   his; agreement checked to 40 digits). Searched without a hit:
   arXiv:1406.5462 (type pi only), 1211.6725, 1810.08843, 2108.09258,
   2108.10238, 2109.10844, 2310.01913, 2502.05106, Ye section 7
   (support 3/2, majorant C|alpha| without plateau), and the citers of
   Sono 2016 listed by a citation index. Not read: Cheer-Goldston
   1993, Goldston-Gonek-Ozluk-Snyder 2000 (both on zeta). A search is
   not a proof of novelty.
4. **Conditional proportions for the weights (1-q/Q)^2 through Johns's
   written proofs (0.841264 and 0.794203): not found elsewhere.** Ye's
   section 7 has other numbers in another model (0.7867, 0.7889,
   0.8091 at support 3/2). The number 0.8412 itself is in Johns's
   Table 5.

Also seen for the first time, cited by Ye: O. D'Souza, "Simple zeros
on the critical line of primitive Dirichlet L-functions on average
over moduli q <= Q: the killed kernel and the Shell kernel",
github.com/Oliverds321/simple-zeros, release v1.0 (October 2026), with
a Lean development. Read on 16 November (12:09) in the repository's
TeX sources, in part (see the row in `literature-sweep-2026-11.md` for
what was and was not read). It works with polynomial profiles and
exact rational values at bandwidths in (1, 2) for its own kernels;
for the kernel min(|alpha|, 1) it quotes only the decimal 0.9322826...
at the limit bandwidth 2, with Sono. No closed form and no values at
intermediate supports for that kernel were seen in the parts read.

## Files

- `extremal-note.tex` -- the draft.
- `scripts/closed_form_check.py`, `closed_form_check.log` -- Theorem 1
  checked numerically at 40 digits at nine supports (A f_beta constant,
  f_beta > 0, formula against quadrature, against the exact enclosures
  and against Sono's expression). Not part of the proof.
- Elsewhere: `johns-assessment/scripts/pc_enclosure.py` (enclosures),
  `af-remark-72/rw_certify.py` (8/125, E, C_0), `af-remark-72/pcert.py`
  (p(2; F_1.60286)).

## Not done

- The proofs of Johns's Lemma 6.5 and Theorem 5.16, on which
  Proposition 4 rests, and Ye's proofs, were not audited by anyone
  here (statements read only).
- The two papers on zeta named in item 3 are still unread.

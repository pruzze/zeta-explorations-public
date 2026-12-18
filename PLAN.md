# PLAN — zeta-explorations

What is left to do, and nothing else. What has been done is in
WORKLOG.md. The plan as it stood from 13 August to 17 November 2026 is
PLAN-ARCHIVE.md (closed, unchanged); "(archive L<n>)" points to a line
there.

## Process rules

1. Every non-trivial task gets a box here BEFORE work starts; it is
   ticked in the same commit that completes it. WORKLOG records the
   past, PLAN the future. A ticked box is removed at the next grooming
   once WORKLOG carries it. (15/8, Fredrik; archive L691)
2. New boxes go under the theme they belong to, not at the top of the
   file. No dated sections.
3. Verify source claims against the source: a review is a reader of
   this article, never an authority on another paper. (16/8; archive
   L2334)
4. After every review round, a fresh reader asks whether any applied
   change made the text worse; a correction is text like any other and
   is read by someone who did not write it. (16/8 and 16/11)
5. The repository (WORKLOG, PLAN, the assessment files) is the layer
   that survives a session. Keep PLAN and the memory file in sync at
   the end of every session. (archive L617)
6. Repositioning style contract (Sodergren, 26 Aug): professional
   register, each fact stated once, no exposition of standard material;
   see .claude/skills/math-prose/SKILL.md. (archive L2324)
7. Deposit descriptions and manuscripts never call an AI review
   "external review" without saying it was an AI of another model
   family; "external" alone reads as a human. (Fredrik, 23/8; archive
   L431)

## 1. Release of 2.6 (the draft called 2.5.1 until 21/11)

- [x] (21/11 15:13, Fredrik: go) Rename the draft 2.5.1 to 2.6: the J1
      rate changes the statement of Theorem 1.1, Corollary 1.2, the
      Montgomery-Taylor theorem and every threshold of Table 2, which
      is more than a corrective third digit. Stamps in both tex files
      and the scope note of the review package; a dated note at the
      head of audit-25/CHANGES-251.md (file name kept). Earlier
      records keep the name 2.5.1. Done 15:15.
- [x] (21/11 15:13, Fredrik: go) Remark at the end of Section 3 on Connes's
      spectral realisation (arXiv:math/9811068, Section III, Theorem 1
      and Corollary 2, read): the on-line part of G_chi with
      multiplicities replaced by 1 is the Gram matrix of his trace
      form on the lattice states. Source:
      external-review/masullo-capped-trace/ (hostile-verified); the
      draft manuscript is not cited. math-prose rules; checker and
      both builds. Done 15:15.
- [x] (21/11 15:13, Fredrik: go) Cold end-to-end read of 2.6-draft by a
      hostile Fable reader who has not seen the text: the whole chain
      of Theorem 1.1 after the J1 batch (every consumer of lambda(q),
      the thresholds, the statements changed in CHANGES-251.md) and
      the new remark. Output: audit-25/COLD-READ-26.md
      Done 15:44: Theorem 1.1 not broken, no fatal finding; 3 errors
      (E2 is in the new remark and is corrected, with I1), 4 gaps, 9
      inconsistencies, 13 minor. The remaining 27 findings are not yet
      verified by me and not applied.
- [x] (21/11 15:57, Fredrik: yes) Correction batch from
      audit-25/COLD-READ-26.md: verify each of E1, E3, G1-G4, I2-I9,
      M1-M13 against the text (reject with reasons what does not
      hold), apply, notes with a deleted-fact ledger, a second reader
      on the diff, checker and builds.
      Done 17:04: 25 findings corrected, 2 rejected with reasons, 1 by
      design, 1 queued (M12, SANCTIONED-EDITS.md); second reader
      ACCEPT WITH FIXES, six fixes applied; checker PASS, 53 and 22
      pages. Open: G1 (book theorem numbers, PLAN-HUMAN), two
      historical sentences in the package, two overfull vboxes for the
      presentation pass.
- [x] (done 07/12: applied and checked, HOLDS WITH MINOR POINTS, ead4adb; delegated decisions in openai-critique-v26.md for Fredrik's morning review) (06/12, Fredrik: yes) ChatGPT review of 2.6-draft, submitted
      automatically by Claude through Fredrik's logged-in Chrome (no
      copy/paste; Fredrik: a stronger model than for paper 1 is fine).
      Memo external-review/openai-review-prompt-v26.md, files
      external-review/v26-review/. Answer saved verbatim as
      external-review/openai-report-v26.md; assessment
      external-review/openai-critique-v26.md; selected changes, then a
      hostile check of them, before the release dance below.
- [x] (done 07/12: doi:10.5281/zenodo.24917153, with the snapshot; 24917023 lacks it and points to 24917153) Release dance and Zenodo deposit of 2.6 (stamps, build id,
      snapshot sweep for private mail and third-party PDFs, STAGING
      FREEZE, Fredrik publishes). Text committed in 56db7be and
      reviewed; waits for Fredrik's word. (archive L98)
      (07/12, Fredrik: "Vi kör!") Started: snapshot sweep (PLAN-ARCHIVE.md
      export-ignored; two paraphrases of a private reply removed from
      WORKLOG and PLAN), description audit-25/zenodo-description-26.md,
      stamps 7 December 2026, build id, PDFs, tarball, Zenodo form.

## 2. The arXiv edition (the end goal)

Decisions that gate it (Fredrik):

- [ ] Which repositioned paper (open since 5/9) and theorem hierarchy
      and title (open since 7/9); input: ChatGPT's structural proposals
      (external-review/openai-critique-arxiv-v25.md) and the D'Souza
      and Johns assessments. Memo written 17/11 23:01:
      repositioning/ARXIV-DECISION-MEMO.md (recommends the Hua-Yang
      comparison as the gate before deciding).
      (archive L239)
- [ ] Endorsement: requests as drafts only; check that submission
      7970779 and its endorsement code are alive (Fredrik's login). (archive
      L238, L239, L468)

- [x] (done 23:14; verdict: nothing in Part I is both substantive and
      ours; one reader; Claude checked the Lemma 6.3 pairing at source) (17/11 23:02, Fredrik: yes) The gate for Decision 1: a
      lemma-by-lemma comparison of Part I with Hua-Yang (both versions
      of arXiv:2608.16034 and arXiv:2609.27808), hostile, by a Fable
      reader who has not worked on our text:
      repositioning/HUA-YANG-COMPARISON.md

- [x] (done 19/11 08:51: CONFIRMED WITH CORRECTIONS, audit-25/J1-*.md;
      C >= 2 + eps0, not > 4 + eps0; HYC gives the MT rate only after
      an unwritten uniformity check, HY2 not at all) J1 of HUA-YANG-COMPARISON.md: the rate O(1/log log q) is the
      choice lambda = 1 - 1/log log q; the same proof is said to give
      O(log log q/log q + (log q)^{-eps0}). Not verified; needs a
      hostile Fable reader before anything uses it. (19/11 08:36, Fredrik: go)
      Two Fable readers in parallel: (a) write the improved-rate proof
      out against family-theorem.tex, every consumer of lambda(q); (b)
      check whether Hua-Yang's displayed errors are uniform in lambda,
      i.e. whether the same rate follows from their papers. Then a
      third, hostile Fable reader on (a). Output: audit-25/J1-*.md
- [x] (done 19/11 19:15: applied, second reader ACCEPT WITH FIXES, all
      four fixes applied, gates PASS) (19/11 08:51, Fredrik: yes; started 18:30) Carry the J1 rate into
      2.5.1: lambda(q) = 1 - C loglog q/log q, the 13 sites of
      J1-derivation.md section 4 plus the 9 corrections of
      J1-hostile-check.md (new A7 roots, A2/A3 small-q roots, accessible-q
      paragraph, review-package mirror, Lean docstring, rerun
      chainD_recompute.py); one sentence crediting what HYC's estimates
      give after the same uniformity check. Second reader on the diff
- [x] (done 20/11 00:37; second reader ACCEPT WITH FIXES, applied) 2.5.1 before release: state the three certified values as
      certified by interval arithmetic (I_b; the bound 0.02981, which
      the text now calls numerical; a(6, 1) and the threshold 2.3745),
      citing the certificates (TwinPrime zeta_certs, read in
      audit-25/CERT-REVIEW.md); where they are kept is to be decided
- [x] (done 20/11 00:37; second reader ACCEPT WITH FIXES, applied) 2.5.1 before release: the derivation of the E_2 bound added to
      B.6 has the structure of Hua-Yang companion Lemma 6.3 (same
      sigma(t) split, same Delta > 2T range); the text must say so
      where it gives the derivation, and Proposition 7.1 must cite
      [HY26b, Lemma 6.3]; likewise Lemma F against [HY26b, Lemma 6.2]

Work, once decided (Part I alone, repositioning/PART-I-CUT.md):

- [ ] Cut Part II out into its own note (archive L387, L390, L393,
      L396): Paper 1 keeps one forward-pointing sentence; re-run the
      checker's mirror rules after the cut; decide the note's deposit.
- [ ] Inline or cite precisely every load-bearing estimate that lives
      only in repository notes (archive L653, L1702), including the
      import specification for Lemma 4.3 that is still owed (archive
      L1618).
- [ ] Bibliography pass: inline journal references to \bibitem with
      verified data; one citation per statement for v1/released AF;
      the informal note's Lemma 3.4 at the inlined A2 proof;
      Garunkstis-Paliulionyte (Glasnik 60(2) 2025), table row or
      footnote. (archive L363, L1117)
- [ ] Referee-level exposures: Appendix E's T-completeness; the 2 pi^2
      constant in the weight bound. (archive L368)
- [ ] Prior work: Hua-Yang (both papers), Johns, D'Souza (both texts,
      with dates; dsouza-assessment/README.md §8), Ye.
- [ ] Presentation: the N-queue of presentation-pass-findings.md;
      a sweep for process narration in mathematical text; the
      presentation pass re-run after each layout-affecting batch.
      (archive L1754, L1759, L1772)
- [ ] Chain-mode review with fresh readers before submission. (archive
      L239)
- [x] (done 22:22: verdict (c), neighbouring field, not to cite; full
      text NOT read (no arXiv; publisher bot check), verdict rests on the
      zbMATH review and four citing papers) (18/11 22:18, Fredrik: yes;
      tip relayed by TwinPrime) Relevance
      reading of Y. Zhang, "On the zeros of zeta'(s) near the critical
      line", Duke Math. J. 110 (2001): what it proves, by what method,
      whether anything transfers to Dirichlet L-functions or to our
      family average. Read at source; bibliographic data from a peer
      session is not a reading. Output:
      external-review/zhang-2001-reading.md
- [ ] Hua-Yang's techniques worth checking against our text (the
      fixed-lambda-then-sup device against Appendix D's endgame, and
      four more in hua-yang-assessment.md). (archive L1666)

- [x] (done 15:20: repositioning/LITERATURE-AND-LEADS-2026-11.md, notes in
      repositioning/literature-notes-2026-11/; mostly abstract-level, nine
      unread items gate the leads) (20/11 15:07, Fredrik asked) Extended literature search (2024-2026,
      arXiv and journals) around simple zeros, pair correlation and
      one-level density in families, low-height zero statistics,
      Levinson/Conrey proportions, and the methods we use; proposals
      for new research leads, each with what is known, what would be
      new, feasibility and a first step. Every cited paper checked to
      exist; claims about content checked against the paper. Output:
      repositioning/LITERATURE-AND-LEADS-2026-11.md

- [ ] (20/11 15:20, proposed, needs Fredrik) Read at the source the
      items that gate the leads (LITERATURE-AND-LEADS-2026-11.md, first
      table): Knausgard arXiv:2610.08965 and 2609.33043, Lamzouri
      2609.02882 and 2610.26841, Fabbian zenodo.23025218 (GL(2), prime
      level), Hiary-Zhao 2512.14907, Garunkstis-Paliulionyte
      doi:10.3336/gm.60.2.03; Nguyen 2611.20347 as a screen

- [x] (done 16:18: statements correct, no textual axiom/sorry; NOT built;
      external-review/alpoge-rh-claim-inspection.md) (20/11 16:13, Fredrik: yes) The note at alpo.ge/remark.pdf (PDF
      dated 20 Nov 2026, no author name in the file) claims a proof of
      RH and GRH formalized in Lean, published as lean.tar.gz.part01-14.
      Download into an isolated directory and READ ONLY: the exact
      statement of the final theorem(s), axioms, sorry, native_decide,
      unsafe/implemented_by, dependencies and toolchain. No build, no
      execution of anything in the archive (a build needs a separate
      yes). Output: external-review/alpoge-rh-claim-inspection.md

- [x] (21/11 06:21) Research the second claimed proof of RH/GRH
      (Masullo, posted by Vakil) and the verification status of the
      Lean proof. Output:
      external-review/rh-grh-two-claims-status-2026-11-21.md
- [x] (21/11 06:28, Fredrik: look at the second proof too) First
      look at Masullo's manuscript "The Music of the Primes": fetch
      the PDF (kept outside the repo), record what it claims, how it
      is organised and how finished it is, and check the public
      criticisms (prime 2 in Thm 11.3.2.1; Chapter 13) against the
      text. Mathematical judgements by a hostile Fable reader only.
      Done 07:22: the draft does not contain the step that
      carries GRH (Section 12.3 is empty), Chapter 13 states no
      theorem; findings are two readers' candidates. Excluded from
      snapshots until Fredrik decides.
      Output: external-review/masullo-grh-first-look.md
- [x] (21/11 13:31, Fredrik: yes) Note on the multiplicity cap in
  Masullo's intended trace formula over Q: what Theorem 13.3.1.1 says
  for F = Q against the explicit formula, GRH and simplicity; where
  the cap comes from (Connes 1999); whether there is a real bridge to
  our rank-trace inequality (Lemma 3.2) and whether the global to
  S-local step can be controlled on average over characters. One
  Fable writer, one Opus prior-art search in parallel, then a hostile
  Fable verification; the note is a candidate until then. Output
  under external-review/masullo-* (excluded from snapshots).
  Done 14:07: external-review/masullo-capped-trace/; no new route to
  simple zeros, one possible remark for the prior-work section.
- [x] (stopped 22/11 23:35 on Fredrik's decision, not completed:
      117,349 of 175,187 modules, 0 errors, no axiom audit; superseded
      by Sutherland's sandboxed `lake build` and the Lean community's
      statement of 21/11; volume rhbuild-vol kept until Fredrik decides)
      (20/11 16:35 started, Fredrik: yes) Build the alpo.ge Lean
      archive and audit the axioms of its five final theorems. Docker
      container `rhbuild` (image rhbuild-img, volume rhbuild-vol),
      no network, non-root, 14 cores, 38 GB; status in
      /work/build.status, log /work/build.log, axioms /work/audit.log
      inside the volume. First rate about 24 files/min, so several
      days if it holds. Record the outcome in
      external-review/alpoge-rh-claim-inspection.md; after a clean
      build consider an independent kernel re-check (lean4checker)

## 2a. After the Lean proof of GRH for Dirichlet L-functions

Fredrik, 22/11 night: use the night for work that builds on the
certified Lean proof; "what can we contribute?". Everything produced
here is a candidate until hostile Fable verification; a correctness
check is not a prior-art check. Output under after-grh/. Third-party
PDFs stay outside the repository.

- [ ] At the next release of the main paper: latex/family-theorem.tex
      (about line 2574) names toolchain v4.33.0-rc2 for the repository's Lean
      code; since 17 Dec 2026 it is v4.35.0 with Mathlib 56a0058.

- [x] (22/11 23:38) Literature after GRH (one Opus agent, sources read
      where possible, tags as in LITERATURE-AND-LEADS-2026-11.md):
      which conditional theorems on simple and distinct zeros have
      exactly RH or GRH for Dirichlet L-functions as hypothesis and so
      become theorems; prior art for the single-modulus family under
      GRH; postings since 20/11 that already draw such consequences.
      Output: after-grh/literature-after-grh.md.
      Done 23/11 00:09: unverified; no single-modulus result above 2/3
      found, conditional or not; originals of Montgomery, Cheer-Goldston,
      GGOS and Ozluk not read.
- [x] (22/11 23:38) Feasibility of a Conrey-Ghosh-Gonek / Bui-Heath-Brown
      argument (mollified moments of L' at the zeros, 19/27 for zeta
      under RH) in the family of characters mod a prime at
      polylogarithmic height, under GRH (one Fable writer, then a
      hostile Fable reader). The pair-correlation bandwidth is capped
      at 1 in this family, so this is the candidate route past
      0.6725. Output: after-grh/cgg-family-feasibility.md and
      after-grh/cgg-family-verification.md.
      Writer done 23/11 00:09 (feasible, four gaps, about 25 pages
      unwritten, all or nothing at theta -> 1/2); hostile reader running.
      Reader done 23/11 00:43: no fatal finding, 3 errors, 2 undeclared gaps;
      "feasible, 19/27" stands as a prediction, not a theorem; 35-45
      pages of proof remain; the lower limit on T was an artefact.
- [x] (22/11 23:38) Map of the Lean archive by reading only (one Opus
      agent; nothing is built or run): the five final statements, the
      top levels of the proof chain, and what our Lean campaign could
      reuse. Output: after-grh/lean-archive-map.md.
      Done 23/11 00:09: unverified; about 2,000 lines read by eye, text
      scans over all files.
- [x] (23/11 00:09) The cheaper route found by the feasibility writer:
      Chirre-Goncalves-de Laat's RH argument (0.6792 for zeta from
      the pair correlation on [-1,1] plus positivity) in the family
      mod a prime under GRH. One Fable writer for a complete proof or
      the obstruction, then a hostile Fable reader. Output:
      after-grh/sdp-family-note.md and after-grh/sdp-family-verification.md.
      Writer done 23/11 00:43: claims a complete proof, constant 1.3207645
      (simple 0.679235, distinct 0.839617), T/(log q loglog q) -> infinity;
      hostile reader running.
      Reader done 23/11 01:00: the theorem stands as stated; one false
      numerical bound corrected; MINOR 2-7 open. Prior-art search
      started 01:05 (after-grh/sdp-family-prior-art.md).
      Prior art done 01:19: not found as a stated result; arXiv after
      19/11 not visible yet, recheck after two mailings.
- [x] (done 23/11 01:05: after-grh/README.md) (22/11 23:38) Synthesis for Fredrik in the morning: what Theorem 1.1
      says once GRH is granted, which of the above is worth pursuing,
      and what it would cost. Output: after-grh/README.md.
- [ ] (23/11 06:27) Fredrik, 23/11 morning: turn after-grh/sdp-family-note.md
      into a short paper. Deposit is a separate decision and waits for
      his word. Steps:
      (a) one Fable writer: LaTeX paper under after-grh/paper/ (amsart,
          format of extremal-note/), math-prose contract, MINOR 2-7 of
          sdp-family-verification.md applied, the window (T, 2T] added
          if the proof carries over, Hua-Yang's range read at the
          source; a public copy of the certificate script. The finding
          on the verification routine of Chirre-Goncalves-de Laat's
          code stays out of the paper and of the public script.
      (b) one Opus agent, in parallel: prior art rechecked (arXiv
          mailings after 19/11, the items listed as not searched) and
          every reference of the paper resolved.
          Done 23/11 06:55 (after-grh/sdp-family-prior-art-recheck.md,
          unchecked): still not found; listings seen through the
          Monday 23/11 mailing (submissions to Friday 20/11 14:00 ET);
          Hua-Yang's two papers give 0.6725 unconditionally on the
          whole range of part (i); bibliographic corrections passed to
          the writer.
      (c) one hostile Fable reader of the LaTeX text and the script.
      (d) coordinator reads the paper; findings applied; tectonic
          build; prose_lint.
      (e) second prior-art recheck after the Tuesday 24/11 mailing.
      (f) report to Fredrik; deposit only on his word.
      Status 23/11 07:35: (a)-(d) done. Paper at
      after-grh/paper/grh-family-simple-zeros.tex (12 pages, both
      windows); hostile reading: stands, no error in the proofs;
      corrections checked by a further reader, its five findings
      repaired. Open: (e), (f).
- [ ] (23/11 08:17) External referee report on the short paper (relayed by
      Fredrik: Downloads/grh-referee-report.pdf, prepared by OpenAI
      Codex; "be critical, do not take changes in just because").
      Each point verified before anything is applied; assessment in
      after-grh/paper/codex-referee-critique.md.
      (a) Point 1, Liu's preprint (Hexagon 2611.00509v1, 16/11):
          verified at the source by the coordinator (pp. 1-8). Our
          two prior-art searches never looked at that server. One
          Opus agent searches it and reads the rest of Liu's paper
          (after-grh/sdp-family-prior-art-hexagon.md). Then Remark 1.3
          and Section 6 of the paper.
      (b) Point 2, the abstract: accept.
      (c) Point 3, integrated error at the full band: recomputed by
          the coordinator, correct; also improves part (i). Changes
          Proposition 2.1, Theorem 1.1, Section 5. Needs a hostile
          check of the diff before it counts.
      (d) Point 4, Lean paragraph to a footnote: not applied; Fredrik's
          decision.
      Status 23/11 08:37: (a)-(c) applied and checked by a separate
      hostile reader (after-grh/paper/REFEREE-CHANGES-CHECK.md: the new
      Theorem 1.1 stands). Open for Fredrik: point 4; whether Liu goes
      into the prior-work section of the 2.6 draft; deposit.

- [x] (done 23/11 11:18: note in latex/family-theorem.tex, checked in external-review/liu-2611.00509-note-check.md; the Lean sentence waits for the deposit) (23/11 11:12) Fredrik's decisions on the two open points of the box
      above (23/11, after a for-and-against evaluation): (1) the Lean
      paragraph of the short paper stays in the introduction as it
      is; at deposit time the status of the three checks still
      running at the 22/11 stamp is read again, and only if they
      have passed is a sentence added that the bounds hold without
      hypothesis granted the formal proof. (2) Liu's preprint goes
      into Section "Relation to prior work" of the 2.6 draft as a
      dated note.
      (a) Re-read at the source what the note states: Liu pp. 4-7
          (definitions, Theorems 2-4, Corollaries 1, 2, 5, Remark 2),
          his bibliography; Hua-Yang v2 Theorem 2.1 for the height
          range.
      (b) Write the note (latex/family-theorem.tex only: the review
          package has no such section) and the bibliography entry;
          math-prose rules; statement level, proofs not checked.
      (c) A separate reader (Opus) checks every sentence of the note
          against the two PDFs.
      (d) Build, consistency checker, WORKLOG, commit.

- [x] (23/11 11:19; done 23/11 14:36: published by Fredrik,
      doi:10.5281/zenodo.24465531, files of commit df90137) Before a
      deposit of the short paper (Fredrik asked
      23/11 whether it is ready; the deposit itself is his word):
      (a) cold end-to-end read of the final text by a fresh hostile
          reader (Fable): the text has been patched in five rounds
          since its last full read, and the last two patches
          (Remark 1.3(d), Section 6) were read by the coordinator
          only. Report: after-grh/paper/FINAL-READ.md.
          Done 23/11 11:40: no error, seven imprecisions (six applied,
          one rejected), nits applied selectively; assessment at the
          end of the report. The changes go to a separate reader
          together with those of (b) and (c).
      (a2) (23/11 13:26, done) supplementary external source review
          (OpenAI Codex, relayed by Fredrik) assessed: no error
          reported; Pratt's 50.073% flagged in project notes
          (verified, status notes added; the short paper does not
          cite it); Montgomery 1973 read at pp. 181-182; the
          search sentence of Section 6 says "under GRH" again.
          Assessment: last addendum of
          after-grh/paper/codex-referee-critique.md. Three changed
          sentences, read by the coordinator only.
      (b) prior-art recheck after the Tuesday 24/11 arXiv mailing,
          Hexagon included (step (e) of the box above); update the
          search paragraph of Section 6.
          23/11 13:50: Fredrik decided to deposit today, for the
          date, without waiting for that mailing; the paper states
          the gap. Hexagon rechecked 13:34 (no new record). The
          recheck after the mailing stays open as a step AFTER the
          deposit; a hit goes into a version 2 of the record.
      (c) read the status of the Lean checks again and apply the
          decision of 23/11 on the Lean paragraph.
          Done 23/11 13:33: Sutherland's page unchanged since
          22/11 16:20 UTC, three checks still running; no sentence
          added.
      (c2) separate reader over all changes since FINAL-READ
          (Fable): done 23/11 13:50, after-grh/paper/DIFF-READ.md; one
          error (a sentence of the Lean paragraph overtaken by our
          own search record), five imprecisions, all applied; the
          corrections checked by the same reader; its last four
          small points applied and read by the coordinator only.
      (d) cosmetic underfull lines; bundle = tex, PDF, certificate.py,
          certificate.log only.

- [ ] (23/11 14:36) After the deposit of the short paper:
      (a) prior-art recheck after the Tuesday 24/11 arXiv mailing
          (announced about 02:00 CET) and after the Wednesday one,
          Hexagon, Zenodo and GitHub included; record in
          after-grh/; a hit goes to Fredrik and, if he decides, into
          a version 2 of the record.
          Tuesday mailing: done 24/11 09:05, NOT FOUND
          (after-grh/prior-art-recheck-2026-11-24.md).
          Wednesday mailing: done 25/11 13:00, NOT FOUND
          (after-grh/prior-art-recheck-2026-11-25.md). Item (a) is
          done; further rechecks only on Fredrik's word.
          Thursday mailing, on Fredrik's word: done 26/11, NOT FOUND
          (after-grh/prior-art-recheck-2026-11-26.md); arXiv:2611.34546
          (Xu: 0.7127 for zeta under RH, above 19/27) noted there; all
          Lean checks finished 25/11 21:49 UTC.
          (28/11 23:58) wording for GRH(q) in a version 2 proposed on
          Fredrik's word: after-grh/paper/v2-hypothesis-wording.md
          (statements and title kept conditional; one sentence in the
          abstract; the Lean paragraph rewritten). Waits for Fredrik.
          (29/11) Fredrik chose the other form: theorem and title
          without GRH(q), the dependence stated beside it; proposal
          rewritten. A version 2 still waits for his word.
          (29/11 23:23) Fredrik: "ok!" -> version 2 prepared. Edits
          applied to the source (59efec7), builds, lint clean; a
          separate hostile reader (Fable) reads the diff, the earlier
          small edits and the facts -> after-grh/paper/V2-READ.md.
          Then: corrections, check of them, Zenodo description v2,
          rebuilt files, form filled in Chrome; Fredrik clicks Publish.
          (30/11 00:06) PUBLISHED by Fredrik: version 2,
          doi:10.5281/zenodo.24665041 (concept 10.5281/zenodo.24465530),
          files as in commit ca44271 (PDF md5 fe511701).
          (03/12 14:12) Status read on Fredrik's request: NOT FOUND
          (after-grh/prior-art-recheck-2026-12-03.md). New: claims of
          RH for Dedekind zeta of totally real and CM fields (Axiom,
          Hexagon 2611.01389, Lean, three cited theorems as axioms;
          B. Liu, arXiv:2612.00545); the chat answer of 30/11 missed
          them, corrected there. Close item: Kim, Hexagon 2612.00309
          (CGdL test, 67.92% for one linear combination); its bound
          C_1 >= 1.3200965 caps Proposition 3.1 at beta = 1 at
          0.6799 / 0.8400; certificates checked with our own script
          (after-grh/kim-ep1-ceiling.md). Open, Fredrik's decision:
          whether the ceiling goes into a version 3 (needs a hostile
          check first); whether the totally real / CM families are a
          topic.
          (03/12 22:43) Further analysis on Fredrik's request, three reports:
          after-grh/kim-ep1-hostile-check.md (hostile Fable: Kim's
          C_1 >= 1.3200965 HOLDS on all five points, certificates
          checked in interval arithmetic; first non-trivial lower
          bound; the ceiling applies exactly to Proposition 3.1 for
          every beta <= 1); after-grh/ep1-literature-and-family-
          support.md (Opus, unchecked: Goldston-Yildirim, Canad. J.
          Math. 50 (1998) Thm 4 may be the family input that Remark
          rem:1.3155 calls missing; if the transfer holds, 1.3155 ->
          0.6845 / 0.84225, beyond the ceiling); after-grh/grh-
          totally-real-cm-status.md (Opus, unchecked: scope of the
          Axiom/Liu claims; dLRTW for abelian fields is already
          unconditional by the Dirichlet theorem, so Remark 1.3(e)
          "under GRH" is out of date; no natural analogue of the short
          paper over totally real / CM fields yet).
          Next, Fredrik's word: verify the Goldston-Yildirim
          translation and the transfer lemma (agent mathematics, a
          candidate until a hostile Fable check).
          (04/12 00:25) Done on Fredrik's word: hostile Fable check,
          after-grh/gy-route-hostile-check.md. GY Theorem 4 and the
          main-term translation hold, but the transfer to the window
          FAILS (GY's statistic is a sinc^2-weighted mean over all
          heights); the input of Remark rem:1.3155 is not in print.
          A family analogue of GGOS would give 1.3154292 (0.684570 /
          0.842285) for q -> infinity, log T = o(q), under RH + GRH for
          moduli up to (qT)^(1/2): a GGOS-length project, every step
          new. Open, Fredrik's decision: whether to attempt it (first
          step: GGOS, Proc. LMS 80 (2000), and Goldston-Gonek, Acta
          Arith. 84 (1998), through a library).
      (b) the four small edits made after the check of the
          corrections and the title line have been read by the
          coordinator only; a version 2, if there is one, starts with
          a separate reader over them.
      (c) open decisions that the deposit does not settle: whether
          and how to tell Chirre-Goncalves-de Laat about the
          verification routine (after running their code, which
          needs Fredrik's word); the constant C; whether the 2.6
          draft should cite the short paper.
- [x] (04/12 09:07) Version 3 of the short paper, on Fredrik's word
      (4/12). Two changes: (1) Remark
      rem:1.3155 gets Kim's bound (Corollary A.2 of Kim v0.2.7) as the
      floor for every constant obtainable from Proposition 3.1, with
      CMR cited for EP1; (2) Remark rem:known gets one closing
      sentence: the forms of RH assumed in (a), (b), (d), CGdL and
      dLRTW concern zeta and Dirichlet L-functions (dLRTW's GRH is RH
      for zeta_K, a product of Dirichlet L-functions for abelian K,
      read at the source, arXiv:1908.04876v1 lines 301-312) and hold
      by the Lean theorem. Steps: edits; build; lint; separate hostile
      reader (Fable) -> after-grh/paper/V3-READ.md; corrections;
      Zenodo description v3; redaction sweep; release files; Fredrik
      clicks Publish.
      (04/12 09:23) Edits, hostile read (V3-READ.md, HOLDS) and the
      check of the corrections (HOLDS) done; committed. Waits for
      Fredrik: label 3 or 2.1; then the Zenodo form.
      (05/12) Fredrik: label 3. Date line set to 5 December 2026
      (5b11dae). Publication on hold (Fredrik): external review with
      ChatGPT first; memo external-review/openai-review-prompt-short-v3.md,
      files in external-review/short-v3-review/. The date line must be
      reset to the actual release day.
      (06/12) PUBLISHED: doi:10.5281/zenodo.24903044 (version 3,
      2026-12-06; concept doi:10.5281/zenodo.24465530). Files read back
      by checksum. Done.

- [ ] (07/12 00:20, Fredrik: work on overnight, literature and new
      variants welcome) (a) Literature sweep since the last recheck
      (03/12): arXiv math.NT listings, Hexagon, Zenodo, GitHub; record in
      after-grh/prior-art-recheck-2026-12-07.md with the servers searched.
      (b) Scouting of new variants now that GRH for Dirichlet L-functions
      holds (Lean): GRH-conditional results on Dirichlet families that
      become unconditional and can be pushed with the tools of paper 1
      and the short paper; after-grh/variants-scouting-2026-12-07.md
      (Opus, candidates only). (c) Paper 2: the three error-term repairs
      E1-E3 of family-mixed-moment-hostile-check.md, using the kernels of
      paper 1; after-grh/paper2-error-terms.md (Fable, candidate until a
      hostile check).
      (07/12 night) (a) done: nothing affects the three works. (b) done;
      hostile check of the two most concrete variants
      (variants-hostile-check-2026-12-07.md, Fable): 2b (at least
      6/7 - o(1) of chi mod q have ord_{1/2} L <= 1; Hughes-Rudnick
      variance + Cantelli) HOLDS, prior art not found (method in print
      for a neighbouring statement, Zhao 2503.15832v2 Sec. 4.5); 3b
      (19/27 down to bounded height in paper 1) FEASIBLE, 5-10 pages,
      key step: replace prop:Nw by the chi-averaged explicit formula.
      3b written and checked (paper1-bounded-height.md, HOLDS WITH GAPS,
      repairs adopted): candidate for paper 1 version 2 (Fredrik).
      (c) Paper 2 complete as notes, each link checked once (HOLDS WITH
      GAPS, repairs in the trailers): paper2-error-terms.md,
      paper2-main-term.md, paper2-x1-x6.md (Theorem 2.5: 0.70736457689990
      - o(1) simple, (log q)^{1/2+eps_0} <= T <= (log q)^A; Corollary 2.6
      via Lean). Next, on Fredrik's word: a numerical test of the family
      identity at small q; the consolidated paper 2 (.tex) with the nine
      repairs; a prior-art recheck; ChatGPT review; Zenodo.
      (07/12, Fredrik: "Vi kör!") Consolidated text after-grh/paper2/
      xu-family.tex (Opus, 20 pp.; certificate.py reproduces Xu's
      fraction, rerun by the coordinator). Next: hostile Fable read of
      the whole text; dedicated prior-art search (family version of
      Xu's test; Hexagon included); then Fredrik: title, ChatGPT review,
      release.
      (07/12) PUBLISHED: doi:10.5281/zenodo.24934019 (version 1; concept
      doi:10.5281/zenodo.24934018), after the ChatGPT 6 Pro review
      (external-review/openai-critique-paper2.md; nine findings applied,
      hostile read of the changes HOLDS WITH MINOR POINTS). Archive
      paper2-provenance.zip (59 files at 92038a72063e) public by Fredrik's
      decision. Optional: hostile style review (WRITER-NOTES item 5); KMV
      citation. Next: paper 1 version 2 (Theorem 1.1' at bounded height,
      the 6/7 remark; reread Remark 1.4(c) on the CLLR weighting).
- [x] (07/12, Fredrik: "Ja, kör!") Paper 1 version 2: Theorem 1.5
      (19/27 for T_0 <= T <= (log q)^A; Section 7 by replacements of
      Sections 2-6, with the repairs of paper1-bounded-height-hostile-
      check.md), Remark 1.6 (6/7 at the central point), Remark 1.4(c)
      CLLR wording, title without "at polylogarithmic height". Numbering
      of Sections 1-6 frozen (paper 2 cites it). Steps: draft (Opus) and
      prior-art search (Opus) in parallel; hostile Fable read of the
      diff; ChatGPT 6 Pro review; release as version 2 of the record
      (concept doi:10.5281/zenodo.24908200), Fredrik clicks Publish.
      (07/12) PUBLISHED: doi:10.5281/zenodo.24942381 (version 2; concept
      doi:10.5281/zenodo.24908200); archive paper1-provenance.zip (63
      files at 3e1df5c4a622) public by Fredrik's decision. Done.
- [ ] (07/12, Fredrik: "Ja, bra plan!") arXiv readiness of paper 1,
      after Zenodo version 2, before any endorsement letter: (1) cold
      whole-paper read by a Fable referee persona (terse specialist;
      style and substance; what to strike, what is missing); (2) arXiv
      edition restructured so that 19/27 at bounded height is proved
      directly (Section 7's replacements merged into Sections 2-6;
      paper 2 keeps citing Zenodo version 1 by DOI), then a hostile
      check of the rewrite; (3) open CITE-CHECKs (Sono16, Özlük, journal
      data), Dickinson's journal PDF; (4) ChatGPT review of the arXiv
      edition. Then: a letter to Södergren (draft only) asking for the
      math.NT endorsement with paper 1 as the paper shown.
      Fredrik first checks submission 7970779 and its code on arXiv;
      Claude checks arXiv's current endorsement and AI-content rules.
      (07/12, checked on info.arxiv.org and blog.arxiv.org) Endorsement
      is per category and stays for later submissions while in good
      standing; endorsers need papers in the domain submitted 3 months
      to 5 years ago; since 10/12/2025 (math) an institutional e-mail
      alone no longer qualifies. Generative AI: allowed, must be
      disclosed as methodology, not listed as author, the author takes
      full responsibility; moderators may decline work needing
      significant revision. Rate limit since 1/10/2026: at most two
      submissions per calendar month and three active at a time
      (rejected ones count) - plan the order of the papers accordingly.
      (07/12) Cold read done (after-grh/paper1/REFEREE-COLD-READ.md: no
      error; major presentation revision) and citation checks done
      (after-grh/paper1/CITE-CHECKS-v2.md). Fredrik's decisions for the
      arXiv edition: main theorem under GRH with a three-sentence remark
      on the Lean theorem (no separate unconditional corollary); the 6/7
      result as a proposition in a short section of its own with a
      self-contained variance bound; Section 8 as a note of at most
      about eight sentences with the archive DOI and a title-page
      footnote; Corollary 1.3 kept, citing the short paper's DOI (no
      rule against citing Zenodo; Fredrik's objection). Rewrite to
      after-grh/paper1-arxiv/ (Opus), then hostile check (Fable).
      (07/12) arXiv edition done: after-grh/paper1-arxiv/cgg-family-arxiv.tex
      (32 pp.), hostile read HOLDS WITH MINOR POINTS (applied); ChatGPT 6
      Pro as referee minor revision, as moderator accept in math.NT
      (applied; hostile check of the changes HOLDS WITH MINOR POINTS,
      applied). The arXiv readiness items 1-4 are done. Erratum for any
      later Zenodo version of paper 1: the Cauchy step in the proof of
      Lemma 5.8 (cgg-family.tex l. ~2001, C_0 = 1) has the gap repaired in
      the arXiv edition (C_0 = 3, L >= 24). Next: the endorsement letter
      to Södergren (draft only), after Fredrik has checked submission
      7970779 and its code.
      (07/12 evening) Style: internal and external reviews merged
      (after-grh/paper1-arxiv/STYLE-MERGE.md). Stage 1 prose (frozen
      math); stage 2 level: standard material (gamma bounds, Lemma 2.1
      background, Lemma 5.2(c) numerics, the proof of Proposition 6.1)
      to an appendix or replaced by citations where verified, Lemma 4.6
      compressed if CGG (5.6)-(5.12) can be checked, Proposition 4.14's
      Euler-product step written out; Remark 1.2 -> one sentence after
      Theorem 1.1 plus the full remark at the end (Fredrik). Then a
      hostile check of stage 2 and ONE final review round with a new
      angle (the endorser's first reading); no further rounds unless it
      finds an error.
      (08/12) Review rounds closed (endorser's-eye review: would
      endorse). Submission 7970779 found incomplete and expired
      (2026-09-02); Fredrik starts a new math.NT submission for a fresh
      endorsement code. BEFORE UPLOAD to arXiv: strip every TeX comment
      from the source (arXiv archives the source, comments included;
      ours hold internal check notes and repository paths), rebuild and
      compare the PDF text with the commented version; upload TeX
      source, not PDF.
      (08/12) Paper 1 version 3 (the arXiv edition) PUBLISHED on Zenodo:
      doi:10.5281/zenodo.24958074; its PDF is the letter's attachment.
      Next: Fredrik sends the endorsement letter (Gmail draft).
- [ ] (05/12) Beyond Kim's ceiling in the prime-modulus family: the CGG
      family route (after-grh/cgg-family-feasibility.md) combined with
      Xu's local test (after-grh/beyond-ceiling-scouting.md, Opus,
      unverified; expected 0.70736 at theta -> 1/2, beats the ceiling
      from theta >= 0.3858). Falsifiers on Fredrik's word (5/12):
      Xu's Thm 5.1 HOLDS (after-grh/xu-thm51-hostile-check.md, Fable);
      G2(c) candidate proof, no loss of theta
      (after-grh/g2c-mollifier-partial-sums.md, Fable, needs an
      independent hostile check; done 06/12: HOLDS, after-grh/
      g2c-hostile-check.md, conditional on G2(a)). Next: the
      principal part of the family mixed moment against Xu's density
      (falsifier 3): main terms agree, constant unchanged (after-grh/
      family-mixed-moment-main-term.md, Fable, candidate); G2(a)
      (kernel Mellin bound).
      (06/12) Mixed moment hostile check: main term HOLDS, gaps in the
      error terms at polylog T (W(gamma/T) -> W_T needs a mean-square
      bound; right-line argument to be replaced). G2(a) proved
      (g2a-kernel-mellin-bound.md) and hostile check HOLDS WITH GAPS
      (g2a-hostile-check.md; sigma >= 1 required; the mixed moment's
      5.2 needs (1+|t|)^{-3} or a min(1+|t|, y^{1/2}) prime-sum bound).
      Open: G1, G3, G4 of the feasibility note; the three error-term
      repairs; then a consolidated write-up. Decision for Fredrik:
      the shape of the paper (one paper, or CGG family first).
      (06/12) Fredrik: two steps. Paper 1 = the CGG family alone
      (19/27 - o(1), every theta < 1/2); paper 2 = Xu's local test on
      top (0.7074), which owns the three mixed-moment error-term
      repairs. Paper 1 needs: G1 with the zero count N(w) and the
      passage w -> sharp count (fifth gap of cgg-family-verification.md)
      and the second line of (2.2); G3 with the kernel log-moment
      bound int |W|(log r)^i << m(w)(log T_2)^i, i <= 4; G4. Three
      Fable agents launched 06/12, each to be followed by an
      independent hostile Fable check; then the consolidated text.
      (06/12) G4 HOLDS after repairs (g4-continuous-moments.md,
      g4-hostile-check.md). G1 HOLDS WITH GAPS (minor: page citations
      for (S1)-(S4), Lemma H to be checked in the consolidated text;
      g1-hostile-check.md). G3 HOLDS WITH GAPS (minor; g3-hostile-check.md).
      All gaps of paper 1 checked. Next: a prior-art search for the
      family CGG result (with Hexagon), then the consolidated text.
      Prior art NOT FOUND (prior-art-paper1-2026-12-06.md); cite Liu,
      Hua-Yang, Wu, Lin. Consolidated text of paper 1: started 06/12.
      (06/12) Draft after-grh/paper1/cgg-family.tex (26 pp.): hostile read
      HOLDS, corrections applied and checked. Next: Fredrik's ChatGPT
      review (memo external-review/openai-review-prompt-paper1.md), then
      openai-critique-paper1.md; open CITE-CHECKs; the distinct-zero
      consequence (0.84777, in a comment) for Fredrik's decision.
      (06/12) ChatGPT review received (external-review/
      paper1-referee-report-openai-2026-12-06.pdf, 18 findings); assessed
      in after-grh/paper1/openai-critique-paper1.md; repairs of
      lem:scaling (residue at w = -w'), lem:Ssum (cancellation) and
      thm:twisted (terms with q | l) applied (2a1d1e7); hostile Fable
      check running (REFEREE-REPAIRS-CHECK.md). Open: finding 6 (derive
      delta of CGG (5.12) explicitly, then hostile check); finding 18
      (condense Section 7 for arXiv?) for Fredrik.
      (06/12) The 11-page review PDF was a re-rendering whose findings
      9-18 differ from the chat's own report (26 pp., ...-original.pdf,
      now the report of record; Fredrik spotted it). Original O9, O10,
      O12, O14 (Dickinson arXiv:2211.06264), O15 (Xu) applied. For
      Fredrik: O16 (state Theorem 1.1 under GRH plus a Lean corollary?),
      O17 (condense Section 7). At release (O18): name the archived
      snapshot DOI and commit in Section 7. Research item (O11): sigma
      with sigma^{-2} = o(L) keeps the kernel constant q^{o(1)}; could
      the height range go below (log q)^{1/2+eps}? Steps to revisit:
      admissibility, prop:reduction, prop:Nw for small sigma, lem:R1,
      the exterior tail (O(q(1+sigma)L)).
      (06/12) Revision DONE and checked: REFEREE-REPAIRS-CHECK.md HOLDS
      (one text error in the lem:scaling repair found and fixed). O16,
      O17 decided (Fredrik delegated): Theorem 1.1 under GRH (primitive
      characters, modulus 1 included) + Corollary 1.2 via Lean; Section 7
      condensed, record in after-grh/paper1/PROVENANCE.md. Open: CITE-
      CHECKs, delta (O6), distinct zeros (0.84777), O11 research item,
      O18 at release.
      (06/12 evening) CITE-CHECKs resolved (CITE-CHECKS.md; Lemma 5.8
      now by partial summation, LEMMA58-CHECK.md HOLDS); O6 DONE: Lemma
      lem:delta with the explicit delta (DELTA-CHECK.md HOLDS, equals CGG
      (5.12)). Round-2 ChatGPT review applied and checked. Open: distinct
      zeros DONE (Corollary 1.3, 0.8477; DISTINCT-CHECK.md HOLDS), O11
      research item, O18 at release, release decision; short paper v4 (if
      any): Section 4 says the family lacks the 19/27 input, now supplied; before arXiv read Dickinson's journal PDF.
      (06/12 23:17) Fredrik: release version 1 on Zenodo today. Release
      files built and frozen (WORKLOG); O18 done (archive + commit in
      Section 7). Next: Zenodo form, Fredrik clicks Publish.
      (06/12) PUBLISHED: doi:10.5281/zenodo.24908201 (version 1; concept
      doi:10.5281/zenodo.24908200). Open: O11 research item; Dickinson's
      journal PDF before arXiv; a human specialist for Sections 3-4.
## 3. Part II

- [x] (done 23:21: REVIEW-2.md; accurate on the preprint, four
      corrections, noted at the head of README.md) (17/11 23:00) Second reader, hostile (Fable), of
      dsouza-assessment/README.md: the statements, the constants and
      the Section 8 consequences for Part II, against the source.
- [ ] Decide what Part II is now (Fredrik). Johns (weighted family,
      0.9322 unconditional) and D'Souza (unweighted, 0.7235
      unconditional, 0.9059 from published density theorems) have
      overtaken the programme towards 11/12 of PLAN-ARCHIVE §B-C;
      Theorem S stands but is passed in value for lambda < 1.882.
      (archive L479, L526-L581, L604)
- [x] (done 23:05; dsouza-assessment/DFS-2025-reading.md: a precedent
      for the idea in the ILS family, not for D'Souza's step near
      sigma = 1; nothing in our text contradicted; started 17/11 23:00) Read Devin-Fiorilli-Sodergren (2025) before
      Part II is rewritten (dsouza-assessment/README.md §8.5): is it a
      precedent for replacing a zero-free strip by density estimates?
- [x] (done 23:10; dsouza-assessment/DPR-2023-reading.md) (17/11 23:05) Read Drappeau-Pratt-Radziwill, ANT 17 (2023)
      805-830: one-level density beyond the classical support for
      Dirichlet L-functions, the family closest to ours; and decide
      which of Kowalski-Michel, Baier-Zhao, DFS belong in Part II's
      prior work (DFS-2025-reading.md, items 6-7)
- [ ] Rewrite the obstruction paragraphs of Part II and of
      latex/part2-note.tex, which D'Souza's density route has made
      outdated (not contradicted); line numbers in
      dsouza-assessment/README.md §8.2. Needs a hostile Fable reader.
- [ ] Whether to rebuild D'Souza's Lean development (third-party build
      code; Fredrik). (archive L108)
- [ ] Johns, the parts Lean does not cover (Theorems 1.2, 1.3,
      1.4(b),(c), Corollary 1.5, the certificates behind 0.9155 and
      0.9241): only if Fredrik chooses option (c) of PLAN-HUMAN 15/11.
      (archive L270)

## 4. Certification of three floating-point numbers

- [x] (done 23:19: all three RIGOROUS, audit-25/CERT-REVIEW.md; Fable
      reader reran their scripts and re-derived the tail argument) (17/11 23:00, Fredrik: yes) The TwinPrime session certifies with
      Arb ball arithmetic: I_b; the supremum 0.02981 of Proposition
      7.3(b); a(6, 1) and the threshold 2.3745 of Appendix D.7. Own
      code, results reported back; each certificate is read here
      before the text says "certified"
## 5. Records and communication

- [x] (done 18/11: reading + second check) (17/11 23:28, Fredrik asked) Verification read of A. Sodergren's
      most recent paper in our area: Cech-Devin-Fiorilli-Matomaki-
      Sodergren, arXiv:2505.18712 (Maass-form families, extended
      density theorem). Hostile Fable read, findings verified at source
      before anyone calls them errors. Nothing goes to the authors
      without Fredrik's decision; not combined with any endorsement
      matter. Output: external-review/cdfms-2505.18712-reading.md
- [x] (draft 00:24: letters/sodergren-cdfms-lemma22.md, Gmail draft;
      E1 confirmed by a second reader) (18/11 00:19, Fredrik: yes) Letter to the authors of
      arXiv:2505.18712 (to Sodergren), drafted only after the second
      check of Lemma 2.2 (external-review/cdfms-E1-second-check.md);
      Gmail draft, Fredrik sends. The readings are export-ignored
      (.gitattributes) until the authors have answered. SENT by Fredrik
      18/11 (recorded 10:29)
- [ ] Sodergren and coauthors: a reply on arXiv:2505.18712, if one
      comes. On an answer, decide whether the readings leave
      export-ignore. (23/11: a reply came on 21/11; the
      export-ignore decision is Fredrik's and is open)
- [x] (SENT by Fredrik 24/11 13:11; recorded 25/11) (24/11 10:40) Two first-contact letters about the short paper
      (Fredrik, 24/11: yes): one to T. Z. Liu (Hexagon 2611.00509),
      one to Hua and Yang. Three to four sentences each, his nine
      letter rules, public facts only (the deposited paper, Remark
      1.3(c) and (d)); new messages in the Drafts folder, not sent;
      texts and what rests on what under letters/. Checked before
      writing: arXiv:2608.16034 is at v2 and arXiv:2609.27808 at v1,
      Hexagon 2611.00509 at v1 (24/11 09:32 UTC). Fredrik reads and
      sends.
      Drafted 24/11: letters/liu-short-paper.md (draft
      r-1116644469693685536) and letters/hua-yang-short-paper.md
      (draft r-1649131597696024211). Open until Fredrik has sent or
      dropped them.
- [x] (23/11) Reply to Sodergren: thanks and a pointer to the short
      paper (letters/sodergren-lemma22-thanks.md). SENT by Fredrik
      23/11 23:38
- [ ] Redaction pass with Fredrik, so that letters/ and PLAN-HUMAN.md
      can return to snapshots (the list is at archive L212).
- [ ] Johns: a reply to the letter of 16 Nov, if one comes.
- [ ] Publish the repository openly? (Fredrik; requires the redaction
      pass and cleaning up tool-results references.) (archive L606)

## 6. Lean

- [ ] Evaluate tracyphasespace/riemann-lean as a dependency for the
      prime side. Parked with the campaign (last Lean change 4 Sep).
      (archive L1016)

## 7. Maintenance

- [ ] fejer_check.log no longer matches fejer_check.py: regenerate, or
      mark it historical. (archive L945)

## 8. Parked

- Next paper, the symplectic port (quadratic characters): not before
  Paper 1 is on arXiv with a human expert reading behind it;
  NEXT-PAPER.md. (archive L402, L411)
- Height-axis extension (experiment-height-axis/): Hua-Yang's second
  version contains its results as statements. Six boxes (archive L419,
  L421, L424, L429, L445, L449: Lemma 4.4's endgame display, window
  swap, tail rewrite with the A6-A8 recompute, G1/B.6 constants under
  the swap, W1 integration, Wall 2) wait on Fredrik's decision whether
  this line continues.
- Note for future probes: gevrey_window_functional.R_generic implements
  the even-only identity; window_hunt.py has the general form.
  (archive L1738)

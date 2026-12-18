# Mathlib PR package: conductor_changeLevel_of_isPrimitive — OBSOLETE

**Status: OBSOLETE as of 2026-08-15. Do not submit. The lemma is already
in Mathlib, in a strictly more general form.**

## What happened

The lemma was found "missing from Mathlib" on 2026-08-13 and proved in
`lean/ZetaGap/ZetaGap/FamilyTheorem.lean`. It was in fact added upstream
two months earlier and we simply did not find it:

* **Upstream name:** `DirichletCharacter.conductor_changeLevel`
* **Upstream PR:** leanprover-community/mathlib4#38339,
  *"feat(NumberTheory/DirichletCharacter): add conductor_changeLevel and
  subgroups of characters mapping to one"*, by Xavier Roblot,
  merged 2026-06-08 (commit `756be5edc9`)
* **File:** `Mathlib/NumberTheory/DirichletCharacter/Basic.lean`, directly
  after `mem_conductorSet_iff_conductor_dvd` — exactly the file *and*
  the insertion point our PR notes had named as the target

```lean
/-- The conductor is invariant under `changeLevel`: lifting a Dirichlet character `χ` of level `n`
to a multiple level `m` does not change its conductor. -/
theorem conductor_changeLevel {m : ℕ} [NeZero m] (hm : n ∣ m) :
    (changeLevel hm χ).conductor = χ.conductor
```

Upstream is more general: no primitivity hypothesis, and it is already
stated over an arbitrary `[CommMonoidWithZero R]` — the generalization our
notes listed as PR work to be done.

## Our lemma is a one-line corollary

Our statement is the `IsPrimitive` special case, since `hψ : ψ.IsPrimitive`
is definitionally `ψ.conductor = c`:

```lean
theorem conductor_changeLevel_of_isPrimitive {q : ℕ} [NeZero q] {c : ℕ}
    (hcq : c ∣ q) (ψ : DirichletCharacter ℂ c) (hψ : ψ.IsPrimitive) :
    (changeLevel hcq ψ).conductor = c := by
  rw [conductor_changeLevel, hψ]
```

Verified 2026-08-15 with `lake env lean` against this project's pinned
Mathlib (`v4.33.0-rc2`, snapshot `51e6992`, 2026-08-03) — which already
contains the upstream lemma. Our ~20-line proof reduces to this `rw`.

## Consequences

* No PR. The forking/branching/attribution plan below is void.
* Any claim in the write-up that this lemma is absent from Mathlib is
  false and has been corrected (`PLAN.md`, `PLAN-HUMAN.md`,
  `family-theorem-draft.md`, `FamilyTheorem.lean` docstring).
* `FamilyTheorem.lean` still carries the long hand proof. It is correct and
  builds, so it was left alone; replacing the body with the one-liner above
  is a safe optional cleanup.
* Lesson for the next "missing from Mathlib" find: grep the *general*
  name (`conductor_changeLevel`) before the hypothesis-decorated one
  (`conductor_changeLevel_of_isPrimitive`), and check the docs site for
  the target file rather than only the local checkout at the time.

---

## Original plan (kept for the record — superseded)

Contents: the lemma + PR notes in `conductor_changeLevel.lean`.

Process once Fredrik gave the go-ahead (the PLAN-HUMAN decision):
1. Fork mathlib4, branch `conductor-changeLevel`
2. Add the lemma to `Mathlib/NumberTheory/DirichletCharacter/Basic.lean`
   (generalized to R per the notes), run `lake build` + linters
3. PR text: "Add conductor invariance under induction: the induced
   character of a primitive character has the same conductor. Needed
   downstream for Möbius decompositions over conductors; apparently
   absent (only ≤-direction lemmas exist)."
4. Attribution: Fredrik Prüzelius + Claude (per Mathlib's AI policy:
   declare AI assistance in the PR description)

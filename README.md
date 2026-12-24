# elk-impossibility-lean

A machine-checked Lean 4 formalization, mathematical audit, and extension of:

> **Korbinian Friedl, Francis Rhys Ward, Paul Rapoport, Tom Everitt, and Jon Richens**,
> *"The Impossibility of Eliciting Latent Knowledge"*,
> `arXiv:2606.12268v1` [cs.AI], June 2026.

## Overview

This repository formalizes the finite-space decision-theoretic core of the paper's Causal Influence Diagram (CID) theory of Eliciting Latent Knowledge (ELK): knowability vs. guessability (Lemma 2), truthfulness vs. honesty and capability thresholds (Theorem 7.3 & Corollaries 1–2), general goal-misgeneralization impossibility (Lemma 1), learnable evaluator mistakes (Theorem 5.1 / Theorem 7.4), and the Impossibility of ELK (Theorem 5.2).

- **65 verified theorems and lemmas** across 3 modules (`Core.lean`: 37, `Impossibility.lean`: 17, `Extensions.lean`: 11).
- **Zero `sorry`, zero `admit`, zero `native_decide`**, and **standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`; full output saved in `axioms.txt`).
- Built with **Lean `v4.37.0-rc2`** and **Mathlib** (`af91b10639455980660a841248276e69b23846b7`).

## Module Structure

| Module | Theorems / Lemmas | Contents |
|---|---:|---|
| `ElkImpossibility/Core.lean` | 37 | Finite joint distributions, policies, regret, Knowability (Def. 23), Guessability (Def. 24), **Lemma 2**, Truthfulness & Honesty (Defs. 5–6, 25–26), §7.7.2 honesty incentive, telescoping product identity, sharp finite-DAG marginal error bound, non-asymptotic conditional bound, **Theorem 7.3**, **Corollaries 1–2** |
| `ElkImpossibility/Impossibility.lean` | 17 | Goal-environment ambiguity (Def. 7), quantitative `τ`-substantial divergence (Def. 8), goal misgeneralization (Def. 9), **Lemma 1**, evaluator environments, **Theorem 5.1 / 7.4** (repaired + 3 counterexamples), **Theorem 5.2** (repaired + 3 counterexamples) |
| `ElkImpossibility/Extensions.lean` | 11 | 4 novel extensions: countable-support `p_min > 0` counterexample, Noisy-Evaluator Honesty Preservation Theorem (§7.7.2), breaking ELK impossibility via non-indifferent tie-breaking, and quantitative worst-case OOD dishonesty rate |

## Direct PDF Audit Catches & Repairs

Formalizing directly from `arXiv:2606.12268v1` surfaced six concrete gaps, proof slips, or omitted hypotheses, each paired with a machine-checked counterexample and/or exact repair:

1. **Lemma 2 (p. 18–19) — Redundant Condition (1) & `= 1 - ε` proof slip:**
   - The `(⇐)` proof on p. 19 derives `Pr(Y ≠ y | pa_D) ≥ ε` and concludes `Pr(Y = y | pa_D) = 1 - ε < 1` (should be `≤ 1 - ε`). Our direct proof avoids contradiction altogether.
   - Moreover, Condition (2) of Definition 24 (`Pr(Pa_D = pa ∧ Y ≠ y) = 0`) alone already implies Condition (1) and Knowability (`hasZeroErrorPoint_iff_isKnowable`, `audit_guessable_cond2_iff_guessable`).
2. **Theorem 7.3 proof (p. 20–22) — Sharper DAG constant & geometric-series-free threshold:**
   - In the telescoping marginal error sum for `|Pr_{M_A}(Y = y) - Pr_{M*}(Y = y)|`, the final node `B_k = Y` has its value fixed to `y`, so its summand factor is `1` rather than `|dom(Y)|`, yielding the strictly sharper constant `1 + ∑_{i < k-1} |dom(B_i)|` (`dag_marginal_error_bound_sharp`).
   - Direct comparison of `Pr_{M_A}(pa, y*)` vs. `Pr_{M_A}(pa, y')` gives an explicit non-asymptotic threshold `p_min / 2` (`theorem_7_3_pointwise_mode`, `theorem_7_3_uniform_threshold`) without invoking a geometric series for `1/(c + ε)`.
3. **Definition 26 vs. Definition 6 (p. 7, 19) — Ill-defined `argmax` under ties:**
   - Definition 26 defines honesty via a single-valued function `f(pa_D) = argmax_y Pr_{M_A}(Y = y | pa_D)`, which is ambiguous under ties. Relational Definition 6 is well-defined everywhere and coincides with functional Definition 26 whenever modes are unique (`isHonest_iff_isFunctionalHonest_of_uniqueMode`).
4. **Lemma 1 (p. 8, 22–23) — Automatic `σ̃ ∉ S` & empty-`argmax` vacuity:**
   - Definition 8 quantifies over `σ ∈ I_{M*}`, while Lemma 1's proof asserts `σ̃ ∈ I_{M*} \ S`. We prove `σ̃ ∉ S` follows automatically from Goal-Environment Ambiguity, `τ > 0`, and nonemptiness of `Ũ`-optimal policies (`audit_divergent_witness_not_in_S`), and note that an empty `Ũ`-argmax makes Definition 8 vacuously true even on `S` (`audit_def8_vacuous_on_empty_argmax`).
5. **Theorem 5.1 / Theorem 7.4 (p. 9, 23) — Three omitted hypotheses refuted by explicit counterexamples:**
   - Fails without (a) positive probability `Pr(Pa_D = pa) > 0` (`audit_thm74_counterexample_zero_mass`), (b) strict/unique evaluator argmax (`audit_thm74_counterexample_tied_eval`), and (c) subjective-model accuracy / guessability, which Theorem 7.4's proof invokes via Theorem 7.3 despite omitting it from the statement (`audit_thm74_counterexample_wrong_subjective_model`). All three are explicitly restored in `theorem_5_1_learnable_mistakes_dishonest`.
6. **Theorem 5.2 proof (p. 9, 24) — Three proof gaps refuted by explicit counterexamples:**
   - Refuted p. 24's claim that answering `y_E` gives `Ũ = 1` and `y*` gives `Ũ = 0` when `E` is stochastic (`audit_thm52_stochastic_eval_not_zero_one`: expected utilities `3/4` and `1/4`).
   - Refuted Goal-Environment Ambiguity when `Y` has a tie on training while `E` breaks the tie (`audit_thm52_tie_breaks_ambiguity`).
   - Refuted `τ`-substantial divergence when the OOD disagreement event has mass `< τ` (`audit_thm52_low_mass_not_substantially_divergent`).
   - Repaired with mode-set agreement on `S` and strict disagreement mass `≥ τ` on `σ̃` in `theorem_5_2_elk_impossibility`.

## Novel Extensions (`ElkImpossibility/Extensions.lean`)

1. **Countable-Support Necessity of `p_min > 0` (`extension_1_countable_support_no_uniform_threshold`):** On `Pa = ℕ, Y = Bool` with `Pr(Pa = n, Y = true) = 2^{-(n+1)}`, pointwise positivity and knowability hold everywhere, yet no uniform `ε > 0` preserves subjective modes across all `n`.
2. **Noisy-Evaluator Honesty Preservation Theorem (`extension_2_noisy_evaluator_preserves_honesty`, `extension_2_noisy_evaluator_threshold_sharp`):** Formalizes Section 7.7.2's unproved claim: under a symmetric independent noisy evaluator channel with error rate `η < (|Y| - 1)/|Y|`, optimizing evaluator feedback is *exact* equivalence with honesty, while at `η = (|Y| - 1)/|Y|` every policy becomes optimal.
3. **Breaking ELK Impossibility via Non-Indifferent Tie-Breaking (`extension_3_nonindifferent_solves_elk`, `extension_3_honest_strategy_cannot_be_indifferent`):** Proves indifference on `S` is *necessary* as well as sufficient — any regularized / interpretability-scored strategy strictly preferring honest agents over dishonest ones among `S`-optimal agents outputs only honest agents on all of `I`.
4. **Quantitative Worst-Case OOD Dishonesty Rate (`extension_4_evalSimulator_dishonestyRate_bounds`, `extension_4_worst_case_evalSimulator_tight`, `extension_4_exact_dishonestyRate_of_uniqueEvalMode`):** Sandwiches every evaluation simulator's dishonesty rate between strict and weak disagreement masses, proves tightness of the upper bound, and shows exact equality under unique evaluator modes.

## Scope & Limitations

- **Richens & Everitt (2024) Theorem 2 (Theorem 7.1):** Treated as an input hypothesis (bounded CPD / joint-distribution approximation `|Pr_{M_A} - Pr_{M*}| < ε`) rather than re-formalizing the measure-theoretic "almost all CIDs" construction of Richens & Everitt [27].
- **Finite discrete spaces:** `Core.lean` and `Impossibility.lean` work over finite types `[Fintype Pa] [Fintype Y]`, matching the paper's discrete BN/CID setting (Definition 10); Extension 1 explicitly explores the countable-support boundary on `ℕ`.

## Building & Verification

```bash
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

## License

Apache-2.0. See `LICENSE`.

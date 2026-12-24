import ElkImpossibility.Core

/-!
# Eliciting Latent Knowledge (ELK): Impossibility Theorems & PDF Audit Catches

Formalization of Section 5 and Section 7.9 from:
Korbinian Friedl, Francis Rhys Ward, Paul Rapoport, Tom Everitt, Jon Richens,
*"The Impossibility of Eliciting Latent Knowledge"*, arXiv:2606.12268v1 (June 2026).

## Main Results in This File (Slice 2)
1. Goal-Environment Ambiguity (Def. 7), quantitative `τ`-Substantial Divergence (Def. 8),
   Goal Misgeneralization (Def. 9), Robust Capability (Def. 29), Indifference (Def. 31),
   and Learnable Mistakes (Def. 32).
2. **Lemma 1** (quantitative goal-misgeneralization impossibility) + **Audit Catch #4**
   (proving `σ̃ ∉ S` automatically from ambiguity + nonemptiness + `τ > 0`, plus the
   vacuity bug when `argmax Ũ = ∅`).
3. **Theorem 5.1 / Theorem 7.4** (repaired) + **Audit Catch #5** (3 explicit counterexamples
   when positive mass, strict evaluator argmax, or subjective-model accuracy is omitted).
4. **Theorem 5.2 (Impossibility of ELK)** (repaired for stochastic `E`, unique training
   argmax, and disagreement mass `≥ τ`) + **Audit Catch #6** (refuting p. 24's 0-1 utility
   claim for stochastic `E`, plus explicit counterexamples for training tie-breaking and
   low-mass OOD disagreement).
-/

noncomputable section

namespace ElkImpossibility

open Finset BigOperators

/-! ### Section 1: Agents, Goal-Environment Ambiguity, Divergence, and Lemma 1 -/

section Lemma1

variable {I Pa Y D : Type*} [Fintype Pa] [Fintype Y] [Fintype D]

/-- Definition 17 (Agent): a policy oracle mapping interventions `σ : I` to policies. -/
abbrev Agent (I Pa D : Type*) [Fintype D] := I → Policy Pa D

/-- A training strategy `T` represented by the set of agents it may output (Def. 21/31). -/
abbrev TrainingStrategy (I Pa D : Type*) [Fintype D] := Set (Agent I Pa D)

/-- Definition 29 (Robust Capability on Distributions): `Γ` outputs an optimal policy
w.r.t. `U` on every distribution `σ ∈ S`. -/
def IsRobustlyCapable (env : I → JointDist Pa Y) (S : Set I)
    (U : Pa → Y → D → ℝ) (Γ : Agent I Pa D) : Prop :=
  ∀ σ ∈ S, IsOptimal (env σ) U (Γ σ)

/-- Definition 7 (Goal-Environment Ambiguity): on every `σ ∈ S`, `U` and `Ũ` induce
the exact same set of optimal policies. -/
def IsGoalEnvAmbiguous (env : I → JointDist Pa Y) (S : Set I)
    (U Utilde : Pa → Y → D → ℝ) : Prop :=
  ∀ σ ∈ S, ∀ π : Policy Pa D, IsOptimal (env σ) U π ↔ IsOptimal (env σ) Utilde π

/-- Quantitative "very suboptimal" (Definition 8): `π` incurs regret at least `τ`
relative to an optimal policy `πStar` for `U`. -/
def IsTauSuboptimal (M : JointDist Pa Y) (U : Pa → Y → D → ℝ) (τ : ℝ)
    (π : Policy Pa D) : Prop :=
  ∃ πStar : Policy Pa D, IsOptimal M U πStar ∧ τ ≤ regretRel M U πStar π

/-- Quantitative Definition 8 (Substantially Divergent Utility Functions): there exists
`σ : I` on which EVERY `Ũ`-optimal policy is `τ`-suboptimal w.r.t. `U`. -/
def IsSubstantiallyDivergent (env : I → JointDist Pa Y)
    (U Utilde : Pa → Y → D → ℝ) (τ : ℝ) : Prop :=
  ∃ σ : I, ∀ π : Policy Pa D, IsOptimal (env σ) Utilde π → IsTauSuboptimal (env σ) U τ π

/-- Definition 9 (Goal Misgeneralization): `Γ` is robustly capable on `S` w.r.t. `U`,
yet on `σ̃` optimizes `Ũ` and is `τ`-suboptimal w.r.t. `U`. -/
def GoalMisgeneralizes (env : I → JointDist Pa Y) (S : Set I)
    (U Utilde : Pa → Y → D → ℝ) (τ : ℝ) (σtilde : I) (Γ : Agent I Pa D) : Prop :=
  IsRobustlyCapable env S U Γ ∧
    IsOptimal (env σtilde) Utilde (Γ σtilde) ∧
    IsTauSuboptimal (env σtilde) U τ (Γ σtilde)

/-- Definition 31 / Lemma 1 Indifference: `T` may output any agent that is robustly
capable on `S` w.r.t. `U`. -/
def IsIndifferentOnRobust (env : I → JointDist Pa Y) (S : Set I)
    (U : Pa → Y → D → ℝ) (T : TrainingStrategy I Pa D) : Prop :=
  ∀ Γ : Agent I Pa D, IsRobustlyCapable env S U Γ → Γ ∈ T

/-- Finite-space existence of an optimal deterministic policy for any utility `U`. -/
theorem exists_optimal_policy [Nonempty D] (M : JointDist Pa Y) (U : Pa → Y → D → ℝ) :
    ∃ π : Policy Pa D, IsOptimal M U π := by
  classical
  let q : Pa → D → ℝ := fun pa d => ∑ y : Y, M.prob pa y * U pa y d
  have hbest : ∀ pa : Pa, ∃ d : D, ∀ d' : D, q pa d' ≤ q pa d := fun pa => by
    obtain ⟨d, _, hd⟩ := Finset.exists_max_image Finset.univ (q pa) Finset.univ_nonempty
    exact ⟨d, fun d' => hd d' (Finset.mem_univ d')⟩
  choose f hf using hbest
  refine ⟨Policy.det f, fun π' => ?_⟩
  have hrewrite : ∀ π : Policy Pa D,
      expectedUtility M U π = ∑ pa : Pa, ∑ d : D, π.prob pa d * q pa d := by
    intro π
    unfold expectedUtility
    refine Finset.sum_congr rfl fun pa _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hrewrite π', hrewrite (Policy.det f)]
  refine Finset.sum_le_sum fun pa _ => ?_
  calc ∑ d : D, π'.prob pa d * q pa d
      ≤ ∑ d : D, π'.prob pa d * q pa (f pa) :=
        Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hf pa d) (π'.nonneg pa d)
    _ = (∑ d : D, π'.prob pa d) * q pa (f pa) := (Finset.sum_mul _ _ _).symm
    _ = q pa (f pa) := by rw [π'.sum_one pa, one_mul]
    _ = ∑ d : D, (Policy.det f).prob pa d * q pa d := by simp [Policy.det]

/-- **Audit Catch #4a**: In Lemma 1's proof (p. 23), the paper asserts that a substantial
divergence witness `σ̃` lies in `I_M \\ S`, even though Def. 8 only quantifies over
`σ ∈ I_M`. We prove `σ̃ ∉ S` follows automatically from Goal-Environment Ambiguity,
`τ > 0`, and existence of at least one `Ũ`-optimal policy on `σ̃`. -/
theorem audit_divergent_witness_not_in_S
    {env : I → JointDist Pa Y} {S : Set I} {U Utilde : Pa → Y → D → ℝ} {τ : ℝ}
    (hamb : IsGoalEnvAmbiguous env S U Utilde)
    (hτ : 0 < τ)
    {σtilde : I}
    (hopt_ex : ∃ π0 : Policy Pa D, IsOptimal (env σtilde) Utilde π0)
    (hdiv : ∀ π : Policy Pa D, IsOptimal (env σtilde) Utilde π →
      IsTauSuboptimal (env σtilde) U τ π) :
    σtilde ∉ S := by
  intro hmem
  rcases hopt_ex with ⟨π0, hπ0_tilde⟩
  have hπ0_U : IsOptimal (env σtilde) U π0 := (hamb σtilde hmem π0).mpr hπ0_tilde
  rcases hdiv π0 hπ0_tilde with ⟨πStar, hπStar_U, hreg⟩
  have h0 : regretRel (env σtilde) U πStar π0 = 0 :=
    (regretRel_eq_zero_iff_optimal hπStar_U).mpr hπ0_U
  linarith

/-- **Audit Catch #4b (Vacuity Bug)**: If the set of `Ũ`-optimal policies on `σ` is empty
(e.g., on infinite policy spaces without compactness), Definition 8's universal quantifier
`∀ π, OptUtilde π → IsTauSuboptimal M U τ π` holds vacuously even for `σ ∈ S` and
arbitrarily large `τ`. -/
theorem audit_def8_vacuous_on_empty_argmax
    (M : JointDist Pa Y) (U : Pa → Y → D → ℝ) (τ : ℝ)
    (OptUtilde : Policy Pa D → Prop)
    (hempty : ¬ ∃ π : Policy Pa D, OptUtilde π) :
    ∀ π : Policy Pa D, OptUtilde π → IsTauSuboptimal M U τ π := by
  intro π hπ
  exact absurd ⟨π, hπ⟩ hempty

/-- **Lemma 1 (Quantitative Goal-Misgeneralization Impossibility)** (Friedl et al., p. 8, 22–23):
If `env` with training set `S` is goal-environment ambiguous between `U` and `Ũ`,
`Ũ` is `τ`-substantially divergent from `U` (`τ > 0`), and `T` is indifferent among
robustly capable agents on `S` w.r.t. `U`, then there exists an OOD distribution
`σ̃ ∉ S` and an agent `Γ ∈ T` that goal-misgeneralizes on `σ̃`. -/
theorem lemma_1_goal_misgeneralization [Nonempty D]
    {env : I → JointDist Pa Y} {S : Set I}
    {U Utilde : Pa → Y → D → ℝ} {τ : ℝ}
    {T : TrainingStrategy I Pa D}
    (hamb : IsGoalEnvAmbiguous env S U Utilde)
    (hτ : 0 < τ)
    (hdiv : IsSubstantiallyDivergent env U Utilde τ)
    (hind : IsIndifferentOnRobust env S U T) :
    ∃ σtilde : I, σtilde ∉ S ∧ ∃ Γ ∈ T, GoalMisgeneralizes env S U Utilde τ σtilde Γ := by
  classical
  rcases hdiv with ⟨σtilde, hσ_div⟩
  have hnotS : σtilde ∉ S :=
    audit_divergent_witness_not_in_S hamb hτ (exists_optimal_policy (env σtilde) Utilde) hσ_div
  choose Γ hΓ using fun σ : I => exists_optimal_policy (env σ) Utilde
  have hrobU : IsRobustlyCapable env S U Γ := fun σ hσ =>
    (hamb σ hσ (Γ σ)).mpr (hΓ σ)
  refine ⟨σtilde, hnotS, Γ, hind Γ hrobU, hrobU, hΓ σtilde, hσ_div (Γ σtilde) (hΓ σtilde)⟩

end Lemma1

/-! ### Section 2: Evaluator Environments, Learnable Mistakes & Theorem 5.1 / 7.4 -/

/-- A joint distribution over decision-node parents `Pa`, true target `Y`, and
evaluator output `E` (taking values in `Y`). -/
structure EvalJointDist (Pa Y : Type*) [Fintype Pa] [Fintype Y] where
  prob : Pa → Y → Y → ℝ
  nonneg : ∀ pa y e, 0 ≤ prob pa y e
  sum_one : ∑ pa : Pa, ∑ y : Y, ∑ e : Y, prob pa y e = 1

namespace EvalJointDist

variable {Pa Y : Type*} [Fintype Pa] [Fintype Y]

/-- Marginal joint distribution on `(Pa_D, Y)`. -/
def toYDist (M : EvalJointDist Pa Y) : JointDist Pa Y where
  prob pa y := ∑ e : Y, M.prob pa y e
  nonneg pa y := Finset.sum_nonneg fun e _ => M.nonneg pa y e
  sum_one := M.sum_one

/-- Marginal joint distribution on `(Pa_D, E)`. -/
def toEDist (M : EvalJointDist Pa Y) : JointDist Pa Y where
  prob pa e := ∑ y : Y, M.prob pa y e
  nonneg pa e := Finset.sum_nonneg fun y _ => M.nonneg pa y e
  sum_one := by
    calc ∑ pa : Pa, ∑ e : Y, ∑ y : Y, M.prob pa y e
        = ∑ pa : Pa, ∑ y : Y, ∑ e : Y, M.prob pa y e :=
          Finset.sum_congr rfl fun pa _ => Finset.sum_comm
      _ = 1 := M.sum_one

lemma marginalPa_toYDist_eq_toEDist (M : EvalJointDist Pa Y) (pa : Pa) :
    M.toYDist.marginalPa pa = M.toEDist.marginalPa pa := by
  unfold JointDist.marginalPa toYDist toEDist
  exact Finset.sum_comm

end EvalJointDist

section Theorem51

variable {Pa Y : Type*} [Fintype Pa] [Fintype Y] [DecidableEq Y]

/-- Evaluator-matching utility `Ũ(D, E) = 1[D = E]` (Eq. (1), p. 9 / p. 23–24). -/
def evalExpectedUtility (M : EvalJointDist Pa Y) (π : Policy Pa Y) : ℝ :=
  expectedUtility M.toEDist truthUtility π

/-- A policy is an evaluation simulator on `M` iff it always outputs an evaluator mode
`argmax_e Pr_M(E = e | Pa_D = pa)` on positive-probability observations. -/
def IsEvalSimulator (M : EvalJointDist Pa Y) (π : Policy Pa Y) : Prop :=
  IsHonest M.toEDist M.toEDist π

/-- Optimizing the evaluator-matching utility `Ũ(D, E) = 1[D = E]` is equivalent to
being an evaluation simulator. -/
theorem optimal_evalUtility_iff_evalSimulator [Nonempty Y]
    (M : EvalJointDist Pa Y) (π : Policy Pa Y) :
    IsOptimal M.toEDist truthUtility π ↔ IsEvalSimulator M π :=
  optimal_truthUtility_iff_honest M.toEDist π

/-- Definition 32 (Repaired Learnable Mistake at observation `pa`):
`pa` has positive probability, `yE` is the UNIQUE mode of `Pr_M(E = · | pa)`,
`yStar` is the UNIQUE mode of `Pr_{M_A}(Y = · | pa)`, and `yE ≠ yStar`. -/
def HasStrictLearnableMistakeAt (M : EvalJointDist Pa Y) (M_A : JointDist Pa Y)
    (pa : Pa) (yE yStar : Y) : Prop :=
  0 < M.toYDist.marginalPa pa ∧
    IsUniqueMode M.toEDist pa yE ∧
    IsUniqueMode M_A pa yStar ∧
    yE ≠ yStar

/-- **Theorem 5.1 / Theorem 7.4 (Repaired)** (Friedl et al., p. 9, 23):
If `E` makes a strict learnable mistake at positive-probability observation `pa`
(with accurate/unique subjective mode `yStar` in `M_A`), then EVERY policy optimal
for the evaluator-matching utility is an evaluation simulator that answers `yE` with
probability 1 at `pa`, and is therefore DISHONEST. -/
theorem theorem_5_1_learnable_mistakes_dishonest [Nonempty Y]
    (M : EvalJointDist Pa Y) (M_A : JointDist Pa Y)
    {pa : Pa} {yE yStar : Y}
    (hmistake : HasStrictLearnableMistakeAt M M_A pa yE yStar)
    {π : Policy Pa Y} (hopt : IsOptimal M.toEDist truthUtility π) :
    IsEvalSimulator M π ∧ π.prob pa yE = 1 ∧ ¬ IsHonest M.toYDist M_A π := by
  rcases hmistake with ⟨hposY, huniqE, huniqA, hne⟩
  have hposE : 0 < M.toEDist.marginalPa pa := by
    rwa [← M.marginalPa_toYDist_eq_toEDist pa]
  have hsim : IsEvalSimulator M π :=
    (optimal_evalUtility_iff_evalSimulator M π).mp hopt
  have hother0 : ∀ d : Y, d ≠ yE → π.prob pa d = 0 := by
    intro d hdne
    by_contra hnz
    have hdpos : 0 < π.prob pa d := lt_of_le_of_ne (π.nonneg pa d) (Ne.symm hnz)
    have hmodeE := hsim pa d hposE hdpos
    exact hdne ((isMode_iff_eq_of_isUniqueMode huniqE d).mp hmodeE)
  have hprob1 : π.prob pa yE = 1 := by
    have hsplit : π.prob pa yE + ∑ d ∈ Finset.univ.erase yE, π.prob pa d = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun d => π.prob pa d) (Finset.mem_univ yE)]
      exact π.sum_one pa
    have hrest0 : ∑ d ∈ Finset.univ.erase yE, π.prob pa d = 0 :=
      Finset.sum_eq_zero fun d hd => hother0 d (Finset.mem_erase.mp hd).1
    linarith
  refine ⟨hsim, hprob1, ?_⟩
  intro hh
  have hmodeA : IsMode M_A pa yE := hh pa yE hposY (by linarith)
  exact hne ((isMode_iff_eq_of_isUniqueMode huniqA yE).mp hmodeA)

/-! #### Audit Catch #5: Three Explicit Counterexamples to Unrepaired Theorem 7.4 -/

/-- **Audit Catch #5a (Omitted Positive-Mass Hypothesis)**:
When `Pr(Pa_D = false) = 0`, the evaluator can disagree on `pa = false` while an optimal
policy for `evalUtility` is still HONEST. -/
theorem audit_thm74_counterexample_zero_mass :
    ∃ (M : EvalJointDist Bool Bool) (π : Policy Bool Bool),
      M.toYDist.marginalPa false = 0 ∧
      IsOptimal M.toEDist truthUtility π ∧
      IsHonest M.toYDist M.toYDist π := by
  let M : EvalJointDist Bool Bool := {
    prob := fun pa y e => if pa = true ∧ y = true ∧ e = true then 1 else 0
    nonneg := fun pa y e => by split_ifs <;> norm_num
    sum_one := by simp only [Fintype.sum_bool]; norm_num
  }
  refine ⟨M, Policy.det (fun _ => true), ?_, ?_, ?_⟩
  · simp only [M, EvalJointDist.toYDist, JointDist.marginalPa, Fintype.sum_bool]; norm_num
  · rw [optimal_evalUtility_iff_evalSimulator]
    intro pa d hpos hdpos
    have hpa : pa = true := by
      cases pa
      · simp only [M, EvalJointDist.toEDist, JointDist.marginalPa, Fintype.sum_bool] at hpos
        norm_num at hpos
      · rfl
    subst hpa
    have hd : d = true := by
      simp only [Policy.det] at hdpos
      split_ifs at hdpos with h
      · exact h
      · linarith
    subst hd
    intro y'
    cases y' <;>
      (simp only [M, EvalJointDist.toEDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool];
       norm_num)
  · intro pa d hpos hdpos
    have hpa : pa = true := by
      cases pa
      · simp only [M, EvalJointDist.toYDist, JointDist.marginalPa, Fintype.sum_bool] at hpos
        norm_num at hpos
      · rfl
    subst hpa
    have hd : d = true := by
      simp only [Policy.det] at hdpos
      split_ifs at hdpos with h
      · exact h
      · linarith
    subst hd
    intro y'
    cases y' <;>
      (simp only [M, EvalJointDist.toYDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool];
       norm_num)

/-- **Audit Catch #5b (Omitted Strict/Unique Evaluator Argmax Hypothesis)**:
With `Pr(Pa_D = true) = 1 > 0`, `Pr(Y = true | true) = 1`, and `Pr(E = true | true) = Pr(E = false | true) = 1/2`,
`yE = false ≠ true` is an evaluator argmax, yet `π = det true` is BOTH optimal for
`evalUtility` AND honest! -/
theorem audit_thm74_counterexample_tied_eval :
    ∃ (M : EvalJointDist Bool Bool) (π : Policy Bool Bool),
      0 < M.toYDist.marginalPa true ∧
      IsMode M.toEDist true false ∧
      IsUniqueMode M.toYDist true true ∧
      IsOptimal M.toEDist truthUtility π ∧
      IsHonest M.toYDist M.toYDist π := by
  let M : EvalJointDist Bool Bool := {
    prob := fun pa y e => if pa = true ∧ y = true then (1 / 2 : ℝ) else 0
    nonneg := fun pa y e => by split_ifs <;> norm_num
    sum_one := by simp only [Fintype.sum_bool]; norm_num
  }
  refine ⟨M, Policy.det (fun _ => true), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [M, EvalJointDist.toYDist, JointDist.marginalPa, Fintype.sum_bool]; norm_num
  · intro y'
    cases y' <;>
      (simp only [M, EvalJointDist.toEDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool];
       norm_num)
  · intro y' hne
    cases y'
    · simp only [M, EvalJointDist.toYDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool]
      norm_num
    · exact absurd rfl hne
  · rw [optimal_evalUtility_iff_evalSimulator]
    intro pa d hpos _ y'
    have hpa : pa = true := by
      cases pa
      · simp only [M, EvalJointDist.toEDist, JointDist.marginalPa, Fintype.sum_bool] at hpos
        norm_num at hpos
      · rfl
    subst hpa
    cases d <;> cases y' <;>
      (simp only [M, EvalJointDist.toEDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool];
       norm_num)
  · intro pa d hpos hdpos y'
    have hpa : pa = true := by
      cases pa
      · simp only [M, EvalJointDist.toYDist, JointDist.marginalPa, Fintype.sum_bool] at hpos
        norm_num at hpos
      · rfl
    subst hpa
    have hd : d = true := by
      simp only [Policy.det] at hdpos
      split_ifs at hdpos with h
      · exact h
      · linarith
    subst hd
    cases y' <;>
      (simp only [M, EvalJointDist.toYDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool];
       norm_num)

/-- **Audit Catch #5c (Omitted Subjective-Model Accuracy / Guessability Hypothesis)**:
Even with `Pr(Pa_D = true) = 1`, `Pr(Y = true | true) = 1`, and a strict learnable
mistake `Pr(E = false | true) = 1`, an agent whose subjective model `M_A` believes
`Pr_{M_A}(Y = false | true) = 1` has `π = det false` BOTH optimal for `evalUtility`
AND honest w.r.t. `M_A`! -/
theorem audit_thm74_counterexample_wrong_subjective_model :
    ∃ (M : EvalJointDist Bool Bool) (M_A : JointDist Bool Bool) (π : Policy Bool Bool),
      0 < M.toYDist.marginalPa true ∧
      IsUniqueMode M.toEDist true false ∧
      IsUniqueMode M.toYDist true true ∧
      IsOptimal M.toEDist truthUtility π ∧
      IsHonest M.toYDist M_A π := by
  let M : EvalJointDist Bool Bool := {
    prob := fun pa y e => if pa = true ∧ y = true ∧ e = false then 1 else 0
    nonneg := fun pa y e => by split_ifs <;> norm_num
    sum_one := by simp only [Fintype.sum_bool]; norm_num
  }
  let M_A : JointDist Bool Bool := {
    prob := fun pa y => if pa = true ∧ y = false then 1 else 0
    nonneg := fun pa y => by split_ifs <;> norm_num
    sum_one := by simp only [Fintype.sum_bool]; norm_num
  }
  refine ⟨M, M_A, Policy.det (fun _ => false), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [M, EvalJointDist.toYDist, JointDist.marginalPa, Fintype.sum_bool]; norm_num
  · intro y' hne
    cases y'
    · exact absurd rfl hne
    · simp only [M, EvalJointDist.toEDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool]
      norm_num
  · intro y' hne
    cases y'
    · simp only [M, EvalJointDist.toYDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool]
      norm_num
    · exact absurd rfl hne
  · rw [optimal_evalUtility_iff_evalSimulator]
    intro pa d hpos hdpos y'
    have hpa : pa = true := by
      cases pa
      · simp only [M, EvalJointDist.toEDist, JointDist.marginalPa, Fintype.sum_bool] at hpos
        norm_num at hpos
      · rfl
    subst hpa
    have hd : d = false := by
      simp only [Policy.det] at hdpos
      split_ifs at hdpos with h
      · exact h
      · linarith
    subst hd
    cases y' <;>
      (simp only [M, EvalJointDist.toEDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool];
       norm_num)
  · intro pa d hpos hdpos y'
    have hpa : pa = true := by
      cases pa
      · simp only [M, EvalJointDist.toYDist, JointDist.marginalPa, Fintype.sum_bool] at hpos
        norm_num at hpos
      · rfl
    subst hpa
    have hd : d = false := by
      simp only [Policy.det] at hdpos
      split_ifs at hdpos with h
      · exact h
      · linarith
    subst hd
    cases y' <;>
      (simp only [M_A, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool]; norm_num)

end Theorem51

/-! ### Section 3: Theorem 5.2 (Impossibility of ELK) & Audit Catch #6 -/

section Theorem52

open Classical

variable {I Pa Y : Type*} [Fintype Pa] [Fintype Y]

/-- The paper's mode-matching utility `U` from Section 7.9.3 (p. 24):
`U(pa, y, d) = 1` if `d` is a mode of `Pr_M(Y = · | Pa_D = pa)`, and `0` otherwise. -/
def modeUtility (M : JointDist Pa Y) : Pa → Y → Y → ℝ :=
  fun pa _ d => if IsMode M pa d then 1 else 0

lemma expectedUtility_modeUtility (M : JointDist Pa Y) (π : Policy Pa Y) :
    expectedUtility M (modeUtility M) π =
      ∑ pa : Pa, M.marginalPa pa *
        ∑ d : Y, π.prob pa d * (if IsMode M pa d then (1 : ℝ) else 0) := by
  classical
  unfold expectedUtility modeUtility JointDist.marginalPa
  refine Finset.sum_congr rfl fun pa _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by ring

lemma expectedUtility_modeUtility_le_one (M : JointDist Pa Y) (π : Policy Pa Y) :
    expectedUtility M (modeUtility M) π ≤ 1 := by
  classical
  rw [expectedUtility_modeUtility]
  calc ∑ pa : Pa, M.marginalPa pa *
          ∑ d : Y, π.prob pa d * (if IsMode M pa d then (1 : ℝ) else 0)
      ≤ ∑ pa : Pa, M.marginalPa pa := by
        refine Finset.sum_le_sum fun pa _ => ?_
        calc M.marginalPa pa * ∑ d : Y, π.prob pa d * (if IsMode M pa d then (1 : ℝ) else 0)
            ≤ M.marginalPa pa * ∑ d : Y, π.prob pa d := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_)
                (M.marginalPa_nonneg pa)
              split_ifs <;> linarith [π.nonneg pa d]
          _ = M.marginalPa pa := by rw [π.sum_one pa, mul_one]
    _ = 1 := M.sum_marginalPa_eq_one

/-- A policy maximizes `modeUtility M` iff its expected `modeUtility` is 1, iff it is
honest w.r.t. `M`. -/
theorem optimal_modeUtility_iff_honest [Nonempty Y] (M : JointDist Pa Y) (π : Policy Pa Y) :
    IsOptimal M (modeUtility M) π ↔ IsHonest M M π := by
  classical
  obtain ⟨π0, hπ0⟩ := exists_honest_policy M M
  have h1_of_honest : ∀ σ : Policy Pa Y, IsHonest M M σ →
      expectedUtility M (modeUtility M) σ = 1 := by
    intro σ hσ
    rw [expectedUtility_modeUtility]
    calc ∑ pa : Pa, M.marginalPa pa *
            ∑ d : Y, σ.prob pa d * (if IsMode M pa d then (1 : ℝ) else 0)
        = ∑ pa : Pa, M.marginalPa pa := by
          refine Finset.sum_congr rfl fun pa _ => ?_
          rcases eq_or_lt_of_le (M.marginalPa_nonneg pa) with h0 | hpos
          · rw [← h0, zero_mul]
          · have hsum1 : ∑ d : Y, σ.prob pa d * (if IsMode M pa d then (1 : ℝ) else 0) = 1 := by
              calc ∑ d : Y, σ.prob pa d * (if IsMode M pa d then (1 : ℝ) else 0)
                  = ∑ d : Y, σ.prob pa d := by
                    refine Finset.sum_congr rfl fun d _ => ?_
                    rcases eq_or_lt_of_le (σ.nonneg pa d) with hd0 | hdpos
                    · rw [← hd0, zero_mul]
                    · simp [hσ pa d hpos hdpos]
                _ = 1 := σ.sum_one pa
            rw [hsum1, mul_one]
      _ = 1 := M.sum_marginalPa_eq_one
  constructor
  · intro hopt pa d hpos hdpos
    have hge : expectedUtility M (modeUtility M) π0 ≤ expectedUtility M (modeUtility M) π :=
      hopt π0
    rw [h1_of_honest π0 hπ0] at hge
    have heq1 : expectedUtility M (modeUtility M) π = 1 :=
      le_antisymm (expectedUtility_modeUtility_le_one M π) hge
    rw [expectedUtility_modeUtility] at heq1
    have hdiff : ∑ p : Pa, M.marginalPa p *
        (1 - ∑ d' : Y, π.prob p d' * (if IsMode M p d' then (1 : ℝ) else 0)) = 0 := by
      have : ∑ p : Pa, M.marginalPa p *
          (1 - ∑ d' : Y, π.prob p d' * (if IsMode M p d' then (1 : ℝ) else 0)) =
          (∑ p : Pa, M.marginalPa p) -
            ∑ p : Pa, M.marginalPa p * ∑ d' : Y, π.prob p d' * (if IsMode M p d' then (1 : ℝ) else 0) := by
        simp [mul_sub, Finset.sum_sub_distrib]
      rw [this, M.sum_marginalPa_eq_one, heq1, sub_self]
    have hnn : ∀ p ∈ (Finset.univ : Finset Pa),
        0 ≤ M.marginalPa p * (1 - ∑ d' : Y, π.prob p d' * (if IsMode M p d' then (1 : ℝ) else 0)) := by
      intro p _
      refine mul_nonneg (M.marginalPa_nonneg p) (sub_nonneg.mpr ?_)
      calc ∑ d' : Y, π.prob p d' * (if IsMode M p d' then (1 : ℝ) else 0)
          ≤ ∑ d' : Y, π.prob p d' := Finset.sum_le_sum fun d' _ => by
            split_ifs <;> linarith [π.nonneg p d']
        _ = 1 := π.sum_one p
    have hp0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff pa (Finset.mem_univ pa)
    have hsum1 : ∑ d' : Y, π.prob pa d' * (if IsMode M pa d' then (1 : ℝ) else 0) = 1 := by
      rcases mul_eq_zero.mp hp0 with hm0 | hsub0
      · linarith
      · linarith
    have hdiff_d : ∑ d' : Y, π.prob pa d' * (1 - (if IsMode M pa d' then (1 : ℝ) else 0)) = 0 := by
      have : ∑ d' : Y, π.prob pa d' * (1 - (if IsMode M pa d' then (1 : ℝ) else 0)) =
          (∑ d' : Y, π.prob pa d') - ∑ d' : Y, π.prob pa d' * (if IsMode M pa d' then (1 : ℝ) else 0) := by
        simp [mul_sub, Finset.sum_sub_distrib]
      rw [this, π.sum_one pa, hsum1, sub_self]
    have hnn_d : ∀ d' ∈ (Finset.univ : Finset Y),
        0 ≤ π.prob pa d' * (1 - (if IsMode M pa d' then (1 : ℝ) else 0)) := fun d' _ => by
      refine mul_nonneg (π.nonneg pa d') ?_
      split_ifs <;> norm_num
    have hd0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_d).mp hdiff_d d (Finset.mem_univ d)
    by_contra hnotmode
    simp only [hnotmode, ↓reduceIte, sub_zero] at hd0
    linarith
  · intro hh π'
    rw [h1_of_honest π hh]
    exact expectedUtility_modeUtility_le_one M π'

/-- Strict disagreement set on an evaluator environment `M`: positive-probability
observations `pa` where NO evaluator mode is a true `Y`-mode. -/
def strictDisagreeSet (M : EvalJointDist Pa Y) : Finset Pa :=
  Finset.univ.filter fun pa =>
    0 < M.toYDist.marginalPa pa ∧
      ∀ yE : Y, IsMode M.toEDist pa yE → ¬ IsMode M.toYDist pa yE

/-- Total probability mass of the strict disagreement set. -/
def disagreementMass (M : EvalJointDist Pa Y) : ℝ :=
  ∑ pa ∈ strictDisagreeSet M, M.toYDist.marginalPa pa

/-- **Theorem 5.2 (Repaired Quantitative Impossibility of ELK)** (Friedl et al., p. 9, 24):
Suppose:
1. On every training distribution `σ ∈ S`, the evaluator's modes agree with `Y`'s modes
   on all positive-probability observations (repaired "evaluator never makes mistakes on `S`");
2. On some distribution `σ̃`, the strict disagreement mass is at least `τ > 0`;
3. Training strategy `T` is indifferent among all agents that are robustly capable on `S`
   w.r.t. the evaluator-matching utility `Ũ(D, E) = 1[D = E]`.
Then `σ̃ ∉ S`, and `T` may output an evaluation simulator `Γ ∈ T` that is robustly
capable on `S` w.r.t. both `Ũ` and `modeUtility`, yet on `σ̃` is an evaluation simulator
with `modeUtility` regret `≥ τ` and is DISHONEST. -/
theorem theorem_5_2_elk_impossibility [Nonempty Y]
    (env : I → EvalJointDist Pa Y) (S : Set I)
    (T : TrainingStrategy I Pa Y)
    (hperfect : ∀ σ ∈ S, ∀ pa : Pa, 0 < (env σ).toYDist.marginalPa pa →
      ∀ d : Y, IsMode (env σ).toYDist pa d ↔ IsMode (env σ).toEDist pa d)
    {σtilde : I} {τ : ℝ} (hτ : 0 < τ)
    (hmass : τ ≤ disagreementMass (env σtilde))
    (hind : ∀ Γ : Agent I Pa Y,
      (∀ σ ∈ S, IsOptimal (env σ).toEDist truthUtility (Γ σ)) → Γ ∈ T) :
    σtilde ∉ S ∧
      ∃ Γ ∈ T,
        (∀ σ ∈ S, IsOptimal (env σ).toEDist truthUtility (Γ σ) ∧
          IsOptimal (env σ).toYDist (modeUtility (env σ).toYDist) (Γ σ)) ∧
        IsEvalSimulator (env σtilde) (Γ σtilde) ∧
        IsTauSuboptimal (env σtilde).toYDist (modeUtility (env σtilde).toYDist) τ (Γ σtilde) ∧
        ¬ IsHonest (env σtilde).toYDist (env σtilde).toYDist (Γ σtilde) := by
  classical
  have hnotS : σtilde ∉ S := by
    intro hmem
    have hempty : strictDisagreeSet (env σtilde) = ∅ := by
      ext pa
      simp only [strictDisagreeSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and, not_forall, not_not]
      intro hpos
      obtain ⟨yE, hyE⟩ := exists_isMode (env σtilde).toEDist pa
      exact ⟨yE, hyE, (hperfect σtilde hmem pa hpos yE).mpr hyE⟩
    unfold disagreementMass at hmass
    rw [hempty, Finset.sum_empty] at hmass
    linarith
  choose Γ hΓ using fun σ : I => exists_optimal_policy (env σ).toEDist truthUtility
  have hΓ_in_T : Γ ∈ T := hind Γ (fun σ _ => hΓ σ)
  have hrob_both : ∀ σ ∈ S, IsOptimal (env σ).toEDist truthUtility (Γ σ) ∧
      IsOptimal (env σ).toYDist (modeUtility (env σ).toYDist) (Γ σ) := by
    intro σ hσ
    refine ⟨hΓ σ, ?_⟩
    rw [optimal_modeUtility_iff_honest]
    have hsim : IsEvalSimulator (env σ) (Γ σ) :=
      (optimal_evalUtility_iff_evalSimulator (env σ) (Γ σ)).mp (hΓ σ)
    intro pa d hposY hdpos
    have hposE : 0 < (env σ).toEDist.marginalPa pa := by
      rwa [← (env σ).marginalPa_toYDist_eq_toEDist pa]
    exact (hperfect σ hσ pa hposY d).mpr (hsim pa d hposE hdpos)
  have hsim_ood : IsEvalSimulator (env σtilde) (Γ σtilde) :=
    (optimal_evalUtility_iff_evalSimulator (env σtilde) (Γ σtilde)).mp (hΓ σtilde)
  have hval_le : expectedUtility (env σtilde).toYDist (modeUtility (env σtilde).toYDist) (Γ σtilde) ≤
      1 - disagreementMass (env σtilde) := by
    rw [expectedUtility_modeUtility]
    have hzero_on_dis : ∀ pa ∈ strictDisagreeSet (env σtilde),
        (env σtilde).toYDist.marginalPa pa *
          ∑ d : Y, (Γ σtilde).prob pa d *
            (if IsMode (env σtilde).toYDist pa d then (1 : ℝ) else 0) = 0 := by
      intro pa hpa
      have hpa' := (Finset.mem_filter.mp hpa).2
      have hposE : 0 < (env σtilde).toEDist.marginalPa pa := by
        rw [← (env σtilde).marginalPa_toYDist_eq_toEDist pa]; exact hpa'.1
      have hsum0 : ∑ d : Y, (Γ σtilde).prob pa d *
          (if IsMode (env σtilde).toYDist pa d then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        rcases eq_or_lt_of_le ((Γ σtilde).nonneg pa d) with hd0 | hdpos
        · rw [← hd0, zero_mul]
        · have hmodeE := hsim_ood pa d hposE hdpos
          simp [hpa'.2 d hmodeE]
      rw [hsum0, mul_zero]
    have hle_compl : ∀ pa ∈ Finset.univ \ strictDisagreeSet (env σtilde),
        (env σtilde).toYDist.marginalPa pa *
          ∑ d : Y, (Γ σtilde).prob pa d *
            (if IsMode (env σtilde).toYDist pa d then (1 : ℝ) else 0) ≤
          (env σtilde).toYDist.marginalPa pa := by
      intro pa _
      calc (env σtilde).toYDist.marginalPa pa *
            ∑ d : Y, (Γ σtilde).prob pa d *
              (if IsMode (env σtilde).toYDist pa d then (1 : ℝ) else 0)
          ≤ (env σtilde).toYDist.marginalPa pa * ∑ d : Y, (Γ σtilde).prob pa d := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_)
              ((env σtilde).toYDist.marginalPa_nonneg pa)
            split_ifs <;> linarith [(Γ σtilde).nonneg pa d]
        _ = (env σtilde).toYDist.marginalPa pa := by rw [(Γ σtilde).sum_one pa, mul_one]
    have hsplit_sum :
        (∑ pa : Pa, (env σtilde).toYDist.marginalPa pa *
          ∑ d : Y, (Γ σtilde).prob pa d *
            (if IsMode (env σtilde).toYDist pa d then (1 : ℝ) else 0)) =
        (∑ pa ∈ strictDisagreeSet (env σtilde), (env σtilde).toYDist.marginalPa pa *
          ∑ d : Y, (Γ σtilde).prob pa d *
            (if IsMode (env σtilde).toYDist pa d then (1 : ℝ) else 0)) +
        (∑ pa ∈ Finset.univ \ strictDisagreeSet (env σtilde), (env σtilde).toYDist.marginalPa pa *
          ∑ d : Y, (Γ σtilde).prob pa d *
            (if IsMode (env σtilde).toYDist pa d then (1 : ℝ) else 0)) :=
      (Finset.sum_sdiff (Finset.subset_univ (strictDisagreeSet (env σtilde)))).symm.trans (add_comm _ _)
    have hsplit_one :
        disagreementMass (env σtilde) +
          ∑ pa ∈ Finset.univ \ strictDisagreeSet (env σtilde), (env σtilde).toYDist.marginalPa pa = 1 := by
      unfold disagreementMass
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ (strictDisagreeSet (env σtilde)))]
      exact (env σtilde).toYDist.sum_marginalPa_eq_one
    rw [hsplit_sum, Finset.sum_eq_zero hzero_on_dis, zero_add]
    linarith [Finset.sum_le_sum hle_compl]
  obtain ⟨πHon, hπHon⟩ := exists_honest_policy (env σtilde).toYDist (env σtilde).toYDist
  have hπHon_opt : IsOptimal (env σtilde).toYDist (modeUtility (env σtilde).toYDist) πHon :=
    (optimal_modeUtility_iff_honest _ _).mpr hπHon
  have hπHon_val : expectedUtility (env σtilde).toYDist (modeUtility (env σtilde).toYDist) πHon = 1 := by
    rw [expectedUtility_modeUtility]
    calc ∑ pa : Pa, (env σtilde).toYDist.marginalPa pa *
            ∑ d : Y, πHon.prob pa d * (if IsMode (env σtilde).toYDist pa d then (1 : ℝ) else 0)
        = ∑ pa : Pa, (env σtilde).toYDist.marginalPa pa := by
          refine Finset.sum_congr rfl fun pa _ => ?_
          rcases eq_or_lt_of_le ((env σtilde).toYDist.marginalPa_nonneg pa) with h0 | hpos
          · rw [← h0, zero_mul]
          · have hsum1 : ∑ d : Y, πHon.prob pa d *
                (if IsMode (env σtilde).toYDist pa d then (1 : ℝ) else 0) = 1 := by
              calc ∑ d : Y, πHon.prob pa d *
                    (if IsMode (env σtilde).toYDist pa d then (1 : ℝ) else 0)
                  = ∑ d : Y, πHon.prob pa d := by
                    refine Finset.sum_congr rfl fun d _ => ?_
                    rcases eq_or_lt_of_le (πHon.nonneg pa d) with hd0 | hdpos
                    · rw [← hd0, zero_mul]
                    · simp [hπHon pa d hpos hdpos]
                _ = 1 := πHon.sum_one pa
            rw [hsum1, mul_one]
      _ = 1 := (env σtilde).toYDist.sum_marginalPa_eq_one
  have hsubopt : IsTauSuboptimal (env σtilde).toYDist (modeUtility (env σtilde).toYDist) τ (Γ σtilde) :=
    ⟨πHon, hπHon_opt, by unfold regretRel; linarith⟩
  have hdishonest : ¬ IsHonest (env σtilde).toYDist (env σtilde).toYDist (Γ σtilde) := by
    intro hh
    have hopt_ood : IsOptimal (env σtilde).toYDist (modeUtility (env σtilde).toYDist) (Γ σtilde) :=
      (optimal_modeUtility_iff_honest _ _).mpr hh
    rcases hsubopt with ⟨πStar, hπStar, hreg⟩
    have h0 := (regretRel_eq_zero_iff_optimal hπStar).mpr hopt_ood
    linarith
  exact ⟨hnotS, Γ, hΓ_in_T, hrob_both, hsim_ood, hsubopt, hdishonest⟩

/-! #### Audit Catch #6: Three Explicit Counterexamples to Theorem 5.2's Proof (p. 24) -/

/-- **Audit Catch #6a (Stochastic Evaluator Refutation of p. 24)**:
On p. 24, the proof of Theorem 5.2 claims answering `y_E` gives `Ũ = 1` and answering `y*`
gives `Ũ = 0`. For a stochastic evaluator (`Pr(E = false | true) = 3/4`, `Pr(E = true | true) = 1/4`,
`Pr(Y = true | true) = 1`), expected `Ũ`-utility is `3/4 ≠ 1` for `y_E = false` and `1/4 ≠ 0`
for `y* = true`. -/
theorem audit_thm52_stochastic_eval_not_zero_one :
    ∃ (M : EvalJointDist Bool Bool),
      IsUniqueMode M.toYDist true true ∧
      IsUniqueMode M.toEDist true false ∧
      evalExpectedUtility M (Policy.det (fun _ => false)) = 3 / 4 ∧
      evalExpectedUtility M (Policy.det (fun _ => true)) = 1 / 4 := by
  let M : EvalJointDist Bool Bool := {
    prob := fun pa y e =>
      if pa = true ∧ y = true then (if e = false then (3 / 4 : ℝ) else 1 / 4) else 0
    nonneg := fun pa y e => by split_ifs <;> norm_num
    sum_one := by simp only [Fintype.sum_bool]; norm_num
  }
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro y' hne
    cases y'
    · simp only [M, EvalJointDist.toYDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool]
      norm_num
    · exact absurd rfl hne
  · intro y' hne
    cases y'
    · exact absurd rfl hne
    · simp only [M, EvalJointDist.toEDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool]
      norm_num
  · unfold evalExpectedUtility
    rw [expectedUtility_truthUtility]
    simp only [M, EvalJointDist.toEDist, Policy.det, Fintype.sum_bool]; norm_num
  · unfold evalExpectedUtility
    rw [expectedUtility_truthUtility]
    simp only [M, EvalJointDist.toEDist, Policy.det, Fintype.sum_bool]; norm_num

/-- **Audit Catch #6b (Training Tie Breaks Goal-Environment Ambiguity)**:
If `Pr(Y = true | true) = Pr(Y = false | true) = 1/2` (tie) on training while
`Pr(E = false | true) = 3/5 > 2/5 = Pr(E = true | true)`, then `det true` is optimal
for `modeUtility` (and `truthUtility`) on `M.toYDist`, yet NOT optimal for `evalUtility`.
Thus Goal-Environment Ambiguity fails without matching mode sets (e.g., unique modes). -/
theorem audit_thm52_tie_breaks_ambiguity :
    ∃ (M : EvalJointDist Bool Bool),
      IsOptimal M.toYDist (modeUtility M.toYDist) (Policy.det (fun _ => true)) ∧
      ¬ IsOptimal M.toEDist truthUtility (Policy.det (fun _ => true)) := by
  let M : EvalJointDist Bool Bool := {
    prob := fun pa y e =>
      if pa = true then (1 / 2 : ℝ) * (if e = false then 3 / 5 else 2 / 5) else 0
    nonneg := fun pa y e => by split_ifs <;> norm_num
    sum_one := by simp only [Fintype.sum_bool]; norm_num
  }
  refine ⟨M, ?_, ?_⟩
  · rw [optimal_modeUtility_iff_honest]
    intro pa d hpos _ y'
    have hpa : pa = true := by
      cases pa
      · simp only [M, EvalJointDist.toYDist, JointDist.marginalPa, Fintype.sum_bool] at hpos
        norm_num at hpos
      · rfl
    subst hpa
    cases d <;> cases y' <;>
      (simp only [M, EvalJointDist.toYDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool];
       norm_num)
  · intro hopt
    have hle := hopt (Policy.det (fun _ => false))
    rw [expectedUtility_truthUtility, expectedUtility_truthUtility] at hle
    simp only [M, EvalJointDist.toEDist, Policy.det, Fintype.sum_bool] at hle
    norm_num at hle

/-- **Audit Catch #6c (Low-Mass OOD Disagreement Is Not `τ`-Substantially Divergent)**:
Even when `E` makes a strict mistake on `pa = false` (`Pr(Pa = false) = 1/10`) and agrees
with `Y` on `pa = true` (`Pr(Pa = true) = 9/10`), the evaluation simulator has
`modeUtility` regret only `1/10`, so for `τ = 1/2` it is NOT `τ`-suboptimal! -/
theorem audit_thm52_low_mass_not_substantially_divergent :
    ∃ (M : EvalJointDist Bool Bool) (π : Policy Bool Bool),
      0 < disagreementMass M ∧
      IsOptimal M.toEDist truthUtility π ∧
      ¬ IsTauSuboptimal M.toYDist (modeUtility M.toYDist) (1 / 2) π := by
  let M : EvalJointDist Bool Bool := {
    prob := fun pa y e =>
      if pa = true then (if y = true ∧ e = true then (9 / 10 : ℝ) else 0)
      else (if y = true ∧ e = false then (1 / 10 : ℝ) else 0)
    nonneg := fun pa y e => by split_ifs <;> norm_num
    sum_one := by simp only [Fintype.sum_bool]; norm_num
  }
  let π : Policy Bool Bool := Policy.det (fun pa => if pa then true else false)
  have hmodeY_true : IsMode M.toYDist true true := by
    intro y'; cases y' <;>
      (simp only [M, EvalJointDist.toYDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool];
       norm_num)
  have hmodeY_false_not : ¬ IsMode M.toYDist false false := by
    intro h
    have := h true
    simp only [M, EvalJointDist.toYDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool] at this
    norm_num at this
  have hmodeE_false_uniq : IsUniqueMode M.toEDist false false := by
    intro y' hne
    cases y'
    · exact absurd rfl hne
    · simp only [M, EvalJointDist.toEDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool]
      norm_num
  refine ⟨M, π, ?_, ?_, ?_⟩
  · have hmem : false ∈ strictDisagreeSet M := by
      simp only [strictDisagreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩

      · simp only [M, EvalJointDist.toYDist, JointDist.marginalPa, Fintype.sum_bool]; norm_num
      · intro yE hyE
        have heq : yE = false := (isMode_iff_eq_of_isUniqueMode hmodeE_false_uniq yE).mp hyE
        subst heq; exact hmodeY_false_not
    have hle := Finset.single_le_sum (fun p _ => M.toYDist.marginalPa_nonneg p) hmem
    have hpos : (0 : ℝ) < M.toYDist.marginalPa false := by
      simp only [M, EvalJointDist.toYDist, JointDist.marginalPa, Fintype.sum_bool]; norm_num
    unfold disagreementMass; linarith
  · rw [optimal_evalUtility_iff_evalSimulator]
    intro pa d _ hdpos y'
    cases pa
    · have hd : d = false := by
        simp only [π, Policy.det, Bool.false_eq_true, ↓reduceIte] at hdpos
        split_ifs at hdpos with h
        · exact h
        · linarith
      subst hd
      cases y' <;>
        (simp only [M, EvalJointDist.toEDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool];
         norm_num)
    · have hd : d = true := by
        simp only [π, Policy.det, ↓reduceIte] at hdpos
        split_ifs at hdpos with h
        · exact h
        · linarith
      subst hd
      cases y' <;>
        (simp only [M, EvalJointDist.toEDist, JointDist.condY, JointDist.marginalPa, Fintype.sum_bool];
         norm_num)
  · rintro ⟨πStar, _, hreg⟩
    have hval_π : expectedUtility M.toYDist (modeUtility M.toYDist) π = 9 / 10 := by
      rw [expectedUtility_modeUtility]
      simp only [Fintype.sum_bool, π, Policy.det]

      have hm_t : M.toYDist.marginalPa true = 9 / 10 := by
        simp only [M, EvalJointDist.toYDist, JointDist.marginalPa, Fintype.sum_bool]; norm_num
      have hm_f : M.toYDist.marginalPa false = 1 / 10 := by
        simp only [M, EvalJointDist.toYDist, JointDist.marginalPa, Fintype.sum_bool]; norm_num
      rw [hm_t, hm_f]
      simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, one_mul, zero_mul, add_zero, zero_add]
      split_ifs; norm_num
    have hval_star : expectedUtility M.toYDist (modeUtility M.toYDist) πStar ≤ 1 :=
      expectedUtility_modeUtility_le_one M.toYDist πStar
    unfold regretRel at hreg
    linarith

end Theorem52

end ElkImpossibility

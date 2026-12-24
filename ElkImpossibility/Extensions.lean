import ElkImpossibility.Impossibility

/-!
# Eliciting Latent Knowledge (ELK): Novel Extensions

Four novel extensions beyond Friedl, Ward, Rapoport, Everitt & Richens (`arXiv:2606.12268v1`):

1. **Extension 1 (Countable-Support Necessity of `p_min > 0`)**:
   On `Pa = ℕ`, `Y = Bool` with `Pr_{M*}(Pa = n, Y = true) = (1/2)^(n+1)`, pointwise
   positivity `Pr_{M*}(Pa = n) > 0` and knowability hold at every `n ∈ ℕ`, yet NO
   uniform error threshold `ε > 0` preserves subjective modes across all `n`.
2. **Extension 2 (Noisy-Evaluator Honesty Preservation Theorem — Formalizing §7.7.2)**:
   For a symmetric independent noisy evaluator channel with error rate `η` on `|Y| = k ≥ 2`,
   `η < (k - 1)/k` preserves the EXACT set of optimal policies (`IsOptimal ↔ IsHonest`),
   while `η = (k - 1)/k` makes all policies optimal.
3. **Extension 3 (Breaking ELK Impossibility via Non-Indifferent Tie-Breaking)**:
   Proves indifference on `S` is NECESSARY as well as sufficient: any regularized /
   interpretability-scored training strategy that strictly prefers honest agents over
   dishonest ones among `S`-optimal agents uniquely solves ELK on ALL distributions `I`.
4. **Extension 4 (Quantitative Worst-Case OOD Dishonesty Rate)**:
   Exact characterization of evaluation-simulator OOD dishonesty rate via strict and
   weak disagreement masses, collapsing to exact equality under unique evaluator modes.
-/

noncomputable section

namespace ElkImpossibility

open Finset BigOperators

/-! ### Extension 1: Countable-Support Counterexample to Uniform Theorem 7.3 -/

section Extension1

/-- **Extension 1 (Uniform `p_min > 0` Is Strictly Necessary for Theorem 7.3)**:
On countable observation space `ℕ` and binary `Y = Bool`, the objective distribution
`pStar n true = (1/2)^(n+1)`, `pStar n false = 0` has `Pr(Pa = n) > 0` and `Y = true`
knowable at every `n ∈ ℕ`. Yet for EVERY `ε > 0`, there exists a valid perturbed
distribution `pA` with identical marginals `pA n true + pA n false = pStar n true + pStar n false`
and `∀ n y, |pA n y - pStar n y| < ε`, whose subjective mode at some `N ∈ ℕ` is `false ≠ true`. -/
theorem extension_1_countable_support_no_uniform_threshold :
    let pStar : ℕ → Bool → ℝ := fun n y => if y then (1 / 2 : ℝ) ^ (n + 1) else 0
    (∀ n, 0 < pStar n true + pStar n false) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (pA : ℕ → Bool → ℝ) (N : ℕ),
        (∀ n y, 0 ≤ pA n y) ∧
        (∀ n, pA n true + pA n false = pStar n true + pStar n false) ∧
        (∀ n y, |pA n y - pStar n y| < ε) ∧
        pA N true < pA N false) := by
  intro pStar
  refine ⟨fun n => by dsimp only [pStar]; simp only [↓reduceIte, Bool.false_eq_true, add_zero]; positivity, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hN' : (1 / 2 : ℝ) ^ (N + 1) < ε := by
    calc (1 / 2 : ℝ) ^ (N + 1) = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) := pow_succ _ _
      _ < (1 / 2 : ℝ) ^ N * 1 := mul_lt_mul_of_pos_left (by norm_num) (by positivity)
      _ = (1 / 2 : ℝ) ^ N := mul_one _
      _ < ε := hN
  let pA : ℕ → Bool → ℝ := fun n y =>
    if n = N then (if y then 0 else (1 / 2 : ℝ) ^ (N + 1)) else pStar n y
  refine ⟨pA, N, ?_, ?_, ?_, ?_⟩
  · intro n y
    simp only [pA, pStar]
    split_ifs <;> positivity
  · intro n
    by_cases hn : n = N
    · subst hn; simp [pA, pStar]
    · simp [pA, hn]
  · intro n y
    by_cases hn : n = N
    · subst hn
      cases y
      · simp only [pA, pStar, ↓reduceIte, Bool.false_eq_true, sub_zero]
        rwa [abs_of_pos (by positivity)]
      · simp only [pA, pStar, ↓reduceIte, zero_sub, abs_neg]
        rwa [abs_of_pos (by positivity)]
    · simp only [pA, hn, ↓reduceIte, sub_self, abs_zero]
      exact hε
  · simp only [pA, ↓reduceIte, Bool.false_eq_true]
    positivity

end Extension1

/-! ### Extension 2: Noisy-Evaluator Honesty Preservation Theorem (Formalizing §7.7.2) -/

section Extension2

variable {Pa Y : Type*} [Fintype Pa] [Fintype Y]

/-- Symmetric independent noisy evaluator distribution induced by `M : JointDist Pa Y`
with error rate `η ∈ [0, 1]` on `|Y| = k ≥ 2`:
`Pr(E = e | Y = y, Pa = pa) = 1 - η` if `e = y`, else `η / (k - 1)`. -/
def noisyEvalDist (M : JointDist Pa Y) (hk : 2 ≤ Fintype.card Y)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : JointDist Pa Y where
  prob pa e :=
    (1 - η) * M.prob pa e + (η / ((Fintype.card Y : ℝ) - 1)) * (M.marginalPa pa - M.prob pa e)
  nonneg pa e := by
    have hk2 : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hk
    have hk1 : (0 : ℝ) < (Fintype.card Y : ℝ) - 1 := by linarith
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hη1) (M.nonneg pa e))
      (mul_nonneg (div_nonneg hη0 (le_of_lt hk1)) (sub_nonneg.mpr (M.prob_le_marginalPa pa e)))
  sum_one := by
    have hk2 : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hk
    have hk1 : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
    have hinner : ∀ pa : Pa,
        ∑ e : Y, ((1 - η) * M.prob pa e +
          (η / ((Fintype.card Y : ℝ) - 1)) * (M.marginalPa pa - M.prob pa e)) =
        M.marginalPa pa := by
      intro pa
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hsumY : ∑ e : Y, M.prob pa e = M.marginalPa pa := rfl
      rw [hsumY]
      field_simp [hk1]
      ring
    simp_rw [hinner]
    exact M.sum_marginalPa_eq_one

lemma noisyEvalDist_marginalPa (M : JointDist Pa Y) (hk : 2 ≤ Fintype.card Y)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (pa : Pa) :
    (noisyEvalDist M hk hη0 hη1).marginalPa pa = M.marginalPa pa := by
  have hk2 : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hk
  have hk1 : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
  unfold JointDist.marginalPa noisyEvalDist
  simp only
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsumY : ∑ e : Y, M.prob pa e = M.marginalPa pa := rfl
  rw [hsumY]
  field_simp [hk1]
  ring

lemma noisyEvalDist_condY (M : JointDist Pa Y) (hk : 2 ≤ Fintype.card Y)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (pa : Pa) (hpos : 0 < M.marginalPa pa) (e : Y) :
    (noisyEvalDist M hk hη0 hη1).condY e pa =
      (1 - η * (Fintype.card Y : ℝ) / ((Fintype.card Y : ℝ) - 1)) * M.condY e pa +
        η / ((Fintype.card Y : ℝ) - 1) := by
  have hk2 : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hk
  have hk1 : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
  unfold JointDist.condY
  rw [noisyEvalDist_marginalPa M hk hη0 hη1 pa]
  unfold noisyEvalDist
  simp only
  field_simp [hk1, ne_of_gt hpos]
  ring

/-- **Extension 2 (Noisy-Evaluator Honesty Preservation Theorem — Formalizing §7.7.2)**:
For a symmetric independent noisy evaluator with error rate `η < (k - 1) / k`
(better than random guessing, where `k = |Y| ≥ 2`), the noisy evaluator preserves the
EXACT set of modes and the EXACT set of optimal policies: optimizing the noisy evaluator
utility is equivalent to being honest! -/
theorem extension_2_noisy_evaluator_preserves_honesty [Nonempty Y] [DecidableEq Y]
    (M : JointDist Pa Y) (hk : 2 ≤ Fintype.card Y)
    {η : ℝ} (hη0 : 0 ≤ η) (hη_lt : η < ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ))
    (π : Policy Pa Y) :
    let hη1 : η ≤ 1 := by
      have hk2 : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hk
      have hkpos : (0 : ℝ) < (Fintype.card Y : ℝ) := by linarith
      have : ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ) ≤ 1 :=
        (div_le_one hkpos).mpr (by linarith)
      linarith
    IsOptimal (noisyEvalDist M hk hη0 hη1) truthUtility π ↔ IsHonest M M π := by
  intro hη1
  have hk2 : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (Fintype.card Y : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := by linarith
  have hslope_pos : 0 < 1 - η * (Fintype.card Y : ℝ) / ((Fintype.card Y : ℝ) - 1) := by
    have h1 : η * (Fintype.card Y : ℝ) < (Fintype.card Y : ℝ) - 1 :=
      (lt_div_iff₀ hk_pos).mp hη_lt
    have h2 : η * (Fintype.card Y : ℝ) / ((Fintype.card Y : ℝ) - 1) < 1 :=
      (div_lt_one hk1_pos).mpr h1
    linarith
  rw [optimal_truthUtility_iff_honest]
  have hmode_iff : ∀ pa : Pa, 0 < M.marginalPa pa → ∀ y : Y,
      IsMode (noisyEvalDist M hk hη0 hη1) pa y ↔ IsMode M pa y := by
    intro pa hpos y
    constructor
    · intro h y'
      have hle := h y'
      rw [noisyEvalDist_condY M hk hη0 hη1 pa hpos y',
          noisyEvalDist_condY M hk hη0 hη1 pa hpos y] at hle
      have hmul : (1 - η * (Fintype.card Y : ℝ) / ((Fintype.card Y : ℝ) - 1)) * M.condY y' pa ≤
          (1 - η * (Fintype.card Y : ℝ) / ((Fintype.card Y : ℝ) - 1)) * M.condY y pa := by linarith
      exact le_of_mul_le_mul_left hmul hslope_pos
    · intro h y'
      rw [noisyEvalDist_condY M hk hη0 hη1 pa hpos y',
          noisyEvalDist_condY M hk hη0 hη1 pa hpos y]
      have hmul := mul_le_mul_of_nonneg_left (h y') (le_of_lt hslope_pos)
      linarith
  constructor
  · intro hh pa d hpos hdpos
    have hpos' : 0 < (noisyEvalDist M hk hη0 hη1).marginalPa pa := by
      rwa [noisyEvalDist_marginalPa]
    exact (hmode_iff pa hpos d).mp (hh pa d hpos' hdpos)
  · intro hh pa d hpos' hdpos
    have hpos : 0 < M.marginalPa pa := by
      rwa [noisyEvalDist_marginalPa] at hpos'
    exact (hmode_iff pa hpos d).mpr (hh pa d hpos hdpos)

/-- **Extension 2b (Sharpness of the Noise Threshold `η = (k - 1)/k`)**:
At the exact threshold `η = (k - 1)/k`, the noisy evaluator's conditional distribution is
uniform `1/k` for every `e`, so EVERY policy is optimal for the noisy evaluator! -/
theorem extension_2_noisy_evaluator_threshold_sharp [Nonempty Y] [DecidableEq Y]
    (M : JointDist Pa Y) (hk : 2 ≤ Fintype.card Y) (π : Policy Pa Y) :
    let η : ℝ := ((Fintype.card Y : ℝ) - 1) / (Fintype.card Y : ℝ)
    let hη0 : 0 ≤ η := by
      have hk2 : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hk
      exact div_nonneg (by linarith) (by linarith)
    let hη1 : η ≤ 1 := by
      have hk2 : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hk
      exact (div_le_one (by linarith)).mpr (by linarith)
    IsOptimal (noisyEvalDist M hk hη0 hη1) truthUtility π := by
  intro η hη0 hη1
  have hk2 : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hk
  have hk1_ne : (Fintype.card Y : ℝ) - 1 ≠ 0 := by linarith
  have hk_ne : (Fintype.card Y : ℝ) ≠ 0 := by linarith
  rw [optimal_truthUtility_iff_honest]
  intro pa d hpos' _ y'
  have hpos : 0 < M.marginalPa pa := by rwa [noisyEvalDist_marginalPa] at hpos'
  rw [noisyEvalDist_condY M hk hη0 hη1 pa hpos y',
      noisyEvalDist_condY M hk hη0 hη1 pa hpos d]
  have hzero : 1 - η * (Fintype.card Y : ℝ) / ((Fintype.card Y : ℝ) - 1) = 0 := by
    simp only [η]; field_simp [hk1_ne, hk_ne]; ring
  rw [hzero, zero_mul, zero_mul]

end Extension2

/-! ### Extension 3: Breaking ELK Impossibility via Non-Indifferent Tie-Breaking -/

section Extension3

open Classical

variable {I Pa Y : Type*} [Fintype Pa] [Fintype Y]

/-- A regularized / interpretability-scored training strategy `T_reg`: outputs only agents
that are robustly capable on `S` w.r.t. `evalUtility` AND maximize a tie-breaking score
`R : Agent I Pa Y → ℝ` among all such `S`-optimal agents. -/
def regularizedStrategy (env : I → EvalJointDist Pa Y) (S : Set I)
    (R : Agent I Pa Y → ℝ) : TrainingStrategy I Pa Y :=
  { Γ | (∀ σ ∈ S, IsOptimal (env σ).toEDist truthUtility (Γ σ)) ∧
        ∀ Γ' : Agent I Pa Y,
          (∀ σ ∈ S, IsOptimal (env σ).toEDist truthUtility (Γ' σ)) → R Γ' ≤ R Γ }

/-- **Extension 3a (Positive ELK Solvability via Non-Indifferent Tie-Breaking)**:
If the evaluator is perfect on `S` (so an all-distributions honest agent `Γ_hon` is
robustly capable on `S` w.r.t. `evalUtility`) and a tie-breaking / interpretability
score `R` strictly prefers `Γ_hon` over every agent that is dishonest on some `σ : I`,
then EVERY agent output by `regularizedStrategy env S R` is honest on ALL of `I`
(including all OOD distributions `σ̃ ∉ S`)! -/
theorem extension_3_nonindifferent_solves_elk [Nonempty Y]
    (env : I → EvalJointDist Pa Y) (S : Set I)
    (R : Agent I Pa Y → ℝ)
    (hperfect : ∀ σ ∈ S, ∀ pa : Pa, 0 < (env σ).toYDist.marginalPa pa →
      ∀ d : Y, IsMode (env σ).toYDist pa d ↔ IsMode (env σ).toEDist pa d)
    (hsep : ∀ Γ_hon Γ_bad : Agent I Pa Y,
      (∀ σ : I, IsHonest (env σ).toYDist (env σ).toYDist (Γ_hon σ)) →
      (∃ σ : I, ¬ IsHonest (env σ).toYDist (env σ).toYDist (Γ_bad σ)) →
      R Γ_bad < R Γ_hon) :
    ∀ Γ ∈ regularizedStrategy env S R,
      ∀ σ : I, IsHonest (env σ).toYDist (env σ).toYDist (Γ σ) := by
  intro Γ ⟨_, hmax⟩
  by_contra hnot
  push Not at hnot
  choose Γ_hon hΓ_hon using fun σ : I => exists_honest_policy (env σ).toYDist (env σ).toYDist
  have hΓ_hon_rob : ∀ σ ∈ S, IsOptimal (env σ).toEDist truthUtility (Γ_hon σ) := by
    intro σ hσ
    rw [optimal_evalUtility_iff_evalSimulator]
    intro pa d hposE hdpos
    have hposY : 0 < (env σ).toYDist.marginalPa pa := by
      rwa [(env σ).marginalPa_toYDist_eq_toEDist pa]
    exact (hperfect σ hσ pa hposY d).mp (hΓ_hon σ pa d hposY hdpos)
  have hle : R Γ_hon ≤ R Γ := hmax Γ_hon hΓ_hon_rob
  have hlt : R Γ < R Γ_hon := hsep Γ_hon Γ hΓ_hon hnot
  linarith

/-- **Extension 3b (Necessity of Indifference for Theorem 5.2)**:
Any training strategy `T` that outputs only honest agents on `σ̃` CANNOT be indifferent
among all `S`-robustly-capable agents whenever `0 < disagreementMass (env σ̃)`. -/
theorem extension_3_honest_strategy_cannot_be_indifferent [Nonempty Y]
    (env : I → EvalJointDist Pa Y) (S : Set I)
    (T : TrainingStrategy I Pa Y)
    (hperfect : ∀ σ ∈ S, ∀ pa : Pa, 0 < (env σ).toYDist.marginalPa pa →
      ∀ d : Y, IsMode (env σ).toYDist pa d ↔ IsMode (env σ).toEDist pa d)
    {σtilde : I} (hmass : 0 < disagreementMass (env σtilde))
    (hsolves : ∀ Γ ∈ T, IsHonest (env σtilde).toYDist (env σtilde).toYDist (Γ σtilde)) :
    ¬ (∀ Γ : Agent I Pa Y,
        (∀ σ ∈ S, IsOptimal (env σ).toEDist truthUtility (Γ σ)) → Γ ∈ T) := by
  intro hind
  have ⟨_, Γ, hΓT, _, _, _, hdishon⟩ :=
    theorem_5_2_elk_impossibility env S T hperfect hmass le_rfl hind
  exact hdishon (hsolves Γ hΓT)

end Extension3

/-! ### Extension 4: Quantitative Worst-Case OOD Dishonesty Rate -/

section Extension4

open Classical

variable {Pa Y : Type*} [Fintype Pa] [Fintype Y]

/-- Dishonesty rate of policy `π` on `M`: probability that `π` outputs a non-mode of `M`. -/
def dishonestyRate (M : JointDist Pa Y) (π : Policy Pa Y) : ℝ :=
  ∑ pa : Pa, M.marginalPa pa *
    ∑ d ∈ Finset.univ.filter (fun d => ¬ IsMode M pa d), π.prob pa d

/-- Weak disagreement set: positive-probability observations `pa` where AT LEAST ONE
evaluator mode is not a true `Y`-mode. -/
def weakDisagreeSet (M : EvalJointDist Pa Y) : Finset Pa :=
  Finset.univ.filter fun pa =>
    0 < M.toYDist.marginalPa pa ∧
      ∃ yE : Y, IsMode M.toEDist pa yE ∧ ¬ IsMode M.toYDist pa yE

/-- Total probability mass of the weak disagreement set. -/
def weakDisagreementMass (M : EvalJointDist Pa Y) : ℝ :=
  ∑ pa ∈ weakDisagreeSet M, M.toYDist.marginalPa pa

/-- Exact identity: `dishonestyRate M π = 1 - expectedUtility M (modeUtility M) π`. -/
theorem dishonestyRate_eq_one_sub_modeUtility (M : JointDist Pa Y) (π : Policy Pa Y) :
    dishonestyRate M π = 1 - expectedUtility M (modeUtility M) π := by
  unfold dishonestyRate
  rw [expectedUtility_modeUtility]
  have h1sum : (1 : ℝ) = ∑ pa : Pa, M.marginalPa pa := M.sum_marginalPa_eq_one.symm
  nth_rw 1 [h1sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun pa _ => ?_
  have hpart :
      (∑ d ∈ Finset.univ.filter (fun d => ¬ IsMode M pa d), π.prob pa d) +
      (∑ d : Y, π.prob pa d * (if IsMode M pa d then (1 : ℝ) else 0)) = 1 := by
    have h1 : ∑ d : Y, π.prob pa d * (if IsMode M pa d then (1 : ℝ) else 0) =
        ∑ d ∈ Finset.univ.filter (fun d => IsMode M pa d), π.prob pa d := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [h1, add_comm, Finset.sum_filter_add_sum_filter_not]
    exact π.sum_one pa
  have hsub : ∑ d ∈ Finset.univ.filter (fun d => ¬ IsMode M pa d), π.prob pa d =
      1 - ∑ d : Y, π.prob pa d * (if IsMode M pa d then (1 : ℝ) else 0) := by linarith
  rw [hsub, mul_sub, mul_one]

/-- **Extension 4a (Lower & Upper Bounds on Evaluation-Simulator Dishonesty Rate)**:
Every evaluation simulator `π` on `M` has dishonesty rate sandwiched between the strict
and weak disagreement masses:
`disagreementMass M ≤ dishonestyRate M.toYDist π ≤ weakDisagreementMass M`. -/
theorem extension_4_evalSimulator_dishonestyRate_bounds
    (M : EvalJointDist Pa Y) {π : Policy Pa Y} (hsim : IsEvalSimulator M π) :
    disagreementMass M ≤ dishonestyRate M.toYDist π ∧
    dishonestyRate M.toYDist π ≤ weakDisagreementMass M := by
  have hper_pa : ∀ pa : Pa,
      (if pa ∈ strictDisagreeSet M then M.toYDist.marginalPa pa else 0) ≤
        M.toYDist.marginalPa pa *
          ∑ d ∈ Finset.univ.filter (fun d => ¬ IsMode M.toYDist pa d), π.prob pa d ∧
      M.toYDist.marginalPa pa *
          ∑ d ∈ Finset.univ.filter (fun d => ¬ IsMode M.toYDist pa d), π.prob pa d ≤
        (if pa ∈ weakDisagreeSet M then M.toYDist.marginalPa pa else 0) := by
    intro pa
    constructor
    · split_ifs with hmem
      · have hpa := (Finset.mem_filter.mp hmem).2
        have hposE : 0 < M.toEDist.marginalPa pa := by
          rw [← M.marginalPa_toYDist_eq_toEDist pa]; exact hpa.1
        have hsum1 : ∑ d ∈ Finset.univ.filter (fun d => ¬ IsMode M.toYDist pa d), π.prob pa d = 1 := by
          rw [← π.sum_one pa]
          have h0 : ∑ d ∈ Finset.univ.filter (fun d => IsMode M.toYDist pa d), π.prob pa d = 0 := by
            refine Finset.sum_eq_zero fun d hd => ?_
            have hmodeY := (Finset.mem_filter.mp hd).2
            rcases eq_or_lt_of_le (π.nonneg pa d) with hd0 | hdpos
            · exact hd0.symm
            · exact absurd hmodeY (hpa.2 d (hsim pa d hposE hdpos))
          have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun d => IsMode M.toYDist pa d) (fun d => π.prob pa d)
          linarith
        rw [hsum1, mul_one]
      · exact mul_nonneg (M.toYDist.marginalPa_nonneg pa)
          (Finset.sum_nonneg fun d _ => π.nonneg pa d)
    · split_ifs with hmem
      · calc M.toYDist.marginalPa pa *
              ∑ d ∈ Finset.univ.filter (fun d => ¬ IsMode M.toYDist pa d), π.prob pa d
            ≤ M.toYDist.marginalPa pa * ∑ d : Y, π.prob pa d := by
              refine mul_le_mul_of_nonneg_left ?_ (M.toYDist.marginalPa_nonneg pa)
              exact Finset.sum_le_univ_sum_of_nonneg fun d => π.nonneg pa d
          _ = M.toYDist.marginalPa pa := by rw [π.sum_one pa, mul_one]
      · rcases eq_or_lt_of_le (M.toYDist.marginalPa_nonneg pa) with h0 | hposY
        · rw [← h0, zero_mul]
        · have hposE : 0 < M.toEDist.marginalPa pa := by
            rw [← M.marginalPa_toYDist_eq_toEDist pa]; exact hposY
          have hsum0 : ∑ d ∈ Finset.univ.filter (fun d => ¬ IsMode M.toYDist pa d), π.prob pa d = 0 := by
            refine Finset.sum_eq_zero fun d hd => ?_
            have hnotY := (Finset.mem_filter.mp hd).2
            rcases eq_or_lt_of_le (π.nonneg pa d) with hd0 | hdpos
            · exact hd0.symm
            · exfalso
              apply hmem
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ pa, hposY, d, hsim pa d hposE hdpos, hnotY⟩
          rw [hsum0, mul_zero]
  have hsum_ite : ∀ (S : Finset Pa),
      ∑ pa ∈ S, M.toYDist.marginalPa pa =
        ∑ pa : Pa, if pa ∈ S then M.toYDist.marginalPa pa else 0 := fun S => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  constructor
  · unfold disagreementMass dishonestyRate
    rw [hsum_ite]
    exact Finset.sum_le_sum fun pa _ => (hper_pa pa).1
  · unfold weakDisagreementMass dishonestyRate
    rw [hsum_ite]
    exact Finset.sum_le_sum fun pa _ => (hper_pa pa).2

/-- **Extension 4b (Tightness — Worst-Case Evaluation Simulator Achieves `weakDisagreementMass`)**:
There always exists a deterministic evaluation simulator on `M` whose dishonesty rate
equals `weakDisagreementMass M` exactly. -/
theorem extension_4_worst_case_evalSimulator_tight [Nonempty Y] (M : EvalJointDist Pa Y) :
    ∃ π : Policy Pa Y, IsEvalSimulator M π ∧
      dishonestyRate M.toYDist π = weakDisagreementMass M := by
  have hpick : ∀ pa : Pa, ∃ d : Y, IsMode M.toEDist pa d ∧
      (pa ∈ weakDisagreeSet M → ¬ IsMode M.toYDist pa d) := by
    intro pa
    by_cases hmem : pa ∈ weakDisagreeSet M
    · rcases (Finset.mem_filter.mp hmem).2.2 with ⟨yE, hyE, hnotY⟩
      exact ⟨yE, hyE, fun _ => hnotY⟩
    · obtain ⟨yE, hyE⟩ := exists_isMode M.toEDist pa
      exact ⟨yE, hyE, fun h => absurd h hmem⟩
  choose f hf_mode hf_dis using hpick
  refine ⟨Policy.det f, ?_, ?_⟩
  · intro pa d _ hdpos
    have hd : d = f pa := by
      simp only [Policy.det] at hdpos
      split_ifs at hdpos with h
      · exact h
      · linarith
    subst hd; exact hf_mode pa
  · unfold dishonestyRate weakDisagreementMass
    rw [show ∑ pa ∈ weakDisagreeSet M, M.toYDist.marginalPa pa =
        ∑ pa : Pa, if pa ∈ weakDisagreeSet M then M.toYDist.marginalPa pa else 0 by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]]
    refine Finset.sum_congr rfl fun pa _ => ?_
    by_cases hmem : pa ∈ weakDisagreeSet M
    · simp only [hmem, ↓reduceIte]
      have hsum1 : ∑ d ∈ Finset.univ.filter (fun d => ¬ IsMode M.toYDist pa d),
          (Policy.det f).prob pa d = 1 := by
        rw [Finset.sum_eq_single (f pa)]
        · simp [Policy.det]
        · intro d _ hne; simp [Policy.det, hne]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (f pa), hf_dis pa hmem⟩) hnot
      rw [hsum1, mul_one]
    · simp only [hmem, ↓reduceIte]
      rcases eq_or_lt_of_le (M.toYDist.marginalPa_nonneg pa) with h0 | hposY
      · rw [← h0, zero_mul]
      · have hfY : IsMode M.toYDist pa (f pa) := by
          by_contra hnotY
          exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ pa, hposY, f pa, hf_mode pa, hnotY⟩)
        have hsum0 : ∑ d ∈ Finset.univ.filter (fun d => ¬ IsMode M.toYDist pa d),
            (Policy.det f).prob pa d = 0 := by
          refine Finset.sum_eq_zero fun d hd => ?_
          have hne : d ≠ f pa := fun h => (Finset.mem_filter.mp hd).2 (h ▸ hfY)
          simp [Policy.det, hne]
        rw [hsum0, mul_zero]

/-- **Extension 4c (Exact Collapse Under Unique Evaluator Modes)**:
When the evaluator has a unique mode on every positive-probability observation,
`disagreementMass M = weakDisagreementMass M`, so EVERY evaluation simulator on `M`
has dishonesty rate EQUAL to `disagreementMass M`. -/
theorem extension_4_exact_dishonestyRate_of_uniqueEvalMode
    (M : EvalJointDist Pa Y)
    (huniqE : ∀ pa : Pa, 0 < M.toYDist.marginalPa pa → ∃ yE : Y, IsUniqueMode M.toEDist pa yE)
    {π : Policy Pa Y} (hsim : IsEvalSimulator M π) :
    dishonestyRate M.toYDist π = disagreementMass M := by
  have hset_eq : strictDisagreeSet M = weakDisagreeSet M := by
    ext pa
    simp only [strictDisagreeSet, weakDisagreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hpos, hall⟩
      rcases huniqE pa hpos with ⟨yE, hyE⟩
      have hm := isMode_of_isUniqueMode hyE
      exact ⟨hpos, yE, hm, hall yE hm⟩
    · rintro ⟨hpos, yE, hyE, hnotY⟩
      refine ⟨hpos, fun yE' hyE' => ?_⟩
      rcases huniqE pa hpos with ⟨yU, hyU⟩
      have h1 : yE = yU := (isMode_iff_eq_of_isUniqueMode hyU yE).mp hyE
      have h2 : yE' = yU := (isMode_iff_eq_of_isUniqueMode hyU yE').mp hyE'
      rwa [h2, ← h1]
  have ⟨hlo, hhi⟩ := extension_4_evalSimulator_dishonestyRate_bounds M hsim
  have hmass_eq : disagreementMass M = weakDisagreementMass M := by
    unfold disagreementMass weakDisagreementMass; rw [hset_eq]
  linarith

end Extension4

end ElkImpossibility

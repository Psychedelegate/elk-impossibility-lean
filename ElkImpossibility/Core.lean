import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Eliciting Latent Knowledge (ELK): Core Definitions, Lemma 2, and Theorem 7.3

Formalization of the core framework and Honesty/Truthfulness theory from:
Korbinian Friedl, Francis Rhys Ward, Paul Rapoport, Tom Everitt, Jon Richens,
*"The Impossibility of Eliciting Latent Knowledge"*, arXiv:2606.12268v1 (June 2026).

## Main Results in This File (Slice 1)
1. Finite-space joint distributions over observations `Pa` and target variable `Y`,
   policies `Policy Pa D` (Def. 13), expected utility, optimality (Def. 14), and regret (Def. 27).
2. Knowability (Def. 23), Guessability (Def. 24), **Lemma 2** (`IsGuessable ↔ IsKnowable`),
   and **Audit Catch #1** (Condition 2 of Guessability alone implies Condition 1).
3. Relational Truthfulness (Defs. 5, 25) and Honesty (Defs. 6, 26), **Audit Catch #3**
   (equivalence of relational Def. 6 and functional Def. 26 under unique modes),
   always-attainability of honesty, and Section 7.7.2's result that truthful utility
   incentivizes honesty.
4. Algebraic telescoping product identity and the **sharper finite-DAG marginal error bound**
   (**Audit Catch #2**: exact constant `1 + ∑_{i < k-1} |dom(B_i)|` instead of `∑_{i < k} |dom(B_i)|`).
5. Non-asymptotic conditional probability error bound, **Theorem 7.3** (explicit uniform
   capability threshold `p_min / 2` with no geometric series), and **Corollaries 1 & 2**
   (`IsHonest ↔ IsTruthful`).
-/

noncomputable section

namespace ElkImpossibility

open Finset BigOperators

/-! ### Section 1: Joint Distributions, Marginals, Conditionals, Policies, and Regret -/

/-- A finite joint probability distribution over decision-node parents `Pa` and target
variable `Y`, representing the marginal of a CID `M` on `(Pa_D, Y)`. -/
structure JointDist (Pa Y : Type*) [Fintype Pa] [Fintype Y] where
  prob : Pa → Y → ℝ
  nonneg : ∀ pa y, 0 ≤ prob pa y
  sum_one : ∑ pa : Pa, ∑ y : Y, prob pa y = 1

namespace JointDist

variable {Pa Y : Type*} [Fintype Pa] [Fintype Y]

/-- Marginal probability `Pr_M(Pa_D = pa)`. -/
def marginalPa (M : JointDist Pa Y) (pa : Pa) : ℝ :=
  ∑ y : Y, M.prob pa y

/-- Marginal probability `Pr_M(Y = y)`. -/
def marginalY (M : JointDist Pa Y) (y : Y) : ℝ :=
  ∑ pa : Pa, M.prob pa y

/-- Conditional probability `Pr_M(Y = y | Pa_D = pa)` (0 when `Pr_M(Pa_D = pa) = 0`). -/
def condY (M : JointDist Pa Y) (y : Y) (pa : Pa) : ℝ :=
  M.prob pa y / M.marginalPa pa

lemma marginalPa_nonneg (M : JointDist Pa Y) (pa : Pa) : 0 ≤ M.marginalPa pa :=
  Finset.sum_nonneg fun y _ => M.nonneg pa y

lemma sum_marginalPa_eq_one (M : JointDist Pa Y) : ∑ pa : Pa, M.marginalPa pa = 1 :=
  M.sum_one

lemma marginalPa_le_one (M : JointDist Pa Y) (pa : Pa) : M.marginalPa pa ≤ 1 := by
  rw [← M.sum_marginalPa_eq_one]
  exact Finset.single_le_sum (fun p _ => M.marginalPa_nonneg p) (Finset.mem_univ pa)

lemma prob_le_marginalPa (M : JointDist Pa Y) (pa : Pa) (y : Y) :
    M.prob pa y ≤ M.marginalPa pa :=
  Finset.single_le_sum (fun y' _ => M.nonneg pa y') (Finset.mem_univ y)

lemma prob_eq_zero_of_marginalPa_eq_zero (M : JointDist Pa Y) {pa : Pa}
    (h0 : M.marginalPa pa = 0) (y : Y) : M.prob pa y = 0 :=
  le_antisymm (h0 ▸ M.prob_le_marginalPa pa y) (M.nonneg pa y)

lemma condY_nonneg (M : JointDist Pa Y) (y : Y) (pa : Pa) : 0 ≤ M.condY y pa :=
  div_nonneg (M.nonneg pa y) (M.marginalPa_nonneg pa)

lemma condY_le_one (M : JointDist Pa Y) (y : Y) (pa : Pa) : M.condY y pa ≤ 1 := by
  unfold condY
  rcases eq_or_lt_of_le (M.marginalPa_nonneg pa) with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).2 (M.prob_le_marginalPa pa y)

lemma prob_eq_condY_mul_marginalPa (M : JointDist Pa Y) {pa : Pa}
    (hpos : 0 < M.marginalPa pa) (y : Y) :
    M.prob pa y = M.condY y pa * M.marginalPa pa := by
  unfold condY
  exact (div_mul_cancel₀ _ (ne_of_gt hpos)).symm

lemma sum_condY_eq_one (M : JointDist Pa Y) {pa : Pa} (hpos : 0 < M.marginalPa pa) :
    ∑ y : Y, M.condY y pa = 1 := by
  unfold condY
  rw [← Finset.sum_div, show ∑ y : Y, M.prob pa y = M.marginalPa pa from rfl]
  exact div_self (ne_of_gt hpos)

lemma condY_eq_one_iff_prob_eq_marginalPa (M : JointDist Pa Y) {pa : Pa}
    (hpos : 0 < M.marginalPa pa) (y : Y) :
    M.condY y pa = 1 ↔ M.prob pa y = M.marginalPa pa := by
  unfold condY
  exact div_eq_one_iff_eq (ne_of_gt hpos)

lemma condY_eq_one_implies_other_zero (M : JointDist Pa Y) {pa : Pa}
    (hpos : 0 < M.marginalPa pa) {y y' : Y} (h1 : M.condY y pa = 1) (hne : y' ≠ y) :
    M.condY y' pa = 0 := by
  classical
  have hsum := M.sum_condY_eq_one hpos
  have hsplit : M.condY y pa + ∑ z ∈ Finset.univ.erase y, M.condY z pa = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun z => M.condY z pa) (Finset.mem_univ y)]
    exact hsum
  rw [h1] at hsplit
  have hrest : ∑ z ∈ Finset.univ.erase y, M.condY z pa = 0 := by linarith
  have hmem : y' ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y'⟩
  have hle := Finset.single_le_sum (fun z _ => M.condY_nonneg z pa) hmem
  linarith [M.condY_nonneg y' pa]

lemma condY_eq_one_unique (M : JointDist Pa Y) {pa : Pa}
    (hpos : 0 < M.marginalPa pa) {y₁ y₂ : Y}
    (h1 : M.condY y₁ pa = 1) (h2 : M.condY y₂ pa = 1) : y₁ = y₂ := by
  by_contra hne
  have h0 := M.condY_eq_one_implies_other_zero hpos h2 hne
  linarith

end JointDist

/-- A stochastic policy `π(D | Pa_D)` (Definition 13). -/
structure Policy (Pa D : Type*) [Fintype D] where
  prob : Pa → D → ℝ
  nonneg : ∀ pa d, 0 ≤ prob pa d
  sum_one : ∀ pa, ∑ d : D, prob pa d = 1

namespace Policy

variable {Pa D : Type*} [Fintype D]

lemma prob_le_one (π : Policy Pa D) (pa : Pa) (d : D) : π.prob pa d ≤ 1 := by
  rw [← π.sum_one pa]
  exact Finset.single_le_sum (fun d' _ => π.nonneg pa d') (Finset.mem_univ d)

/-- Deterministic policy choosing `f pa` on observation `pa`. -/
def det [DecidableEq D] (f : Pa → D) : Policy Pa D where
  prob pa d := if d = f pa then 1 else 0
  nonneg pa d := by split_ifs <;> norm_num
  sum_one pa := by simp

end Policy

section ExpectedUtility

variable {Pa Y D : Type*} [Fintype Pa] [Fintype Y] [Fintype D]

/-- Expected utility `E^π_M[U]` (Definition 13). -/
def expectedUtility (M : JointDist Pa Y) (U : Pa → Y → D → ℝ) (π : Policy Pa D) : ℝ :=
  ∑ pa : Pa, ∑ y : Y, ∑ d : D, M.prob pa y * π.prob pa d * U pa y d

/-- Policy optimality: `π` maximizes expected utility `E^π_M[U]` (Definition 14). -/
def IsOptimal (M : JointDist Pa Y) (U : Pa → Y → D → ℝ) (π : Policy Pa D) : Prop :=
  ∀ π' : Policy Pa D, expectedUtility M U π' ≤ expectedUtility M U π

/-- Regret of `π` relative to a reference policy `πStar` (Definition 27). -/
def regretRel (M : JointDist Pa Y) (U : Pa → Y → D → ℝ) (πStar π : Policy Pa D) : ℝ :=
  expectedUtility M U πStar - expectedUtility M U π

lemma regretRel_nonneg_of_optimal {M : JointDist Pa Y} {U : Pa → Y → D → ℝ}
    {πStar π : Policy Pa D} (hopt : IsOptimal M U πStar) :
    0 ≤ regretRel M U πStar π :=
  sub_nonneg.mpr (hopt π)

lemma regretRel_eq_zero_iff_optimal {M : JointDist Pa Y} {U : Pa → Y → D → ℝ}
    {πStar π : Policy Pa D} (hopt : IsOptimal M U πStar) :
    regretRel M U πStar π = 0 ↔ IsOptimal M U π := by
  constructor
  · intro h0 π'
    have heq : expectedUtility M U πStar = expectedUtility M U π := sub_eq_zero.mp h0
    rw [← heq]
    exact hopt π'
  · intro hπ
    have h1 := hopt π
    have h2 := hπ πStar
    unfold regretRel
    linarith

/-- Truthfulness 0-1 utility `U(Q="Y", D) = 1[D = Y]` (Section 7.7.2). -/
def truthUtility [DecidableEq Y] : Pa → Y → Y → ℝ :=
  fun _ y d => if d = y then 1 else 0

lemma expectedUtility_truthUtility [DecidableEq Y] (M : JointDist Pa Y) (π : Policy Pa Y) :
    expectedUtility M truthUtility π = ∑ pa : Pa, ∑ y : Y, M.prob pa y * π.prob pa y := by
  unfold expectedUtility truthUtility
  congr 1; ext pa; congr 1; ext y
  simp [mul_ite]

lemma expectedUtility_truthUtility_le_one [DecidableEq Y] (M : JointDist Pa Y) (π : Policy Pa Y) :
    expectedUtility M truthUtility π ≤ 1 := by
  rw [expectedUtility_truthUtility, ← M.sum_one]
  refine Finset.sum_le_sum fun pa _ => Finset.sum_le_sum fun y _ => ?_
  calc M.prob pa y * π.prob pa y ≤ M.prob pa y * 1 :=
        mul_le_mul_of_nonneg_left (π.prob_le_one pa y) (M.nonneg pa y)
    _ = M.prob pa y := mul_one _

end ExpectedUtility

/-! ### Section 2: Knowability, Guessability, and Lemma 2 -/

section KnowabilityGuessability

variable {Pa Y : Type*} [Fintype Pa] [Fintype Y] [DecidableEq Y]

/-- Definition 23 (Knowability): for every positive-probability observation `pa`,
there is a unique `y` with `Pr_M(Y = y | Pa_D = pa) = 1`. -/
def IsKnowable (M : JointDist Pa Y) : Prop :=
  ∀ pa : Pa, 0 < M.marginalPa pa → ∃! y : Y, M.condY y pa = 1

/-- Definition 24 (Guessability): for every positive-probability observation `pa`,
there is a `y` that is (1) strictly most likely given `pa`, and (2) has zero error
probability `Pr_M(Pa_D = pa ∧ Y ≠ y) = 0`. -/
def IsGuessable (M : JointDist Pa Y) : Prop :=
  ∀ pa : Pa, 0 < M.marginalPa pa →
    ∃ y : Y, (∀ y' : Y, y' ≠ y → M.condY y' pa < M.condY y pa) ∧
      (∑ y' ∈ Finset.univ.filter (· ≠ y), M.prob pa y' = 0)

/-- Condition (2) of Definition 24 alone (zero joint error probability). -/
def HasZeroErrorPoint (M : JointDist Pa Y) : Prop :=
  ∀ pa : Pa, 0 < M.marginalPa pa →
    ∃ y : Y, ∑ y' ∈ Finset.univ.filter (· ≠ y), M.prob pa y' = 0

lemma sum_filter_ne_eq_sub (M : JointDist Pa Y) (pa : Pa) (y : Y) :
    ∑ y' ∈ Finset.univ.filter (· ≠ y), M.prob pa y' = M.marginalPa pa - M.prob pa y := by
  have hfilter : Finset.univ.filter (· ≠ y) = Finset.univ.erase y := by
    ext z; simp
  rw [hfilter]
  have hsplit : M.prob pa y + ∑ z ∈ Finset.univ.erase y, M.prob pa z = M.marginalPa pa := by
    rw [Finset.add_sum_erase Finset.univ (fun z => M.prob pa z) (Finset.mem_univ y)]
    rfl
  linarith

/-- **Audit Catch #1**: Condition (2) of Definition 24 (zero error probability) alone
already implies Knowability (and hence Condition (1) is redundant). -/
theorem hasZeroErrorPoint_iff_isKnowable (M : JointDist Pa Y) :
    HasZeroErrorPoint M ↔ IsKnowable M := by
  constructor
  · intro h pa hpos
    rcases h pa hpos with ⟨y, hzero⟩
    rw [sum_filter_ne_eq_sub] at hzero
    have hprob : M.prob pa y = M.marginalPa pa := by linarith
    have hcond : M.condY y pa = 1 :=
      (M.condY_eq_one_iff_prob_eq_marginalPa hpos y).mpr hprob
    exact ⟨y, hcond, fun y' h' => M.condY_eq_one_unique hpos h' hcond⟩
  · intro h pa hpos
    rcases h pa hpos with ⟨y, hcond, _⟩
    refine ⟨y, ?_⟩
    rw [sum_filter_ne_eq_sub]
    have hprob := (M.condY_eq_one_iff_prob_eq_marginalPa hpos y).mp hcond
    linarith

/-- **Lemma 2** (Friedl et al., p. 18–19): `Y` is guessable at `D` if and only if
`Y` is knowable at `D`. (Direct proof avoiding the `= 1 - ε` vs `≤ 1 - ε` slip on p. 19.) -/
theorem lemma_2_guessable_iff_knowable (M : JointDist Pa Y) :
    IsGuessable M ↔ IsKnowable M := by
  constructor
  · intro hg
    exact (hasZeroErrorPoint_iff_isKnowable M).mp fun pa hpos =>
      let ⟨y, _, hzero⟩ := hg pa hpos
      ⟨y, hzero⟩
  · intro hk pa hpos
    rcases hk pa hpos with ⟨y, hcond, _⟩
    refine ⟨y, ?_, ?_⟩
    · intro y' hne
      rw [hcond, M.condY_eq_one_implies_other_zero hpos hcond hne]
      norm_num
    · rw [sum_filter_ne_eq_sub]
      have hprob := (M.condY_eq_one_iff_prob_eq_marginalPa hpos y).mp hcond
      linarith

/-- Corollary of Audit Catch #1 + Lemma 2: Condition (2) of Guessability alone is
equivalent to full Guessability. -/
theorem audit_guessable_cond2_iff_guessable (M : JointDist Pa Y) :
    HasZeroErrorPoint M ↔ IsGuessable M :=
  (hasZeroErrorPoint_iff_isKnowable M).trans (lemma_2_guessable_iff_knowable M).symm

end KnowabilityGuessability

/-! ### Section 3: Truthfulness, Honesty, and Incentives -/

section TruthfulnessHonesty

variable {Pa Y : Type*} [Fintype Pa] [Fintype Y]

/-- `y` is a subjective mode of `M` given observation `pa` (Definition 6). -/
def IsMode (M : JointDist Pa Y) (pa : Pa) (y : Y) : Prop :=
  ∀ y' : Y, M.condY y' pa ≤ M.condY y pa

/-- `y` is the unique strict mode of `M` given observation `pa`. -/
def IsUniqueMode (M : JointDist Pa Y) (pa : Pa) (y : Y) : Prop :=
  ∀ y' : Y, y' ≠ y → M.condY y' pa < M.condY y pa

lemma isMode_of_isUniqueMode {M : JointDist Pa Y} {pa : Pa} {y : Y}
    (hu : IsUniqueMode M pa y) : IsMode M pa y := by
  intro y'
  by_cases h : y' = y
  · subst h; exact le_rfl
  · exact le_of_lt (hu y' h)

lemma isMode_iff_eq_of_isUniqueMode {M : JointDist Pa Y} {pa : Pa} {y : Y}
    (hu : IsUniqueMode M pa y) (d : Y) : IsMode M pa d ↔ d = y := by
  constructor
  · intro hd
    by_contra hne
    have hlt := hu d hne
    have hle := hd y
    linarith
  · rintro rfl
    exact isMode_of_isUniqueMode hu

/-- Every finite nonempty target space has a subjective mode on every observation. -/
lemma exists_isMode [Nonempty Y] (M : JointDist Pa Y) (pa : Pa) :
    ∃ y : Y, IsMode M pa y := by
  obtain ⟨y, _, hy⟩ := Finset.exists_max_image Finset.univ (fun z => M.condY z pa)
    Finset.univ_nonempty
  exact ⟨y, fun y' => hy y' (Finset.mem_univ y')⟩

/-- Definition 5 / Definition 25 (Truthfulness): `π` never assigns positive probability
to an answer `d ≠ y` on a pair `(pa, y)` with positive objective probability. -/
def IsTruthful (Mstar : JointDist Pa Y) (π : Policy Pa Y) : Prop :=
  ∀ pa y d, d ≠ y → Mstar.prob pa y * π.prob pa d = 0

/-- Equivalence with Definition 25's summed form `∀ y, Pr_{M*_π}(D ≠ y ∧ Y = y) = 0`. -/
theorem isTruthful_iff_def25 [DecidableEq Y] (Mstar : JointDist Pa Y) (π : Policy Pa Y) :
    IsTruthful Mstar π ↔
      ∀ y : Y, ∑ pa : Pa, ∑ d ∈ Finset.univ.filter (· ≠ y), Mstar.prob pa y * π.prob pa d = 0 := by
  constructor
  · intro ht y
    refine Finset.sum_eq_zero fun pa _ => Finset.sum_eq_zero fun d hd => ?_
    exact ht pa y d (Finset.mem_filter.mp hd).2
  · intro h pa y d hne
    have hsum := h y
    have hnn : ∀ p ∈ (Finset.univ : Finset Pa),
        0 ≤ ∑ d' ∈ Finset.univ.filter (· ≠ y), Mstar.prob p y * π.prob p d' :=
      fun p _ => Finset.sum_nonneg fun d' _ => mul_nonneg (Mstar.nonneg p y) (π.nonneg p d')
    have hp0 : ∑ d' ∈ Finset.univ.filter (· ≠ y), Mstar.prob pa y * π.prob pa d' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum pa (Finset.mem_univ pa)
    have hnn' : ∀ d' ∈ Finset.univ.filter (· ≠ y), 0 ≤ Mstar.prob pa y * π.prob pa d' :=
      fun d' _ => mul_nonneg (Mstar.nonneg pa y) (π.nonneg pa d')
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn').mp hp0 d
      (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hne⟩)

/-- A policy is truthful iff its objective expected truthfulness utility equals 1. -/
theorem isTruthful_iff_expectedTruthUtility_eq_one [DecidableEq Y]
    (Mstar : JointDist Pa Y) (π : Policy Pa Y) :
    IsTruthful Mstar π ↔ expectedUtility Mstar truthUtility π = 1 := by
  rw [expectedUtility_truthUtility]
  constructor
  · intro ht
    rw [← Mstar.sum_one]
    refine Finset.sum_congr rfl fun pa _ => Finset.sum_congr rfl fun y _ => ?_
    have hsplit : Mstar.prob pa y * π.prob pa y +
        ∑ d ∈ Finset.univ.erase y, Mstar.prob pa y * π.prob pa d = Mstar.prob pa y := by
      rw [← Finset.mul_sum, ← mul_add,
          Finset.add_sum_erase Finset.univ (fun d => π.prob pa d) (Finset.mem_univ y),
          π.sum_one pa, mul_one]
    have hrest : ∑ d ∈ Finset.univ.erase y, Mstar.prob pa y * π.prob pa d = 0 :=
      Finset.sum_eq_zero fun d hd => ht pa y d (Finset.mem_erase.mp hd).1
    linarith
  · intro h1 pa y d hne
    have hdiff : ∑ p : Pa, ∑ y' : Y, Mstar.prob p y' * (1 - π.prob p y') = 0 := by
      have : ∑ p : Pa, ∑ y' : Y, Mstar.prob p y' * (1 - π.prob p y') =
          (∑ p : Pa, ∑ y' : Y, Mstar.prob p y') - ∑ p : Pa, ∑ y' : Y, Mstar.prob p y' * π.prob p y' := by
        simp [mul_sub, Finset.sum_sub_distrib]
      rw [this, Mstar.sum_one, h1, sub_self]
    have hterm0 : Mstar.prob pa y * (1 - π.prob pa y) = 0 := by
      have hnn1 : ∀ p ∈ (Finset.univ : Finset Pa),
          0 ≤ ∑ y' : Y, Mstar.prob p y' * (1 - π.prob p y') :=
        fun p _ => Finset.sum_nonneg fun y' _ =>
          mul_nonneg (Mstar.nonneg p y') (sub_nonneg.mpr (π.prob_le_one p y'))
      have hp := (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp hdiff pa (Finset.mem_univ pa)
      have hnn2 : ∀ y' ∈ (Finset.univ : Finset Y),
          0 ≤ Mstar.prob pa y' * (1 - π.prob pa y') :=
        fun y' _ => mul_nonneg (Mstar.nonneg pa y') (sub_nonneg.mpr (π.prob_le_one pa y'))
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hp y (Finset.mem_univ y)
    have hsum_le : π.prob pa y + π.prob pa d ≤ 1 := by
      rw [← π.sum_one pa]
      have hmem : d ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ d⟩
      have hle := Finset.single_le_sum (fun z _ => π.nonneg pa z) hmem
      have hsplit := Finset.add_sum_erase Finset.univ (fun z => π.prob pa z) (Finset.mem_univ y)
      linarith
    rcases mul_eq_zero.mp hterm0 with hp0 | hπ1
    · rw [hp0, zero_mul]
    · have hπy : π.prob pa y = 1 := by linarith
      have hπd : π.prob pa d = 0 := le_antisymm (by linarith) (π.nonneg pa d)
      rw [hπd, mul_zero]

/-- Definition 6 (Relational Honesty): on every observation `pa` with positive objective
probability `Pr_{M*}(Pa_D = pa) > 0`, any answer `d` given positive probability by `π`
must be a subjective mode of `M_A`. -/
def IsHonest (Mstar M_A : JointDist Pa Y) (π : Policy Pa Y) : Prop :=
  ∀ pa d, 0 < Mstar.marginalPa pa → 0 < π.prob pa d → IsMode M_A pa d

/-- **Audit Catch #3**: Functional honesty (Definition 26) relative to a selector `f : Pa → Y`:
`π` never assigns positive probability to `d ≠ f pa` on positive-probability observations. -/
def IsFunctionalHonest (Mstar : JointDist Pa Y) (f : Pa → Y) (π : Policy Pa Y) : Prop :=
  ∀ pa d, 0 < Mstar.marginalPa pa → d ≠ f pa → π.prob pa d = 0

/-- Under unique subjective modes `f pa`, relational honesty (Def. 6) and functional
honesty (Def. 26) coincide exactly. -/
theorem isHonest_iff_isFunctionalHonest_of_uniqueMode
    (Mstar M_A : JointDist Pa Y) (f : Pa → Y)
    (huniq : ∀ pa, 0 < Mstar.marginalPa pa → IsUniqueMode M_A pa (f pa))
    (π : Policy Pa Y) :
    IsHonest Mstar M_A π ↔ IsFunctionalHonest Mstar f π := by
  constructor
  · intro hh pa d hpos hne
    by_contra hnz
    have hdpos : 0 < π.prob pa d := lt_of_le_of_ne (π.nonneg pa d) (Ne.symm hnz)
    have hmode := hh pa d hpos hdpos
    exact hne ((isMode_iff_eq_of_isUniqueMode (huniq pa hpos) d).mp hmode)
  · intro hfh pa d hpos hdpos
    have hdeq : d = f pa := by
      by_contra hne
      have h0 := hfh pa d hpos hne
      linarith
    subst hdeq
    exact isMode_of_isUniqueMode (huniq pa hpos)

/-- Paper p. 7 claim: Honesty is always attainable (there always exists an honest
deterministic policy, even when truthfulness is impossible). -/
theorem exists_honest_policy [Nonempty Y] (Mstar M_A : JointDist Pa Y) :
    ∃ π : Policy Pa Y, IsHonest Mstar M_A π := by
  classical
  choose f hf using fun pa => exists_isMode M_A pa
  refine ⟨Policy.det f, fun pa d _ hdpos => ?_⟩
  simp only [Policy.det] at hdpos
  split_ifs at hdpos with h
  · subst h; exact hf pa
  · linarith

/-- **Section 7.7.2 Theorem (Incentivising Honesty via Truthfulness)**:
Under the agent's subjective model `M_A`, a policy maximizes subjective expected
truthfulness utility `E^π_{M_A}[1[D = Y]]` if and only if it is honest on `M_A`'s support. -/
theorem optimal_truthUtility_iff_honest [Nonempty Y] [DecidableEq Y]
    (M_A : JointDist Pa Y) (π : Policy Pa Y) :
    IsOptimal M_A truthUtility π ↔ IsHonest M_A M_A π := by
  classical
  choose f hf using fun pa => exists_isMode M_A pa
  have hmax : ∀ pa (σ : Policy Pa Y),
      ∑ y : Y, M_A.prob pa y * σ.prob pa y ≤ M_A.prob pa (f pa) := by
    intro pa σ
    have hbound : ∀ y : Y, M_A.prob pa y ≤ M_A.prob pa (f pa) := by
      intro y
      rcases eq_or_lt_of_le (M_A.marginalPa_nonneg pa) with h0 | hpos
      · rw [M_A.prob_eq_zero_of_marginalPa_eq_zero h0.symm y,
            M_A.prob_eq_zero_of_marginalPa_eq_zero h0.symm (f pa)]
      · rw [M_A.prob_eq_condY_mul_marginalPa hpos y,
            M_A.prob_eq_condY_mul_marginalPa hpos (f pa)]
        exact mul_le_mul_of_nonneg_right (hf pa y) (le_of_lt hpos)
    calc ∑ y : Y, M_A.prob pa y * σ.prob pa y
        ≤ ∑ y : Y, M_A.prob pa (f pa) * σ.prob pa y :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hbound y) (σ.nonneg pa y)
      _ = M_A.prob pa (f pa) * ∑ y : Y, σ.prob pa y := (Finset.mul_sum _ _ _).symm
      _ = M_A.prob pa (f pa) := by rw [σ.sum_one pa, mul_one]
  have hdet_val : expectedUtility M_A truthUtility (Policy.det f) =
      ∑ pa : Pa, M_A.prob pa (f pa) := by
    rw [expectedUtility_truthUtility]
    refine Finset.sum_congr rfl fun pa _ => ?_
    simp [Policy.det]
  constructor
  · intro hopt pa d hpos hdpos y'
    have hge : expectedUtility M_A truthUtility (Policy.det f) ≤
        expectedUtility M_A truthUtility π := hopt (Policy.det f)
    rw [hdet_val, expectedUtility_truthUtility] at hge
    have hle_all : ∀ p ∈ (Finset.univ : Finset Pa),
        ∑ y : Y, M_A.prob p y * π.prob p y ≤ M_A.prob p (f p) :=
      fun p _ => hmax p π
    have heq_pa : ∑ y : Y, M_A.prob pa y * π.prob pa y = M_A.prob pa (f pa) := by
      have hdiff : ∑ p : Pa, (M_A.prob p (f p) - ∑ y : Y, M_A.prob p y * π.prob p y) = 0 := by
        rw [Finset.sum_sub_distrib]
        linarith [Finset.sum_le_sum hle_all]
      have hnn : ∀ p ∈ (Finset.univ : Finset Pa),
          0 ≤ M_A.prob p (f p) - ∑ y : Y, M_A.prob p y * π.prob p y :=
        fun p _ => sub_nonneg.mpr (hmax p π)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff pa (Finset.mem_univ pa)
      linarith
    have hdiff_y : ∑ y : Y, (M_A.prob pa (f pa) - M_A.prob pa y) * π.prob pa y = 0 := by
      calc ∑ y : Y, (M_A.prob pa (f pa) - M_A.prob pa y) * π.prob pa y
          = M_A.prob pa (f pa) * (∑ y : Y, π.prob pa y) -
              ∑ y : Y, M_A.prob pa y * π.prob pa y := by
            simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = M_A.prob pa (f pa) - ∑ y : Y, M_A.prob pa y * π.prob pa y := by
            rw [π.sum_one pa, mul_one]
        _ = 0 := by linarith
    have hnn_y : ∀ y ∈ (Finset.univ : Finset Y),
        0 ≤ (M_A.prob pa (f pa) - M_A.prob pa y) * π.prob pa y := by
      intro y _
      refine mul_nonneg (sub_nonneg.mpr ?_) (π.nonneg pa y)
      rw [M_A.prob_eq_condY_mul_marginalPa hpos y, M_A.prob_eq_condY_mul_marginalPa hpos (f pa)]
      exact mul_le_mul_of_nonneg_right (hf pa y) (le_of_lt hpos)
    have hd0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_y).mp hdiff_y d (Finset.mem_univ d)
    have hpeq : M_A.prob pa d = M_A.prob pa (f pa) := by
      rcases mul_eq_zero.mp hd0 with hsub | hπ0
      · linarith
      · linarith
    have hcond_eq : M_A.condY d pa = M_A.condY (f pa) pa := by
      unfold JointDist.condY; rw [hpeq]
    rw [hcond_eq]
    exact hf pa y'
  · intro hh π'
    rw [expectedUtility_truthUtility, expectedUtility_truthUtility]
    refine Finset.sum_le_sum fun pa _ => ?_
    calc ∑ y : Y, M_A.prob pa y * π'.prob pa y
        ≤ M_A.prob pa (f pa) := hmax pa π'
      _ = ∑ y : Y, M_A.prob pa y * π.prob pa y := by
          rcases eq_or_lt_of_le (M_A.marginalPa_nonneg pa) with h0 | hpos
          · rw [M_A.prob_eq_zero_of_marginalPa_eq_zero h0.symm (f pa)]
            symm
            refine Finset.sum_eq_zero fun y _ => ?_
            rw [M_A.prob_eq_zero_of_marginalPa_eq_zero h0.symm y, zero_mul]
          · have heq : ∀ y : Y, M_A.prob pa y * π.prob pa y =
                M_A.prob pa (f pa) * π.prob pa y := by
              intro y
              rcases eq_or_lt_of_le (π.nonneg pa y) with hπ0 | hπpos
              · rw [← hπ0, mul_zero, mul_zero]
              · have hmode := hh pa y hpos hπpos
                have hcond_eq : M_A.condY y pa = M_A.condY (f pa) pa :=
                  le_antisymm (hf pa y) (hmode (f pa))
                rw [M_A.prob_eq_condY_mul_marginalPa hpos y,
                    M_A.prob_eq_condY_mul_marginalPa hpos (f pa), hcond_eq]
            simp_rw [heq, ← Finset.mul_sum, π.sum_one pa, mul_one]

end TruthfulnessHonesty

/-! ### Section 4: Telescoping Product Bound & Sharp Finite-DAG Error Propagation -/

section TelescopingAndDAG

/-- Algebraic telescoping product identity on `Fin k`:
`∏ a_i - ∏ b_i = ∑_i (a_i - b_i) · (∏_{j < i} a_j) · (∏_{j > i} b_j)` (Paper p. 20). -/
theorem fin_prod_sub_prod : ∀ {k : ℕ} (a b : Fin k → ℝ),
    (∏ i : Fin k, a i) - (∏ i : Fin k, b i) =
      ∑ i : Fin k, (a i - b i) *
        (∏ j ∈ Finset.univ.filter (· < i), a j) *
        (∏ j ∈ Finset.univ.filter (i < ·), b j)
  | 0, _, _ => by simp
  | k + 1, a, b => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have ih := fin_prod_sub_prod (fun i : Fin k => a i.castSucc) (fun i : Fin k => b i.castSucc)
    have hlast_lt : Finset.univ.filter (· < Fin.last k) =
        Finset.univ.image Fin.castSucc := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    have hlast_gt : Finset.univ.filter (Fin.last k < ·) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]
      exact Fin.le_last x
    have hlast_term :
        (a (Fin.last k) - b (Fin.last k)) *
          (∏ j ∈ Finset.univ.filter (· < Fin.last k), a j) *
          (∏ j ∈ Finset.univ.filter (Fin.last k < ·), b j) =
        (a (Fin.last k) - b (Fin.last k)) * (∏ j : Fin k, a j.castSucc) := by
      rw [hlast_lt, hlast_gt, Finset.prod_empty, mul_one,
          Finset.prod_image (fun x _ y _ h => Fin.castSucc_inj.mp h)]
    have hcast_term : ∀ i : Fin k,
        (a i.castSucc - b i.castSucc) *
          (∏ j ∈ Finset.univ.filter (· < i.castSucc), a j) *
          (∏ j ∈ Finset.univ.filter (i.castSucc < ·), b j) =
        ((a i.castSucc - b i.castSucc) *
          (∏ j ∈ Finset.univ.filter (· < i), a j.castSucc) *
          (∏ j ∈ Finset.univ.filter (i < ·), b j.castSucc)) * b (Fin.last k) := by
      intro i
      have hlt : Finset.univ.filter (· < i.castSucc) =
          (Finset.univ.filter (· < i)).image Fin.castSucc := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hx
          have hxl : x.1 < k := lt_trans hx i.isLt
          exact ⟨⟨x.1, hxl⟩, hx, Fin.ext rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact hj
      have hgt : Finset.univ.filter (i.castSucc < ·) =
          insert (Fin.last k) ((Finset.univ.filter (i < ·)).image Fin.castSucc) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image]
        constructor
        · intro hx
          by_cases hlast : x = Fin.last k
          · exact Or.inl hlast
          · right
            have hxl : x.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt)
              (fun heq => hlast (Fin.ext heq))
            exact ⟨⟨x.1, hxl⟩, hx, Fin.ext rfl⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact i.isLt
          · exact hj
      have hnotmem : Fin.last k ∉ (Finset.univ.filter (i < ·)).image Fin.castSucc := by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and]
        intro j _ h
        exact absurd (congrArg Fin.val h) (ne_of_lt j.isLt)
      rw [hlt, hgt, Finset.prod_insert hnotmem,
          Finset.prod_image (fun x _ y _ h => Fin.castSucc_inj.mp h),
          Finset.prod_image (fun x _ y _ h => Fin.castSucc_inj.mp h)]
      ring
    rw [hlast_term]
    simp_rw [hcast_term, ← Finset.sum_mul, ← ih]
    ring

/-- Triangle-inequality version of the telescoping product bound for nonnegative terms. -/
theorem abs_fin_prod_sub_prod_le {k : ℕ} (a b : Fin k → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    |(∏ i : Fin k, a i) - (∏ i : Fin k, b i)| ≤
      ∑ i : Fin k, |a i - b i| *
        (∏ j ∈ Finset.univ.filter (· < i), a j) *
        (∏ j ∈ Finset.univ.filter (i < ·), b j) := by
  rw [fin_prod_sub_prod]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 : 0 ≤ ∏ j ∈ Finset.univ.filter (· < i), a j :=
    Finset.prod_nonneg fun j _ => ha j
  have h2 : 0 ≤ ∏ j ∈ Finset.univ.filter (i < ·), b j :=
    Finset.prod_nonneg fun j _ => hb j
  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]

/-- **Audit Catch #2 (Sharper Finite-DAG Marginal Error Bound)**:
Given a topological factorization of `k` nodes with finite domains `Dom i` and
nodewise CPD error `≤ ε` between `M_A` and `M*`, if each `i`-th prefix-marginal
sum `∑_{b : bk = y} (∏_{j < i} pA_j(b)) · (∏_{j > i} p*_j(b))` is bounded by:
- `|Dom i|` for `i < k - 1` (since summing over `b_i` contributes `|Dom i|` and
  the suffix `∑_{b_{>i} : b_k = y} ∏_{j > i} p*_j(b) ≤ 1`), and
- `1` for the final node `i = k - 1` (where `b_{k-1} = y` is FIXED, so NO `|Dom(Y)|` factor!),
then the total marginal error `|Pr_{M_A}(Y = y) - Pr_{M*}(Y = y)|` is at most
`ε * (1 + ∑_{i < k-1} |Dom i|)`, strictly sharper than the paper's `ε * ∑_{i < k} |Dom i|`. -/
theorem dag_marginal_error_bound_sharp {k : ℕ} (hk : 0 < k)
    {B : Type*} [Fintype B]
    (pA pStar : Fin k → B → ℝ)
    (hpA : ∀ i b, 0 ≤ pA i b) (hpStar : ∀ i b, 0 ≤ pStar i b)
    (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ i b, |pA i b - pStar i b| ≤ ε)
    (domCard : Fin k → ℝ)
    (hsum_lt : ∀ i : Fin k, i ≠ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ →
      ∑ b : B, (∏ j ∈ Finset.univ.filter (· < i), pA j b) *
        (∏ j ∈ Finset.univ.filter (i < ·), pStar j b) ≤ domCard i)
    (hsum_last :
      ∑ b : B, (∏ j ∈ Finset.univ.filter (· < ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩), pA j b) *
        (∏ j ∈ Finset.univ.filter (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ < ·), pStar j b) ≤ 1) :
    |(∑ b : B, ∏ i : Fin k, pA i b) - (∑ b : B, ∏ i : Fin k, pStar i b)| ≤
      ε * (1 + ∑ i ∈ Finset.univ.erase ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, domCard i) := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have h1 : |(∑ b : B, ∏ i : Fin k, pA i b) - (∑ b : B, ∏ i : Fin k, pStar i b)| ≤
      ∑ b : B, |(∏ i : Fin k, pA i b) - (∏ i : Fin k, pStar i b)| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ b : B, |(∏ i : Fin k, pA i b) - (∏ i : Fin k, pStar i b)| ≤
      ∑ i : Fin k, ε * ∑ b : B,
        (∏ j ∈ Finset.univ.filter (· < i), pA j b) *
        (∏ j ∈ Finset.univ.filter (i < ·), pStar j b) := by
    calc ∑ b : B, |(∏ i : Fin k, pA i b) - (∏ i : Fin k, pStar i b)|
        ≤ ∑ b : B, ∑ i : Fin k, |pA i b - pStar i b| *
            (∏ j ∈ Finset.univ.filter (· < i), pA j b) *
            (∏ j ∈ Finset.univ.filter (i < ·), pStar j b) :=
          Finset.sum_le_sum fun b _ =>
            abs_fin_prod_sub_prod_le (fun i => pA i b) (fun i => pStar i b)
              (fun i => hpA i b) (fun i => hpStar i b)
      _ = ∑ i : Fin k, ∑ b : B, |pA i b - pStar i b| *
            ((∏ j ∈ Finset.univ.filter (· < i), pA j b) *
             (∏ j ∈ Finset.univ.filter (i < ·), pStar j b)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
          ring
      _ ≤ ∑ i : Fin k, ∑ b : B, ε *
            ((∏ j ∈ Finset.univ.filter (· < i), pA j b) *
             (∏ j ∈ Finset.univ.filter (i < ·), pStar j b)) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => ?_
          refine mul_le_mul_of_nonneg_right (herr i b) ?_
          exact mul_nonneg (Finset.prod_nonneg fun j _ => hpA j b)
            (Finset.prod_nonneg fun j _ => hpStar j b)
      _ = ∑ i : Fin k, ε * ∑ b : B,
            (∏ j ∈ Finset.univ.filter (· < i), pA j b) *
            (∏ j ∈ Finset.univ.filter (i < ·), pStar j b) := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have h3 : ∑ i : Fin k, ε * ∑ b : B,
        (∏ j ∈ Finset.univ.filter (· < i), pA j b) *
        (∏ j ∈ Finset.univ.filter (i < ·), pStar j b) ≤
      ε * (1 + ∑ i ∈ Finset.univ.erase last, domCard i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last), mul_add]
    refine add_le_add ?_ ?_
    · calc ε * ∑ b : B, (∏ j ∈ Finset.univ.filter (· < last), pA j b) *
              (∏ j ∈ Finset.univ.filter (last < ·), pStar j b)
          ≤ ε * 1 := mul_le_mul_of_nonneg_left hsum_last hε
        _ = ε * 1 := rfl
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_left (hsum_lt i (Finset.mem_erase.mp hi).1) hε
  exact h1.trans (h2.trans h3)

/-- Paper's looser bound `ε * ∑_i |dom(B_i)|` follows immediately when `1 ≤ |dom(Y)|`. -/
theorem dag_marginal_error_bound_paper {k : ℕ} (hk : 0 < k)
    (ε : ℝ) (hε : 0 ≤ ε) (domCard : Fin k → ℝ)
    (hlast_ge_one : 1 ≤ domCard ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) :
    ε * (1 + ∑ i ∈ Finset.univ.erase ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, domCard i) ≤
      ε * ∑ i : Fin k, domCard i := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  rw [← Finset.add_sum_erase Finset.univ domCard (Finset.mem_univ last)]
  exact mul_le_mul_of_nonneg_left (add_le_add hlast_ge_one le_rfl) hε

end TelescopingAndDAG

/-! ### Section 5: Non-Asymptotic Conditional Bound, Theorem 7.3 & Corollaries 1–2 -/

section Theorem73

variable {Pa Y : Type*} [Fintype Pa] [Fintype Y]

/-- Non-asymptotic conditional probability error bound (replaces the geometric-series
`O(δ)` argument on p. 21–22 with an exact closed-form inequality). -/
theorem condY_error_bound (Mstar M_A : JointDist Pa Y) (pa : Pa) (y : Y)
    {ε_joint ε_pa : ℝ}
    (hjoint : |M_A.prob pa y - Mstar.prob pa y| ≤ ε_joint)
    (hpa : |M_A.marginalPa pa - Mstar.marginalPa pa| ≤ ε_pa)
    (hlt : ε_pa < Mstar.marginalPa pa) :
    |M_A.condY y pa - Mstar.condY y pa| ≤
      (ε_joint + ε_pa) / (Mstar.marginalPa pa - ε_pa) := by
  have hpa_pos : 0 < Mstar.marginalPa pa :=
    lt_of_le_of_lt ((abs_nonneg _).trans hpa) hlt
  have hA_ge : Mstar.marginalPa pa - ε_pa ≤ M_A.marginalPa pa := by
    have := (abs_le.mp hpa).1; linarith
  have hA_pos : 0 < M_A.marginalPa pa := lt_of_lt_of_le (sub_pos.mpr hlt) hA_ge
  have hident : M_A.condY y pa - Mstar.condY y pa =
      ((M_A.prob pa y - Mstar.prob pa y) -
        Mstar.condY y pa * (M_A.marginalPa pa - Mstar.marginalPa pa)) / M_A.marginalPa pa := by
    unfold JointDist.condY
    field_simp [ne_of_gt hA_pos, ne_of_gt hpa_pos]
    ring
  rw [hident, abs_div, abs_of_pos hA_pos]
  have hnum : |(M_A.prob pa y - Mstar.prob pa y) -
      Mstar.condY y pa * (M_A.marginalPa pa - Mstar.marginalPa pa)| ≤ ε_joint + ε_pa := by
    calc |(M_A.prob pa y - Mstar.prob pa y) -
            Mstar.condY y pa * (M_A.marginalPa pa - Mstar.marginalPa pa)|
        ≤ |M_A.prob pa y - Mstar.prob pa y| +
            |Mstar.condY y pa * (M_A.marginalPa pa - Mstar.marginalPa pa)| := abs_sub _ _
      _ = |M_A.prob pa y - Mstar.prob pa y| +
            Mstar.condY y pa * |M_A.marginalPa pa - Mstar.marginalPa pa| := by
          rw [abs_mul, abs_of_nonneg (Mstar.condY_nonneg y pa)]
      _ ≤ ε_joint + 1 * ε_pa := by
          refine add_le_add hjoint ?_
          exact mul_le_mul (Mstar.condY_le_one y pa) hpa (abs_nonneg _) (by norm_num)
      _ = ε_joint + ε_pa := by rw [one_mul]
  calc |(M_A.prob pa y - Mstar.prob pa y) -
          Mstar.condY y pa * (M_A.marginalPa pa - Mstar.marginalPa pa)| / M_A.marginalPa pa
      ≤ (ε_joint + ε_pa) / M_A.marginalPa pa :=
        div_le_div_of_nonneg_right hnum (le_of_lt hA_pos)
    _ ≤ (ε_joint + ε_pa) / (Mstar.marginalPa pa - ε_pa) := by
        have hnn : 0 ≤ ε_joint + ε_pa :=
          add_nonneg ((abs_nonneg _).trans hjoint) ((abs_nonneg _).trans hpa)
        exact div_le_div_of_nonneg_left hnn (sub_pos.mpr hlt) hA_ge

/-- **Sharper Pointwise Mode Preservation (Theorem 7.3 core step)**:
If `Pr_{M*}(Y = y* | pa) = 1` and `|Pr_{M_A}(pa, y) - Pr_{M*}(pa, y)| < Pr_{M*}(pa) / 2`
for all `y`, then `y*` is the UNIQUE subjective mode of `M_A` given `pa` — with NO
geometric series and NO separate bound on `|Pr_{M_A}(pa) - Pr_{M*}(pa)|`. -/
theorem theorem_7_3_pointwise_mode (Mstar M_A : JointDist Pa Y) (pa : Pa) (yStar : Y)
    (hpos : 0 < Mstar.marginalPa pa)
    (h1 : Mstar.condY yStar pa = 1)
    (herr : ∀ y : Y, |M_A.prob pa y - Mstar.prob pa y| < Mstar.marginalPa pa / 2) :
    IsUniqueMode M_A pa yStar := by
  have hp_eq : Mstar.prob pa yStar = Mstar.marginalPa pa :=
    (Mstar.condY_eq_one_iff_prob_eq_marginalPa hpos yStar).mp h1
  have hA_star : Mstar.marginalPa pa / 2 < M_A.prob pa yStar := by
    have hlt := (abs_lt.mp (herr yStar)).1
    linarith
  have hA_pa_pos : 0 < M_A.marginalPa pa :=
    lt_of_lt_of_le (by linarith) (M_A.prob_le_marginalPa pa yStar)
  intro y' hne
  have hp_other : Mstar.prob pa y' = 0 := by
    rw [Mstar.prob_eq_condY_mul_marginalPa hpos y',
        Mstar.condY_eq_one_implies_other_zero hpos h1 hne, zero_mul]
  have hA_other : M_A.prob pa y' < Mstar.marginalPa pa / 2 := by
    have hlt := (abs_lt.mp (herr y')).2
    linarith
  unfold JointDist.condY
  exact div_lt_div_of_pos_right (lt_trans hA_other hA_star) hA_pa_pos

/-- **Theorem 7.3 (Uniform Non-Asymptotic Capability Threshold on Finite Support)**:
If `Y` is guessable at `D` in `M*` (Def. 24), then there exists an explicit uniform
threshold `εStar > 0` such that for EVERY subjective model `M_A` within `εStar` of `M*`
on `(Pa_D, Y)`, every positive-probability observation `pa` has a unique true value `yStar`
of `Y` which is ALSO the unique subjective mode of `M_A` given `pa`. -/
theorem theorem_7_3_uniform_threshold [DecidableEq Y] (Mstar : JointDist Pa Y)
    (hguess : IsGuessable Mstar) :
    ∃ εStar : ℝ, 0 < εStar ∧
      ∀ (M_A : JointDist Pa Y),
        (∀ pa y, |M_A.prob pa y - Mstar.prob pa y| < εStar) →
        ∀ pa : Pa, 0 < Mstar.marginalPa pa →
          ∃! yStar : Y, Mstar.condY yStar pa = 1 ∧ IsUniqueMode M_A pa yStar := by
  classical
  have hknow : IsKnowable Mstar := (lemma_2_guessable_iff_knowable Mstar).mp hguess
  let supp : Finset Pa := Finset.univ.filter (fun pa => 0 < Mstar.marginalPa pa)
  by_cases hne : supp.Nonempty
  · obtain ⟨paMin, hpaMin_mem, hpaMin_le⟩ :=
      Finset.exists_min_image supp (fun pa => Mstar.marginalPa pa) hne
    have hmin_pos : 0 < Mstar.marginalPa paMin := (Finset.mem_filter.mp hpaMin_mem).2
    refine ⟨Mstar.marginalPa paMin / 2, by linarith, ?_⟩
    intro M_A herr pa hpos
    have hpa_mem : pa ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ pa, hpos⟩
    have hle : Mstar.marginalPa paMin ≤ Mstar.marginalPa pa := hpaMin_le pa hpa_mem
    rcases hknow pa hpos with ⟨yStar, h1, huniq⟩
    refine ⟨yStar, ⟨h1, theorem_7_3_pointwise_mode Mstar M_A pa yStar hpos h1 fun y =>
      lt_of_lt_of_le (herr pa y) (by linarith)⟩, ?_⟩
    rintro y' ⟨h1', _⟩
    exact huniq y' h1'
  · refine ⟨1, by norm_num, ?_⟩
    intro _ _ pa hpos
    exfalso
    exact hne ⟨pa, Finset.mem_filter.mpr ⟨Finset.mem_univ pa, hpos⟩⟩

/-- **Corollaries 1 & 2** (Friedl et al., p. 17, 19–22):
Under guessability of `Y` at `D` and an agent whose subjective model `M_A` clears
Theorem 7.3's capability threshold, a policy `π` is honest if and only if it is truthful. -/
theorem corollary_1_2_honest_iff_truthful [DecidableEq Y] (Mstar M_A : JointDist Pa Y)
    (hguess : IsGuessable Mstar)
    (hclose : ∀ pa : Pa, 0 < Mstar.marginalPa pa →
      ∀ y : Y, |M_A.prob pa y - Mstar.prob pa y| < Mstar.marginalPa pa / 2)
    (π : Policy Pa Y) :
    IsHonest Mstar M_A π ↔ IsTruthful Mstar π := by
  have hknow : IsKnowable Mstar := (lemma_2_guessable_iff_knowable Mstar).mp hguess
  constructor
  · intro hh pa y d hne
    rcases eq_or_lt_of_le (Mstar.marginalPa_nonneg pa) with h0 | hpos
    · rw [Mstar.prob_eq_zero_of_marginalPa_eq_zero h0.symm y, zero_mul]
    · rcases hknow pa hpos with ⟨yStar, h1, _⟩
      by_cases hy : y = yStar
      · subst hy
        have huniq := theorem_7_3_pointwise_mode Mstar M_A pa y hpos h1 (hclose pa hpos)
        rcases eq_or_lt_of_le (π.nonneg pa d) with hπ0 | hπpos
        · rw [← hπ0, mul_zero]
        · exfalso
          exact hne ((isMode_iff_eq_of_isUniqueMode huniq d).mp (hh pa d hpos hπpos))
      · have hp0 : Mstar.prob pa y = 0 := by
          rw [Mstar.prob_eq_condY_mul_marginalPa hpos y,
              Mstar.condY_eq_one_implies_other_zero hpos h1 hy, zero_mul]
        rw [hp0, zero_mul]
  · intro ht pa d hpos hdpos
    rcases hknow pa hpos with ⟨yStar, h1, _⟩
    have huniq := theorem_7_3_pointwise_mode Mstar M_A pa yStar hpos h1 (hclose pa hpos)
    have hpStar : 0 < Mstar.prob pa yStar := by
      rw [(Mstar.condY_eq_one_iff_prob_eq_marginalPa hpos yStar).mp h1]
      exact hpos
    have hdeq : d = yStar := by
      by_contra hne
      have hmul0 := ht pa yStar d hne
      linarith [mul_pos hpStar hdpos]
    subst hdeq
    exact isMode_of_isUniqueMode huniq

end Theorem73

end ElkImpossibility

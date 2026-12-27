/-
Identification in two-index weighted quantile sum regression.
Formal statements and proofs of Proposition 1, Lemma 1, Lemma 2 and Theorem 1.
Checked with Lean 4.33.0 and Mathlib v4.33.0.

Notation            paper                         here
  coefficients      beta                          β : J → ℝ
  partial effects   psi⁺(beta), psi⁻(beta)        psiPos β, psiNeg β
  index effects     pi⁺, pi⁻                      p, m
  weights           w⁺, w⁻ in the simplex         wp, wm with IsWeight
  shift             s                             ∑ j, shared p m wp wm j
  deviance          D_n(beta, theta)              D β θ, any function with the stated properties
  sums over S       beta_S, sigma_S(V)            ssum S β, sd S V
  critical value    c_a(V), z_a                   crit a V, zq a
  interval          [L, U]                        [lower α b V, upper α b V]
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace.Real

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

noncomputable section

namespace WQS2i

variable {J : Type*} [Fintype J]

/-- Positive partial effect. -/
def psiPos (β : J → ℝ) : ℝ := ∑ j, max (β j) 0

/-- Negative partial effect. -/
def psiNeg (β : J → ℝ) : ℝ := ∑ j, min (β j) 0

theorem psiPos_nonneg (β : J → ℝ) : 0 ≤ psiPos β :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem psiNeg_nonpos (β : J → ℝ) : psiNeg β ≤ 0 :=
  sum_nonpos fun _ _ => min_le_right _ _

theorem psi_net (β : J → ℝ) : psiPos β + psiNeg β = ∑ j, β j := by
  unfold psiPos psiNeg
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [max_add_min, add_zero]

theorem psi_abs (β : J → ℝ) : psiPos β - psiNeg β = ∑ j, |β j| := by
  unfold psiPos psiNeg
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases le_total 0 (β j) with h | h
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg h, sub_zero]
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos h, zero_sub]

theorem psiNeg_eq (β : J → ℝ) : psiNeg β = -psiPos (-β) := by
  unfold psiPos psiNeg
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases le_total 0 (β j) with h | h
  · rw [min_eq_right h, max_eq_right (by simpa using h), neg_zero]
  · rw [min_eq_left h, max_eq_left (by simpa using h)]; simp

/-- A vector in the unit simplex. -/
structure IsWeight (w : J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ w j
  sum_one : ∑ j, w j = 1

/-- The coefficients on the scores implied by index effects `p`, `m` and weights `wp`, `wm`. -/
def coef (p m : ℝ) (wp wm : J → ℝ) : J → ℝ := fun j => p * wp j + m * wm j

/-! ### Proposition 1, algebraic part -/

/-- The part of exposure `j` that enters both indices. -/
def shared (p m : ℝ) (wp wm : J → ℝ) (j : J) : ℝ := min (p * wp j) (-(m * wm j))

theorem shared_nonneg {p m : ℝ} {wp wm : J → ℝ} (hp : 0 ≤ p) (hm : m ≤ 0)
    (hwp : IsWeight wp) (hwm : IsWeight wm) (j : J) : 0 ≤ shared p m wp wm j :=
  le_min (mul_nonneg hp (hwp.nonneg j))
    (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hm (hwm.nonneg j)))

/-- Proposition 1, first direction: index effects are the partial effects shifted by the shared part. -/
theorem index_eq_partial_add_shared {p m : ℝ} {wp wm : J → ℝ}
    (hwp : IsWeight wp) (hwm : IsWeight wm) :
    p = psiPos (coef p m wp wm) + ∑ j, shared p m wp wm j ∧
      m = psiNeg (coef p m wp wm) - ∑ j, shared p m wp wm j := by
  have key : ∀ a c : ℝ, max (a + c) 0 + min a (-c) = a ∧ min (a + c) 0 - min a (-c) = c := by
    intro a c
    rcases le_total 0 (a + c) with h | h
    · rw [max_eq_left h, min_eq_right h, min_eq_right (by linarith : -c ≤ a)]
      constructor <;> ring
    · rw [max_eq_right h, min_eq_left h, min_eq_left (by linarith : a ≤ -c)]
      constructor <;> ring
  constructor
  · calc p = ∑ j, p * wp j := by rw [← mul_sum, hwp.sum_one, mul_one]
      _ = ∑ j, (max (coef p m wp wm j) 0 + shared p m wp wm j) :=
          sum_congr rfl fun j _ => ((key (p * wp j) (m * wm j)).1).symm
      _ = _ := sum_add_distrib
  · calc m = ∑ j, m * wm j := by rw [← mul_sum, hwm.sum_one, mul_one]
      _ = ∑ j, (min (coef p m wp wm j) 0 - shared p m wp wm j) :=
          sum_congr rfl fun j _ => ((key (p * wp j) (m * wm j)).2).symm
      _ = _ := sum_sub_distrib ..

theorem exists_isWeight [Nonempty J] : ∃ w : J → ℝ, IsWeight w := by
  classical
  obtain ⟨i⟩ := ‹Nonempty J›
  exact ⟨fun j => if j = i then 1 else 0, fun j => by positivity, by simp⟩

/-- A non-negative vector with sum `p` is `p` times a weight vector. -/
theorem exists_weight_of_nonneg [Nonempty J] {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ∃ w, IsWeight w ∧ ∀ j, (∑ k, a k) * w j = a j := by
  rcases (sum_nonneg fun j (_ : j ∈ univ) => ha j).eq_or_lt with h | h
  · obtain ⟨w, hw⟩ := exists_isWeight (J := J)
    refine ⟨w, hw, fun j => ?_⟩
    rw [← h, zero_mul]
    exact ((sum_eq_zero_iff_of_nonneg fun j _ => ha j).1 h.symm j (mem_univ j)).symm
  · refine ⟨fun j => a j / ∑ k, a k, ⟨fun j => div_nonneg (ha j) h.le, ?_⟩, fun j => ?_⟩
    · simp only [div_eq_mul_inv]
      rw [← sum_mul, mul_inv_cancel₀ h.ne']
    · field_simp

/-- Proposition 1, converse: every shift `s ≥ 0` is attained. -/
theorem attain [Nonempty J] (β : J → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ wp wm : J → ℝ, IsWeight wp ∧ IsWeight wm ∧
      coef (psiPos β + s) (psiNeg β - s) wp wm = β := by
  classical
  obtain ⟨i⟩ := id ‹Nonempty J›
  let u : J → ℝ := fun j => if j = i then s else 0
  have hu : ∀ j, 0 ≤ u j := fun j => by dsimp only [u]; split_ifs <;> simp [hs]
  have hus : ∑ j, u j = s := by simp [u]
  obtain ⟨wp, hwp, hp⟩ := exists_weight_of_nonneg (a := fun j => max (β j) 0 + u j)
    fun j => add_nonneg (le_max_right _ _) (hu j)
  obtain ⟨wm, hwm, hm⟩ := exists_weight_of_nonneg (a := fun j => -(min (β j) 0) + u j)
    fun j => add_nonneg (neg_nonneg.2 (min_le_right _ _)) (hu j)
  refine ⟨wp, wm, hwp, hwm, funext fun j => ?_⟩
  have h1 : ∑ k, (max (β k) 0 + u k) = psiPos β + s := by rw [sum_add_distrib, hus]; rfl
  have h2 : ∑ k, (-(min (β k) 0) + u k) = -(psiNeg β - s) := by
    rw [sum_add_distrib, hus, sum_neg_distrib]; unfold psiNeg; ring
  have e1 := hp j
  have e2 := hm j
  rw [h1] at e1
  rw [h2] at e2
  have e3 : max (β j) 0 + min (β j) 0 = β j := by rw [max_add_min, add_zero]
  unfold coef
  linarith

/-- The algebraic core of Proposition 1. -/
theorem index_effects_iff [Nonempty J] (β : J → ℝ) (p m : ℝ) :
    (0 ≤ p ∧ m ≤ 0 ∧ ∃ wp wm, IsWeight wp ∧ IsWeight wm ∧ coef p m wp wm = β) ↔
      ∃ s, 0 ≤ s ∧ p = psiPos β + s ∧ m = psiNeg β - s := by
  constructor
  · rintro ⟨hp, hm, wp, wm, hwp, hwm, rfl⟩
    exact ⟨_, sum_nonneg fun j _ => shared_nonneg hp hm hwp hwm j,
      index_eq_partial_add_shared hwp hwm⟩
  · rintro ⟨s, hs, rfl, rfl⟩
    obtain ⟨wp, wm, h⟩ := attain β hs
    exact ⟨add_nonneg (psiPos_nonneg β) hs, by linarith [psiNeg_nonpos β], wp, wm, h⟩

/-- Proposition 1 (a). -/
theorem net_identified {β : J → ℝ} {p m s : ℝ} (hp : p = psiPos β + s) (hm : m = psiNeg β - s) :
    p + m = ∑ j, β j := by rw [← psi_net β, hp, hm]; ring

/-- Proposition 1 (b). -/
theorem partial_effects_are_bounds {β : J → ℝ} {p m s : ℝ} (hs : 0 ≤ s)
    (hp : p = psiPos β + s) (hm : m = psiNeg β - s) : psiPos β ≤ p ∧ |psiNeg β| ≤ |m| := by
  have := psiNeg_nonpos β
  refine ⟨by linarith, ?_⟩
  rw [abs_of_nonpos this, abs_of_nonpos (by linarith : m ≤ 0)]
  linarith

/-- Proposition 1 (c): the shift is zero iff no exposure enters both indices. -/
theorem shift_zero_iff_no_overlap {p m : ℝ} {wp wm : J → ℝ} (hp : 0 ≤ p) (hm : m ≤ 0)
    (hwp : IsWeight wp) (hwm : IsWeight wm) :
    p = psiPos (coef p m wp wm) ↔ ∀ j, (p * wp j) * (m * wm j) = 0 := by
  have h0 := fun j (_ : j ∈ (univ : Finset J)) => shared_nonneg hp hm hwp hwm j
  have h1 := (index_eq_partial_add_shared (p := p) (m := m) hwp hwm).1
  have h2 : p = psiPos (coef p m wp wm) ↔ ∑ j, shared p m wp wm j = 0 := by
    constructor <;> intro h <;> linarith
  rw [h2, sum_eq_zero_iff_of_nonneg h0]
  refine ⟨fun h j => ?_, fun h j _ => ?_⟩
  · have := h j (mem_univ j)
    unfold shared at this
    rcases min_choice (p * wp j) (-(m * wm j)) with e | e <;> rw [e] at this
    · rw [this, zero_mul]
    · rw [neg_eq_zero.1 this, mul_zero]
  · have a := mul_nonneg hp (hwp.nonneg j)
    have b := mul_nonpos_of_nonpos_of_nonneg hm (hwm.nonneg j)
    unfold shared
    rcases mul_eq_zero.1 (h j) with e | e
    · rw [e]; exact min_eq_left (by linarith)
    · rw [e, neg_zero]; exact min_eq_right a

/-! ### Lemma 1, the penalty -/

/-- Weights behind the free parameters, `w_j = v_j² / ∑ v_k²`. -/
def wt (v : J → ℝ) : J → ℝ := fun j => v j ^ 2 / ∑ k, v k ^ 2

theorem sum_sq_pos {v : J → ℝ} (hv : v ≠ 0) : 0 < ∑ k, v k ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact sum_pos' (fun k _ => sq_nonneg _) ⟨i, mem_univ i, by
    have : v i ≠ 0 := by simpa using hi
    positivity⟩

theorem wt_isWeight {v : J → ℝ} (hv : v ≠ 0) : IsWeight (wt v) :=
  ⟨fun j => div_nonneg (sq_nonneg _) (sum_sq_pos hv).le, by
    simp only [wt, div_eq_mul_inv]
    rw [← sum_mul, mul_inv_cancel₀ (sum_sq_pos hv).ne']⟩

theorem wt_smul {k : ℝ} (hk : k ≠ 0) (v : J → ℝ) : wt (k • v) = wt v := by
  funext j
  have : ∑ i, (k • v) i ^ 2 = k ^ 2 * ∑ i, v i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by simp [mul_pow]
  unfold wt
  rw [this]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hk)

/-- Every weight vector is reached by some `v ≠ 0`. -/
theorem exists_wt_eq {w : J → ℝ} (hw : IsWeight w) : ∃ v : J → ℝ, v ≠ 0 ∧ wt v = w := by
  have h : ∑ k, (√(w k)) ^ 2 = 1 := by
    rw [← hw.sum_one]; exact sum_congr rfl fun k _ => Real.sq_sqrt (hw.nonneg k)
  refine ⟨fun j => √(w j), fun h0 => ?_, funext fun j => ?_⟩
  · have : ∀ k, √(w k) = 0 := fun k => congrFun h0 k
    simp [this] at h
  · simp only [wt]; rw [h, div_one, Real.sq_sqrt (hw.nonneg j)]

section Penalty
variable {N : Type*}

/-- The free parameters of the two-index model. `θ` collects intercept and covariates. -/
structure Param (J N : Type*) where
  p : ℝ
  m : ℝ
  vp : J → ℝ
  vm : J → ℝ
  θ : N

/-- Sign constraints on the index effects and non-zero weight parameters. -/
structure Feasible (q : Param J N) : Prop where
  hp : 0 ≤ q.p
  hm : q.m ≤ 0
  hvp : q.vp ≠ 0
  hvm : q.vm ≠ 0

/-- Coefficients on the scores implied by the free parameters. -/
def Param.beta (q : Param J N) : J → ℝ := coef q.p q.m (wt q.vp) (wt q.vm)

/-- Published objective, for a penalty `pen` on the free weight parameters. -/
def published (D : (J → ℝ) → N → ℝ) (pen : (J → ℝ) → ℝ) (lam : ℝ) (q : Param J N) : ℝ :=
  D q.beta q.θ + lam * (pen q.vp + pen q.vm)

/-- Effect-penalized objective: the penalty acts on the index effects. Lean names use `repaired`. -/
def repaired (D : (J → ℝ) → N → ℝ) (lam : ℝ) (q : Param J N) : ℝ :=
  D q.beta q.θ + lam * (q.p + |q.m|)

/-- Lasso objective on the scores. -/
def lasso (D : (J → ℝ) → N → ℝ) (lam : ℝ) (β : J → ℝ) (θ : N) : ℝ :=
  D β θ + lam * ∑ j, |β j|

/-- What the proof of part (a) needs from the penalty: positive away from zero, and
driven to zero by rescaling. -/
structure IsScalePenalty (pen : (J → ℝ) → ℝ) : Prop where
  pos : ∀ v, v ≠ 0 → 0 < pen v
  small : ∀ v, ∀ ε > 0, ∃ k0 > 0, ∀ k : ℝ, 0 < k → k < k0 → pen (k • v) < ε

/-- The absolute-value penalty, used for continuous and binary outcomes. -/
theorem isScalePenalty_abs : IsScalePenalty (fun v : J → ℝ => ∑ j, |v j|) where
  pos v hv := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact sum_pos' (fun _ _ => abs_nonneg _) ⟨i, mem_univ i, abs_pos.2 (by simpa using hi)⟩
  small v ε hε := by
    have hS : 0 ≤ ∑ j, |v j| := sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨ε / (∑ j, |v j| + 1), by positivity, fun k hk hk' => ?_⟩
    have e : ∑ j, |(k • v) j| = k * ∑ j, |v j| := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by simp [abs_mul, abs_of_pos hk]
    rw [lt_div_iff₀ (by positivity)] at hk'
    simp only [e]; nlinarith

/-- The squared penalty, used in `gWQS` for counts and multinomial outcomes. -/
theorem isScalePenalty_sq : IsScalePenalty (fun v : J → ℝ => ∑ j, v j ^ 2) where
  pos v hv := sum_sq_pos hv
  small v ε hε := by
    have hS : 0 ≤ ∑ j, v j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨min 1 (ε / (∑ j, v j ^ 2 + 1)), by positivity, fun k hk hk' => ?_⟩
    have e : ∑ j, (k • v) j ^ 2 = k ^ 2 * ∑ j, v j ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by simp [mul_pow]
    have h1 := hk'.trans_le (min_le_left _ _)
    have h2 := hk'.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    have h3 : k ^ 2 ≤ k := by nlinarith
    simp only [e]; nlinarith

/-- With shift zero, every coefficient vector is reached by a feasible parameter. -/
theorem exists_param [Nonempty J] (β : J → ℝ) (θ : N) :
    ∃ q : Param J N, Feasible q ∧ q.beta = β ∧ q.θ = θ ∧ q.p = psiPos β ∧ q.m = psiNeg β := by
  obtain ⟨wp, wm, hwp, hwm, h⟩ := attain β le_rfl
  obtain ⟨vp, hvp, rfl⟩ := exists_wt_eq hwp
  obtain ⟨vm, hvm, rfl⟩ := exists_wt_eq hwm
  rw [add_zero, sub_zero] at h
  exact ⟨⟨psiPos β, psiNeg β, vp, vm, θ⟩, ⟨psiPos_nonneg β, psiNeg_nonpos β, hvp, hvm⟩,
    h, rfl, rfl, rfl⟩

section Published
variable [Nonempty J] {D : (J → ℝ) → N → ℝ} {Dstar : ℝ} {pen : (J → ℝ) → ℝ}

/-- Lemma 1 (a): the infimum of the published objective is the unpenalized minimum. -/
theorem published_isGLB (hpen : IsScalePenalty pen) (hD : ∀ β θ, Dstar ≤ D β θ)
    (hatt : ∃ β θ, D β θ = Dstar) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsGLB (published D pen lam '' {q | Feasible q}) Dstar := by
  constructor
  · rintro _ ⟨q, hq, rfl⟩
    have := mul_nonneg hlam (add_nonneg (hpen.pos _ hq.hvp).le (hpen.pos _ hq.hvm).le)
    unfold published
    linarith [hD q.beta q.θ]
  · intro b hb
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨β, θ, h0⟩ := hatt
    obtain ⟨q, hq, hβ, hθ, -, -⟩ := exists_param β θ
    have hε' : 0 < ε / (2 * (lam + 1)) := by positivity
    obtain ⟨k1, hk1, h1⟩ := hpen.small q.vp _ hε'
    obtain ⟨k2, hk2, h2⟩ := hpen.small q.vm _ hε'
    let k := min k1 k2 / 2
    have hk : 0 < k := by positivity
    have hlt : k < min k1 k2 := half_lt_self (by positivity)
    have e1 := h1 k hk (hlt.trans_le (min_le_left _ _))
    have e2 := h2 k hk (hlt.trans_le (min_le_right _ _))
    let q' : Param J N := ⟨q.p, q.m, k • q.vp, k • q.vm, q.θ⟩
    have hq' : Feasible q' := ⟨hq.hp, hq.hm, smul_ne_zero hk.ne' hq.hvp, smul_ne_zero hk.ne' hq.hvm⟩
    have hb' : q'.beta = β := by
      rw [← hβ]; simp only [Param.beta, q', wt_smul hk.ne']
    have := hb ⟨q', hq', rfl⟩
    have e3 : published D pen lam q' = Dstar + lam * (pen (k • q.vp) + pen (k • q.vm)) := by
      unfold published; rw [hb', ← h0, ← hθ]
    rw [e3] at this
    have e4 : pen (k • q.vp) + pen (k • q.vm) < ε / (lam + 1) := by
      have : ε / (2 * (lam + 1)) + ε / (2 * (lam + 1)) = ε / (lam + 1) := by field_simp; ring
      linarith
    rw [lt_div_iff₀ (by positivity)] at e4
    have e5 : 0 < pen (k • q.vp) + pen (k • q.vm) := add_pos (hpen.pos _ hq'.hvp) (hpen.pos _ hq'.hvm)
    nlinarith

omit [Nonempty J] in
/-- Lemma 1 (a): for a positive penalty the infimum is not attained. -/
theorem published_not_attained (hpen : IsScalePenalty pen) (hD : ∀ β θ, Dstar ≤ D β θ)
    {lam : ℝ} (hlam : 0 < lam) {q : Param J N} (hq : Feasible q) :
    Dstar < published D pen lam q := by
  have := mul_pos hlam (add_pos (hpen.pos _ hq.hvp) (hpen.pos _ hq.hvm))
  unfold published
  linarith [hD q.beta q.θ]
end Published

section Repaired
variable {D : (J → ℝ) → N → ℝ}

/-- At given coefficients the effect penalty is the penalty of the Lasso plus twice the shift. -/
theorem repaired_eq (lam : ℝ) {q : Param J N} (hq : Feasible q) :
    ∃ s, 0 ≤ s ∧ q.p = psiPos q.beta + s ∧ q.m = psiNeg q.beta - s ∧
      repaired D lam q = lasso D lam q.beta q.θ + 2 * lam * s := by
  have hwp := wt_isWeight hq.hvp
  have hwm := wt_isWeight hq.hvm
  obtain ⟨h1, h2⟩ := index_eq_partial_add_shared (p := q.p) (m := q.m) hwp hwm
  refine ⟨_, sum_nonneg fun j _ => shared_nonneg hq.hp hq.hm hwp hwm j, h1, h2, ?_⟩
  unfold repaired lasso
  rw [abs_of_nonpos hq.hm, ← psi_abs q.beta]
  have e1 : q.p = psiPos q.beta + ∑ j, shared q.p q.m (wt q.vp) (wt q.vm) j := h1
  have e2 : q.m = psiNeg q.beta - ∑ j, shared q.p q.m (wt q.vp) (wt q.vm) j := h2
  linear_combination lam * e1 - lam * e2

/-- `q` minimizes the effect-penalized objective over the feasible set. -/
def IsRepairedMin (D : (J → ℝ) → N → ℝ) (lam : ℝ) (q : Param J N) : Prop :=
  Feasible q ∧ ∀ q', Feasible q' → repaired D lam q ≤ repaired D lam q'

/-- `(β, θ)` minimizes the objective of the Lasso. -/
def IsLassoMin (D : (J → ℝ) → N → ℝ) (lam : ℝ) (β : J → ℝ) (θ : N) : Prop :=
  ∀ β' θ', lasso D lam β θ ≤ lasso D lam β' θ'

/-- Lemma 1 (b): a feasible parameter minimizes the effect-penalized objective iff its shift is
zero and its coefficients solve the Lasso. -/
theorem isRepairedMin_iff [Nonempty J] {lam : ℝ} (hlam : 0 < lam) {q : Param J N}
    (hq : Feasible q) :
    IsRepairedMin D lam q ↔
      q.p = psiPos q.beta ∧ q.m = psiNeg q.beta ∧ IsLassoMin D lam q.beta q.θ := by
  obtain ⟨s, hs, hp, hm, he⟩ := repaired_eq (D := D) lam hq
  constructor
  · rintro ⟨-, hmin⟩
    have key : ∀ β θ, lasso D lam q.beta q.θ + 2 * lam * s ≤ lasso D lam β θ := by
      intro β θ
      obtain ⟨q', hq', hβ, hθ, hp', hm'⟩ := exists_param β θ
      obtain ⟨s', hs', hp'', -, he'⟩ := repaired_eq (D := D) lam hq'
      have : s' = 0 := by rw [hβ, hp'] at hp''; linarith
      have h := hmin q' hq'
      rw [he, he', this, hβ, hθ] at h
      linarith
    have h0 : s = 0 := by
      have := key q.beta q.θ
      by_contra hne
      have : 0 < 2 * lam * s := by positivity
      linarith
    subst h0
    exact ⟨by linarith, by linarith, fun β θ => by linarith [key β θ]⟩
  · rintro ⟨h1, -, h3⟩
    have h0 : s = 0 := by linarith
    refine ⟨hq, fun q' hq' => ?_⟩
    obtain ⟨s', hs', -, -, he'⟩ := repaired_eq (D := D) lam hq'
    rw [he, he', h0]
    have := h3 q'.beta q'.θ
    have : 0 ≤ 2 * lam * s' := by positivity
    linarith

/-- Lemma 1 (b), converse: every solution of the Lasso comes from an effect-penalized minimizer. -/
theorem exists_repairedMin_of_lassoMin [Nonempty J] {lam : ℝ} (hlam : 0 < lam)
    {β : J → ℝ} {θ : N} (h : IsLassoMin D lam β θ) :
    ∃ q : Param J N, IsRepairedMin D lam q ∧ q.beta = β ∧ q.θ = θ := by
  obtain ⟨q, hq, hβ, hθ, hp, hm⟩ := exists_param β θ
  exact ⟨q, (isRepairedMin_iff hlam hq).2 ⟨by rw [hβ, hp], by rw [hβ, hm], by rwa [hβ, hθ]⟩, hβ, hθ⟩
end Repaired

end Penalty

/-! ### Assumption 1 and Proposition 1 as stated -/

section Identification
variable {L Ω : Type*} [Fintype L] [MeasurableSpace Ω] {μ : Measure Ω}

/-- The regressor vector `(1, x', Z')'`. -/
def regressors (x : Ω → J → ℝ) (z : Ω → L → ℝ) (ω : Ω) : Unit ⊕ (J ⊕ L) → ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim (x ω) (z ω))

/-- Second-moment matrix of a random vector. -/
def secondMoment {K : Type*} (μ : Measure Ω) (W : Ω → K → ℝ) : Matrix K K ℝ :=
  Matrix.of fun i k => ∫ ω, W ω i * W ω k ∂μ

/-- If the second-moment matrix is positive definite, only the zero combination vanishes. -/
theorem eq_zero_of_ae_zero {K : Type*} [Fintype K] {W : Ω → K → ℝ}
    (hint : ∀ i k, Integrable (fun ω => W ω i * W ω k) μ) (hpd : (secondMoment μ W).PosDef)
    {d : K → ℝ} (h : ∀ᵐ ω ∂μ, ∑ k, d k * W ω k = 0) : d = 0 := by
  by_contra hd
  have h1 := hpd.dotProduct_mulVec_pos hd
  have h2 : star d ⬝ᵥ (secondMoment μ W) *ᵥ d = ∫ ω, (∑ k, d k * W ω k) * (∑ k, d k * W ω k) ∂μ := by
    have : ∀ ω, (∑ k, d k * W ω k) * (∑ k, d k * W ω k)
        = ∑ i, ∑ k, d i * d k * (W ω i * W ω k) := fun ω => by
      rw [Finset.sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    simp_rw [this]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hint i k).const_mul _]
    simp only [dotProduct, Matrix.mulVec, star_trivial, secondMoment, Matrix.of_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => (hint i k).const_mul _, mul_sum]
    exact sum_congr rfl fun k _ => by rw [integral_const_mul]; ring
  rw [h2] at h1
  have h3 : ∫ ω, (∑ k, d k * W ω k) * (∑ k, d k * W ω k) ∂μ = 0 := by
    rw [integral_eq_zero_of_ae]
    filter_upwards [h] with ω hω
    simp [hω]
  linarith

/-- The two-index model (equation (3) of the paper) with index effects `p` and `m`.
`lin ω` stands for `g (E(Y | x, Z))`. -/
def TwoIndexModel (μ : Measure Ω) (lin : Ω → ℝ) (x : Ω → J → ℝ) (z : Ω → L → ℝ) (p m : ℝ) : Prop :=
  0 ≤ p ∧ m ≤ 0 ∧ ∃ wp wm : J → ℝ, IsWeight wp ∧ IsWeight wm ∧ ∃ (b0 : ℝ) (h : L → ℝ),
    ∀ᵐ ω ∂μ, lin ω = b0 + p * ∑ j, wp j * x ω j + m * ∑ j, wm j * x ω j + ∑ l, h l * z ω l

/-- **Proposition 1.** Under Assumption 1 and the regression (1), the index effects for which
the two-index model holds are exactly `(ψ⁺ + s, ψ⁻ - s)` with `s ≥ 0`. -/
theorem identified_set [Nonempty J] {lin : Ω → ℝ} {x : Ω → J → ℝ} {z : Ω → L → ℝ}
    (hint : ∀ i k, Integrable (fun ω => regressors x z ω i * regressors x z ω k) μ)
    (hpd : (secondMoment μ (regressors x z)).PosDef)
    {β0 : ℝ} {β : J → ℝ} {η : L → ℝ}
    (hreg : ∀ᵐ ω ∂μ, lin ω = β0 + ∑ j, β j * x ω j + ∑ l, η l * z ω l) (p m : ℝ) :
    TwoIndexModel μ lin x z p m ↔ ∃ s, 0 ≤ s ∧ p = psiPos β + s ∧ m = psiNeg β - s := by
  rw [← index_effects_iff]
  have hc : ∀ (wp wm : J → ℝ) ω, p * ∑ j, wp j * x ω j + m * ∑ j, wm j * x ω j
      = ∑ j, coef p m wp wm j * x ω j := fun wp wm ω => by
    unfold coef
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  constructor
  · rintro ⟨hp, hm, wp, wm, hwp, hwm, b0, h, hω⟩
    refine ⟨hp, hm, wp, wm, hwp, hwm, ?_⟩
    have key := eq_zero_of_ae_zero hint hpd
      (d := Sum.elim (fun _ => b0 - β0) (Sum.elim (coef p m wp wm - β) (h - η))) (by
        filter_upwards [hω, hreg] with ω h1 h2
        have h3 := hc wp wm ω
        simp only [regressors, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
          sub_mul, sum_sub_distrib, univ_unique, sum_singleton, mul_one]
        linarith)
    funext j
    have := congrFun key (Sum.inr (Sum.inl j))
    simp only [Sum.elim_inr, Sum.elim_inl, Pi.sub_apply, Pi.zero_apply] at this
    linarith
  · rintro ⟨hp, hm, wp, wm, hwp, hwm, rfl⟩
    refine ⟨hp, hm, wp, wm, hwp, hwm, β0, η, ?_⟩
    filter_upwards [hreg] with ω h1
    have h3 := hc wp wm ω
    linarith
end Identification

/-! ### Lemma 1 (c), vanishing penalty -/

section Vanishing
variable {L : Type*} [Fintype L] {D : (J → ℝ) → (L → ℝ) → ℝ}

theorem continuous_l1 : Continuous fun β : J → ℝ => ∑ j, |β j| := by fun_prop

theorem continuous_psiPos : Continuous (psiPos : (J → ℝ) → ℝ) := by
  unfold psiPos; fun_prop

theorem continuous_psiNeg : Continuous (psiNeg : (J → ℝ) → ℝ) := by
  unfold psiNeg; fun_prop

/-- Growth of a convex continuous function away from its unique minimizer. -/
theorem linear_growth (hcont : Continuous fun t : (J → ℝ) × (L → ℝ) => D t.1 t.2)
    (hconv : ConvexOn ℝ Set.univ fun t : (J → ℝ) × (L → ℝ) => D t.1 t.2)
    {t0 : (J → ℝ) × (L → ℝ)} (huniq : ∀ t, t ≠ t0 → D t0.1 t0.2 < D t.1 t.2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ > 0, ∀ t, δ ≤ dist t t0 → κ * (dist t t0 / δ) ≤ D t.1 t.2 - D t0.1 t0.2 := by
  let f : (J → ℝ) × (L → ℝ) → ℝ := fun t => D t.1 t.2
  rcases (Metric.sphere t0 δ).eq_empty_or_nonempty with he | hne
  · -- no point at distance `δ`, so no point further away either
    refine ⟨1, one_pos, fun t ht => ?_⟩
    exfalso
    have hd : 0 < dist t t0 := hδ.trans_le ht
    have : t0 + (δ / dist t t0) • (t - t0) ∈ Metric.sphere t0 δ := by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, Real.norm_eq_abs,
        abs_of_pos (div_pos hδ hd), div_mul_cancel₀ _ hd.ne']
    rw [he] at this
    exact this
  · obtain ⟨m, hm, hmin⟩ := (isCompact_sphere t0 δ).exists_isMinOn hne hcont.continuousOn
    have hm0 : m ≠ t0 := by
      rintro rfl
      rw [Metric.mem_sphere, dist_self] at hm
      exact hδ.ne hm
    refine ⟨f m - f t0, sub_pos.2 (huniq m hm0), fun t ht => ?_⟩
    have hd : 0 < dist t t0 := hδ.trans_le ht
    set r := δ / dist t t0 with hr
    have hr0 : 0 < r := div_pos hδ hd
    have hr1 : r ≤ 1 := (div_le_one hd).2 ht
    have hmem : (1 - r) • t0 + r • t ∈ Metric.sphere t0 δ := by
      have : (1 - r) • t0 + r • t - t0 = r • (t - t0) := by module
      rw [Metric.mem_sphere, dist_eq_norm, this, norm_smul, ← dist_eq_norm, Real.norm_eq_abs, abs_of_pos hr0,
        hr, div_mul_cancel₀ _ hd.ne']
    have h1 : f m ≤ f ((1 - r) • t0 + r • t) := hmin hmem
    have h2 : f ((1 - r) • t0 + r • t) ≤ (1 - r) • f t0 + r • f t :=
      hconv.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) hr0.le (by ring)
    simp only [smul_eq_mul] at h2
    have h3 : f m - f t0 ≤ r * (f t - f t0) := by linarith
    have h4 : dist t t0 / δ = r⁻¹ := by rw [hr, inv_div]
    rw [h4, mul_inv_le_iff₀ hr0]
    linarith

variable (hcont : Continuous fun t : (J → ℝ) × (L → ℝ) => D t.1 t.2)
    (hconv : ConvexOn ℝ Set.univ fun t : (J → ℝ) × (L → ℝ) => D t.1 t.2)
    {t0 : (J → ℝ) × (L → ℝ)} (huniq : ∀ t, t ≠ t0 → D t0.1 t0.2 < D t.1 t.2)

include hcont hconv huniq

theorem exists_lassoMin {lam : ℝ} (hlam : 0 < lam) : ∃ β θ, IsLassoMin D lam β θ := by
  obtain ⟨κ, hκ, hg⟩ := linear_growth hcont hconv huniq one_pos
  have hS : 0 ≤ ∑ j, |t0.1 j| := sum_nonneg fun _ _ => abs_nonneg _
  let R := max 1 (lam * (∑ j, |t0.1 j|) / κ + 1)
  let F : (J → ℝ) × (L → ℝ) → ℝ := fun t => lasso D lam t.1 t.2
  have hF : Continuous F := by
    have := continuous_l1.comp (continuous_fst (X := J → ℝ) (Y := L → ℝ))
    exact hcont.add (this.const_mul lam)
  have hR0 : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall t0 R).exists_isMinOn
    ⟨t0, Metric.mem_closedBall_self hR0⟩ hF.continuousOn
  refine ⟨t.1, t.2, fun β' θ' => ?_⟩
  by_cases hin : (β', θ') ∈ Metric.closedBall t0 R
  · exact ht hin
  · rw [Metric.mem_closedBall, not_le] at hin
    have h1 : (1 : ℝ) ≤ dist (β', θ') t0 := (le_max_left _ _).trans hin.le
    have h2 := hg _ h1
    have h3 : lam * (∑ j, |t0.1 j|) / κ + 1 < dist (β', θ') t0 := (le_max_right _ _).trans_lt hin
    have h4 : lam * ∑ j, |t0.1 j| < κ * dist (β', θ') t0 := by
      have : lam * (∑ j, |t0.1 j|) / κ < dist (β', θ') t0 := by linarith
      rw [div_lt_iff₀ hκ] at this
      linarith
    have h5 : 0 ≤ lam * ∑ j, |β' j| := mul_nonneg hlam.le (sum_nonneg fun _ _ => abs_nonneg _)
    have h6 : F t ≤ F t0 := ht (Metric.mem_closedBall_self hR0)
    simp only [F, lasso, div_one] at h6 h2 ⊢
    linarith

/-- **Lemma 1 (c), existence.** -/
theorem exists_repairedMin [Nonempty J] {lam : ℝ} (hlam : 0 < lam) :
    ∃ q : Param J (L → ℝ), IsRepairedMin D lam q := by
  obtain ⟨β, θ, h⟩ := exists_lassoMin hcont hconv huniq hlam
  obtain ⟨q, hq, -⟩ := exists_repairedMin_of_lassoMin hlam h
  exact ⟨q, hq⟩

/-- **Lemma 1 (c), convergence.** As the penalty vanishes the effect-penalized index effects converge
to the partial effects of the unpenalized fit. -/
theorem repaired_tendsto [Nonempty J] {ε : ℝ} (hε : 0 < ε) :
    ∃ lam0 > 0, ∀ lam, 0 < lam → lam < lam0 → ∀ q : Param J (L → ℝ), IsRepairedMin D lam q →
      |q.p - psiPos t0.1| < ε ∧ |q.m - psiNeg t0.1| < ε := by
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuous_iff.1 continuous_psiPos t0.1 ε hε
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuous_iff.1 continuous_psiNeg t0.1 ε hε
  have hδ : 0 < min δ1 δ2 := lt_min hδ1 hδ2
  obtain ⟨κ, hκ, hg⟩ := linear_growth hcont hconv huniq hδ
  have hS : 0 ≤ ∑ j, |t0.1 j| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨κ / (∑ j, |t0.1 j| + 1), by positivity, fun lam hlam hlam' q hq => ?_⟩
  obtain ⟨hp, hm, hl⟩ := (isRepairedMin_iff hlam hq.1).1 hq
  have hclose : dist (q.beta, q.θ) t0 < min δ1 δ2 := by
    by_contra hfar
    rw [not_lt] at hfar
    have h3 := hg _ hfar
    have h4 : (1 : ℝ) ≤ dist (q.beta, q.θ) t0 / min δ1 δ2 := (one_le_div hδ).2 hfar
    have h5 := hl t0.1 t0.2
    have h6 : 0 ≤ lam * ∑ j, |q.beta j| := mul_nonneg hlam.le (sum_nonneg fun _ _ => abs_nonneg _)
    rw [lt_div_iff₀ (by positivity)] at hlam'
    unfold lasso at h5
    simp only at h3
    nlinarith
  have hb : dist q.beta t0.1 < min δ1 δ2 := (le_max_left _ _).trans_lt hclose
  rw [hp, hm, ← Real.dist_eq, ← Real.dist_eq]
  exact ⟨h1 _ (hb.trans_le (min_le_left _ _)), h2 _ (hb.trans_le (min_le_right _ _))⟩
end Vanishing

/-! ### Lemma 2, partial effects as maxima over subsets -/

/-- Sum of the entries in `S`. -/
def ssum (S : Finset J) (b : J → ℝ) : ℝ := ∑ j ∈ S, b j

theorem ssum_le_psiPos (S : Finset J) (β : J → ℝ) : ssum S β ≤ psiPos β :=
  (sum_le_sum fun j _ => le_max_left (β j) 0).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => le_max_right _ _)

/-- The maximizing subset `S* = {j : β_j > 0}`. -/
def posSet (β : J → ℝ) : Finset J := univ.filter fun j => 0 < β j

theorem ssum_posSet (β : J → ℝ) : ssum (posSet β) β = psiPos β := by
  unfold ssum posSet psiPos
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

/-- **Lemma 2.** -/
theorem psiPos_isGreatest (β : J → ℝ) :
    IsGreatest (Set.range fun S : Finset J => ssum S β) (psiPos β) :=
  ⟨⟨posSet β, ssum_posSet β⟩, by rintro _ ⟨S, rfl⟩; exact ssum_le_psiPos S β⟩

/-! ### General tools: image measures, shrinking closed sets, and quantiles -/

/-- The image of a probability measure is a probability measure. Mathlib had this as a named
theorem up to v4.33 and has it as an instance since v4.34, so it is proved here to work with both. -/
theorem isProb_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X}
    [IsProbabilityMeasure ν] {f : X → Y} (hf : AEMeasurable f ν) : IsProbabilityMeasure (ν.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- A weak limit may be replaced by any probability measure that is the same measure. -/
theorem tendsto_of_measure_eq {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {p : ι → ProbabilityMeasure X} {a b : ProbabilityMeasure X}
    (h : Tendsto p l (𝓝 a)) (hab : (a : Measure X) = (b : Measure X)) : Tendsto p l (𝓝 b) := by
  have e : a = b := ProbabilityMeasure.toMeasure_injective hab
  rw [← e]
  exact h

/-- Probability measures that are eventually the same measure as `a` converge weakly to `a`. -/
theorem tendsto_of_eventually_measure_eq {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {l : Filter ι} {p : ι → ProbabilityMeasure X} {a : ProbabilityMeasure X}
    (h : ∀ᶠ i in l, (a : Measure X) = (p i : Measure X)) : Tendsto p l (𝓝 a) := by
  have h0 : Tendsto (fun _ : ι => a) l (𝓝 a) := tendsto_const_nhds
  refine h0.congr' ?_
  filter_upwards [h] with i hi
  have e : a = p i := ProbabilityMeasure.toMeasure_injective hi
  exact e

/-- If `C δ` decreases to `C 0` as `δ ↓ 0`, its probability does too. -/
theorem exists_shrink {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {C : ℝ → Set X} (hmeas : ∀ δ, MeasurableSet (C δ)) (hmono : Monotone C)
    (hinter : ∀ x, (∀ δ > 0, x ∈ C δ) → x ∈ C 0) {a : ℝ} (ha : ν.real (C 0) < a) :
    ∃ δ > 0, ν.real (C δ) < a := by
  let s : ℕ → Set X := fun n => C (1 / ((n : ℝ) + 1))
  have hs : Antitone s := fun m n hmn => hmono (one_div_le_one_div_of_le (by positivity)
    (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith))
  have hI : ⋂ n, s n = C 0 := by
    refine Set.Subset.antisymm (fun x hx => hinter x fun δ hδ => ?_)
      (Set.subset_iInter fun n => hmono (by positivity))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact hmono hn.le (Set.mem_iInter.1 hx n)
  have h := tendsto_measure_iInter_atTop (μ := ν) (s := s)
    (fun n => (hmeas _).nullMeasurableSet) hs ⟨0, measure_ne_top _ _⟩
  rw [hI] at h
  have h' : Tendsto (fun n => ν.real (s n)) atTop (𝓝 (ν.real (C 0))) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν (C 0))).comp h
  obtain ⟨n, hn⟩ := (h'.eventually_lt_const ha).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

/-- Portmanteau for a family of closed sets that decreases to `C 0`. -/
theorem eventually_real_lt {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [HasOuterApproxClosed X] [BorelSpace X] {μs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : Tendsto μs atTop (𝓝 ν)) {C : ℝ → Set X} (hclosed : ∀ δ, IsClosed (C δ))
    (hmono : Monotone C) (hinter : ∀ x, (∀ δ > 0, x ∈ C δ) → x ∈ C 0) {a : ℝ}
    (ha : (ν : Measure X).real (C 0) < a) :
    ∃ δ > 0, ∀ᶠ k in atTop, (μs k : Measure X).real (C δ) < a := by
  obtain ⟨δ, hδ, hlt⟩ := exists_shrink (ν : Measure X) (fun δ => (hclosed δ).measurableSet)
    hmono hinter ha
  refine ⟨δ, hδ, ?_⟩
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (hclosed δ)
  have ha0 : 0 < a := measureReal_nonneg.trans_lt ha
  have h2 : (ν : Measure X) (C δ) < ENNReal.ofReal a :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 hlt
  filter_upwards [eventually_lt_of_limsup_lt (h1.trans_lt h2)] with k hk
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hk

/-- The `a`-quantile, the smallest `t` with `a ≤ ρ (-∞, t]`. -/
def quantile (ρ : Measure ℝ) (a : ℝ) : ℝ := sInf {t | a ≤ ρ.real (Set.Iic t)}

section Quantile
variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {a : ℝ}

theorem quantile_set_nonempty (ha1 : a < 1) : {t | a ≤ ρ.real (Set.Iic t)}.Nonempty := by
  have h := (ENNReal.tendsto_toReal (measure_ne_top ρ Set.univ)).comp (tendsto_measure_Iic_atTop ρ)
  rw [measure_univ, ENNReal.toReal_one] at h
  obtain ⟨t, ht⟩ := (h.eventually_const_lt ha1).exists
  exact ⟨t, ht.le⟩

theorem quantile_set_bddBelow (ha : 0 < a) : BddBelow {t | a ≤ ρ.real (Set.Iic t)} := by
  have h : ρ.real (⋂ n : ℕ, Set.Iic (-(n : ℝ))) = 0 := by
    have : ⋂ n : ℕ, Set.Iic (-(n : ℝ)) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact ⟨n, by linarith⟩
    rw [this, measureReal_empty]
  have h1 := tendsto_measure_iInter_atTop (μ := ρ) (s := fun n : ℕ => Set.Iic (-(n : ℝ)))
    (fun n => measurableSet_Iic.nullMeasurableSet)
    (fun m n hmn => Set.Iic_subset_Iic.2 (by simpa using hmn)) ⟨0, measure_ne_top _ _⟩
  have h2 : Tendsto (fun n : ℕ => ρ.real (Set.Iic (-(n : ℝ)))) atTop (𝓝 0) := by
    rw [← h]
    exact (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp h1
  obtain ⟨n, hn⟩ := (h2.eventually_lt_const ha).exists
  refine ⟨-(n : ℝ), fun t ht => ?_⟩
  by_contra hlt
  have := measureReal_mono (μ := ρ) (Set.Iic_subset_Iic.2 (not_le.1 hlt).le)
  exact absurd (ht.trans this) (not_le.2 hn)

theorem le_real_quantile (ha1 : a < 1) : a ≤ ρ.real (Set.Iic (quantile ρ a)) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨δ, hδ, h⟩ := exists_shrink ρ (C := fun δ => Set.Iic (quantile ρ a + δ))
    (fun _ => measurableSet_Iic) (fun _ _ h => Set.Iic_subset_Iic.2 (by linarith))
    (fun x hx => by
      simp only [Set.mem_Iic, add_zero]
      exact le_of_forall_pos_le_add fun δ hδ => hx δ hδ) (a := a) (by simpa using hlt)
  obtain ⟨t, ht, hlt'⟩ := exists_lt_of_csInf_lt (quantile_set_nonempty ρ ha1)
    (show quantile ρ a < quantile ρ a + δ by linarith)
  have := measureReal_mono (μ := ρ) (Set.Iic_subset_Iic.2 hlt'.le)
  exact absurd ((show a ≤ ρ.real (Set.Iic t) from ht).trans this) (not_le.2 h)

theorem quantile_le (ha : 0 < a) {t : ℝ} (ht : a ≤ ρ.real (Set.Iic t)) : quantile ρ a ≤ t :=
  csInf_le (quantile_set_bddBelow ρ ha) ht
end Quantile

/-! ### The normal law and the critical value -/

/-- Standard deviation of the sum over `S` when the covariance matrix is `V`. -/
def sd (S : Finset J) (V : Matrix J J ℝ) : ℝ := √(∑ i ∈ S, ∑ j ∈ S, V i j)

omit [Fintype J] in
theorem continuous_sd (S : Finset J) : Continuous (sd S : Matrix J J ℝ → ℝ) := by
  unfold sd; fun_prop

variable [DecidableEq J]

theorem sum_sum_eq (S : Finset J) (V : Matrix J J ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, V i j
      = (fun j => if j ∈ S then (1 : ℝ) else 0) ⬝ᵥ V *ᵥ (fun j => if j ∈ S then (1 : ℝ) else 0) := by
  simp [dotProduct, Matrix.mulVec, Finset.sum_ite_mem]

theorem sd_pos {S : Finset J} (hS : S.Nonempty) {V : Matrix J J ℝ} (hV : V.PosDef) : 0 < sd S V := by
  refine Real.sqrt_pos.2 ?_
  rw [sum_sum_eq]
  obtain ⟨i, hi⟩ := hS
  have h := hV.dotProduct_mulVec_pos (x := fun j => if j ∈ S then (1 : ℝ) else 0)
    (fun h0 => by simpa [hi] using congrFun h0 i)
  simpa using h

theorem sum_nonneg_of_posSemidef (S : Finset J) {V : Matrix J J ℝ} (hV : V.PosSemidef) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, V i j := by
  rw [sum_sum_eq]
  simpa using hV.dotProduct_mulVec_nonneg (fun j => if j ∈ S then (1 : ℝ) else 0)

omit [Fintype J] [DecidableEq J] in
theorem sd_smul (S : Finset J) (V : Matrix J J ℝ) {r : ℝ} (hr : 0 ≤ r) :
    sd S (r • V) = √r * sd S V := by
  unfold sd
  rw [← Real.sqrt_mul hr, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [mul_sum]; rfl

/-- `N(0, V)` as an element of the space of probability measures. -/
def gauss (V : Matrix J J ℝ) : ProbabilityMeasure (EuclideanSpace ℝ J) :=
  ⟨multivariateGaussian 0 V, inferInstance⟩

/-- `N(0, V_k)` converges weakly to `N(0, V)` when `V_k → V`. -/
theorem gauss_tendsto {V : ℕ → Matrix J J ℝ} {W : Matrix J J ℝ} (hV : ∀ k, (V k).PosSemidef)
    (hW : W.PosSemidef) (h : Tendsto V atTop (𝓝 W)) :
    Tendsto (fun k => gauss (V k)) atTop (𝓝 (gauss W)) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  have hc : Continuous fun U : Matrix J J ℝ =>
      Complex.exp (((⟪t, (0 : EuclideanSpace ℝ J)⟫ : ℝ) : ℂ) * Complex.I - ((t ⬝ᵥ U *ᵥ t : ℝ) : ℂ) / 2) := by
    have : Continuous fun U : Matrix J J ℝ => (t ⬝ᵥ U *ᵥ t : ℝ) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    fun_prop
  have := (hc.tendsto W).comp h
  refine (this.congr fun k => ?_).trans_eq ?_
  · simp only [Function.comp, gauss, ProbabilityMeasure.coe_mk]
    rw [charFun_multivariateGaussian (hV k)]
  · simp only [gauss, ProbabilityMeasure.coe_mk]
    rw [charFun_multivariateGaussian hW]

/-- Scaling a centered normal vector. -/
theorem map_smul_gaussian {V : Matrix J J ℝ} (hV : V.PosSemidef) (r : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ J) V).map (fun x => r • x)
      = multivariateGaussian 0 (r ^ 2 • V) := by
  have : IsProbabilityMeasure ((multivariateGaussian (0 : EuclideanSpace ℝ J) V).map fun x => r • x) :=
    isProb_map (by fun_prop)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_smul, charFun_multivariateGaussian hV,
    charFun_multivariateGaussian (hV.smul (sq_nonneg r))]
  congr 1
  simp only [inner_zero_right, Matrix.smul_mulVec, dotProduct_smul, WithLp.ofLp_smul,
    smul_dotProduct, Matrix.mulVec_smul, smul_eq_mul]
  push_cast
  ring

/-- The sum over `S` of a centered normal vector is `N(0, σ_S²)`. -/
theorem map_ssum_gaussian {V : Matrix J J ℝ} (hV : V.PosSemidef) (S : Finset J) :
    (multivariateGaussian (0 : EuclideanSpace ℝ J) V).map (fun x : EuclideanSpace ℝ J => ssum S x)
      = gaussianReal 0 (∑ i ∈ S, ∑ j ∈ S, V i j).toNNReal := by
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ J) := ∑ j ∈ S, EuclideanSpace.proj j
  have hℓ : ∀ x : EuclideanSpace ℝ J, ℓ x = ssum S x := fun x => by
    simp [ℓ, ssum]
  have h1 : (fun x : EuclideanSpace ℝ J => ssum S x) = ℓ := funext fun x => (hℓ x).symm
  rw [h1, IsGaussian.map_eq_gaussianReal]
  congr 1
  · rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id]
    simp
  · congr 1
    have h2 : (ℓ : EuclideanSpace ℝ J → ℝ) = ∑ j ∈ S, fun x : EuclideanSpace ℝ J => x j := by
      rw [← h1]; ext x; simp [ssum]
    rw [h2, variance_sum' fun j _ => ?_]
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => covariance_eval_multivariateGaussian hV i j
    · exact IsGaussian.memLp_dual _ (EuclideanSpace.proj (𝕜 := ℝ) j) 2 (by simp)

theorem gaussian_ssum_eq_zero {V : Matrix J J ℝ} (hV : V.PosDef) {S : Finset J} (hS : S.Nonempty)
    (t : ℝ) : multivariateGaussian (0 : EuclideanSpace ℝ J) V {x | ssum S x = t} = 0 := by
  have h := map_ssum_gaussian hV.posSemidef S
  have hpos : 0 < ∑ i ∈ S, ∑ j ∈ S, V i j := Real.sqrt_pos.1 (sd_pos hS hV)
  have hm : Measurable fun x : EuclideanSpace ℝ J => ssum S x := by unfold ssum; fun_prop
  have := nullSingletonClass_gaussianReal (μ := 0) (v := (∑ i ∈ S, ∑ j ∈ S, V i j).toNNReal)
    (by simpa using hpos)
  have h2 := congrArg (fun ν => ν {t}) h
  simp only [measure_singleton] at h2
  rwa [Measure.map_apply hm (measurableSet_singleton t)] at h2

/-- The non-empty subsets of exposures. -/
def subsets (J : Type*) [Fintype J] [DecidableEq J] : Finset (Finset J) :=
  univ.filter Finset.Nonempty

theorem mem_subsets {S : Finset J} : S ∈ subsets J ↔ S.Nonempty := by simp [subsets]

variable [Nonempty J]

theorem subsets_nonempty : (subsets J).Nonempty :=
  ⟨univ, mem_subsets.2 univ_nonempty⟩

/-- The studentized maximum `max_S x_S / σ_S(V)`. -/
def maxT (V : Matrix J J ℝ) (x : EuclideanSpace ℝ J) : ℝ :=
  (subsets J).sup' subsets_nonempty fun S => ssum S x / sd S V

theorem measurable_maxT (V : Matrix J J ℝ) : Measurable (maxT V) := by
  have : Continuous (maxT V) := by
    unfold maxT
    refine Continuous.finset_sup'_apply _ fun S _ => ?_
    unfold ssum; fun_prop
  exact this.measurable

/-- The critical value `c_a(V)`: the `a`-quantile of `max_S ξ_S / σ_S(V)`, `ξ ~ N(0, V)`. -/
def crit (a : ℝ) (V : Matrix J J ℝ) : ℝ :=
  quantile ((multivariateGaussian (0 : EuclideanSpace ℝ J) V).map (maxT V)) a

instance (V : Matrix J J ℝ) :
    IsProbabilityMeasure ((multivariateGaussian (0 : EuclideanSpace ℝ J) V).map (maxT V)) :=
  isProb_map (measurable_maxT V).aemeasurable

theorem crit_smul (a : ℝ) {V : Matrix J J ℝ} (hV : V.PosSemidef) {r : ℝ} (hr : 0 < r) :
    crit a (r • V) = crit a V := by
  unfold crit
  congr 1
  have h1 : multivariateGaussian (0 : EuclideanSpace ℝ J) (r • V)
      = (multivariateGaussian (0 : EuclideanSpace ℝ J) V).map fun x => √r • x := by
    rw [map_smul_gaussian hV, Real.sq_sqrt hr.le]
  rw [h1, Measure.map_map (measurable_maxT _) (by fun_prop)]
  congr 1
  funext x
  have hr' : √r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  simp only [Function.comp, maxT]
  refine sup'_congr _ rfl fun S _ => ?_
  rw [sd_smul S V hr.le]
  have : ssum S (√r • x).ofLp = √r * ssum S x.ofLp := by simp [ssum, mul_sum]
  rw [this, mul_div_mul_left _ _ hr']

instance : FirstCountableTopology (Matrix J J ℝ) :=
  inferInstanceAs (FirstCountableTopology (J → J → ℝ))

theorem maxT_le_iff {V : Matrix J J ℝ} (hV : V.PosDef) {x : EuclideanSpace ℝ J} {t : ℝ} :
    maxT V x ≤ t ↔ ∀ S ∈ subsets J, ssum S x ≤ t * sd S V := by
  unfold maxT
  rw [sup'_le_iff]
  exact forall₂_congr fun S hS => div_le_iff₀ (sd_pos (mem_subsets.1 hS) hV)

theorem real_map_maxT (V : Matrix J J ℝ) (t : ℝ) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ J) V).map (maxT V)).real (Set.Iic t)
      = (multivariateGaussian (0 : EuclideanSpace ℝ J) V).real {x | maxT V x ≤ t} := by
  rw [map_measureReal_apply (measurable_maxT V) measurableSet_Iic]; rfl

/-- Lower semicontinuity of the critical value at a positive definite matrix. -/
theorem crit_lsc {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {W : Matrix J J ℝ} (hW : W.PosDef) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ V in 𝓝[{V | V.PosSemidef}] W, crit a W - δ ≤ crit a V := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨Vs, hVs, hbad⟩ := exists_seq_forall_of_frequently
    (hcon.and_eventually eventually_mem_nhdsWithin)
  have hlim : Tendsto Vs atTop (𝓝 W) := hVs.mono_right nhdsWithin_le_nhds
  have hpsd : ∀ k, (Vs k).PosSemidef := fun k => (hbad k).2
  set t := crit a W - δ with ht
  -- closed sets that decrease to `{maxT W ≤ t}`
  let C : ℝ → Set (EuclideanSpace ℝ J) := fun η => {x | ∀ S ∈ subsets J, ssum S x ≤ t * sd S W + η}
  have hC0 : C 0 = {x | maxT W x ≤ t} := by
    ext x; simp only [C, add_zero, Set.mem_ofPred_eq]; exact (maxT_le_iff hW).symm
  have hlt : (gauss W : Measure (EuclideanSpace ℝ J)).real (C 0) < a := by
    by_contra hge
    rw [not_lt, hC0] at hge
    have : crit a W ≤ t := quantile_le _ ha (by rw [real_map_maxT]; exact hge)
    linarith
  obtain ⟨η, hη, hev⟩ := eventually_real_lt (gauss_tendsto hpsd hW.posSemidef hlim) (C := C)
    (fun η => by
      have : C η = ⋂ S ∈ subsets J, {x : EuclideanSpace ℝ J | ssum S x ≤ t * sd S W + η} := by
        ext; simp [C]
      rw [this]
      refine isClosed_biInter fun S _ => isClosed_le ?_ continuous_const
      unfold ssum; fun_prop)
    (fun η η' h x hx S hS => (hx S hS).trans (by linarith))
    (fun x hx S hS => by
      rw [add_zero]
      exact le_of_forall_pos_le_add fun η hη => hx η hη S hS) hlt
  have hsd : ∀ᶠ k in atTop, ∀ S ∈ subsets J, 0 < sd S (Vs k) ∧ t * sd S (Vs k) < t * sd S W + η := by
    rw [Finset.eventually_all]
    intro S hS
    have h1 : Tendsto (fun k => sd S (Vs k)) atTop (𝓝 (sd S W)) := ((continuous_sd S).tendsto W).comp hlim
    exact (h1.eventually_const_lt (sd_pos (mem_subsets.1 hS) hW)).and
      ((h1.const_mul t).eventually_lt_const (by linarith))
  obtain ⟨k, hk1, hk2⟩ := (hev.and hsd).exists
  have h3 : a ≤ (gauss (Vs k) : Measure (EuclideanSpace ℝ J)).real {x | maxT (Vs k) x ≤ t} := by
    have := le_real_quantile ((multivariateGaussian (0 : EuclideanSpace ℝ J) (Vs k)).map (maxT (Vs k))) ha1
    rw [real_map_maxT] at this
    refine this.trans (measureReal_mono fun x hx => ?_)
    exact (show maxT (Vs k) x ≤ crit a (Vs k) from hx).trans (not_le.1 (hbad k).1).le
  have h4 : {x | maxT (Vs k) x ≤ t} ⊆ C η := fun x hx S hS => by
    have : ssum S x / sd S (Vs k) ≤ t := (le_sup' (fun S => ssum S x / sd S (Vs k)) hS).trans hx
    exact ((div_le_iff₀ (hk2 S hS).1).1 this).trans (hk2 S hS).2.le
  exact absurd (h3.trans (measureReal_mono h4)) (not_le.2 hk1)

/-- The limit law puts probability at most `1 - a` on `{max_S ξ_S / σ_S ≥ c_a}`. -/
theorem gauss_tail {a : ℝ} (ha1 : a < 1) {W : Matrix J J ℝ} (hW : W.PosDef) :
    (gauss W : Measure (EuclideanSpace ℝ J)).real
      {x | ∃ S ∈ subsets J, crit a W * sd S W ≤ ssum S x} ≤ 1 - a := by
  set ν : Measure (EuclideanSpace ℝ J) := multivariateGaussian 0 W with hν
  set c := crit a W
  have h1 : a ≤ ν.real {x | maxT W x ≤ c} := by
    have := le_real_quantile (ν.map (maxT W)) ha1
    rwa [real_map_maxT] at this
  have hmeas : MeasurableSet {x | maxT W x ≤ c} := measurable_maxT W measurableSet_Iic
  let N : Set (EuclideanSpace ℝ J) := ⋃ S ∈ subsets J, {x | ssum S x = c * sd S W}
  have hN : ν N = 0 := (measure_biUnion_null_iff (subsets J).countable_toSet).2 fun S hS =>
    gaussian_ssum_eq_zero hW (mem_subsets.1 hS) _
  have hsub : {x : EuclideanSpace ℝ J | ∃ S ∈ subsets J, c * sd S W ≤ ssum S x} ⊆
      {x | maxT W x ≤ c}ᶜ ∪ N := by
    rintro x ⟨S, hS, hx⟩
    by_cases hle : maxT W x ≤ c
    · right
      exact Set.mem_biUnion (Finset.mem_coe.2 hS) (le_antisymm ((maxT_le_iff hW).1 hle S hS) hx)
    · exact Or.inl hle
  have h2 : ν.real ({x | maxT W x ≤ c}ᶜ ∪ N) ≤ ν.real {x | maxT W x ≤ c}ᶜ + ν.real N :=
    measureReal_union_le _ _
  have h3 : ν.real N = 0 := by simp [measureReal_def, hN]
  have h4 : ν.real {x | maxT W x ≤ c}ᶜ = 1 - ν.real {x | maxT W x ≤ c} := probReal_compl_eq_one_sub hmeas
  have h5 := measureReal_mono (μ := ν) hsub
  calc (gauss W : Measure (EuclideanSpace ℝ J)).real _ ≤ _ := h5
    _ ≤ 1 - a := by linarith

/-- The upper `a`-quantile of the standard normal law. -/
def zq (a : ℝ) : ℝ := quantile (gaussianReal 0 1) a

omit [Nonempty J] in
/-- One-sided bound for a single subset. -/
theorem gauss_tail_neg {a : ℝ} (ha1 : a < 1) {W : Matrix J J ℝ} (hW : W.PosDef)
    {S : Finset J} (hS : S.Nonempty) :
    (gauss W : Measure (EuclideanSpace ℝ J)).real {x | zq a * sd S W ≤ -ssum S x} ≤ 1 - a := by
  have hs := sd_pos hS hW
  set v := ∑ i ∈ S, ∑ j ∈ S, W i j with hv
  have hv0 : 0 < v := Real.sqrt_pos.1 hs
  have hm : Measurable fun x : EuclideanSpace ℝ J => ssum S x := by unfold ssum; fun_prop
  -- law of `-ξ_S / σ_S`
  have h1 : (multivariateGaussian (0 : EuclideanSpace ℝ J) W).map
      (fun x : EuclideanSpace ℝ J => -(1 / sd S W) * ssum S x)
      = gaussianReal 0 1 := by
    have h2 : (fun x : EuclideanSpace ℝ J => -(1 / sd S W) * ssum S x)
        = (fun y => -(1 / sd S W) * y) ∘ fun x : EuclideanSpace ℝ J => ssum S x := rfl
    rw [h2, ← Measure.map_map (by fun_prop) hm, map_ssum_gaussian hW.posSemidef S,
      gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    have : sd S W ^ 2 = v := Real.sq_sqrt hv0.le
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, Real.coe_toNNReal _ hv0.le, ← hv]
    rw [← this]
    field_simp
  have hset : {x : EuclideanSpace ℝ J | zq a * sd S W ≤ -ssum S x}
      = (fun x : EuclideanSpace ℝ J => -(1 / sd S W) * ssum S x) ⁻¹' Set.Ici (zq a) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
    rw [← le_div_iff₀ hs]
    constructor <;> intro h <;> [skip; skip] <;> (convert h using 1; ring)
  have h3 : (gauss W : Measure (EuclideanSpace ℝ J)).real {x | zq a * sd S W ≤ -ssum S x}
      = (gaussianReal 0 1).real (Set.Ici (zq a)) := by
    rw [hset, ← h1, map_measureReal_apply (by fun_prop) measurableSet_Ici]; rfl
  rw [h3]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h4 : (gaussianReal 0 1).real (Set.Ici (zq a)) = (gaussianReal 0 1).real (Set.Iic (zq a))ᶜ := by
    rw [Set.compl_Iic]; exact measureReal_congr Ioi_ae_eq_Ici.symm
  rw [h4, probReal_compl_eq_one_sub measurableSet_Iic]
  have h5 : a ≤ (gaussianReal 0 1).real (Set.Iic (zq a)) := le_real_quantile (gaussianReal 0 1) ha1
  linarith

/-! ### Assumption 2 and Theorem 1 -/

/-- **Assumption 2.** `Pr P n` is the law of the sample of size `n` under `P`, `β P` the true
coefficient vector, `bhat` the estimator, `Vhat` its estimated covariance matrix, and `Sig P n`
the matrices `Σ_{P,n}` in the compact set `K`. -/
structure UniformNormal {Cls : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (Pr : Cls → ∀ n, Measure (Ω n)) [∀ P n, IsProbabilityMeasure (Pr P n)]
    (β : Cls → EuclideanSpace ℝ J) (bhat : ∀ n, Ω n → EuclideanSpace ℝ J)
    (Vhat : ∀ n, Ω n → Matrix J J ℝ) (Sig : Cls → ℕ → Matrix J J ℝ) (K : Set (Matrix J J ℝ)) : Prop where
  psd : ∀ n ω, (Vhat n ω).PosSemidef
  compact : IsCompact K
  posDef : ∀ V ∈ K, V.PosDef
  mem : ∀ P n, Sig P n ∈ K
  normal : ∀ (nk : ℕ → ℕ) (Pk : ℕ → Cls) (W : Matrix J J ℝ), Tendsto nk atTop atTop →
    Tendsto (fun k => Sig (Pk k) (nk k)) atTop (𝓝 W) →
    TendstoInDistribution (fun k ω => √(nk k : ℝ) • (bhat (nk k) ω - β (Pk k))) atTop id
      (fun k => Pr (Pk k) (nk k)) (multivariateGaussian 0 W)
  consistent : ∀ (nk : ℕ → ℕ) (Pk : ℕ → Cls) (W : Matrix J J ℝ), Tendsto nk atTop atTop →
    Tendsto (fun k => Sig (Pk k) (nk k)) atTop (𝓝 W) → ∀ U ∈ 𝓝 W,
    Tendsto (fun k => (Pr (Pk k) (nk k)).real {ω | (nk k : ℝ) • Vhat (nk k) ω ∉ U}) atTop (𝓝 0)

/-- Lower limit of the interval. -/
def lower (α : ℝ) (b : EuclideanSpace ℝ J) (V : Matrix J J ℝ) : ℝ :=
  max 0 ((subsets J).sup' subsets_nonempty fun S => ssum S b - crit (1 - α / 2) V * sd S V)

/-- Upper limit of the interval. -/
def upper (α : ℝ) (b : EuclideanSpace ℝ J) (V : Matrix J J ℝ) : ℝ :=
  max 0 ((subsets J).sup' subsets_nonempty fun S => ssum S b + zq (1 - α / 2) * sd S V)

/-- Outside the two error events `A_n` and `B_n` the interval covers. -/
theorem covers_of_good {α : ℝ} {β b : EuclideanSpace ℝ J} {V : Matrix J J ℝ}
    (hA : ∀ S ∈ subsets J, S = posSet β → ¬ zq (1 - α / 2) * sd S V < -ssum S (b - β))
    (hB : ¬ ∃ S ∈ subsets J, crit (1 - α / 2) V * sd S V < ssum S (b - β)) :
    lower α b V ≤ psiPos β ∧ psiPos β ≤ upper α b V := by
  have hsub : ∀ S : Finset J, ssum S (b - β) = ssum S b - ssum S β := fun S => by
    simp [ssum, sum_sub_distrib]
  constructor
  · refine max_le (psiPos_nonneg _) (sup'_le _ _ fun S hS => ?_)
    have h1 : ssum S (b - β) ≤ crit (1 - α / 2) V * sd S V := by
      by_contra h; exact hB ⟨S, hS, not_le.1 h⟩
    rw [hsub] at h1
    linarith [ssum_le_psiPos S (β : J → ℝ)]
  · rcases (posSet (β : J → ℝ)).eq_empty_or_nonempty with he | hne
    · have : psiPos (β : J → ℝ) = 0 := by rw [← ssum_posSet, he]; simp [ssum]
      rw [this]; exact le_max_left _ _
    · have hS := mem_subsets.2 hne
      have h1 := not_lt.1 (hA _ hS rfl)
      rw [hsub, ssum_posSet] at h1
      refine le_max_of_le_right (le_trans ?_ (le_sup' _ hS))
      simp only
      linarith

omit [Nonempty J] in
/-- Common part of the bounds for `A_n` and `B_n`. `ℓ i` are continuous statistics of the
scaled estimation error and `h i` thresholds that are lower semicontinuous at the limit. -/
theorem eventually_error_lt {ι : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {Q : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (Q k)]
    {X : ∀ k, Ω k → EuclideanSpace ℝ J} {Vk : ∀ k, Ω k → Matrix J J ℝ} {W : Matrix J J ℝ}
    (hX : TendstoInDistribution X atTop id Q (multivariateGaussian 0 W))
    (hpsd : ∀ k ω, (Vk k ω).PosSemidef)
    (hVk : ∀ U ∈ 𝓝 W, Tendsto (fun k => (Q k).real {ω | Vk k ω ∉ U}) atTop (𝓝 0))
    (F : Finset ι) {ℓ : ι → EuclideanSpace ℝ J → ℝ} (hℓ : ∀ i, Continuous (ℓ i))
    {h : ι → Matrix J J ℝ → ℝ}
    (hh : ∀ i ∈ F, ∀ δ > 0, ∀ᶠ V in 𝓝[{V | V.PosSemidef}] W, h i W - δ ≤ h i V) {a : ℝ}
    (hbound : (gauss W : Measure (EuclideanSpace ℝ J)).real {x | ∃ i ∈ F, h i W ≤ ℓ i x} < a) :
    ∀ᶠ k in atTop, (Q k).real {ω | ∃ i ∈ F, h i (Vk k ω) < ℓ i (X k ω)} < a := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hbound
  let C : ℝ → Set (EuclideanSpace ℝ J) := fun δ => {x | ∃ i ∈ F, h i W - δ ≤ ℓ i x}
  have hid : (multivariateGaussian (0 : EuclideanSpace ℝ J) W).map id
      = multivariateGaussian (0 : EuclideanSpace ℝ J) W := Measure.map_id
  have hlaw := tendsto_of_measure_eq (b := gauss W) hX.tendsto hid
  obtain ⟨δ, hδ, hev⟩ := eventually_real_lt hlaw (C := C) (a := b)
    (fun δ => by
      have : C δ = ⋃ i ∈ F, {x | h i W - δ ≤ ℓ i x} := by ext; simp [C]
      rw [this]
      exact isClosed_biUnion_finset fun i _ => isClosed_le continuous_const (hℓ i))
    (fun δ δ' hd x ⟨i, hi, hx⟩ => ⟨i, hi, by linarith⟩)
    (fun x hx => by
      -- finitely many indices, so one of them works for all small `δ`
      by_contra hne
      have hall : ∀ i ∈ F, ℓ i x < h i W := fun i hi => by
        by_contra hge
        exact hne ⟨i, hi, by simpa using not_lt.1 hge⟩
      rcases F.eq_empty_or_nonempty with rfl | hF
      · obtain ⟨i, hi, -⟩ := hx 1 one_pos
        simp at hi
      · let m := F.inf' hF fun i => h i W - ℓ i x
        have hm : 0 < m := (lt_inf'_iff _).2 fun i hi => sub_pos.2 (hall i hi)
        obtain ⟨i, hi, hle⟩ := hx (m / 2) (by positivity)
        have : m ≤ h i W - ℓ i x := inf'_le _ hi
        linarith)
    (by simpa [C] using hb1)
  -- the event that the thresholds are not yet close to their limits
  have hU : ∀ᶠ V in 𝓝[{V | V.PosSemidef}] W, ∀ i ∈ F, h i W - δ ≤ h i V :=
    (Finset.eventually_all F).2 fun i hi => hh i hi δ hδ
  obtain ⟨U, hUW, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  filter_upwards [hev, (hVk U hUW).eventually_lt_const (sub_pos.2 hb2)] with k hk1 hk2
  have hsub : {ω | ∃ i ∈ F, h i (Vk k ω) < ℓ i (X k ω)} ⊆ X k ⁻¹' C δ ∪ {ω | Vk k ω ∉ U} := by
    rintro ω ⟨i, hi, hlt⟩
    by_cases hin : Vk k ω ∈ U
    · exact Or.inl ⟨i, hi, (hUsub ⟨hin, hpsd k ω⟩ i hi).trans hlt.le⟩
    · exact Or.inr hin
  have hCm : MeasurableSet (C δ) := by
    have : C δ = ⋃ i ∈ F, {x | h i W - δ ≤ ℓ i x} := by ext; simp [C]
    rw [this]
    exact (isClosed_biUnion_finset fun i _ =>
      isClosed_le continuous_const (hℓ i)).measurableSet
  have h1 : (Q k).real (X k ⁻¹' C δ) < b := by
    have h0 : ((Q k).map (X k)).real (C δ) < b := hk1
    rw [measureReal_def, Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable k) hCm] at h0
    exact h0
  calc (Q k).real _ ≤ (Q k).real (X k ⁻¹' C δ ∪ {ω | Vk k ω ∉ U}) := measureReal_mono hsub
    _ ≤ (Q k).real (X k ⁻¹' C δ) + (Q k).real {ω | Vk k ω ∉ U} := measureReal_union_le _ _
    _ < a := by linarith

section Main
variable {Cls : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {Pr : Cls → ∀ n, Measure (Ω n)} [∀ P n, IsProbabilityMeasure (Pr P n)]
  {β : Cls → EuclideanSpace ℝ J} {bhat : ∀ n, Ω n → EuclideanSpace ℝ J}
  {Vhat : ∀ n, Ω n → Matrix J J ℝ} {Sig : Cls → ℕ → Matrix J J ℝ} {K : Set (Matrix J J ℝ)}

/-- The union of the two error events `A_n` and `B_n`. -/
def errorEvent (α : ℝ) (β b : EuclideanSpace ℝ J) (V : Matrix J J ℝ) : Prop :=
  (∃ S ∈ subsets J, S = posSet β ∧ zq (1 - α / 2) * sd S V < -ssum S (b - β)) ∨
    ∃ S ∈ subsets J, crit (1 - α / 2) V * sd S V < ssum S (b - β)

/-- Every sequence has a subsequence along which `A_n` and `B_n` together have probability below
`α + ε`. The proof bounds each of them by `α / 2 + ε / 2`. -/
theorem error_along_sequence (H : UniformNormal Pr β bhat Vhat Sig K) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) {nk : ℕ → ℕ} {Pk : ℕ → Cls} (hnk : Tendsto nk atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ k in atTop,
      (Pr (Pk (φ k)) (nk (φ k))).real
        {ω | errorEvent α (β (Pk (φ k))) (bhat (nk (φ k)) ω) (Vhat (nk (φ k)) ω)} < α + ε := by
  obtain ⟨W, hWK, φ, hφ, hlim⟩ := H.compact.tendsto_subseq fun k => H.mem (Pk k) (nk k)
  refine ⟨φ, hφ, ?_⟩
  have hW := H.posDef W hWK
  have hnφ : Tendsto (fun k => nk (φ k)) atTop atTop := hnk.comp hφ.tendsto_atTop
  have hX := H.normal (fun k => nk (φ k)) (fun k => Pk (φ k)) W hnφ hlim
  have hV := H.consistent (fun k => nk (φ k)) (fun k => Pk (φ k)) W hnφ hlim
  have hpsd : ∀ k ω, ((nk (φ k) : ℝ) • Vhat (nk (φ k)) ω).PosSemidef := fun k ω =>
    (H.psd _ _).smul (Nat.cast_nonneg _)
  have ha : 0 < 1 - α / 2 := by linarith
  have ha1 : 1 - α / 2 < 1 := by linarith
  have hssum : ∀ S : Finset J, Continuous fun x : EuclideanSpace ℝ J => ssum S x := fun S => by
    unfold ssum; fun_prop
  -- upper limit, for every fixed subset
  have hA : ∀ᶠ k in atTop, ∀ S ∈ subsets J, (Pr (Pk (φ k)) (nk (φ k))).real
      {ω | ∃ T ∈ ({S} : Finset (Finset J)), zq (1 - α / 2) * sd T ((nk (φ k) : ℝ) • Vhat (nk (φ k)) ω)
        < -ssum T (√(nk (φ k) : ℝ) • (bhat (nk (φ k)) ω - β (Pk (φ k))))} < α / 2 + ε / 2 := by
    refine (Finset.eventually_all _).2 fun S hS => ?_
    refine eventually_error_lt hX hpsd hV {S} (ℓ := fun T x => -ssum T x)
      (h := fun T V => zq (1 - α / 2) * sd T V) (fun T => (hssum T).neg) (fun T _ δ hδ => ?_) ?_
    · have : Tendsto (fun V => zq (1 - α / 2) * sd T V) (𝓝[{V | V.PosSemidef}] W)
          (𝓝 (zq (1 - α / 2) * sd T W)) :=
        (((continuous_sd T).const_mul _).tendsto W).mono_left nhdsWithin_le_nhds
      filter_upwards [this.eventually_const_lt (sub_lt_self _ hδ)] with V hV using hV.le
    · have := gauss_tail_neg ha1 hW (mem_subsets.1 hS)
      simp only [mem_singleton, exists_eq_left]
      linarith
  -- lower limit, all subsets at once
  have hB : ∀ᶠ k in atTop, (Pr (Pk (φ k)) (nk (φ k))).real
      {ω | ∃ S ∈ subsets J, crit (1 - α / 2) ((nk (φ k) : ℝ) • Vhat (nk (φ k)) ω)
          * sd S ((nk (φ k) : ℝ) • Vhat (nk (φ k)) ω)
        < ssum S (√(nk (φ k) : ℝ) • (bhat (nk (φ k)) ω - β (Pk (φ k))))} < α / 2 + ε / 2 := by
    refine eventually_error_lt hX hpsd hV (subsets J) (ℓ := fun S x => ssum S x)
      (h := fun S V => crit (1 - α / 2) V * sd S V) hssum (fun S hS δ hδ => ?_) ?_
    · -- lower semicontinuity of `c_a(V) σ_S(V)`
      have hsW := sd_pos (mem_subsets.1 hS) hW
      set c := crit (1 - α / 2) W
      have hδ' : 0 < δ / (2 * sd S W) := by positivity
      have h1 := crit_lsc ha ha1 hW hδ'
      have h2 : Tendsto (fun V => (c - δ / (2 * sd S W)) * sd S V) (𝓝[{V | V.PosSemidef}] W)
          (𝓝 ((c - δ / (2 * sd S W)) * sd S W)) :=
        (((continuous_sd S).const_mul _).tendsto W).mono_left nhdsWithin_le_nhds
      have h3 : c * sd S W - δ < (c - δ / (2 * sd S W)) * sd S W := by
        have : δ / (2 * sd S W) * sd S W = δ / 2 := by field_simp
        rw [sub_mul, this]; linarith
      filter_upwards [h1, h2.eventually_const_lt h3] with V hV1 hV2
      exact hV2.le.trans (mul_le_mul_of_nonneg_right hV1 (Real.sqrt_nonneg _))
    · have := gauss_tail ha1 hW
      linarith
  have hpos : ∀ᶠ k in atTop, 0 < nk (φ k) := hnφ.eventually_gt_atTop 0
  filter_upwards [hA, hB, hpos] with k hA hB hn
  have hn' : (0 : ℝ) < nk (φ k) := by exact_mod_cast hn
  have hr : 0 < √(nk (φ k) : ℝ) := Real.sqrt_pos.2 hn'
  have hsc : ∀ (S : Finset J) (x : EuclideanSpace ℝ J), ssum S (√(nk (φ k) : ℝ) • x)
      = √(nk (φ k) : ℝ) * ssum S x := fun S x => by simp [ssum, mul_sum]
  set Q := Pr (Pk (φ k)) (nk (φ k))
  set T := posSet (β (Pk (φ k)) : J → ℝ)
  -- the scaled events contain the original ones
  have e2 : {ω | ∃ S ∈ subsets J, crit (1 - α / 2) (Vhat (nk (φ k)) ω) * sd S (Vhat (nk (φ k)) ω)
        < ssum S (bhat (nk (φ k)) ω - β (Pk (φ k)))} ⊆ {ω | ∃ S ∈ subsets J,
      crit (1 - α / 2) ((nk (φ k) : ℝ) • Vhat (nk (φ k)) ω) * sd S ((nk (φ k) : ℝ) • Vhat (nk (φ k)) ω)
        < ssum S (√(nk (φ k) : ℝ) • (bhat (nk (φ k)) ω - β (Pk (φ k))))} := by
    rintro ω ⟨S, hS, hlt⟩
    refine ⟨S, hS, ?_⟩
    rw [crit_smul _ (H.psd _ _) hn', sd_smul S _ hn'.le, hsc]
    nlinarith
  by_cases hT : T ∈ subsets J
  · have hA' := hA T hT
    have e1 : {ω | ∃ S ∈ subsets J, S = T ∧ zq (1 - α / 2) * sd S (Vhat (nk (φ k)) ω)
          < -ssum S (bhat (nk (φ k)) ω - β (Pk (φ k)))} ⊆ {ω | ∃ S ∈ ({T} : Finset (Finset J)),
        zq (1 - α / 2) * sd S ((nk (φ k) : ℝ) • Vhat (nk (φ k)) ω)
          < -ssum S (√(nk (φ k) : ℝ) • (bhat (nk (φ k)) ω - β (Pk (φ k))))} := by
      rintro ω ⟨S, -, rfl, hlt⟩
      refine ⟨_, mem_singleton_self _, ?_⟩
      rw [sd_smul _ _ hn'.le, hsc]
      nlinarith
    calc Q.real {ω | errorEvent α (β (Pk (φ k))) (bhat (nk (φ k)) ω) (Vhat (nk (φ k)) ω)}
        ≤ Q.real (_ ∪ _) := measureReal_mono fun ω hω => hω.imp (fun h => e1 h) (fun h => e2 h)
      _ ≤ _ := measureReal_union_le _ _
      _ < α + ε := by linarith
  · calc Q.real {ω | errorEvent α (β (Pk (φ k))) (bhat (nk (φ k)) ω) (Vhat (nk (φ k)) ω)}
        ≤ _ := measureReal_mono fun ω hω => hω.elim
          (fun ⟨S, hS, hST, _⟩ => absurd (show T ∈ subsets J by rw [hST] at hS; exact hS) hT) (fun h => e2 h)
      _ < α + ε := by linarith

/-- Uniform version: both errors together have probability below `α + ε` for all large
`n`, uniformly in `P`. -/
theorem error_uniform (H : UniformNormal Pr β bhat Vhat Sig K) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) : ∃ n0, ∀ n ≥ n0, ∀ P,
      (Pr P n).real {ω | errorEvent α (β P) (bhat n ω) (Vhat n ω)} < α + ε := by
  by_contra hcon
  push Not at hcon
  choose nk hnk Pk hPk using hcon
  have ht : Tendsto nk atTop atTop := tendsto_atTop_mono hnk tendsto_id
  obtain ⟨φ, -, hev⟩ := error_along_sequence H hα hα1 hε (Pk := Pk) ht
  obtain ⟨k, hk⟩ := hev.exists
  exact absurd (hPk (φ k)) (not_le.2 hk)

theorem covers_of_not_error {α : ℝ} {β b : EuclideanSpace ℝ J} {V : Matrix J J ℝ}
    (h : ¬ errorEvent α β b V) : lower α b V ≤ psiPos β ∧ psiPos β ≤ upper α b V :=
  covers_of_good (fun S hS hST hlt => h (Or.inl ⟨S, hS, hST, hlt⟩)) fun h' => h (Or.inr h')

/-- **Theorem 1**, in ε-form: coverage is at least `1 - α - ε` for all large `n`, uniformly in `P`. -/
theorem interval_uniform (H : UniformNormal Pr β bhat Vhat Sig K) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) : ∃ n0, ∀ n ≥ n0, ∀ P, 1 - α - ε ≤
      (Pr P n).real {ω | lower α (bhat n ω) (Vhat n ω) ≤ psiPos (β P) ∧
        psiPos (β P) ≤ upper α (bhat n ω) (Vhat n ω)} := by
  obtain ⟨n0, h0⟩ := error_uniform H hα hα1 hε
  refine ⟨n0, fun n hn P => ?_⟩
  set G := {ω | lower α (bhat n ω) (Vhat n ω) ≤ psiPos (β P) ∧ psiPos (β P) ≤ upper α (bhat n ω) (Vhat n ω)}
  set B := {ω | errorEvent α (β P) (bhat n ω) (Vhat n ω)}
  have hcov : (Set.univ : Set (Ω n)) ⊆ G ∪ B := fun ω _ => by
    by_cases hB : errorEvent α (β P) (bhat n ω) (Vhat n ω)
    · exact Or.inr hB
    · exact Or.inl (covers_of_not_error hB)
  have h1 : (Pr P n).real Set.univ ≤ (Pr P n).real G + (Pr P n).real B :=
    (measureReal_mono hcov).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h1
  linarith [h0 n hn P]

/-- **Theorem 1**, as stated: the limit inferior of the smallest coverage is at least `1 - α`. -/
theorem interval_liminf [Nonempty Cls] (H : UniformNormal Pr β bhat Vhat Sig K) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) : 1 - α ≤ liminf (fun n => ⨅ P, (Pr P n).real
      {ω | lower α (bhat n ω) (Vhat n ω) ≤ psiPos (β P) ∧
        psiPos (β P) ≤ upper α (bhat n ω) (Vhat n ω)}) atTop := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n0, h0⟩ := interval_uniform H hα hα1 hε
  have hev : ∀ᶠ n in atTop, 1 - α - ε ≤ ⨅ P, (Pr P n).real
      {ω | lower α (bhat n ω) (Vhat n ω) ≤ psiPos (β P) ∧
        psiPos (β P) ≤ upper α (bhat n ω) (Vhat n ω)} := by
    filter_upwards [eventually_ge_atTop n0] with n hn
    exact le_ciInf fun P => h0 n hn P
  have hb : IsCoboundedUnder (· ≥ ·) atTop (fun n => ⨅ P, (Pr P n).real
      {ω | lower α (bhat n ω) (Vhat n ω) ≤ psiPos (β P) ∧
        psiPos (β P) ≤ upper α (bhat n ω) (Vhat n ω)}) := by
    refine IsBoundedUnder.isCoboundedUnder_ge (isBoundedUnder_of ⟨1, fun n => ?_⟩)
    exact (ciInf_le ⟨0, by rintro _ ⟨P, rfl⟩; exact measureReal_nonneg⟩ (Classical.arbitrary Cls)).trans
      measureReal_le_one
  linarith [le_liminf_of_le hb hev]

omit [Nonempty J] in
/-- Assumption 2 for `(β̂, V̂)` gives Assumption 2 for `(-β̂, V̂)`. -/
theorem UniformNormal.neg (H : UniformNormal Pr β bhat Vhat Sig K) :
    UniformNormal Pr (fun P => -β P) (fun n ω => -bhat n ω) Vhat Sig K where
  psd := H.psd
  compact := H.compact
  posDef := H.posDef
  mem := H.mem
  consistent := H.consistent
  normal nk Pk W hnk hW := by
    have h := H.normal nk Pk W hnk hW
    have hWK : W ∈ K := H.compact.isClosed.mem_of_tendsto hW (Eventually.of_forall fun k => H.mem _ _)
    have h2 := h.continuous_comp (g := fun x : EuclideanSpace ℝ J => -x) continuous_neg
    have hX : ∀ k, (fun x : EuclideanSpace ℝ J => -x) ∘ (fun ω => √(nk k : ℝ) • (bhat (nk k) ω - β (Pk k)))
        = fun ω => √(nk k : ℝ) • (-bhat (nk k) ω - -β (Pk k)) := fun k => by
      funext ω
      simp only [Function.comp, ← smul_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub]
    have hlaw : (multivariateGaussian (0 : EuclideanSpace ℝ J) W).map (fun x => -x)
        = multivariateGaussian 0 W := by
      have := map_smul_gaussian (H.posDef W hWK).posSemidef (-1)
      simpa using this
    have hfun : (fun k => (fun x : EuclideanSpace ℝ J => -x) ∘
          (fun ω => √(nk k : ℝ) • (bhat (nk k) ω - β (Pk k))))
        = fun k ω => √(nk k : ℝ) • (-bhat (nk k) ω - -β (Pk k)) := funext hX
    rw [hfun] at h2
    refine ⟨h2.forall_aemeasurable, by fun_prop, ?_⟩
    have hid : (multivariateGaussian (0 : EuclideanSpace ℝ J) W).map
        ((fun x : EuclideanSpace ℝ J => -x) ∘ id)
        = (multivariateGaussian (0 : EuclideanSpace ℝ J) W).map id := by
      change (multivariateGaussian (0 : EuclideanSpace ℝ J) W).map (fun x => -x)
        = (multivariateGaussian (0 : EuclideanSpace ℝ J) W).map id
      exact hlaw.trans Measure.map_id.symm
    exact tendsto_of_measure_eq h2.tendsto hid

/-- Coverage of `ψ⁺(-β)` is coverage of `ψ⁻(β)` by the reflected interval. -/
theorem neg_covers {α : ℝ} {b0 b : EuclideanSpace ℝ J} {V : Matrix J J ℝ}
    (h : ¬ errorEvent α (-b0) (-b) V) : -upper α (-b) V ≤ psiNeg b0 ∧ psiNeg b0 ≤ -lower α (-b) V := by
  obtain ⟨ha, hb⟩ := covers_of_not_error h
  have h1 : psiNeg (b0 : J → ℝ) = -psiPos ((-b0 : EuclideanSpace ℝ J) : J → ℝ) := psiNeg_eq _
  constructor <;> rw [h1] <;> linarith

/-- **Theorem 1**, negative partial effect. -/
theorem interval_uniform_neg (H : UniformNormal Pr β bhat Vhat Sig K) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) : ∃ n0, ∀ n ≥ n0, ∀ P, 1 - α - ε ≤
      (Pr P n).real {ω | -upper α (-bhat n ω) (Vhat n ω) ≤ psiNeg (β P) ∧
        psiNeg (β P) ≤ -lower α (-bhat n ω) (Vhat n ω)} := by
  obtain ⟨n0, h0⟩ := error_uniform H.neg hα hα1 hε
  refine ⟨n0, fun n hn P => ?_⟩
  set G := {ω | -upper α (-bhat n ω) (Vhat n ω) ≤ psiNeg (β P) ∧
    psiNeg (β P) ≤ -lower α (-bhat n ω) (Vhat n ω)}
  set B := {ω | errorEvent α (-β P) (-bhat n ω) (Vhat n ω)}
  have hcov : (Set.univ : Set (Ω n)) ⊆ G ∪ B := fun ω _ => by
    by_cases hB : errorEvent α (-β P) (-bhat n ω) (Vhat n ω)
    · exact Or.inr hB
    · exact Or.inl (neg_covers hB)
  have h1 : (Pr P n).real Set.univ ≤ (Pr P n).real G + (Pr P n).real B :=
    (measureReal_mono hcov).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h1
  linarith [h0 n hn P]

/-- **Theorem 1**, joint coverage of both partial effects (Bonferroni). -/
theorem interval_uniform_joint (H : UniformNormal Pr β bhat Vhat Sig K) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) : ∃ n0, ∀ n ≥ n0, ∀ P, 1 - 2 * α - ε ≤
      (Pr P n).real {ω | (lower α (bhat n ω) (Vhat n ω) ≤ psiPos (β P) ∧
          psiPos (β P) ≤ upper α (bhat n ω) (Vhat n ω)) ∧
        (-upper α (-bhat n ω) (Vhat n ω) ≤ psiNeg (β P) ∧
          psiNeg (β P) ≤ -lower α (-bhat n ω) (Vhat n ω))} := by
  obtain ⟨n1, h1⟩ := error_uniform H hα hα1 (half_pos hε)
  obtain ⟨n2, h2⟩ := error_uniform H.neg hα hα1 (half_pos hε)
  refine ⟨max n1 n2, fun n hn P => ?_⟩
  set G := {ω | (lower α (bhat n ω) (Vhat n ω) ≤ psiPos (β P) ∧
      psiPos (β P) ≤ upper α (bhat n ω) (Vhat n ω)) ∧
    (-upper α (-bhat n ω) (Vhat n ω) ≤ psiNeg (β P) ∧
      psiNeg (β P) ≤ -lower α (-bhat n ω) (Vhat n ω))}
  set B1 := {ω | errorEvent α (β P) (bhat n ω) (Vhat n ω)}
  set B2 := {ω | errorEvent α (-β P) (-bhat n ω) (Vhat n ω)}
  have hcov : (Set.univ : Set (Ω n)) ⊆ G ∪ (B1 ∪ B2) := fun ω _ => by
    by_cases hB1 : errorEvent α (β P) (bhat n ω) (Vhat n ω)
    · exact Or.inr (Or.inl hB1)
    · by_cases hB2 : errorEvent α (-β P) (-bhat n ω) (Vhat n ω)
      · exact Or.inr (Or.inr hB2)
      · exact Or.inl ⟨covers_of_not_error hB1, neg_covers hB2⟩
  have h3 : (Pr P n).real Set.univ ≤ (Pr P n).real G + ((Pr P n).real B1 + (Pr P n).real B2) :=
    (measureReal_mono hcov).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
  rw [probReal_univ] at h3
  have h4 := h1 n ((le_max_left _ _).trans hn) P
  have h5 := h2 n ((le_max_right _ _).trans hn) P
  linarith
end Main

/-! ### Assumption 2 can be satisfied -/

/-- Law of an estimator that is exactly `N(b, V / n)`. -/
def exactLaw (V : Matrix J J ℝ) (b : EuclideanSpace ℝ J) (n : ℕ) : Measure (EuclideanSpace ℝ J) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ J) V).map fun x => b + (√(n : ℝ))⁻¹ • x

instance (V : Matrix J J ℝ) (b : EuclideanSpace ℝ J) (n : ℕ) : IsProbabilityMeasure (exactLaw V b n) :=
  isProb_map (by fun_prop)

omit [Nonempty J] in
/-- Assumption 2 is not vacuous. It holds for an estimator that is exactly normal, uniformly
over **all** coefficient vectors `b`, so also over those with entries at or near zero. -/
theorem uniformNormal_exact {V : Matrix J J ℝ} (hV : V.PosDef) :
    UniformNormal (exactLaw V) (fun b => b) (fun _ x => x) (fun n _ => ((n : ℝ))⁻¹ • V)
      (fun _ _ => V) {V} where
  psd n _ := hV.posSemidef.smul (by positivity)
  compact := isCompact_singleton
  posDef U hU := by rw [Set.mem_singleton_iff.1 hU]; exact hV
  mem _ _ := rfl
  normal nk Pk W hnk hW := by
    have hWV : W = V := tendsto_nhds_unique hW tendsto_const_nhds
    subst hWV
    refine ⟨fun k => by fun_prop, by fun_prop, ?_⟩
    have hev : ∀ᶠ k in atTop, (multivariateGaussian (0 : EuclideanSpace ℝ J) W).map id
        = (exactLaw W (Pk k) (nk k)).map
          (fun x : EuclideanSpace ℝ J => √(nk k : ℝ) • (x - Pk k)) := by
      filter_upwards [hnk.eventually_gt_atTop 0] with k hk
      unfold exactLaw
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext x
      have : √(nk k : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hk)).ne'
      simp [smul_smul, mul_inv_cancel₀ this]
    exact tendsto_of_eventually_measure_eq hev
  consistent nk Pk W hnk hW U hU := by
    have hWV : W = V := tendsto_nhds_unique hW tendsto_const_nhds
    subst hWV
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hnk.eventually_gt_atTop 0] with k hk
    have h0 : (nk k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp [smul_smul, mul_inv_cancel₀ h0, mem_of_mem_nhds hU]

end WQS2i

/-! ### Axioms behind the main results

Each line should list only `propext`, `Classical.choice` and `Quot.sound`. -/

#print axioms WQS2i.identified_set
#print axioms WQS2i.net_identified
#print axioms WQS2i.partial_effects_are_bounds
#print axioms WQS2i.shift_zero_iff_no_overlap
#print axioms WQS2i.published_isGLB
#print axioms WQS2i.published_not_attained
#print axioms WQS2i.isRepairedMin_iff
#print axioms WQS2i.exists_repairedMin_of_lassoMin
#print axioms WQS2i.exists_repairedMin
#print axioms WQS2i.repaired_tendsto
#print axioms WQS2i.psiPos_isGreatest
#print axioms WQS2i.psiNeg_eq
#print axioms WQS2i.interval_uniform
#print axioms WQS2i.interval_liminf
#print axioms WQS2i.interval_uniform_neg
#print axioms WQS2i.interval_uniform_joint
#print axioms WQS2i.uniformNormal_exact

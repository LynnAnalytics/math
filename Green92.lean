/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

/-!
# Green 92. Determinants and matrix powers for the trace count

For every natural number n, write T(n) = numTraces n. Two formulas using the
same integer matrix give the following bounds.

    A(n) / 2 ≤ T(n) ≤ 24 A(n),       S(n) ≤ T(n) ≤ S(n) + 1.

`Green92.green_92` uses the determinant ratio A(n) as the answer. Its definition
in section 1 involves only counts of embeddings of single subsequences. It has
no sample-size parameter and no optimization over decoders. Section 23 gives
the pointwise bound `green_92_all`, including the empty word.

Sections 28 and 29 use matrix powers to compute the integer S(n), called
`TraceBound.indexCount`. The stronger theorems `Green92.green_92_additive` and
`Green92.green_92_equivalent` give the second bound and T(n) / S(n) → 1.

## Formulas

Write N = 2^n and D = 4096 N³. Index rows and columns by nonnegative integer
vectors a indexed by the N binary words x of length n, with ∑ₓ aₓ ≤ D.
Write c(x,y) for the number of ways to obtain y as a subsequence of x.
For each row a and each shorter word y, form s = ∑ₓ aₓ c(x,y).
For s > 0, put bₓ = ⌊D aₓ c(x,y) / s⌋. Add s to the entry H(a,b) of an
initially zero matrix. Define

    B = D² I − (D/N) H,
    z(a) = (∑ₓ aₓ)² − ∑ₓ aₓ²,
    A(n) = maxᵢ |det(B with column i replaced by z)| / |det B|.

The integer determinant in the denominator is nonzero by `TraceBound.volume_pos`.
Equivalently A(n) is the largest entry of the solution of B v = z.
For the second formula set

    P = H / (ND),
    q(a) = (∑ₓ aₓ − maxₓ aₓ) / D,
    S(n) = #{0 ≤ j < 24 N | maxₐ (Pʲ q)(a) > 1/10}.

The dimension is binomial(D+N,N), so both formulas are expensive to evaluate.
Determining a simpler asymptotic growth rate in n remains open here.

## Proof

The matrix P = H/(ND) moves weights a/D to rounded conditional weights.
A full-length observation identifies x, so each row has sum at most 1 − 1/N.
The maximum principle gives v = ∑ₜ Pᵗ g with g = z/D² and 0 ≤ v ≤ N.

The t-th summand is at most twice the optimal average error for the weights
a/D. In the other direction, for any probability vector p the average error
after t observations is at most the summand at ⌊Dp⌋ plus (t+2)N/D.
These are `term_le_risk` and `risk_le_term`. They use monotonicity of optimal
average error in each weight and the loss of at most 1/D per coordinate.

Averaging over times through ⌊24 A(n)⌋ bounds the error for every prior by
less than 1/20. Convex separation and deterministic rounding give a single
decoder with worst-case error at most 1/10. Conversely a successful decoder
using T observations can be amplified on three independent blocks. Summation
of its error bounds gives v ≤ 2T. Section 10 identifies the product law
used in the proof with the exact mask count in Formal Conjectures.

## Other forms of the bounds

Sections 13 and 14 give a second characterization in dimension N. Write Cᵧ
for the diagonal matrix with entries c(x,y), now including full-length y.
Let B(n) be the supremum of c − f(p) over probability vectors p, real c
and seminorms f on ℝᴺ satisfying both inequalities for every u ≥ 0,

    c ‖u‖∞ ≤ f(u),
    ∑ᵧ f(Cᵧ u) ≤ N (f(u) + ‖u‖₁ − ‖u‖∞).

Then `green_92_norm_bounds` gives (20/29) B(n) ≤ numTraces n ≤ 20 B(n).
Any one feasible seminorm and vector yield a lower bound. The converse
uses sums of sup norms after diagonal scaling, one for each observation block.
Theorem `normValue_le_iff` identifies B(n) exactly with the supremum over
priors of the cumulative optimal average error.

Section 15 only compares pairs of words. With δ(n) the least squared
Hellinger distance in the convention 1 − affinity, `green_92_pair_bounds` gives

    2 / (5 δ(n)) ≤ numTraces n ≤ ⌈log(10 N) / δ(n)⌉.

Sections 16 to 22 give explicit estimates directly in n. The upper estimate
uses the mean polynomial, following [Nazarov and Peres](https://arxiv.org/abs/1612.03599)
and [De, O'Donnell and Servedio](https://arxiv.org/abs/1612.03148). A finite product
of rotations lets us apply the maximum modulus principle on a disk tangent
to the unit circle. Moving a single 1 at the midpoint gives the lower estimate
by comparing adjacent binomial laws. The conclusions are

    green_92_mean_upper     numTraces n ≤ ⌈exp(128 n^(1/3))⌉,
    green_92_linear_lower   13 n / 20 ≤ numTraces n.

Section 23 proves A(0) = T(0) = 0, A(1) = 1 and T(1) = 4.

## The additive bound

The orbit of q under P approximates optimal average error with an error at
most (j+1)N/D after j steps. No j ≥ T(n) is counted by S(n). For the converse,
if j < 24 N is uncounted, every prior has optimal average error at most
1/10 + 1/(24 N). Theorem `TraceBound.within_one` gives T(n) ≤ j+1.

The extra trace identifies the input with probability at least 1/N. Convex
separation then gives one randomized rule with error below 1/10 − 1/(32 N)
on every input. For n ≥ 2 each particular batch of j+1 observations has
probability at most 1/(32 N). To prove this we bound its probability by that
of its vector of lengths. Two words differing by a swap force j ≥ 6. For
n ≥ 10 the midpoint comparison also forces 20 j ≥ 13 n.

Section 24 uses Hall’s theorem to assign distinct observations to the
inputs. On each upper level set of its row of probabilities, each input gets
at least the floor of its fractional assignment. Summing this discrepancy
over levels bounds the increase in error by the largest atom of that row.
This pays for deterministic rounding. Lengths zero and one are handled
separately.

## Estimating the answer without building the determinant

Sections 30 to 33 give a randomized algorithm with two settings. For every
n and s uniform on `TraceBound.Estimate.Table C n`, write e = estimate C s.
Theorems `green_92_estimator_precise` and `green_92_estimator` give

    C = precise n       Pr[e ≤ T(n) ≤ e + 1] ≥ 99/100,
    C = coarse          Pr[T(n) ≤ e ≤ 3 T(n)] ≥ 99/100.

The randomness is internal to the calculation. The estimator needs only n
and a table of fair bits. It never requests traces of an unknown word.

Try budgets m from 0 through 72 N. Start each with all weights w(x) = 1.
In each of k rounds, draw m independent masks, shared by
all inputs x. For the outputs yⱼ of x under these masks, choose z maximizing
w(z) ∏ⱼ c(z,yⱼ), breaking ties lexicographically. Multiply w(x) by b if z = x
and by b+1 otherwise, updating all weights simultaneously. Accept m when
∑ₓ w(x) ≤ λᵏ. All comparisons use integer arithmetic.

    precise n     b = 6 N,  k = 20 b² (2n + 14),  λ = b + 1/10 + 1/(16 b),
    coarse        b = 4,    k = 1210 (2n + 14),   λ = 121/30.

Return the first accepted m, with zero as a fallback. The two error estimates
use total weight and a weighted geometric mean of inverse weights, respectively.
The number of trials, masks and arithmetic operations is polynomial in N = 2^n.
These costs are for estimating the sample count.

## Small examples

Section 34 verifies both endpoints of the additive bound. At n = 1, a
deterministic decoder must commit to one of the inputs on all-empty traces.
At n = 2, a rule using six traces succeeds on at least 3709 of the 4096
mask sequences for each input. The swap argument excludes five traces.

    n           0   1   2
    S(n)        0   3   6
    T(n)        0   4   6

## Source

The definitions of `trace`, `successProb` and `numTraces` and the statement of
`green_92` are from [Formal Conjectures, Green 92](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/GreensOpenProblems/92.lean).
This standalone version fills the answer and supplies the proof. It uses Lean and
Mathlib v4.33.1. Run `lake env lean Green92.lean` in a matching Mathlib project.

Ben Green, [100 open problems, problem 92](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.92).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Green92

/--
`trace x S` is the trace of the string `x` that keeps the bits in the positions of `S` and
deletes the others, read in order.
-/
def trace {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) : List Bool :=
  ((List.finRange n).filter fun i ↦ decide (i ∈ S)).map x

open scoped Classical in
/--
`successProb R x` is the probability that the decoder `R` returns `x` when it is applied to `m`
independent traces of `x`. Each bit is kept independently with probability $1/2$, so the family
`S : Fin m → Finset (Fin n)` of sets of kept positions is uniformly distributed.
-/
noncomputable def successProb {n m : ℕ} (R : (Fin m → List Bool) → Fin n → Bool)
    (x : Fin n → Bool) : ℝ :=
  (Finset.univ.filter fun (S : Fin m → Finset (Fin n)) ↦ R (fun j ↦ trace x (S j)) = x).card /
    (Fintype.card (Fin m → Finset (Fin n)) : ℝ)

/--
`numTraces n` is the least number $m$ of traces such that some decoder recovers every string
$x \in \{0,1\}^n$ from $m$ independent traces with probability at least $0.9$.

Such an $m$ exists: a single trace keeps all bits with probability $2^{-n}$, so a decoder that
returns a trace of full length, if there is one, succeeds with probability at least
$1 - (1 - 2^{-n})^m$. Hence the `sInf` is a minimum.
-/
noncomputable def numTraces (n : ℕ) : ℕ :=
  sInf {m | ∃ R : (Fin m → List Bool) → Fin n → Bool,
    ∀ x, (9 / 10 : ℝ) ≤ successProb R x}

end Green92

/- ## 1. The integer matrix and its column replacements -/

namespace TraceBound
open Finset

variable (X : Type) [Fintype X]

def mesh : ℕ := 4096 * Fintype.card X ^ 3

abbrev State := {a : X → Fin (mesh X + 1) // ∑ i, (a i).val ≤ mesh X}

instance : Nonempty (State X) := ⟨⟨fun _ => 0, by simp⟩⟩

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Mask (n : ℕ) := Finset (Fin n)

/-- All possible retained strings, including the empty word. -/
def alphabet (n : ℕ) : Finset (List Bool) :=
  univ.image fun z : Word n × Mask n => Green92.trace z.1 z.2

abbrev Letter (n : ℕ) := ↥(alphabet n)

variable {n : ℕ}

def emit (x : Word n) (s : Mask n) : Letter n :=
  ⟨Green92.trace x s, mem_image.mpr ⟨(x, s), mem_univ _, rfl⟩⟩

/-- The number of embeddings of y as a subsequence of x. -/
def countSub (x : Word n) (y : Letter n) : ℕ :=
  (univ.filter fun s : Mask n => emit x s = y).card

abbrev Grid (n : ℕ) := State (Word n)

/-- The total number of embeddings in a multiset containing aₓ copies of x. -/
def score (a : Grid n) (y : Letter n) : ℕ :=
  ∑ x, (a.val x).val * countSub x y

/-- Integer contribution of y to H(a, b). A zero score contributes zero
regardless of the result of natural number division. -/
def edge (a b : Grid n) (y : Letter n) : ℕ :=
  if y.val.length = n then 0
  else if ∀ x, (a.val x).val * countSub x y * mesh (Word n) / score a y = (b.val x).val
    then score a y else 0

/-- B = D² I − (D/N) H. The multiplier 4096 · (2^n)² is exactly D/N. -/
def system (n : ℕ) : Matrix (Grid n) (Grid n) ℤ :=
  Matrix.of fun a b =>
    (if a = b then (mesh (Word n) : ℤ)^2 else 0) -
      4096 * ((2 : ℤ)^n)^2 * ∑ y, (edge a b y : ℤ)

/-- Number of ordered pairs of copies whose underlying words differ. -/
def column (a : Grid n) : ℤ :=
  (∑ x, ((a.val x).val : ℤ)) ^ 2 - ∑ x, ((a.val x).val : ℤ)^2

/-- Largest absolute determinant after replacing one column. -/
def topMinor (n : ℕ) : ℕ :=
  univ.sup fun a => ((system n).updateCol a column).det.natAbs

def volume (n : ℕ) : ℕ := (system n).det.natAbs

/-- A ratio of integers computed from subsequence counts.
Section 11 proves that the denominator is nonzero. -/
def formula (n : ℕ) : ℚ := topMinor n / (volume n : ℚ)

end TraceBound

/- ## 2. From small average loss for every prior to one worst-case rule -/

noncomputable section
namespace TraceBound
open Finset
open scoped Classical

variable {X Y : Type} [Fintype Y]

/-- Rows are possible inputs and columns are observations. -/
structure Law (X Y : Type) [Fintype Y] where
  prob : X → Y → ℝ
  nn : ∀ x y, 0 ≤ prob x y
  total : ∀ x, ∑ y, prob x y = 1

def mass [Fintype X] (p : X → ℝ) : ℝ := ∑ x, p x

def miss (x z : X) : ℝ := if z = x then 0 else 1

def err (P : Law X Y) (d : Y → X) (x : X) : ℝ :=
  ∑ y, P.prob x y * miss x (d y)

lemma miss_nn (x z : X) : 0 ≤ miss x z := by unfold miss; split <;> norm_num

lemma miss_le (x z : X) : miss x z ≤ 1 := by unfold miss; split <;> norm_num

lemma err_nn (P : Law X Y) (d : Y → X) (x : X) : 0 ≤ err P d x :=
  sum_nonneg fun y _ => mul_nonneg (P.nn x y) (miss_nn x (d y))

lemma err_le (P : Law X Y) (d : Y → X) (x : X) : err P d x ≤ 1 := by
  refine le_trans (b := ∑ y, P.prob x y) ?_ (P.total x).le
  exact sum_le_sum fun y _ => mul_le_of_le_one_right (P.nn _ _) (miss_le _ _)

def loss (P : Law X Y) (r : Y → X → ℝ) (x : X) : ℝ :=
  ∑ y, P.prob x y * (1 - r y x)

variable [Fintype X]

def randomized (r : Y → X → ℝ) : Prop :=
  (∀ y x, 0 ≤ r y x) ∧ (∀ y, ∑ x, r y x = 1)

def losses (P : Law X Y) : Set (X → ℝ) :=
  {v | ∃ r, randomized r ∧ v = loss P r}

lemma err_mem (P : Law X Y) (d : Y → X) : err P d ∈ losses P := by
  refine ⟨fun y x => if d y = x then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro y x
    dsimp
    split <;> norm_num
  · intro y
    simp
  · funext x
    unfold err loss
    refine sum_congr rfl fun y _ => ?_
    by_cases h : d y = x <;> simp [miss, h]

lemma convex_losses (P : Law X Y) : Convex ℝ (losses P) := by
  rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩ _ ⟨s, ⟨hs, hs'⟩, rfl⟩ a b ha hb hab
  refine ⟨fun y x => a * r y x + b * s y x, ⟨?_, ?_⟩, ?_⟩
  · exact fun y x => add_nonneg (mul_nonneg ha (hr _ _)) (mul_nonneg hb (hs _ _))
  · intro y
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hr', hs', mul_one, mul_one, hab]
  · funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, loss, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    linear_combination P.prob x y * hab

/-- An open coordinate box can be separated from a convex set of loss
vectors only by a functional with nonnegative coefficients. -/
lemma box_minimax [Nonempty X] (K : Set (X → ℝ)) (hK : Convex ℝ K)
    {u v : ℝ} (huv : u < v)
    (h : ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → mass p = 1 →
      ∃ l ∈ K, ∑ x, p x * l x ≤ u) :
    ∃ l ∈ K, ∀ x, l x < v := by
  let U := {z : X → ℝ | ∀ i, z i < v}
  have hop : IsOpen U := by
    have he : U = ⋂ i, {z : X → ℝ | z i < v} := by ext; simp [U]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have hco : Convex ℝ U := by
    intro z hz w hw a b ha hb hab i
    change a * z i + b * w i < v
    rcases ha.eq_or_lt with ha0|ha'
    · subst a
      rw [zero_add] at hab
      simpa [hab] using hw i
    calc
      _ < a * v + b * v :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hz i) ha')
          (mul_le_mul_of_nonneg_left (hw i).le hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  by_contra hno
  have hd : Disjoint U K := Set.disjoint_left.mpr fun _ hz hk => hno ⟨_, hk, hz⟩
  obtain ⟨f, t, hU, hK'⟩ := geometric_hahn_banach_open hco hop hK hd
  let base : X → ℝ := fun _ => u
  let e (i : X) : X → ℝ := Pi.single i 1
  let a := fun i => f (e i)
  have eval (z : X → ℝ) : f z = ∑ i, a i * z i := by
    have he : (∑ i, z i • e i) = z := by
      funext j
      simp [e, Finset.sum_apply, Pi.single_apply]
    calc
      _ = f (∑ i, z i • e i) := congrArg f he.symm
      _ = _ := by simp [map_sum, a, mul_comm]
  have ht := hU base (fun _ => huv)
  have ha (i : X) : 0 ≤ a i := by
    by_contra! hi
    let c := (t - f base) / (-a i)
    have hc : 0 ≤ c := div_nonneg (by linarith) (by linarith)
    have hz : base - c • e i ∈ U := by
      intro j
      change u - c * e i j < v
      have he : 0 ≤ e i j := by simp [e, Pi.single_apply]; split <;> norm_num
      exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg hc he)) huv
    have hb := hU _ hz
    rw [map_sub, map_smul, smul_eq_mul] at hb
    have hc' : c * (-a i) = t - f base := div_mul_cancel₀ _ (by linarith)
    change f base - c * a i < t at hb
    linarith
  have hpos : 0 < mass a := by
    by_contra! hh
    have hzero (i : X) : a i = 0 :=
      le_antisymm ((single_le_sum (f := a) (fun j _ => ha j) (mem_univ i)).trans hh) (ha i)
    let i := Classical.arbitrary X
    obtain ⟨l, hl, _⟩ := h (e i) (by
      intro j
      simp [e, Pi.single_apply]
      split <;> norm_num) (by simp [mass, e, Pi.single_apply])
    have hl' := hK' l hl
    simp [eval, hzero] at ht hl'
    linarith
  obtain ⟨l, hl, hl'⟩ := h (fun i => a i / mass a) (fun i => div_nonneg (ha i) hpos.le)
    (by unfold mass; rw [← sum_div]; exact div_self hpos.ne')
  simp only [div_mul_eq_mul_div, ← sum_div] at hl'
  have hlt : f l ≤ f base := by
    rw [eval, eval]
    simp only [base, ← sum_mul]
    exact (div_le_iff₀ hpos).mp hl' |>.trans_eq (mul_comm _ _)
  exact (lt_of_le_of_lt hlt ht).not_ge (hK' l hl)

variable [Nonempty X]

/-- Under every prior there is a decision of average error less than 1/20,
with uniform slack. Separation provides a randomized rule valid simultaneously
for all inputs. Choosing the most likely output at each observation at most
doubles each error. -/
lemma deterministic (P : Law X Y) {u : ℝ} (hu : u < 1 / 20)
    (h : ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → mass p = 1 →
      ∃ d : Y → X, ∑ x, p x * err P d x ≤ u) :
    ∃ d : Y → X, ∀ x, err P d x ≤ 1 / 10 := by
  obtain ⟨_, ⟨r, ⟨hr, hr'⟩, rfl⟩, hl⟩ := box_minimax _ (convex_losses P) hu (by
    intro p hp hs
    obtain ⟨d, hd⟩ := h p hp hs
    exact ⟨_, err_mem P d, hd⟩)
  choose d _ hd using fun y => exists_max_image univ (r y) univ_nonempty
  refine ⟨d, fun x => ?_⟩
  have hpt (y : Y) : miss x (d y) ≤ 2 * (1 - r y x) := by
    unfold miss
    split
    next =>
      have hle := (single_le_sum (f := r y) (fun i _ => hr y i) (mem_univ x)).trans_eq (hr' y)
      linarith
    next hne =>
      have hs := single_le_sum (s := univ.erase x) (f := r y)
        (fun i _ => hr y i) (mem_erase.mpr ⟨hne, mem_univ _⟩)
      have he := add_sum_erase univ (r y) (mem_univ x)
      rw [hr'] at he
      linarith [hd y x (mem_univ _)]
  calc
    err P d x ≤ 2 * loss P r x := by
      unfold err loss
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left (hpt y) (P.nn _ _)
    _ ≤ 1/10 := by linarith [hl x]

end TraceBound
end

/- ## 3. Bayes error for arbitrary weights and independent observations -/

noncomputable section
namespace TraceBound
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]

def peak (p : X → ℝ) := univ.sup' univ_nonempty p
def gap (p : X → ℝ) := mass p - peak p

lemma le_peak (p : X → ℝ) (x : X) : p x ≤ peak p := le_sup' p (mem_univ x)
lemma peak_eq (p : X → ℝ) : ∃ x, peak p = p x := by
  obtain ⟨x, _, hx⟩ := exists_mem_eq_sup' univ_nonempty p
  exact ⟨x, hx⟩

lemma gap_nn {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) : 0 ≤ gap p := by
  obtain ⟨x, hx⟩ := peak_eq p
  exact sub_nonneg.mpr (hx.trans_le (single_le_sum (f := p) (fun i _ => hp i) (mem_univ x)))

lemma gap_le {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) : gap p ≤ mass p := by
  obtain ⟨x, hx⟩ := peak_eq p
  exact sub_le_self _ (hx.symm ▸ hp x)

omit [Nonempty X] in
lemma test_loss (p : X → ℝ) (z : X) :
    ∑ x, p x * miss x z = mass p - p z := by
  have h (x : X) : p x * miss x z = p x - (if z = x then p x else 0) := by
    by_cases hx : z = x <;> simp [miss, hx]
  simp_rw [h]
  simp [mass, sum_sub_distrib]

/-- Error under a prior p, without requiring that its total mass be one. -/
def bayes (P : Law X Y) (p : X → ℝ) :=
  ∑ y, gap (fun x => p x * P.prob x y)

omit [Nonempty X] in
lemma decompose (P : Law X Y) (p : X → ℝ) (d : Y → X) :
    ∑ x, p x * err P d x =
    ∑ y, (mass (fun x => p x * P.prob x y) - p (d y) * P.prob (d y) y) := by
  simp only [err, mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => test_loss (fun x => p x * P.prob x y) (d y)

lemma bayes_le_err (P : Law X Y) (p : X → ℝ) (d : Y → X) :
    bayes P p ≤ ∑ x, p x * err P d x := by
  rw [decompose]
  exact sum_le_sum fun y _ =>
    sub_le_sub_left (le_peak (fun x => p x * P.prob x y) (d y)) _

lemma bayes_attained (P : Law X Y) (p : X → ℝ) :
    ∃ d : Y → X, bayes P p = ∑ x, p x * err P d x := by
  choose d hd using fun y => peak_eq (fun x => p x * P.prob x y)
  refine ⟨d, ?_⟩
  rw [decompose]
  unfold bayes gap
  exact sum_congr rfl fun y _ => congrArg (_ - ·) (hd y)

lemma bayes_nn (P : Law X Y) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) : 0 ≤ bayes P p :=
  sum_nonneg fun y _ => gap_nn (fun x => mul_nonneg (hp x) (P.nn x y))

lemma bayes_le_gap (P : Law X Y) (p : X → ℝ) : bayes P p ≤ gap p := by
  obtain ⟨z, hz⟩ := peak_eq p
  refine (bayes_le_err P p (fun _ => z)).trans_eq ?_
  have hc (x : X) : err P (fun _ => z) x = miss x z := by
    simp [err, ← sum_mul, P.total]
  simp only [hc, test_loss, gap, hz]

lemma bayes_mono (P : Law X Y) {p q : X → ℝ} (h : ∀ x, p x ≤ q x) :
    bayes P p ≤ bayes P q := by
  obtain ⟨d, hd⟩ := bayes_attained P q
  rw [hd]
  exact (bayes_le_err P p d).trans
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (err_nn _ _ _))

lemma bayes_lipschitz (P : Law X Y) {p q : X → ℝ} (h : ∀ x, p x ≤ q x) :
    bayes P q ≤ bayes P p + (mass q - mass p) := by
  obtain ⟨d, hd⟩ := bayes_attained P p
  rw [hd]
  unfold mass
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine (bayes_le_err P q d).trans (sum_le_sum fun x _ => ?_)
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr (h x)) (err_le P d x)]

lemma bayes_scale (P : Law X Y) (p : X → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    bayes P (fun x => c * p x) = c * bayes P p := by
  apply le_antisymm
  · obtain ⟨d, hd⟩ := bayes_attained P p
    rw [hd, mul_sum]
    simpa only [mul_assoc] using bayes_le_err P (fun x => c * p x) d
  · obtain ⟨d, hd⟩ := bayes_attained P (fun x => c * p x)
    rw [hd]
    simpa only [mul_assoc, mul_sum] using mul_le_mul_of_nonneg_left (bayes_le_err P p d) hc

/-- The law of a block of independent observations. -/
def batch (P : Law X Y) (m : ℕ) : Law X (Fin m → Y) where
  prob x t := ∏ i, P.prob x (t i)
  nn x t := prod_nonneg fun _ _ => P.nn _ _
  total x := by
    simpa [P.total] using
      (Fintype.prod_sum (ι := Fin m) (κ := fun _ => Y) fun _ y => P.prob x y).symm

def risk (P : Law X Y) (m : ℕ) (p : X → ℝ) := bayes (batch P m) p

lemma risk_zero (P : Law X Y) (p : X → ℝ) : risk P 0 p = gap p := by
  simp [risk, bayes, batch]

/-- Conditioning on one additional observation. -/
lemma risk_succ (P : Law X Y) (m : ℕ) (p : X → ℝ) :
    risk P (m+1) p = ∑ y, risk P m (fun x => p x * P.prob x y) := by
  unfold risk bayes
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Y)).sum_comp, Fintype.sum_prod_type]
  simp [batch, Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]

lemma risk_down (P : Law X Y) (p : X → ℝ) (m : ℕ) :
    risk P (m+1) p ≤ risk P m p := by
  induction m generalizing p with
  | zero =>
    rw [risk_zero, risk_succ]
    simpa only [risk_zero, bayes] using bayes_le_gap P p
  | succ m ih =>
    rw [risk_succ P (m+1), risk_succ P m]
    exact sum_le_sum fun _ _ => ih _

end TraceBound
end

/- ## 4. Amplification and summability of the remaining errors -/

noncomputable section
namespace TraceBound
open Finset
open scoped Classical

variable {X Y : Type} [Fintype Y]

def vote (x y z : X) := if x = y then x else z

lemma vote_err (i x y z : X) :
    miss i (vote x y z) ≤
      miss i x * miss i y + miss i x * miss i z + miss i y * miss i z := by
  by_cases h₁ : x = i <;> by_cases h₂ : y = i <;> by_cases h₃ : z = i <;>
    by_cases h : x = y <;> (simp [vote, miss, h, h₁, h₂, h₃] <;> grind)

def three (Y : Type) (m : ℕ) :
    (Fin m → Y) × (Fin m → Y) × (Fin m → Y) ≃ (Fin (m+(m+m)) → Y) :=
  (Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv m m)).trans (Fin.appendEquiv m (m+m))

lemma triple_prob (P : Law X Y) (m : ℕ) (x : X) (a b c : Fin m → Y) :
    (batch P (m+(m+m))).prob x (three Y m (a, b, c)) =
    (batch P m).prob x a * ((batch P m).prob x b * (batch P m).prob x c) := by
  change (∏ i, P.prob x (Fin.append a (Fin.append b c) i)) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, batch]

lemma triple_sum (P : Law X Y) (x : X) (f g h : Y → ℝ) :
    ∑ a, ∑ b, ∑ c, P.prob x a * (P.prob x b * P.prob x c) * (f a * g b * h c) =
    (∑ a, P.prob x a * f a) * (∑ b, P.prob x b * g b) * (∑ c, P.prob x c * h c) := by
  rw [mul_assoc (∑ a, P.prob x a * f a), sum_mul (s := univ) (f := fun b => P.prob x b * g b)]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  ring

lemma amplify (P : Law X Y) {m : ℕ} (d : (Fin m → Y) → X) :
    ∃ d' : (Fin (m+(m+m)) → Y) → X, ∀ x,
       err (batch P (m+(m+m))) d' x ≤ 3 * (err (batch P m) d x)^2 := by
  let D := fun z : (Fin m → Y) × (Fin m → Y) × (Fin m → Y) =>
    vote (d z.1) (d z.2.1) (d z.2.2)
  refine ⟨D ∘ (three Y m).symm, fun x => ?_⟩
  let Q := batch P m
  let f := fun a => miss x (d a)
  let g := fun _ : Fin m → Y => (1 : ℝ)
  unfold err
  rw [← (three Y m).sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, triple_prob, Function.comp_apply, Equiv.symm_apply_apply]
  calc
    _ ≤ ∑ a, ∑ b, ∑ c, Q.prob x a * (Q.prob x b * Q.prob x c) *
          (f a * f b * g c + f a * g b * f c + g a * f b * f c) := by
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (Q.nn _ _) (mul_nonneg (Q.nn _ _) (Q.nn _ _)))
        simpa [f, g, D] using vote_err x (d a) (d b) (d c)
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [triple_sum Q x f f g, triple_sum Q x f g f, triple_sum Q x g f f]
      simp only [g, mul_one, Q.total]
      unfold Q f
      ring

variable [Fintype X] [Nonempty X]

lemma risk_le_rule (P : Law X Y) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : mass p ≤ 1)
    {T : ℕ} (d : (Fin T → Y) → X) {ε : ℝ} (he : 0 ≤ ε)
    (hd : ∀ x, err (batch P T) d x ≤ ε) {t : ℕ} (ht : T ≤ t) :
    risk P t p ≤ ε := by
  have hm : Antitone (fun k => risk P k p) := antitone_nat_of_succ_le (risk_down P p)
  refine (hm ht).trans ((bayes_le_err (batch P T) p d).trans ?_)
  calc
    _ ≤ ∑ x, p x * ε := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i) (hp i)
    _ ≤ ε := by rw [← sum_mul]; exact mul_le_of_le_one_left he hs

/-- Sum the remaining risks by using three times the block length and at
most three times the squared error after each majority vote. The estimate
is uniform in the truncation length k. -/
theorem risk_tail (P : Law X Y) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : mass p ≤ 1)
    (k : ℕ) {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1 / 10)
    (d : (Fin T → Y) → X) (hd : ∀ x, err (batch P T) d x ≤ ε) :
    ∑ i ∈ range k, risk P (T+i) p ≤ T * (2 * ε + 25 * ε^2) := by
  induction k using Nat.strong_induction_on generalizing T ε with
  | h k ih =>
    have hhead (m : ℕ) (hm : m ≤ T+T) :
        ∑ i ∈ range m, risk P (T+i) p ≤ 2 * T * ε := by
      calc
        _ ≤ ∑ _i ∈ range m, ε :=
          sum_le_sum fun i _ => risk_le_rule P hp hs d he hd (Nat.le_add_right _ _)
        _ = m * ε := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show m ≤ 2*T by omega)) he
    by_cases hk : k ≤ T+T
    · exact (hhead k hk).trans (by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) (sq_nonneg ε)])
    obtain ⟨d', hd'⟩ := amplify P d
    have hu (x : X) : err (batch P (T+(T+T))) d' x ≤ 3 * ε^2 :=
      (hd' x).trans (by gcongr; exact err_nn _ _ _; exact hd x)
    have he'' : 3 * ε^2 ≤ 1 / 10 := by nlinarith
    have ht := ih (k-(T+T)) (by omega) (T := T+(T+T)) (by omega)
      (by positivity) he'' d' hu
    have hc : ε^2 ≤ 1/100 := by nlinarith
    have hb : 2 * (T : ℝ) * ε + (↑(T+(T+T)) : ℝ) * (2 * (3 * ε^2) + 25 * (3 * ε^2)^2)
        ≤ T * (2 * ε + 25 * ε^2) := by
      push_cast
      have h₂ : 675 * ε^4 ≤ 7 * ε^2 := by nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg ε)]
      linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg T)]
    refine le_trans ?_ hb
    have H := sum_range_add (fun i => risk P (T+i) p) (T+T) (k-(T+T))
    rw [Nat.add_sub_of_le (by omega : T+T ≤ k)] at H
    rw [H]
    simp only [← Nat.add_assoc] at ht ⊢
    exact add_le_add (hhead _ le_rfl) ht

end TraceBound
end

/- ## 5. Rounding down on the simplex and counting unequal pairs -/

noncomputable section
namespace TraceBound
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

def weights (a : State X) (x : X) : ℝ := ((a.val x).val : ℝ) / mesh X
def stepError (X : Type) [Fintype X] : ℝ := Fintype.card X / (mesh X : ℝ)

lemma weights_nn (a : State X) (x : X) : 0 ≤ weights a x := by
  unfold weights
  positivity

lemma error_nn (X : Type) [Fintype X] : 0 ≤ stepError X := by
  unfold stepError
  positivity

variable [Nonempty X]

lemma mesh_pos (X : Type) [Fintype X] [Nonempty X] : (0 : ℝ) < mesh X := by
  unfold mesh
  positivity

lemma weights_sum (a : State X) : mass (weights a) ≤ 1 := by
  unfold weights mass
  rw [← sum_div, div_le_iff₀ (mesh_pos X), one_mul, ← Nat.cast_sum]
  exact_mod_cast a.property

def Valid (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ mass p ≤ 1

def snap (p : X → ℝ) : State X := by
  by_cases hp : Valid p
  · let v (x : X) := ⌊p x * mesh X⌋₊
    have h (x : X) : (v x : ℝ) ≤ p x * mesh X :=
      Nat.floor_le (mul_nonneg (hp.1 x) (Nat.cast_nonneg _))
    have hv : ∑ i, v i ≤ mesh X := by
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_sum]
      refine (sum_le_sum fun i _ => h i).trans ?_
      rw [← sum_mul]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hp.2
    exact ⟨fun x => ⟨v x, Nat.lt_succ_of_le
      ((single_le_sum (f := v) (fun i _ => Nat.zero_le _) (mem_univ x)).trans hv)⟩, hv⟩
  · exact ⟨fun _ => 0, by simp⟩

omit [Nonempty X] in
lemma snap_def {p : X → ℝ} (hp : Valid p) (x : X) :
    weights (snap p) x = (⌊p x * mesh X⌋₊ : ℝ) / mesh X := by
  simp [weights, snap, hp]

lemma snap_le {p : X → ℝ} (hp : Valid p) (x : X) : weights (snap p) x ≤ p x := by
  rw [snap_def hp, div_le_iff₀ (mesh_pos X)]
  exact Nat.floor_le (mul_nonneg (hp.1 x) (Nat.cast_nonneg _))

lemma snap_error {p : X → ℝ} (hp : Valid p) :
    mass p - mass (weights (snap p)) ≤ stepError X := by
  unfold mass
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _i : X, 1 / (mesh X : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [snap_def hp, sub_le_iff_le_add, ← add_div, le_div_iff₀ (mesh_pos X), add_comm]
      exact (Nat.lt_floor_add_one _).le
    _ = _ := by simp [stepError, div_eq_mul_inv]

lemma risk_snap {Y : Type} [Fintype Y] (P : Law X Y) (k : ℕ) {p : X → ℝ} (hp : Valid p) :
    risk P k p ≤ risk P k (weights (snap p)) + stepError X :=
  (bayes_lipschitz (batch P k) (snap_le hp)).trans
    (add_le_add le_rfl (snap_error hp))

/-- The mass assigned to ordered pairs of different words. -/
def pairs (a : State X) : ℝ :=
  ∑ i, weights a i * (mass (weights a) - weights a i)

omit [Nonempty X] in
lemma pairs_nn (a : State X) : 0 ≤ pairs a :=
  sum_nonneg fun i _ => mul_nonneg (weights_nn a i)
    (sub_nonneg.mpr (single_le_sum (f := weights a) (fun j _ => weights_nn a j) (mem_univ i)))

lemma pairs_le_one (a : State X) : pairs a ≤ 1 := by
  refine le_trans ?_ (weights_sum a)
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (weights_nn a i)
    ((sub_le_self _ (weights_nn a i)).trans (weights_sum a))

lemma pairs_upper (a : State X) : pairs a ≤ 2 * gap (weights a) := by
  let w := weights a
  obtain ⟨i, hi⟩ := peak_eq w
  have hs : mass w ≤ 1 := weights_sum a
  have hb : 0 ≤ w i := weights_nn a i
  have hc : w i ≤ mass w := single_le_sum (f := w) (fun j _ => weights_nn a j) (mem_univ i)
  have hd : (w i)^2 ≤ ∑ j, (w j)^2 :=
    single_le_sum (f := fun j => (w j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  change (∑ j, w j * (mass w - w j)) ≤ 2 * (mass w - peak w)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← sq, hi]
  change mass w * mass w - (∑ j, w j ^ 2) ≤ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 2 - mass w - w i by linarith)]

lemma pairs_lower (a : State X) :
    mass (weights a) * gap (weights a) ≤ pairs a := by
  unfold pairs
  have h : mass (weights a) = ∑ j, weights a j := rfl
  rw [h, sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (le_peak (weights a) i) _) (weights_nn a i)

end TraceBound
end

/- ## 6. One conditional update and the matrix of transitions -/

noncomputable section
namespace TraceBound
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Omit the outputs which identify the input outright. For the deletion
channel these are the outputs of full length. -/
structure Model (X Y : Type) [Fintype X] [Fintype Y] extends Law X Y where
  keep : Y → Prop
  missing : ∀ x, ∑ y, (if keep y then prob x y else 0) = 1 - 1 / (Fintype.card X : ℝ)
  identifies : ∀ y, ¬keep y → ∃ i, ∀ x, x ≠ i → prob x y = 0

variable (M : Model X Y)

def raw (a : State X) (y : Y) (x : X) : ℝ := weights a x * M.prob x y

def size (a : State X) (y : Y) : ℝ := mass (raw M a y)

def conditional (a : State X) (y : Y) (x : X) : ℝ :=
  raw M a y x / size M a y

def move (a : State X) (y : Y) : State X := snap (conditional M a y)

def factor (a : State X) (y : Y) : ℝ := if M.keep y then size M a y else 0

/-- Each row is built from the columns of one channel matrix. -/
def kernel : Matrix (State X) (State X) ℝ :=
  Matrix.of fun a b => ∑ y, if move M a y = b then factor M a y else 0

lemma row_eval [DecidableEq X] (v : State X → ℝ) (a : State X) :
    (kernel M).mulVec v a = ∑ y, factor M a y * v (move M a y) := by
  simp only [kernel, Matrix.mulVec, dotProduct, Matrix.of_apply, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma raw_nn (a : State X) (y : Y) (x : X) : 0 ≤ raw M a y x :=
  mul_nonneg (weights_nn _ _) (M.nn _ _)

lemma size_nn (a : State X) (y : Y) : 0 ≤ size M a y := sum_nonneg fun x _ => raw_nn M a y x

lemma factor_nn (a : State X) (y : Y) : 0 ≤ factor M a y := by
  unfold factor
  split
  · exact size_nn _ _ _
  · exact le_rfl

lemma kernel_nn (a b : State X) : 0 ≤ kernel M a b := by
  apply sum_nonneg
  intro y _
  split
  · exact factor_nn _ _ _
  · exact le_rfl

lemma cond_nn (a : State X) (y : Y) (x : X) : 0 ≤ conditional M a y x :=
  div_nonneg (raw_nn _ _ _ _) (size_nn _ _ _)

lemma cond_mass (a : State X) (y : Y) (hs : 0 < size M a y) :
    mass (conditional M a y) = 1 := by
  unfold mass conditional
  rw [← sum_div]
  exact div_self hs.ne'

lemma raw_eq (a : State X) (y : Y) :
    raw M a y = fun x => size M a y * conditional M a y x := by
  funext x
  rcases (size_nn M a y).eq_or_lt with he|h
  · have hx : raw M a y x ≤ size M a y :=
      single_le_sum (f := raw M a y) (fun z _ => raw_nn _ _ _ _) (mem_univ x)
    rw [← he, zero_mul]
    exact le_antisymm (hx.trans_eq he.symm) (raw_nn _ _ _ _)
  · exact (mul_div_cancel₀ _ h.ne').symm

variable [Nonempty X]

def decay (X : Type) [Fintype X] := 1 - 1 / (Fintype.card X : ℝ)

lemma decay_nn (X : Type) [Fintype X] [Nonempty X] : 0 ≤ decay X := by
  have h : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))

lemma decay_lt (X : Type) [Fintype X] [Nonempty X] : decay X < 1 :=
  sub_lt_self _ (by positivity)

lemma factor_sum (a : State X) : ∑ y, factor M a y ≤ decay X := by
  have he (y : Y) :
      factor M a y = ∑ x, weights a x * (if M.keep y then M.prob x y else 0) := by
    by_cases hy : M.keep y <;> simp [factor, hy, size, mass, raw]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← mul_sum, M.missing]
  rw [← sum_mul]
  exact mul_le_of_le_one_left (decay_nn X) (weights_sum a)

lemma row_bound [DecidableEq X] (a : State X) : ∑ b, kernel M a b ≤ decay X := by
  simpa [Matrix.mulVec, dotProduct] using (row_eval M (fun _ => 1) a).trans_le
    (show ∑ y, factor M a y * 1 ≤ decay X by simpa using factor_sum M a)

lemma risk_step (a : State X) (t : ℕ) :
    risk M.toLaw (t+1) (weights a) =
    ∑ y, factor M a y * risk M.toLaw t (conditional M a y) := by
  rw [risk_succ]
  refine sum_congr rfl fun y _ => ?_
  change risk M.toLaw t (raw M a y) = _
  unfold factor
  split
  next =>
    rw [raw_eq]
    exact bayes_scale _ _ (size_nn _ _ _)
  next h =>
    obtain ⟨i, hi⟩ := M.identifies y h
    have hm : mass (raw M a y) = raw M a y i := by
      unfold mass
      refine sum_eq_single_of_mem i (mem_univ _) (fun x _ hx => ?_)
      simp [raw, hi x hx]
    rw [zero_mul]
    exact le_antisymm ((bayes_le_gap (batch M.toLaw t) _).trans
      (sub_nonpos.mpr (hm.trans_le (le_peak _ i)))) (bayes_nn _ (raw_nn M a y))

end TraceBound
end

/- ## 7. The inverse and its partial sums -/

noncomputable section
namespace TraceBound
open Finset
open scoped Classical

variable {I : Type} [Fintype I] [Nonempty I]

/-- The maximum principle for a substochastic matrix with a uniform deficit. -/
lemma compare {A : Matrix I I ℝ} {ρ : ℝ} (hρ : ρ < 1) (ha : ∀ i j, 0 ≤ A i j)
    (hs : ∀ i, ∑ j, A i j ≤ ρ) {u v : I → ℝ}
    (h : ∀ i, u i - A.mulVec u i ≤ v i - A.mulVec v i) : ∀ i, u i ≤ v i := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => u i - v i) univ_nonempty
  intro k
  by_contra! hk
  have hd : 0 < u i - v i := lt_of_lt_of_le (sub_pos.mpr hk) (hi k (mem_univ k))
  have he : A.mulVec u i - A.mulVec v i < u i - v i := by
    simp only [Matrix.mulVec, dotProduct, ← sum_sub_distrib, ← mul_sub]
    calc
      _ ≤ ∑ j, A i j * (u i - v i) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (ha i j)
      _ < _ := by rw [← sum_mul]; exact mul_lt_of_lt_one_left hd ((hs i).trans_lt hρ)
  linarith [h i]

lemma invertible_sub [DecidableEq I] {A : Matrix I I ℝ} {ρ : ℝ}
    (hρ : ρ < 1) (ha : ∀ i j, 0 ≤ A i j)
    (hs : ∀ i, ∑ j, A i j ≤ ρ) : IsUnit (1 - A) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v h
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h
  exact funext fun i =>
    le_antisymm (compare hρ ha hs (u := u) (v := v) (fun j => (congrFun h j).le) i)
      (compare hρ ha hs (u := v) (v := u) (fun j => (congrFun h.symm j).le) i)

variable {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y]
variable (M : Model X Y)

/-- A single linear solve. -/
def potential : State X → ℝ := ((1 - kernel M)⁻¹).mulVec pairs

def value : ℝ := peak (potential M)

lemma kernel_unit : IsUnit (1 - kernel M) :=
  invertible_sub (decay_lt X) (kernel_nn M) (row_bound M)

lemma potential_eq (a : State X) :
    potential M a = pairs a + (kernel M).mulVec (potential M) a := by
  have h : (1 - kernel M).mulVec (potential M) = pairs := by
    rw [potential, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (kernel_unit M)), Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
  exact sub_eq_iff_eq_add.mp (congrFun h a)

lemma potential_nn (a : State X) : 0 ≤ potential M a := by
  apply compare (decay_lt X) (kernel_nn M) (row_bound M)
    (u := fun _ => 0) (v := potential M) _ a
  intro i
  rw [potential_eq M i, add_sub_cancel_right]
  simpa [Matrix.mulVec, dotProduct] using pairs_nn i

lemma potential_bound (a : State X) : potential M a ≤ (Fintype.card X : ℝ) := by
  apply compare (decay_lt X) (kernel_nn M) (row_bound M)
    (u := potential M) (v := fun _ => (Fintype.card X : ℝ)) _ a
  intro i
  rw [potential_eq M i, add_sub_cancel_right]
  have hN : (0 : ℝ) < Fintype.card X := by positivity
  simp only [Matrix.mulVec, dotProduct, ← sum_mul]
  refine (pairs_le_one i).trans ?_
  rw [le_sub_comm]
  refine (mul_le_mul_of_nonneg_right (row_bound M i) hN.le).trans ?_
  rw [decay, sub_mul, one_mul, div_mul_cancel₀ _ hN.ne']

lemma value_bounds : 0 ≤ value M ∧ value M ≤ (Fintype.card X : ℝ) := by
  obtain ⟨i, hi⟩ := peak_eq (potential M)
  unfold value
  rw [hi]
  exact ⟨potential_nn M i, potential_bound M i⟩

def term (t : ℕ) : State X → ℝ := (kernel M).mulVec^[t] pairs

omit [Nonempty X] in
lemma term_zero : term M 0 = pairs := rfl

omit [Nonempty X] in
lemma term_next (t : ℕ) : term M (t+1) = (kernel M).mulVec (term M t) :=
  Function.iterate_succ_apply' _ _ _

omit [Nonempty X] in
lemma term_nn (t : ℕ) (a : State X) : 0 ≤ term M t a := by
  induction t generalizing a with
  | zero => exact pairs_nn a
  | succ t ih =>
    rw [term_next]
    exact sum_nonneg fun i _ => mul_nonneg (kernel_nn M a i) (ih i)

lemma term_le_one (t : ℕ) (a : State X) : term M t a ≤ 1 := by
  induction t generalizing a with
  | zero => exact pairs_le_one a
  | succ t ih =>
    rw [term_next]
    refine le_trans ?_ ((row_bound M a).trans (decay_lt X).le)
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (kernel_nn M a i) (ih i)

def partialSum (t : ℕ) (a : State X) := ∑ i ∈ range t, term M i a

omit [Nonempty X] in
lemma partial_next (t : ℕ) (a : State X) :
    partialSum M (t+1) a = pairs a + (kernel M).mulVec (partialSum M t) a := by
  unfold partialSum
  rw [sum_range_succ', term_zero, add_comm]
  simp only [term_next, Matrix.mulVec, dotProduct, mul_sum]
  rw [sum_comm (s := range t) (t := univ)]

lemma tail_bound (t : ℕ) (a : State X) :
    0 ≤ potential M a - partialSum M t a ∧
    potential M a - partialSum M t a ≤ decay X ^ t * (Fintype.card X : ℝ) := by
  induction t generalizing a with
  | zero => simpa [partialSum] using And.intro (potential_nn M a) (potential_bound M a)
  | succ t ih =>
    rw [partial_next, potential_eq M a, add_sub_add_left_eq_sub]
    simp only [Matrix.mulVec, dotProduct, ← sum_sub_distrib, ← mul_sub]
    constructor
    · exact sum_nonneg fun i _ => mul_nonneg (kernel_nn M a i) (ih i).1
    · calc
        _ ≤ ∑ i, kernel M a i * (decay X ^ t * (Fintype.card X : ℝ)) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i).2 (kernel_nn M a i)
        _ ≤ decay X ^ (t+1) * (Fintype.card X : ℝ) := by
          rw [← sum_mul, pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_right (row_bound _ _)
            (mul_nonneg (pow_nonneg (decay_nn X) _) (Nat.cast_nonneg _))

end TraceBound
end

/- ## 8. Comparison between the potential and the required number of observations -/

noncomputable section
namespace TraceBound
open Finset Filter
open scoped Classical Topology
variable {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y]
variable (M : Model X Y)

/-- Rounding down cannot increase the risk. The estimate in this direction
is exact at every time and for every state, including states of mass below one. -/
lemma term_le_risk (k : ℕ) (a : State X) :
    term M k a ≤ 2 * risk M.toLaw k (weights a) := by
  induction k generalizing a with
  | zero =>
    rw [risk_zero, term_zero]
    exact pairs_upper _
  | succ k ih =>
    rw [risk_step, term_next, row_eval, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [mul_left_comm 2]
    by_cases hs : size M a y = 0
    · simp [factor, hs]
    have h : Valid (conditional M a y) :=
      ⟨cond_nn M a y, (cond_mass M a y (lt_of_le_of_ne (size_nn M a y) (Ne.symm hs))).le⟩
    apply mul_le_mul_of_nonneg_left _ (factor_nn _ _ _)
    refine (ih (move M a y)).trans ?_
    exact mul_le_mul_of_nonneg_left (bayes_mono _ (snap_le h)) (by norm_num)

omit [DecidableEq X] in
lemma snap_gap {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : mass p = 1) :
    gap (weights (snap p)) ≤ pairs (snap p) + stepError X := by
  let a := snap p
  have he := snap_error (show Valid p from ⟨hp, hs.le⟩)
  rw [hs] at he
  have hm : gap (weights a) ≤ 1 := (gap_le (weights_nn a)).trans (weights_sum a)
  have hc : 0 ≤ 1 - mass (weights a) := sub_nonneg.mpr (weights_sum a)
  have hh := mul_le_of_le_one_right hc hm
  change 1 - mass (weights a) ≤ stepError X at he
  change gap (weights a) ≤ pairs a + stepError X
  linarith [pairs_lower a]

/-- In the other direction every rounding costs at most one mesh interval
per coordinate. Conditioning costs no additional factor because the row
weights have total at most one. -/
lemma risk_le_term (k : ℕ) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : mass p = 1) :
    risk M.toLaw k p ≤ term M k (snap p) + (k+2 : ℝ) * stepError X := by
  induction k generalizing p with
  | zero =>
    refine (risk_snap M.toLaw 0 (show Valid p from ⟨hp, hs.le⟩)).trans ?_
    rw [risk_zero, term_zero]
    push_cast
    linarith [snap_gap hp hs]
  | succ k ih =>
    let a := snap p
    let e := ((k : ℝ)+2) * stepError X
    have he : 0 ≤ e := mul_nonneg (by positivity) (error_nn _)
    refine (risk_snap M.toLaw (k+1) (show Valid p from ⟨hp, hs.le⟩)).trans ?_
    have hu : risk M.toLaw (k+1) (weights a) ≤ term M (k+1) a + e := by
      rw [risk_step, term_next, row_eval]
      calc
        _ ≤ ∑ y, factor M a y * (term M k (move M a y) + e) := by
          refine sum_le_sum fun y _ => ?_
          rcases (size_nn M a y).eq_or_lt with hz|h
          · simp [factor, ← hz]
          · exact mul_le_mul_of_nonneg_left (ih (cond_nn M a y) (cond_mass M a y h))
              (factor_nn _ _ _)
        _ ≤ _ := by
          simp only [mul_add, sum_add_distrib, ← sum_mul]
          exact add_le_add le_rfl (mul_le_of_le_one_left he
            ((factor_sum M a).trans (decay_lt X).le))
    refine (add_le_add_left hu _).trans_eq ?_
    unfold a e
    push_cast
    ring

/-- Since more observations can only help, the last risk is no larger
than the average of all the risks up to that time. -/
lemma risk_average (k : ℕ) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : mass p = 1) :
    risk M.toLaw k p ≤ value M / (k+1 : ℝ) + (k+2 : ℝ) * stepError X := by
  let b := risk M.toLaw k p - (k+2 : ℝ) * stepError X
  have hm : Antitone (fun i => risk M.toLaw i p) :=
    antitone_nat_of_succ_le (risk_down _ _)
  have hh : ∀ i ∈ range (k+1), b ≤ term M i (snap p) := by
    intro i hi
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold b
    apply sub_le_iff_le_add.mpr
    exact (hm hle).trans ((risk_le_term M i hp hs).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.add_le_add_right hle 2) (error_nn _))))
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : (0 : ℝ) < k+1), mul_comm]
  calc
    _ = ∑ _i ∈ range (k+1), b := by simp [b, mul_sub]
    _ ≤ partialSum M (k+1) (snap p) := sum_le_sum hh
    _ ≤ potential M (snap p) := sub_nonneg.mp (tail_bound M _ _).1
    _ ≤ _ := le_peak _ _

omit [DecidableEq X] in
lemma error_budget (k : ℕ) (hk : (k : ℝ) ≤ 24 * Fintype.card X) :
    ((k : ℝ) + 2) * stepError X ≤ 26 / 4096 := by
  have h : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  unfold stepError mesh
  push_cast
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  have he : (k : ℝ) + 2 ≤ 26 * Fintype.card X := by linarith
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (Fintype.card X)),
    pow_le_pow_right₀ h (by decide : 2 ≤ 3)]

theorem decoder_exists :
    ∃ d : (Fin ⌊24 * value M⌋₊ → Y) → X,
      ∀ x, err (batch M.toLaw ⌊24 * value M⌋₊) d x ≤ 1 / 10 := by
  let k := ⌊24 * value M⌋₊
  have hk : (k : ℝ) ≤ 24 * Fintype.card X :=
    (Nat.floor_le (mul_nonneg (by norm_num) (value_bounds M).1)).trans
      (mul_le_mul_of_nonneg_left (value_bounds M).2 (by norm_num))
  apply deterministic (u := 1/24 + 26/4096) _ (by norm_num)
  intro p hp hs
  obtain ⟨d, hd⟩ := bayes_attained (batch M.toLaw k) p
  refine ⟨d, hd.ge.trans ((risk_average M k hp hs).trans ?_)⟩
  refine add_le_add ?_ (error_budget k hk)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hl : 24 * value M < (k : ℝ)+1 := Nat.lt_floor_add_one _
  linarith

lemma partial_le_rule {T : ℕ} (hT : 1 ≤ T) (d : (Fin T → Y) → X)
    (hd : ∀ x, err (batch M.toLaw T) d x ≤ 1 / 10)
    (a : State X) (k : ℕ) : partialSum M k a ≤ 2 * T := by
  have hh : partialSum M T a ≤ (T : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range T, (1 : ℝ) := sum_le_sum fun i _ => term_le_one M i a
      _ = _ := by simp
  have hu : ∑ i ∈ range k, term M (T+i) a ≤
      2 * ((T : ℝ) * (2 * (1/10) + 25 * (1/10)^2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (risk_tail M.toLaw (weights_nn a) (weights_sum a) k hT (by norm_num) le_rfl d hd)
        (by norm_num : (0 : ℝ) ≤ 2))
    rw [mul_sum]
    exact sum_le_sum fun i _ => term_le_risk M _ _
  have hk : partialSum M k a ≤ partialSum M (T+k) a :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega : k ≤ T+k))
      (fun i _ _ => term_nn M i a)
  unfold partialSum at *
  rw [sum_range_add] at hk
  linarith [Nat.cast_nonneg (α := ℝ) T]

theorem value_le_rule {T : ℕ} (hT : 1 ≤ T) (d : (Fin T → Y) → X)
    (hd : ∀ x, err (batch M.toLaw T) d x ≤ 1 / 10) :
    value M ≤ 2 * T := by
  obtain ⟨a, ha⟩ := peak_eq (potential M)
  unfold value
  rw [ha]
  have ht : Tendsto (fun k : ℕ => decay X ^ k * (Fintype.card X : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (decay_nn X) (decay_lt X)).mul_const
      (Fintype.card X : ℝ)
  apply sub_nonpos.mp
  apply ge_of_tendsto ht
  exact Eventually.of_forall fun k => (sub_le_sub_left (partial_le_rule M hT d hd a k) _).trans
    (tail_bound M k a).2

end TraceBound
end

/- ## 9. The fair deletion channel and its full-length outputs -/

noncomputable section
namespace TraceBound
open Finset Green92
open scoped Classical

variable {n : ℕ}

def freq (x : Word n) (y : Letter n) : ℝ :=
  countSub x y / (Fintype.card (Mask n) : ℝ)

lemma card_word (n : ℕ) : Fintype.card (Word n) = 2^n := by
  simp [Word]

lemma card_mask (n : ℕ) : Fintype.card (Mask n) = 2^n := by
  simp [Mask, Fintype.card_finset]

lemma count_sum (x : Word n) (y : Letter n) :
    (countSub x y : ℝ) = ∑ s : Mask n, if emit x s = y then 1 else 0 :=
  (sum_boole _ _).symm

lemma freq_total (x : Word n) : ∑ y, freq x y = 1 := by
  simp only [freq, count_sum, ← sum_div]
  rw [sum_comm]
  simp

lemma emit_length (x : Word n) (s : Mask n) :
    (emit x s).val.length = n ↔ s = univ := by
  change (Green92.trace x s).length = n ↔ _
  rw [Green92.trace, List.length_map]
  constructor
  · intro h
    have hs : ((List.finRange n).filter fun i => decide (i ∈ s)) = List.finRange n :=
      List.filter_sublist.eq_of_length (by simpa using h)
    exact eq_univ_of_forall fun i => of_decide_eq_true (List.filter_eq_self.mp hs i
      (List.mem_finRange i))
  · rintro rfl
    simp

lemma emit_inj {x z : Word n} (h : emit x univ = emit z univ) : x = z := by
  have h' := congrArg Subtype.val h
  simp only [emit, Green92.trace, mem_univ, decide_true, List.filter_true] at h'
  exact funext fun i => List.map_inj_left.mp h' i (List.mem_finRange i)

lemma identify (y : Letter n) (hy : y.val.length = n) :
    ∃ i, ∀ x, x ≠ i → freq x y = 0 := by
  obtain ⟨⟨i, u⟩, _, hi⟩ := mem_image.mp y.property
  have he : emit i u = y := Subtype.ext hi
  have hu := (emit_length i u).mp (by rw [he]; exact hy)
  subst u
  refine ⟨i, fun x hx => ?_⟩
  have hne (s : Mask n) : emit x s ≠ y := by
    intro h
    have hs := (emit_length x s).mp (by rw [h]; exact hy)
    subst s
    exact hx (emit_inj (h.trans he.symm))
  simp [freq, count_sum, hne]

lemma freq_proper (x : Word n) :
    ∑ y, (if y.val.length ≠ n then freq x y else 0) =
    1 - 1 / (Fintype.card (Word n) : ℝ) := by
  have he : ∑ y, (if y.val.length = n then freq x y else 0) =
      1 / (Fintype.card (Mask n) : ℝ) := by
    rw [← sum_filter]
    simp only [freq, count_sum, ← sum_div]
    rw [sum_comm]
    simp [emit_length]
  rw [card_mask] at he
  rw [card_word, ← he, ← freq_total x, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : y.val.length = n <;> simp [h]

def deletion (n : ℕ) : Model (Word n) (Letter n) where
  prob := freq
  nn x y := by unfold freq; positivity
  total := freq_total
  keep y := y.val.length ≠ n
  missing x := by
    refine Eq.trans ?_ (freq_proper x)
    refine sum_congr rfl fun y _ => ?_
    by_cases h : y.val.length = n <;> simp [h]
  identifies y h := identify y (not_not.mp h)

end TraceBound
end

/- ## 10. Agreement with the uniform mask count in Green92.successProb -/

noncomputable section
namespace TraceBound
open Finset Green92
open scoped Classical

variable {n m : ℕ}

def seen (x : Word n) (S : Fin m → Mask n) (i : Fin m) : Letter n :=
  emit x (S i)

lemma batch_counts (x : Word n) (t : Fin m → Letter n) :
    (batch (deletion n).toLaw m).prob x t =
    (∑ S : Fin m → Mask n, if seen x S = t then (1 : ℝ) else 0) /
      (Fintype.card (Fin m → Mask n) : ℝ) := by
  change (∏ i, freq x (t i)) = _
  simp only [freq, count_sum, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    Fintype.card_fun, Nat.cast_pow]
  rw [Fintype.prod_sum (ι := Fin m) (κ := fun _ => Mask n)
    (fun i s => if emit x s = t i then (1 : ℝ) else 0)]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  split
  next he =>
    refine prod_eq_one fun i _ => if_pos ?_
    exact congrFun he i
  next he =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ i) (if_neg hi)

lemma error_eq (x : Word n) (d : (Fin m → Letter n) → Word n)
    (R : (Fin m → List Bool) → Word n)
    (h : ∀ t, d t = R (fun i => (t i).val)) :
    err (batch (deletion n).toLaw m) d x = 1 - Green92.successProb R x := by
  have hc : (0 : ℝ) < Fintype.card (Fin m → Mask n) := by positivity
  have he : err (batch (deletion n).toLaw m) d x =
      (∑ S : Fin m → Mask n, miss x (d (seen x S))) /
        (Fintype.card (Fin m → Mask n) : ℝ) := by
    simp only [err, batch_counts, div_mul_eq_mul_div, ← sum_div, sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  rw [he]
  have hr (S : Fin m → Mask n) : miss x (d (seen x S)) =
      1 - if R (fun j => Green92.trace x (S j)) = x then 1 else 0 := by
    rw [h]
    simp only [miss, seen, emit]
    by_cases hr : R (fun i => Green92.trace x (S i)) = x <;> simp [hr]
  simp_rw [hr]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_div, div_self hc.ne']
  simp only [Green92.successProb, sum_boole, Word, Mask]

def wrap (R : (Fin m → List Bool) → Word n) (t : Fin m → Letter n) :=
  R (fun i => (t i).val)

def extend (d : (Fin m → Letter n) → Word n) (t : Fin m → List Bool) : Word n :=
  if h : ∀ i, t i ∈ alphabet n then d (fun i => ⟨t i, h i⟩) else (fun _ => false)

lemma extend_eq (d : (Fin m → Letter n) → Word n) (t : Fin m → Letter n) :
    d t = extend d (fun i => (t i).val) := by
  unfold extend
  rw [dif_pos (fun i => (t i).property)]

def Good (n : ℕ) (m : ℕ) : Prop :=
  ∃ R : (Fin m → List Bool) → Word n, ∀ x, 9/10 ≤ Green92.successProb R x

lemma good_iff (n m : ℕ) : Good n m ↔
    ∃ d : (Fin m → Letter n) → Word n, ∀ x,
      err (batch (deletion n).toLaw m) d x ≤ 1/10 := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨wrap R, fun x => ?_⟩
    rw [error_eq x (wrap R) R (fun _ => rfl)]
    linarith [hR x]
  · rintro ⟨d, hd⟩
    refine ⟨extend d, fun x => ?_⟩
    have h := hd x
    rw [error_eq _ d (extend d) (extend_eq d)] at h
    linarith

/-- The set in the definition of `numTraces` is nonempty, so its infimum
is attained. This also covers the empty word. -/
lemma optimal_good (n : ℕ) : Good n (numTraces n) :=
  Nat.sInf_mem (s := {j | Good n j}) ⟨_, (good_iff n _).mpr (decoder_exists (deletion n))⟩

lemma positive_budget (hn : 1 ≤ n) (h : Good n m) : 1 ≤ m := by
  by_contra! hk
  have hm : m = 0 := by omega
  subst m
  obtain ⟨d, hd⟩ := (good_iff n 0).mp h
  let t : Fin 0 → Letter n := Fin.elim0
  let x := fun i => !(d t i)
  have hx : d t ≠ x := by
    intro he
    have hi := congrFun he ⟨0, hn⟩
    unfold x at hi
    exact (Bool.not_eq_self _).mp hi.symm
  have he : err (batch (deletion n).toLaw 0) d x = 1 := by
    rw [err, Fintype.sum_unique]
    have ht : (default : Fin 0 → Letter n) = t := Subsingleton.elim _ _
    rw [ht]
    simp [batch, miss, hx]
  linarith [hd x]

end TraceBound
end

/- ## 11. Clearing denominators and applying Cramer’s rule -/

noncomputable section
namespace TraceBound
open Finset
open scoped Classical
variable {n : ℕ}

lemma size_score (a : Grid n) (y : Letter n) :
    size (deletion n) a y =
    (score a y : ℝ) / ((mesh (Word n) : ℝ) * 2^n) := by
  change (∑ x, weights a x * freq x y) = _
  simp only [weights, freq, card_mask, Nat.cast_pow, Nat.cast_ofNat, score,
    Nat.cast_sum, Nat.cast_mul, div_mul_div_comm, sum_div]

lemma move_floor (a : Grid n) (y : Letter n) (x : Word n) (hs : 0 < size (deletion n) a y) :
    ((move (deletion n) a y).val x).val =
    (a.val x).val * countSub x y * mesh (Word n) / score a y := by
  have hv : Valid (conditional (deletion n) a y) :=
    ⟨cond_nn _ _ _, (cond_mass _ _ _ hs).le⟩
  have h := snap_def hv x
  have hd := mesh_pos (Word n)
  have hf : ((move (deletion n) a y).val x).val =
      ⌊conditional (deletion n) a y x * mesh (Word n)⌋₊ :=
    Nat.cast_injective (R := ℝ) ((div_left_inj' hd.ne').mp h)
  rw [hf, ← Nat.floor_div_eq_div (K := ℝ)]
  congr 1
  rw [conditional, size_score]
  change (weights a x * freq x y) / _ * _ = _
  rw [weights, freq, card_mask]
  push_cast
  rw [div_mul_div_comm, div_div_div_cancel_right₀ (by positivity)]
  ring

lemma edge_eq (a b : Grid n) (y : Letter n) :
    4096 * ((2 : ℝ)^n)^2 * edge a b y =
    (mesh (Word n) : ℝ)^2 *
      (if move (deletion n) a y = b then factor (deletion n) a y else 0) := by
  have hd := mesh_pos (Word n)
  have hn : 0 < (2 : ℝ)^n := by positivity
  have hs := size_score a y
  have hu : (deletion n).keep y ↔ y.val.length ≠ n := Iff.rfl
  unfold edge factor
  by_cases hy : y.val.length = n
  · simp [hu, hy]
  rw [if_neg hy, if_pos (hu.mpr hy)]
  rcases (size_nn (deletion n) a y).eq_or_lt with hz|hp
  · rw [← hz] at hs ⊢
    have h : (score a y : ℝ) = 0 :=
      (div_eq_zero_iff.mp hs.symm).resolve_right (by positivity)
    simp [show score a y = 0 by exact_mod_cast h]
  have he : (∀ x, (a.val x).val * countSub x y * mesh (Word n) / score a y =
        (b.val x).val) ↔ move (deletion n) a y = b := by
    simp_rw [← move_floor a y _ hp]
    exact ⟨fun h => Subtype.ext (funext fun x => Fin.ext (h x)), fun h x => by rw [h]⟩
  by_cases hb : move (deletion n) a y = b
  · rw [if_pos (he.mpr hb), if_pos hb, hs]
    have hm : (mesh (Word n) : ℝ) = 4096 * ((2 : ℝ)^n)^3 := by
      simp [mesh]
    field_simp
    rw [hm]
    ring
  · simp [hb, he]

def realSystem (n : ℕ) := (system n).map (fun x => (x : ℝ))

lemma system_eq (n : ℕ) :
    realSystem n = (mesh (Word n) : ℝ)^2 • (1 - kernel (deletion n)) := by
  ext a b
  simp only [realSystem, system, Matrix.map_apply, Matrix.of_apply,
    Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sum,
    Int.cast_natCast, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply,
    kernel, mul_sub, mul_sum, edge_eq]
  congr 1
  split <;> simp

lemma column_eq (n : ℕ) :
    (fun a : Grid n => (column a : ℝ)) = (mesh (Word n) : ℝ)^2 • (pairs (X := Word n)) := by
  funext a
  have hd := mesh_pos (Word n)
  simp only [column, Int.cast_sub, Int.cast_pow, Int.cast_sum, Int.cast_natCast,
    Pi.smul_apply, smul_eq_mul, pairs, mass, weights, mul_sub, sum_sub_distrib, ← sum_mul,
    ← sum_div, ← sq, div_pow]
  field_simp

lemma realSystem_unit (n : ℕ) : IsUnit (realSystem n) := by
  rw [system_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
  have hd := mesh_pos (Word n)
  exact IsUnit.mul (isUnit_iff_ne_zero.mpr (by positivity))
    ((Matrix.isUnit_iff_isUnit_det _).mp (kernel_unit (deletion n)))

lemma realSystem_solve (n : ℕ) :
    (realSystem n).mulVec (potential (deletion n)) = fun a => (column a : ℝ) := by
  rw [system_eq, column_eq, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  congr 1
  exact funext fun i => sub_eq_iff_eq_add.mpr (potential_eq (deletion n) i)

lemma det_eq (a : Grid n) :
    (((system n).updateCol a column).det : ℝ) =
    ((system n).det : ℝ) * potential (deletion n) a := by
  have h := (Matrix.mulVec_injective_iff_isUnit.mpr (realSystem_unit n))
    (a₁ := (realSystem n).cramer (fun i => (column i : ℝ)))
    (a₂ := (realSystem n).det • potential (deletion n)) (by
      rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, realSystem_solve])
  rw [Int.cast_det, Int.cast_det, Matrix.map_updateCol]
  exact congrFun h a

lemma volume_pos (n : ℕ) : 0 < (volume n : ℝ) := by
  rw [volume, Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
  exact abs_pos.mpr (isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (realSystem_unit n)))

lemma minor_eq (a : Grid n) :
    ((((system n).updateCol a column).det.natAbs) : ℝ) =
    (volume n : ℝ) * potential (deletion n) a := by
  rw [volume, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs,
    det_eq, abs_mul, abs_of_nonneg (potential_nn _ _)]

lemma topMinor_eq (n : ℕ) :
    (topMinor n : ℝ) = (volume n : ℝ) * value (deletion n) := by
  let f (a : Grid n) := ((system n).updateCol a column).det.natAbs
  have hv := (volume_pos n).le
  apply le_antisymm
  · obtain ⟨a, _, ha⟩ := exists_mem_eq_sup univ univ_nonempty f
    change ((univ.sup f : ℕ) : ℝ) ≤ _
    rw [ha]
    exact (minor_eq a).trans_le (mul_le_mul_of_nonneg_left (le_peak _ _) hv)
  · obtain ⟨a, ha⟩ := peak_eq (potential (deletion n))
    rw [value, ha, ← minor_eq]
    exact Nat.cast_le.mpr (le_sup (f := f) (mem_univ a))

theorem formula_eq (n : ℕ) : (formula n : ℝ) = value (deletion n) := by
  rw [formula, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, topMinor_eq,
    mul_div_cancel_left₀ _ (volume_pos n).ne']

end TraceBound
end

/- ## 12. The pointwise bounds and the asymptotic statement -/

noncomputable section
namespace Green92
open TraceBound Asymptotics Filter

/-- A ratio of two natural numbers obtained from the subsequence counts at length `n`. -/
def green_92.answer : ℕ → ℝ := fun n => formula n

lemma answer_eq (n : ℕ) : green_92.answer n = value (deletion n) := formula_eq n

lemma answer_nonneg (n : ℕ) : 0 ≤ green_92.answer n :=
  (answer_eq n).symm ▸ (value_bounds (deletion n)).1

theorem green_92_bounds {n : ℕ} (hn : 1 ≤ n) :
    green_92.answer n ≤ 2 * (numTraces n : ℝ) ∧
      (numTraces n : ℝ) ≤ 24 * green_92.answer n := by
  rw [answer_eq]
  let m := ⌊24 * value (deletion n)⌋₊
  have h : Good n m := (good_iff n m).mpr (decoder_exists (deletion n))
  have hmin := optimal_good n
  have hle : numTraces n ≤ m := Nat.sInf_le (s := {j | Good n j}) h
  obtain ⟨d, hd⟩ := (good_iff n _).mp hmin
  exact ⟨value_le_rule (deletion n) (positive_budget hn hmin) d hd,
    (Nat.cast_le.mpr hle).trans (Nat.floor_le (mul_nonneg (by norm_num)
      (value_bounds (deletion n)).1))⟩

/-- The Formal Conjectures statement with the answer from section 1. -/
theorem green_92 : (fun n ↦ (numTraces n : ℝ)) =Θ[atTop] green_92.answer := by
  constructor
  · rw [isBigO_iff]
    refine ⟨24, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have ha := answer_nonneg n
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg ha]
      using (green_92_bounds hn).2
  · rw [isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have ha := answer_nonneg n
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg ha]
      using (green_92_bounds hn).1

end Green92
end

/- ## 13. An equivalent criterion using seminorms and diagonal maps -/

noncomputable section
namespace TraceBound
open Finset Filter
open scoped Classical Topology

variable {X Y : Type} [Fintype Y]

/-- Multiplication by the diagonal matrix of single observation probabilities. -/
def diagonal (P : Law X Y) (y : Y) (p : X → ℝ) : X → ℝ := fun x => p x * P.prob x y

lemma diagonal_nn (P : Law X Y) (y : Y) {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∀ i, 0 ≤ diagonal P y p i := fun i => mul_nonneg (hp i) (P.nn i y)

variable [Fintype X]

lemma diagonal_sum (P : Law X Y) (p : X → ℝ) :
    ∑ y, mass (diagonal P y p) = mass p := by
  unfold mass diagonal
  rw [sum_comm]
  simp [← mul_sum, P.total]

variable [Nonempty X]

lemma norm_eq_peak {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ‖p‖ = peak p := by
  obtain ⟨i, hi⟩ := peak_eq p
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (hi.symm ▸ hp i)).mpr
    intro j
    rw [Real.norm_of_nonneg (hp _)]
    exact le_peak _ _
  · rw [hi, ← Real.norm_of_nonneg (hp i)]
    exact norm_le_pi_norm _ _

/-- The total optimal average error over the first k observation counts. -/
def area (P : Law X Y) (k : ℕ) (p : X → ℝ) := ∑ i ∈ range k, risk P i p

lemma area_succ (P : Law X Y) (k : ℕ) (p : X → ℝ) :
    area P (k+1) p = gap p + ∑ y, area P k (diagonal P y p) := by
  unfold area
  rw [sum_range_succ', risk_zero, add_comm]
  simp_rw [risk_succ]
  rw [sum_comm]
  rfl

lemma area_mono (P : Law X Y) {p : X → ℝ} (hp : ∀ i, 0 ≤ p i)
    {j k : ℕ} (h : j ≤ k) : area P j p ≤ area P k p :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => bayes_nn _ hp)

lemma area_le (P : Law X Y) (k : ℕ) (p : X → ℝ) :
    area P k p ≤ k * gap p := by
  calc
    _ ≤ ∑ _i ∈ range k, gap p := sum_le_sum fun i _ => bayes_le_gap (batch P i) p
    _ = _ := by simp

/-- A finite sum of ℓ∞ seminorms after diagonal scalings. -/
def blockNorm (P : Law X Y) : Seminorm ℝ (X → ℝ) :=
  Seminorm.of (fun p => ∑ y, ‖diagonal P y p‖)
    (by
      intro p q
      rw [← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      have h : diagonal P y (p + q) = diagonal P y p + diagonal P y q := by
        ext
        simp [diagonal, add_mul]
      rw [h]
      exact norm_add_le _ _)
    (by
      intro c p
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have h : diagonal P y (c • p) = c • diagonal P y p := by
        ext
        simp [diagonal, mul_assoc]
      rw [h, norm_smul])

lemma blockNorm_eq (P : Law X Y) {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) :
    blockNorm P p = mass p - bayes P p := by
  change (∑ y, ‖diagonal P y p‖) = mass p - ∑ y, (mass (diagonal P y p) - peak (diagonal P y p))
  rw [sum_sub_distrib, diagonal_sum, sub_sub_cancel]
  exact sum_congr rfl fun y _ => norm_eq_peak (diagonal_nn _ _ hp)

def accumulated (P : Law X Y) : ℕ → Seminorm ℝ (X → ℝ)
  | 0 => 0
  | k+1 => accumulated P k + blockNorm (batch P k)

lemma accumulated_eq (P : Law X Y) (k : ℕ) {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) :
    accumulated P k p = k * mass p - area P k p := by
  induction k with
  | zero => simp [area, accumulated]
  | succ k ih =>
    rw [accumulated, add_apply, ih, blockNorm_eq _ hp]
    simp only [area, sum_range_succ, risk, Nat.cast_succ]
    ring

/-- Admissible seminorms have a prescribed lower bound and limited expansion
under a family of diagonal maps. Both inequalities are on the nonnegative cone. -/
def admissible (P : Law X Y) (c : ℝ) (f : Seminorm ℝ (X → ℝ)) : Prop :=
  ∀ p : X → ℝ, (∀ i, 0 ≤ p i) →
    c * ‖p‖ ≤ f p ∧
    ∑ y, f (diagonal P y p) ≤ f p + (mass p - ‖p‖)

lemma accumulated_admissible (P : Law X Y) (k : ℕ) :
    admissible P k (accumulated P k) := by
  intro p hp
  rw [accumulated_eq _ _ hp, norm_eq_peak hp]
  constructor
  · have ha := area_le P k p
    unfold gap at ha
    linarith
  · simp_rw [fun y => accumulated_eq P k (diagonal_nn P y hp)]
    rw [sum_sub_distrib, ← mul_sum, diagonal_sum]
    have h := area_mono P hp (Nat.le_succ k)
    rw [area_succ, gap] at h
    linarith

/-- Each admissible seminorm bounds its own defect by a sum of optimal errors
plus a final error term, by iteration only in the proof. -/
lemma deficit_le (P : Law X Y) {c : ℝ} {f : Seminorm ℝ (X → ℝ)} (hf : admissible P c f)
    (k : ℕ) {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) :
    c * mass p - f p ≤ area P k p + c * risk P k p := by
  induction k generalizing p with
  | zero =>
    rw [risk_zero, show area P 0 p = 0 by simp [area], zero_add, gap, ← norm_eq_peak hp]
    linarith [(hf p hp).1]
  | succ k ih =>
    have h := sum_le_sum (s := univ) fun y _ => ih (diagonal_nn P y hp)
    rw [sum_sub_distrib, ← mul_sum, diagonal_sum, sum_add_distrib, ← mul_sum] at h
    rw [area_succ, risk_succ, gap, ← norm_eq_peak hp]
    unfold diagonal at h ⊢
    have h' := (hf p hp).2
    unfold diagonal at h'
    linarith

lemma area_bound (P : Law X Y) {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : mass p ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) (d : (Fin T → Y) → X)
    (hd : ∀ x, err (batch P T) d x ≤ 1/10) (k : ℕ) :
    area P k p ≤ 29/20 * T := by
  have h1 := area_mono P hp (Nat.le_add_left k T)
  have h2 : area P T p ≤ (T : ℝ) :=
    (area_le P T p).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ((gap_le hp).trans hs))
  have h3 := risk_tail P hp hs k hT (by norm_num) le_rfl d hd
  unfold area at *
  rw [sum_range_add] at h1
  linarith

theorem norm_bound (P : Law X Y) {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : mass p = 1)
    {c : ℝ} {f : Seminorm ℝ (X → ℝ)} (hf : admissible P c f)
    {T : ℕ} (hT : 1 ≤ T) (d : (Fin T → Y) → X)
    (hd : ∀ x, err (batch P T) d x ≤ 1/10) :
    c - f p ≤ 29/20 * T := by
  have hb := area_bound P hp hs.le hT d hd
  have hsumm : Summable (fun k => risk P k p) :=
    summable_of_sum_range_le (fun k => bayes_nn (batch P k) hp) hb
  have ht : Tendsto (fun k => c * risk P k p) atTop (𝓝 0) := by
    simpa using hsumm.tendsto_atTop_zero.const_mul c
  apply sub_nonpos.mp
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun k => ?_
  have h := deficit_le P hf k hp
  rw [hs] at h
  linarith [hb k]

/-- The universal bound on seminorm deficits supplies an actual decoder. -/
theorem decoder_of_norm_bounds (P : Law X Y) {B : ℝ}
    (hB : ∀ c : ℝ, ∀ f : Seminorm ℝ (X → ℝ), admissible P c f →
      ∀ p, (∀ i, 0 ≤ p i) → mass p = 1 → c - f p ≤ B) :
    ∃ d : (Fin ⌊20 * B⌋₊ → Y) → X,
      ∀ x, err (batch P ⌊20 * B⌋₊) d x ≤ 1/10 := by
  let k := ⌊20 * B⌋₊
  have hpos : 0 < (k : ℝ) + 1 := by positivity
  apply deterministic (u := B / (k+1 : ℝ)) _ ((div_lt_iff₀ hpos).mpr (by
    linarith [show 20 * B < (k : ℝ) + 1 from Nat.lt_floor_add_one _]))
  intro p hp hs
  have hb := hB _ _ (accumulated_admissible P (k+1)) p hp hs
  rw [accumulated_eq P _ hp, hs, mul_one, sub_sub_cancel] at hb
  obtain ⟨d, hd⟩ := bayes_attained (batch P k) p
  refine ⟨d, hd.ge.trans ((le_div_iff₀ hpos).mpr ?_)⟩
  have hm : Antitone (fun i => risk P i p) := antitone_nat_of_succ_le (risk_down _ _)
  calc
    _ = ∑ _i ∈ range (k+1), risk P k p := by simp [risk, mul_comm]
    _ ≤ area P (k+1) p := sum_le_sum fun i hi => hm (Nat.le_of_lt_succ (mem_range.mp hi))
    _ ≤ _ := hb

end TraceBound
end

/- ## 14. The criterion in dimension 2^n -/

noncomputable section
namespace TraceBound
open Finset Green92
open scoped Classical

variable {n : ℕ}

/-- A diagonal map given directly by integer subsequence counts. -/
def countMap (y : Letter n) (u : Word n → ℝ) : Word n → ℝ :=
  fun x => u x * countSub x y

/-- Expansion on the positive cone is tested on one family of diagonal matrices.
The norm in the right-hand side of each inequality is the ordinary sup norm. -/
def expansion (n : ℕ) (c : ℝ) (f : Seminorm ℝ (Word n → ℝ)) : Prop :=
  ∀ u : Word n → ℝ, (∀ x, 0 ≤ u x) →
    c * ‖u‖ ≤ f u ∧
    ∑ y, f (countMap y u) ≤ (2 : ℝ)^n * (f u + ((∑ x, u x) - ‖u‖))

def deficits (n : ℕ) : Set ℝ :=
  {t | ∃ (c : ℝ) (f : Seminorm ℝ (Word n → ℝ)), expansion n c f ∧
    ∃ p : Word n → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧ t = c - f p}

/-- A geometric alternative to the arithmetic formula. Its vector space has
dimension 2^n. -/
def normValue (n : ℕ) : ℝ := sSup (deficits n)

lemma expansion_iff (c : ℝ) (f : Seminorm ℝ (Word n → ℝ)) :
    expansion n c f ↔ admissible (deletion n).toLaw c f := by
  have hN : 0 < (2 : ℝ)^n := by positivity
  have he (u : Word n → ℝ) (y : Letter n) :
      countMap y u = (2 : ℝ)^n • diagonal (deletion n).toLaw y u := by
    funext x
    change u x * (countSub x y : ℝ) = (2 : ℝ)^n * (u x * freq x y)
    rw [freq, card_mask]
    push_cast
    field_simp
  unfold expansion admissible
  simp_rw [he, map_smul_eq_mul, Real.norm_of_nonneg hN.le, ← mul_sum,
    mul_le_mul_iff_right₀ hN]
  rfl

lemma deficits_nonempty (n : ℕ) : (deficits n).Nonempty := by
  let z : Word n := fun _ => false
  let p : Word n → ℝ := Pi.single z 1
  have hp (x : Word n) : 0 ≤ p x := by simp [p, Pi.single_apply]; split <;> norm_num
  exact ⟨_, _, _, (expansion_iff _ _).mpr (accumulated_admissible (deletion n).toLaw 0),
    p, hp, by simp [p, Pi.single_apply], rfl⟩

lemma deficits_bounded (hn : 1 ≤ n) :
    ∀ b ∈ deficits n, b ≤ 29/20 * (numTraces n : ℝ) := by
  rintro _ ⟨c, f, hf, p, hp, hs, rfl⟩
  have hg := optimal_good n
  obtain ⟨d, hd⟩ := (good_iff _ _).mp hg
  exact norm_bound (deletion n).toLaw hp hs ((expansion_iff c f).mp hf)
    (positive_budget hn hg) d hd

theorem traces_of_expansion {B : ℝ} (hB : ∀ b ∈ deficits n, b ≤ B) :
    Good n ⌊20 * B⌋₊ :=
  (good_iff n _).mpr (decoder_of_norm_bounds (deletion n).toLaw
    (fun c f hf p hp hs => hB _ ⟨c, f, (expansion_iff c f).mpr hf, p, hp, hs, rfl⟩))

end TraceBound

namespace Green92
open TraceBound Asymptotics Filter

theorem green_92_norm_bounds {n : ℕ} (hn : 1 ≤ n) :
    normValue n ≤ 29/20 * (numTraces n : ℝ) ∧
      (numTraces n : ℝ) ≤ 20 * normValue n := by
  have hb : BddAbove (deficits n) := ⟨_, deficits_bounded hn⟩
  refine ⟨csSup_le (deficits_nonempty n) (deficits_bounded hn), ?_⟩
  have h : Good n ⌊20 * normValue n⌋₊ := traces_of_expansion fun _ h => le_csSup hb h
  have hp : 0 ≤ 20 * normValue n := by
    by_contra! hneg
    have hz := positive_budget hn h
    rw [Nat.floor_of_nonpos hneg.le] at hz
    omega
  exact (Nat.cast_le.mpr (Nat.sInf_le (s := {j | Good n j}) h)).trans (Nat.floor_le hp)

theorem green_92_norm : (fun n ↦ (numTraces n : ℝ)) =Θ[atTop] normValue := by
  constructor
  · rw [isBigO_iff]
    refine ⟨20, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (green_92_norm_bounds hn).2.trans
      (mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact le_abs_self _) (by norm_num))
  · rw [isBigO_iff]
    refine ⟨29/20, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hb := green_92_norm_bounds hn
    have hp : 0 ≤ normValue n := by linarith [Nat.cast_nonneg (α := ℝ) (numTraces n)]
    rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hb.1

end Green92
end

noncomputable section
namespace TraceBound
open Finset Filter
open scoped Topology

/-- The seminorm optimization equals the supremum, over fixed priors and
finite horizons, of the sum of optimal average errors. This identity includes
every horizon, with no loss in the constant. -/
theorem normValue_le_iff {n : ℕ} (hn : 1 ≤ n) (B : ℝ) :
    normValue n ≤ B ↔
      ∀ (p : Word n → ℝ), (∀ i, 0 ≤ p i) → mass p = 1 →
        ∀ k : ℕ, area (deletion n).toLaw k p ≤ B := by
  constructor
  · intro h p hp hs k
    have hb : BddAbove (deficits n) := ⟨_, deficits_bounded hn⟩
    refine (le_csSup hb ?_).trans h
    refine ⟨k, _, (expansion_iff _ _).mpr (accumulated_admissible _ k), p, hp, hs, ?_⟩
    rw [accumulated_eq _ _ hp, hs, mul_one, sub_sub_cancel]
  · intro h
    apply csSup_le (deficits_nonempty n)
    rintro _ ⟨c, f, hf, p, hp, hs, rfl⟩
    have ha := h p hp hs
    have hm : Summable (fun k => risk (deletion n).toLaw k p) :=
      summable_of_sum_range_le (fun k => bayes_nn (batch (deletion n).toLaw k) hp) ha
    have ht : Tendsto (fun k => c * risk (deletion n).toLaw k p) atTop (𝓝 0) := by
      simpa using hm.tendsto_atTop_zero.const_mul c
    apply sub_nonpos.mp
    apply ge_of_tendsto ht
    refine Eventually.of_forall fun k => ?_
    have hd := deficit_le _ ((expansion_iff c f).mp hf) k hp
    rw [show mass p = 1 from hs] at hd
    linarith [ha k]

end TraceBound
end

/- ## 15. Pairwise bounds from Hellinger affinity -/

noncomputable section
namespace TraceBound
open Finset
open scoped Classical

variable {X Y : Type} [Fintype Y]

/-- Hellinger affinity of two rows of a finite channel. -/
def affinity (P : Law X Y) (x z : X) : ℝ :=
  ∑ y, √(P.prob x y * P.prob z y)

lemma affinity_nn (P : Law X Y) (x z : X) : 0 ≤ affinity P x z :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma affinity_batch (P : Law X Y) (m : ℕ) (x z : X) :
    affinity (batch P m) x z = affinity P x z ^ m := by
  calc
    _ = ∑ t : Fin m → Y, ∏ i, √(P.prob x (t i) * P.prob z (t i)) := by
      refine sum_congr rfl fun t _ => ?_
      simp only [batch, ← prod_mul_distrib]
      exact Real.sqrt_prod _ (fun i _ => mul_nonneg (P.nn _ _) (P.nn _ _))
    _ = ∏ _i : Fin m, ∑ y, √(P.prob x y * P.prob z y) :=
      (Fintype.prod_sum (ι := Fin m) (κ := fun _ => Y) (fun _ y => √(P.prob x y * P.prob z y))).symm
    _ = _ := by simp [affinity]

lemma affinity_le_loss (P : Law X Y) {x z : X} (hne : x ≠ z) (d : Y → X) :
    affinity P x z ≤ 1/3 + 4/3 * (err P d x + err P d z) := by
  have h (y : Y) :
      √(P.prob x y * P.prob z y) ≤
      (P.prob x y + P.prob z y) / 6 +
        4/3 * (P.prob x y * miss x (d y) + P.prob z y * miss z (d y)) := by
    have hx := P.nn x y
    have hz := P.nn z y
    by_cases he : d y = x
    · simp only [miss, he, if_true, if_neg hne]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg (P.prob x y - 9 * P.prob z y)]
    · have hu := mul_nonneg hz (miss_nn z (d y))
      simp only [miss, if_neg he] at *
      refine le_trans (b := (P.prob x y + P.prob z y) / 6 + 4/3 * P.prob x y) ?_ (by linarith)
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg (P.prob z y - 9 * P.prob x y)]
  have hs := sum_le_sum (s := univ) fun y _ => h y
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, P.total, P.total, ← mul_sum,
    sum_add_distrib] at hs
  unfold affinity err
  linarith

lemma affinity_le_of_rule (P : Law X Y) {x z : X} (hne : x ≠ z) (d : Y → X)
    (hd : ∀ i, err P d i ≤ 1/10) : affinity P x z ≤ 3/5 := by
  have hs := affinity_le_loss P hne d
  linarith [hd x, hd z]

lemma pair_lower (P : Law X Y) {m : ℕ} {x z : X} (hne : x ≠ z) (d : (Fin m → Y) → X)
    (hd : ∀ i, err (batch P m) d i ≤ 1/10) :
    2/5 ≤ m * (1 - affinity P x z) := by
  have h := affinity_le_of_rule (batch P m) hne d hd
  rw [affinity_batch] at h
  have h' := one_add_mul_le_pow
    (show -2 ≤ affinity P x z - 1 by linarith [affinity_nn P x z]) m
  rw [add_sub_cancel] at h'
  linarith

variable [Fintype X] [Nonempty X]

/-- The maximum-likelihood rule is simultaneously controlled by the sum of
the pairwise affinities from each input. -/
lemma likelihood (P : Law X Y) (m : ℕ) :
    ∃ d : (Fin m → Y) → X, ∀ x,
      err (batch P m) d x ≤ ∑ z, if z = x then 0 else affinity P x z ^ m := by
  let Q := batch P m
  choose d _ hd using fun y => exists_max_image univ (fun i => Q.prob i y) univ_nonempty
  refine ⟨d, fun x => ?_⟩
  have hw (y : Fin m → Y) : Q.prob x y * miss x (d y) ≤
      ∑ z, if z = x then 0 else √(Q.prob x y * Q.prob z y) := by
    refine le_trans ?_ (single_le_sum (f := fun z => if z = x then 0 else
        √(Q.prob x y * Q.prob z y)) (fun i _ => by split <;> positivity) (mem_univ (d y)))
    unfold miss
    split
    · simp
    · rw [mul_one]
      exact Real.le_sqrt_of_sq_le (by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (hd y x (mem_univ x)) (Q.nn _ _))
  refine le_trans (sum_le_sum (s := univ) (fun y _ => hw y)) ?_
  rw [sum_comm]
  exact sum_le_sum fun z _ => by
    by_cases he : z = x
    · simp [he]
    · simp only [if_neg he]
      exact (affinity_batch P m x z).le

end TraceBound
end

noncomputable section
namespace TraceBound
open Finset Green92
open scoped Classical

variable {n : ℕ}

/-- This pair statistic uses only the embedding counts of two words. -/
def overlap (x z : Word n) : ℝ := (∑ y, √((countSub x y : ℝ) * countSub z y)) / 2^n

def maxOverlap (n : ℕ) : ℝ :=
  peak (fun u : Word n × Word n => if u.1 = u.2 then 0 else overlap u.1 u.2)

def separation (n : ℕ) : ℝ := 1 - maxOverlap n

lemma overlap_eq (x z : Word n) : overlap x z = affinity (deletion n).toLaw x z := by
  rw [overlap, affinity, sum_div]
  refine sum_congr rfl fun y _ => ?_
  change _ = √(freq x y * freq z y)
  rw [freq, freq, card_mask]
  push_cast
  rw [div_mul_div_comm, ← sq, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]

lemma overlap_le {x z : Word n} (hne : x ≠ z) :
    affinity (deletion n).toLaw x z ≤ maxOverlap n := by
  have h : (if x = z then 0 else overlap x z) ≤ maxOverlap n :=
    le_peak (fun u : Word n × Word n => if u.1 = u.2 then 0 else overlap u.1 u.2) (x, z)
  rwa [if_neg hne, overlap_eq] at h

lemma separation_le (n : ℕ) : separation n ≤ 1 := by
  let x : Word n := fun _ => false
  have h : (if x = x then 0 else overlap x x) ≤ maxOverlap n :=
    le_peak (fun u : Word n × Word n => if u.1 = u.2 then 0 else overlap u.1 u.2) (x, x)
  rw [if_pos rfl] at h
  exact sub_le_self _ h

lemma pair_budget (hn : 1 ≤ n) : 2/5 ≤ (numTraces n : ℝ) * separation n := by
  have hg := optimal_good n
  obtain ⟨d, hd⟩ := (good_iff n _).mp hg
  obtain ⟨⟨x, z⟩, he⟩ := peak_eq (fun u : Word n × Word n =>
    if u.1 = u.2 then 0 else overlap u.1 u.2)
  rw [separation, maxOverlap, he]
  change 2/5 ≤ _ * (1 - if x = z then 0 else overlap x z)
  split
  next =>
    have ht : (1 : ℝ) ≤ numTraces n := by exact_mod_cast positive_budget hn hg
    linarith
  next hne =>
    rw [overlap_eq]
    exact pair_lower _ hne d hd

lemma separation_pos (hn : 1 ≤ n) : 0 < separation n := by
  by_contra! he
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (numTraces n)) he,
    pair_budget hn]

lemma traces_of_separation {m : ℕ} (h : Real.log (10 * 2^n) ≤ m * separation n) :
    Good n m := by
  have hi : (2 : ℝ)^n * Real.exp (-(m : ℝ) * separation n) ≤ 1/10 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have h' := Real.exp_monotone h
    rw [Real.exp_log (by positivity)] at h'
    linarith
  obtain ⟨d, hd⟩ := likelihood (deletion n).toLaw m
  refine (good_iff n m).mpr ⟨d, fun x => (hd x).trans ?_⟩
  calc
    _ ≤ ∑ _i : Word n, Real.exp (-(m : ℝ) * separation n) := by
      refine sum_le_sum fun z _ => ?_
      split
      · exact (Real.exp_pos _).le
      next hne =>
        rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
        refine pow_le_pow_left₀ (affinity_nn _ _ _) ?_ _
        refine (overlap_le (Ne.symm hne)).trans ?_
        unfold separation
        linarith [Real.add_one_le_exp (-(1 - maxOverlap n))]
    _ = (2 : ℝ)^n * Real.exp (-(m : ℝ) * separation n) := by
      rw [sum_const, card_univ, card_word, nsmul_eq_mul]
      push_cast
      rfl
    _ ≤ _ := hi

end TraceBound

namespace Green92
open TraceBound

/-- A much smaller, pairwise estimate with a logarithmic factor in the number of words. -/
theorem green_92_pair_bounds {n : ℕ} (hn : 1 ≤ n) :
    (2/5) / separation n ≤ (numTraces n : ℝ) ∧
      numTraces n ≤ ⌈Real.log (10 * 2^n) / separation n⌉₊ := by
  have hp := separation_pos hn
  exact ⟨(div_le_iff₀ hp).mpr (pair_budget hn),
    Nat.sInf_le (s := {j | Good n j}) (traces_of_separation
      ((div_le_iff₀ hp).mp (Nat.le_ceil _)))⟩

end Green92
end

/- ## 16. A product of rotations and the maximum modulus principle -/

noncomputable section
namespace TraceBound.Arc
open Finset Metric

def turn (L j : ℕ) : ℂ :=
  Complex.exp (Complex.I * (((j : ℝ)-L) * 4 / L : ℝ))

lemma turn_norm (L j : ℕ) : ‖turn L j‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

lemma near_one {L : ℕ} (hL : 1 ≤ L) {v : ℂ} (hv : ‖v‖ = 1) :
    ∃ j ∈ range (2*L+1), ‖turn L j * v - 1‖ ≤ 4/(L : ℝ) := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  let a := (L : ℝ) - v.arg * L / 4
  have hlo : 0 ≤ a := by
    unfold a
    nlinarith [mul_le_mul_of_nonneg_right ((Complex.arg_le_pi v).trans Real.pi_lt_four.le) hp.le]
  have hhi : a ≤ 2 * L := by
    unfold a
    nlinarith [mul_le_mul_of_nonneg_right
      (show -4 ≤ v.arg by linarith [Complex.neg_pi_lt_arg v, Real.pi_lt_four]) hp.le]
  let j := ⌊a⌋₊
  have hj : (j : ℝ) ≤ a := Nat.floor_le hlo
  have hj' : a < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have hmem : j ≤ 2*L := by exact_mod_cast hj.trans hhi
  refine ⟨j, mem_range.mpr (by omega), ?_⟩
  have he : Complex.exp (Complex.I * (v.arg : ℂ)) = v := by
    simpa [hv, mul_comm] using Complex.norm_mul_exp_arg_mul_I v
  let b := ((j : ℝ)-L)*4/L
  have ht : turn L j * v = Complex.exp (Complex.I * ((b + v.arg : ℝ) : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, he]
    rfl
  rw [ht]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_le]
  unfold a at hj hj'
  unfold b
  constructor
  · rw [← neg_div, ← sub_le_iff_le_add, div_sub' hp.ne', div_le_div_iff_of_pos_right hp]
    linarith
  · rw [← le_sub_iff_add_le, div_sub' hp.ne', div_le_div_iff_of_pos_right hp]
    linarith

lemma max_point {F : ℂ → ℂ} (hd : Differentiable ℂ F) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ‖F 0‖ ≤ ‖F v‖ := by
  obtain ⟨v, hv, hm⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, by simp⟩ hd.continuous.norm.continuousOn
  refine ⟨v, by simpa using hv, ?_⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := closedBall (0 : ℂ) 1) isBounded_closedBall hd.diffContOnCl ?_ (subset_closure (by simp))
  rw [frontier_closedBall _ one_ne_zero]
  exact fun z hz => hm hz

/-- Apply the maximum modulus principle to a finite product of rotations.
At a maximizing point one rotation is near 1, and all other factors are bounded. -/
lemma large_near_one {G : ℂ → ℂ} (hd : Differentiable ℂ G) (h0 : 3/8 ≤ ‖G 0‖)
    (hb : ∀ u, ‖u‖ = 1 → ‖G u‖ ≤ 6) {L : ℕ} (hL : 1 ≤ L) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖u-1‖ ≤ 4/(L : ℝ) ∧
      (1/16 : ℝ)^(2*L+1) ≤ ‖G u‖ := by
  let S := range (2*L+1)
  let F := fun v => ∏ j ∈ S, G (turn L j * v)
  have hF : Differentiable ℂ F := Differentiable.fun_finsetProd fun j _ =>
    hd.comp (differentiable_const _ |>.mul differentiable_id)
  obtain ⟨v, hv, hm⟩ := max_point hF
  obtain ⟨j, hj, ht⟩ := near_one hL hv
  have hn (i : ℕ) : ‖turn L i * v‖ = 1 := by rw [norm_mul, turn_norm, hv, mul_one]
  refine ⟨_, hn j, ht, ?_⟩
  have hp : (∏ i ∈ S.erase j, ‖G (turn L i * v)‖) ≤ (6 : ℝ)^(2*L+1) := by
    refine le_trans (prod_le_prod (g := fun _ => (6 : ℝ))
      (fun _ _ => norm_nonneg _) (fun i _ => hb _ (hn i))) ?_
    rw [prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    exact (card_le_card (erase_subset _ _)).trans_eq (card_range _)
  have h : (3/8 : ℝ)^(2*L+1) ≤ (6 : ℝ)^(2*L+1) * ‖G (turn L j * v)‖ := by
    refine le_trans (pow_le_pow_left₀ (by norm_num) h0 _) ?_
    unfold F at hm
    rw [norm_prod, norm_prod] at hm
    simp only [mul_zero, prod_const, S, card_range] at hm
    rw [← prod_erase_mul _ _ hj] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  rw [show (1/16 : ℝ) = (3/8)/6 by norm_num, div_pow, div_le_iff₀ (by positivity)]
  rwa [mul_comm ‖G _‖]

def point (u : ℂ) := (1 + 3 * u) / 4

lemma geometry {u : ℂ} (hu : ‖u‖ = 1) :
    ‖point u‖^2 = 1 - (3/16) * ‖u-1‖^2 ∧
    ‖1-point u‖^2 = (9/16) * ‖u-1‖^2 ∧
    ‖2*point u-1‖^2 = 1 + (3/4) * ‖u-1‖^2 := by
  have he : ‖u‖^2 = 1 := by simp [hu]
  simp only [point, Complex.sq_norm, Complex.normSq_apply] at he ⊢
  norm_num
  constructor
  · linarith
  constructor <;> linarith

lemma point_bounds {u : ℂ} (hu : ‖u‖ = 1) :
    1/2 ≤ ‖point u‖ ∧ ‖point u‖ ≤ 1 ∧
    ‖1-point u‖^2 = 3 * (1 - ‖point u‖) * (1 + ‖point u‖) := by
  obtain ⟨hz, hz', _⟩ := geometry hu
  have h : ‖u-1‖ ≤ 2 := by
    have h := norm_sub_le u (1 : ℂ)
    rw [hu, norm_one] at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [norm_nonneg (u-1), norm_nonneg (point u)]
  · nlinarith [sq_nonneg ‖u-1‖]
  · linarith

lemma cost {u : ℂ} {L : ℕ} (hu : ‖u‖ = 1) (ht : ‖u-1‖ ≤ 4/(L : ℝ))
    : 1 ≤ ‖point u‖ * Real.exp (6 / (L : ℝ)^2) ∧
      ‖2*point u-1‖ ≤ Real.exp (6 / (L : ℝ)^2) := by
  obtain ⟨hz, _, hw⟩ := geometry hu
  obtain ⟨hp, hq, _⟩ := point_bounds hu
  have h : ‖u-1‖^2 ≤ 16/(L : ℝ)^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) ht 2
    norm_num [div_pow] at hh
    exact hh
  have h0 := Real.add_one_le_exp (6 / (L : ℝ)^2)
  have hn : 0 ≤ 6 / (L : ℝ)^2 := by positivity
  rw [div_eq_mul_inv] at h h0 hn ⊢
  constructor
  · have hlo : 1 - ‖point u‖ ≤ 3 * ((L : ℝ)^2)⁻¹ := by
      linarith [mul_le_of_le_one_right (norm_nonneg (point u)) hq]
    linarith [mul_le_mul_of_nonneg_right hp hn,
      mul_le_mul_of_nonneg_left h0 (norm_nonneg (point u))]
  · nlinarith [sq_nonneg (‖2*point u-1‖-1)]

lemma cost_pow {L n : ℕ} (hL : 1 ≤ L) (hn : n ≤ L^3) :
    Real.exp (6 / (L : ℝ)^2) ^ n ≤ Real.exp (6 * L) := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [show (n : ℝ) ≤ (L : ℝ)^3 by exact_mod_cast hn]

end TraceBound.Arc
end

/- ## 17. Separation of the polynomials of two distinct words -/

noncomputable section
namespace TraceBound.Arc

def bit (b : Bool) : ℂ := if b then 1 else 0

def poly : List Bool → ℂ → ℂ
  | [], _ => 0
  | b :: bs, z => bit b + z * poly bs z

lemma bit_le (b : Bool) : ‖bit b‖ ≤ 1 := by cases b <;> simp [bit]

lemma bits_le (b c : Bool) : ‖bit b - bit c‖ ≤ 1 := by cases b <;> cases c <;> simp [bit]

lemma bits_eq {b c : Bool} (h : b ≠ c) : ‖bit b - bit c‖ = 1 := by
  cases b <;> cases c <;> simp_all [bit]

lemma poly_diff (l : List Bool) : Differentiable ℂ (poly l) := by
  induction l with
  | nil => exact differentiable_const _
  | cons b bs ih =>
    change Differentiable ℂ (fun z => bit b + z * poly bs z)
    exact (differentiable_const _).add (differentiable_id.mul ih)

lemma poly_le (l : List Bool) {z : ℂ} {R : ℝ} (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖poly l z‖ ≤ l.length * R ^ l.length := by
  induction l with
  | nil => simp [poly]
  | cons b bs ih =>
    have hn : 0 ≤ R := by linarith
    rw [poly, List.length_cons, Nat.cast_succ, pow_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h := mul_le_mul hz ih (norm_nonneg _) hn
    linarith [bit_le b, one_le_pow₀ hR (n := bs.length+1) |>.trans_eq (pow_succ R bs.length)]

lemma diff_le {l r : List Bool} (hl : l.length = r.length) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (1 - ‖z‖) * ‖poly l z - poly r z‖ ≤ 1 := by
  induction l generalizing r with
  | nil =>
    have hr : r = [] := List.length_eq_zero_iff.mp hl.symm
    simp [hr]
  | cons a l ih =>
    cases r with
    | nil => simp at hl
    | cons b r =>
      have hj := ih (r := r) (by simpa using hl)
      have he : poly (a::l) z - poly (b::r) z = bit a - bit b + z*(poly l z - poly r z) := by
        simp only [poly]
        ring
      rw [he]
      have hm := norm_add_le (bit a - bit b) (z*(poly l z - poly r z))
      rw [norm_mul] at hm
      linarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hz),
        mul_le_mul_of_nonneg_left (bits_le a b) (sub_nonneg.mpr hz),
        mul_le_mul_of_nonneg_left hj (norm_nonneg z)]

lemma first_diff {l r : List Bool} (hl : l.length = r.length) (hne : l ≠ r) :
    ∃ (k : ℕ) (a b : Bool) (s t : List Bool),
      k ≤ l.length ∧ a ≠ b ∧ s.length = t.length ∧
      ∀ z : ℂ, poly l z - poly r z = z^k * (poly (a::s) z - poly (b::t) z) := by
  induction l generalizing r with
  | nil => exact False.elim (hne (List.length_eq_zero_iff.mp hl.symm).symm)
  | cons a l ih =>
    cases r with
    | nil => simp at hl
    | cons b r =>
      have h : l.length = r.length := by simpa using hl
      by_cases he : a = b
      · subst b
        obtain ⟨k, b, c, s, t, hk, hb, hs, h'⟩ := ih h (fun hh => hne (by rw [hh]))
        refine ⟨k+1, b, c, s, t, by simpa, hb, hs, fun z => ?_⟩
        rw [poly, poly, add_sub_add_left_eq_sub, ← mul_sub, h', pow_succ']
        ring
      · exact ⟨0, a, b, l, r, by omega, he, h, by simp⟩

def damped (l r : List Bool) (u : ℂ) : ℂ :=
  (1 - point u)^2 * (poly l (point u) - poly r (point u))

lemma damped_diff (l r : List Bool) : Differentiable ℂ (damped l r) := by
  have hp : Differentiable ℂ point := by unfold point; fun_prop
  exact (((differentiable_const _).sub hp).pow 2).mul
    (((poly_diff l).comp hp).sub ((poly_diff r).comp hp))

lemma damped_le {l r : List Bool} (hl : l.length = r.length) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖damped l r u‖ ≤ 6 := by
  obtain ⟨_, hz, he⟩ := point_bounds hu
  rw [damped, norm_mul, norm_pow, he]
  have hd := diff_le hl hz
  linarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1 + ‖point u‖)]

lemma damped_zero {a b : Bool} {s t : List Bool} (hb : a ≠ b) (hs : s.length = t.length) :
    3/8 ≤ ‖damped (a::s) (b::t) 0‖ := by
  have hn : ‖point 0‖ = 1/4 := by simp [point]
  have hm : ‖1 - point 0‖ = 3/4 := by
    rw [show 1 - point 0 = (3 : ℂ)/4 by unfold point; ring]
    norm_num
  have ht := diff_le hs (show ‖point 0‖ ≤ 1 by rw [hn]; norm_num)
  rw [hn] at ht
  have he : poly (a::s) (point 0) - poly (b::t) (point 0) =
      bit a - bit b + point 0 * (poly s (point 0) - poly t (point 0)) := by
    simp only [poly]
    ring
  have h := norm_sub_le (bit a - bit b + point 0 * (poly s (point 0) - poly t (point 0)))
    (point 0 * (poly s (point 0) - poly t (point 0)))
  rw [add_sub_cancel_right, bits_eq hb, norm_mul, hn] at h
  rw [damped, norm_mul, norm_pow, hm, he]
  linarith

lemma arc_size {L : ℕ} (hL : 1 ≤ L) :
    4 * Real.exp (-(12 * (L : ℝ))) ≤ (1/16 : ℝ)^(2*L+1) := by
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h3 : 16 ≤ Real.exp 3 := by
    have h : (16 : ℝ) ≤ Real.exp 1 ^ 3 := by
      exact (by norm_num : (16 : ℝ) ≤ (2.7 : ℝ)^3).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
    rwa [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ)*1 = 3 by norm_num] at h
  have h2 : 4 ≤ Real.exp 3 := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, one_div, inv_pow, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine (mul_le_mul h2 (pow_le_pow_left₀ (by norm_num) h3 _)
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith

/-- A point in the image of the small arc separates the two polynomials. -/
lemma distinguish {l r : List Bool} (hl : l.length = r.length) (hne : l ≠ r)
    {L : ℕ} (hL : 1 ≤ L) (hn : l.length ≤ L^3) :
    ∃ w : ℂ, ‖w‖ ≤ Real.exp (6 / (L : ℝ)^2) ∧
      Real.exp (-(18 * (L : ℝ))) ≤ ‖poly l ((1+w)/2) - poly r ((1+w)/2)‖ := by
  obtain ⟨k, a, b, s, t, hk, hb, hs, he⟩ := first_diff hl hne
  have hd : ∀ u, ‖u‖ = 1 → ‖damped (a::s) (b::t) u‖ ≤ 6 :=
    fun _ hu => damped_le (by simpa) hu
  obtain ⟨u, hu, ht, hg⟩ := large_near_one (damped_diff _ _) (damped_zero hb hs) hd hL
  obtain ⟨hc, hw⟩ := cost hu ht
  refine ⟨2 * point u - 1, hw, ?_⟩
  have h₁ : Real.exp (-(12 * (L : ℝ))) ≤
      ‖poly (a::s) (point u) - poly (b::t) (point u)‖ := by
    have h₂ : ‖1 - point u‖ ≤ 2 := by
      have h := norm_sub_le (1 : ℂ) (point u)
      rw [norm_one] at h
      linarith [(point_bounds hu).2.1]
    rw [damped, norm_mul, norm_pow] at hg
    have h₃ : ‖1 - point u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1-point u)]
    linarith [arc_size hL, mul_le_mul_of_nonneg_right h₃
      (norm_nonneg (poly (a::s) (point u) - poly (b::t) (point u)))]
  have h₂ : Real.exp (-(6 * (L : ℝ))) ≤ ‖point u‖^k := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (by positivity)]
    have h := one_le_pow₀ hc (n := k)
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (cost_pow hL (hk.trans hn)) (by positivity))
  rw [show (1 + (2 * point u - 1)) / 2 = point u by ring, he, norm_mul, norm_pow]
  refine le_trans ?_ (mul_le_mul h₂ h₁ (by positivity) (by positivity))
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end TraceBound.Arc
end

/- ## 18. The generating function of a uniformly masked word -/

noncomputable section
namespace TraceBound
open Finset Green92

variable {n : ℕ}

/-- A mask splits into an independent first bit and a mask on the tail. -/
def splitMask (n : ℕ) : Bool × Mask n ≃ Mask (n+1) where
  toFun w := univ.filter fun i =>
    Fin.cases (motive := fun _ => Bool) w.1 (fun j => decide (j ∈ w.2)) i = true
  invFun s := (decide (0 ∈ s), univ.filter fun j => j.succ ∈ s)
  left_inv := by
    rintro ⟨b, s⟩
    simp
  right_inv := by
    intro s
    ext i
    cases i using Fin.cases <;> simp

lemma trace_split (x : Word (n+1)) (s : Mask n) (b : Bool) :
    Green92.trace x (splitMask n (b, s)) =
      let t := Green92.trace (fun i : Fin n => x i.succ) s
      if b then x 0 :: t else t := by
  cases b <;> simp [Green92.trace, List.finRange_succ, List.filter_cons, List.filter_map,
    splitMask, Function.comp_def]

lemma trace_length (x : Word n) (s : Mask n) :
    (Green92.trace x s).length ≤ n := by
  unfold Green92.trace
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma letter_length (y : Letter n) : y.val.length ≤ n := by
  obtain ⟨⟨x, s⟩, _, he⟩ := mem_image.mp y.property
  rw [← he]
  exact trace_length x s

namespace Arc

/-- Generating function for the expected bits of a random trace, multiplied
by the number of equally likely masks. -/
lemma sum_poly (x : Word n) (w : ℂ) :
    ∑ s : Mask n, poly (Green92.trace x s) w =
    (2 : ℂ)^n * (poly (List.ofFn x) ((1+w)/2) / 2) := by
  induction n with
  | zero => simp [poly, Green92.trace, Mask]
  | succ n ih =>
    rw [← (splitMask n).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [trace_split, if_true, Bool.false_eq_true, if_false, poly,
      sum_add_distrib, sum_const, card_univ, card_mask, nsmul_eq_mul, ← mul_sum]
    rw [ih, List.ofFn_succ, poly]
    push_cast
    ring

lemma mean_poly (x : Word n) (w : ℂ) :
    (∑ y, (freq x y : ℂ) * poly y.val w) = poly (List.ofFn x) ((1+w)/2) / 2 := by
  simp only [freq, count_sum, card_mask, Complex.ofReal_div, Complex.ofReal_sum,
    apply_ite (Complex.ofReal), Complex.ofReal_one, Complex.ofReal_zero,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat,
    div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm, div_eq_iff (by simp), mul_comm _ ((2 : ℂ)^n), ← sum_poly]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (emit x s) (mem_univ _)]
  · simp [emit]
  · intro y _ hne
    simp [Ne.symm hne]

end Arc
end TraceBound
end

/- ## 19. An explicit upper bound in terms of n -/

noncomputable section
namespace TraceBound
open Finset

variable {X Y : Type} [Fintype Y]

def distance (P : Law X Y) (x z : X) := ∑ y, |P.prob x y - P.prob z y|

lemma distance_sq (P : Law X Y) (x z : X) : distance P x z ^ 2 ≤ 8 * (1 - affinity P x z) := by
  let a (y : Y) := √(P.prob x y)
  let b (y : Y) := √(P.prob z y)
  have ha (y : Y) : a y ^ 2 = P.prob x y := Real.sq_sqrt (P.nn _ _)
  have hb (y : Y) : b y ^ 2 = P.prob z y := Real.sq_sqrt (P.nn _ _)
  have he (y : Y) : |a y - b y| * (a y + b y) = |P.prob x y - P.prob z y| := by
    rw [← abs_of_nonneg (show 0 ≤ a y + b y from add_nonneg
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul, mul_comm, ← sq_sub_sq, ha, hb]
  have af (y : Y) : a y * b y = √(P.prob x y * P.prob z y) :=
    (Real.sqrt_mul (P.nn _ _) _).symm
  have h₁ : ∑ y, |a y - b y|^2 = 2 - 2 * affinity P x z := by
    simp_rw [sq_abs, sub_sq, ha, hb, mul_assoc, af]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, P.total, P.total, affinity]
    ring
  have h₂ : ∑ y, (a y + b y)^2 = 2 + 2 * affinity P x z := by
    simp_rw [add_sq, ha, hb, mul_assoc, af]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, P.total, P.total, affinity]
    ring
  have h := sum_mul_sq_le_sq_mul_sq univ (fun y => |a y - b y|) (fun y => a y + b y)
  simp_rw [he, h₁, h₂] at h
  unfold distance
  nlinarith [sq_nonneg (1 - affinity P x z)]

lemma difference_of_means (P : Law X Y) (x z : X) (f : Y → ℂ) {C : ℝ}
    (h : ∀ y, ‖f y‖ ≤ C) :
    ‖(∑ y, (P.prob x y : ℂ) * f y) - ∑ y, (P.prob z y : ℂ) * f y‖ ≤ distance P x z * C := by
  rw [← sum_sub_distrib, distance, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h y) (abs_nonneg _)

namespace Arc
open Green92

variable {n L : ℕ}

lemma signal {x z : Word n} (hne : x ≠ z) (hL : 1 ≤ L) (hn : n ≤ L^3) :
    Real.exp (-(18 * (L : ℝ))) / 2 ≤
      distance (deletion n).toLaw x z * (n * Real.exp (6 * (L : ℝ))) := by
  have hneq : List.ofFn x ≠ List.ofFn z := fun h => hne (List.ofFn_injective h)
  obtain ⟨w, hw, hp⟩ := distinguish (by simp) hneq hL (by simpa)
  let R := Real.exp (6 / (L : ℝ)^2)
  have hr : 1 ≤ R := Real.one_le_exp (by positivity)
  have h (y : Letter n) : ‖poly y.val w‖ ≤ n * Real.exp (6 * (L : ℝ)) := by
    refine (poly_le _ hr hw).trans ?_
    exact mul_le_mul (by exact_mod_cast letter_length y)
      (cost_pow hL ((letter_length y).trans hn)) (by positivity) (by positivity)
  have he := difference_of_means (deletion n).toLaw x z (fun y => poly y.val w) h
  change ‖(∑ y, (freq x y : ℂ) * poly y.val w) - ∑ y, (freq z y : ℂ) * poly y.val w‖ ≤ _ at he
  rw [mean_poly, mean_poly, ← sub_div, norm_div, Complex.norm_ofNat] at he
  exact (div_le_div_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 2)).trans he

lemma pair_signal {x z : Word n} (hne : x ≠ z) (hL : 1 ≤ L) (hn : n ≤ L^3) :
    1 ≤ 32 * (n : ℝ)^2 * Real.exp (48 * (L : ℝ)) *
      (1 - affinity (deletion n).toLaw x z) := by
  let D := distance (deletion n).toLaw x z
  have hd : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  have h₁ : 1 ≤ 2 * D * n * Real.exp (24 * (L : ℝ)) := by
    have h := signal hne hL hn
    rw [Real.exp_neg, ← one_div] at h
    have hk := (div_le_iff₀ (Real.exp_pos _)).mp ((div_le_iff₀
      (by norm_num : (0 : ℝ) < 2)).mp h)
    rw [show 24 * (L : ℝ) = 6 * L + 18 * L by ring, Real.exp_add]
    exact hk.trans_eq (by unfold D; ring)
  have he : Real.exp (48 * (L : ℝ)) = Real.exp (24 * (L : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  refine (one_le_pow₀ h₁ (n := 2)).trans ?_
  have hh : D^2 ≤ 8 * (1 - affinity (deletion n).toLaw x z) := distance_sq _ _ _
  linarith only [mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 4 * (n : ℝ)^2 * Real.exp (24 * (L : ℝ)) ^ 2)]

lemma exp_mono_nat (a : ℝ) (ha : 0 ≤ a) (hL : 1 ≤ L) : Real.exp a ≤ Real.exp (a * L) :=
  Real.exp_monotone (le_mul_of_one_le_right ha (by exact_mod_cast hL))

lemma n_cost (hn : n ≤ L^3) : (n : ℝ) ≤ Real.exp (3 * (L : ℝ)) := by
  have hx : (L : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  refine (show (n : ℝ) ≤ (L : ℝ)^3 by exact_mod_cast hn).trans ?_
  simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using
    pow_le_pow_left₀ (Nat.cast_nonneg _) hx 3

lemma log_cost (hL : 1 ≤ L) (hn : n ≤ L^3) :
    Real.log (10 * 2^n) ≤ Real.exp (6 * (L : ℝ)) := by
  have hc : 10 + 2 ≤ Real.exp (3 * (L : ℝ)) := by
    refine le_trans ?_ (exp_mono_nat 3 (by norm_num) hL)
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
      (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1) 3
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have h₁ : Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
  have h₂ : Real.log 10 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<10)]
  have he : 1 ≤ Real.exp (3 * (L : ℝ)) := Real.one_le_exp (by positivity)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show 6 * (L : ℝ) = 3 * L + 3 * L by ring, Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left hc (Real.exp_pos (3 * L)).le,
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n), n_cost hn]

lemma factor_cost (hL : 1 ≤ L) (hn : n ≤ L^3) :
    32 * (n : ℝ)^2 * Real.exp (48 * (L : ℝ)) ≤ Real.exp (58 * (L : ℝ)) := by
  have hc : 32 ≤ Real.exp (4 * (L : ℝ)) := by
    refine le_trans ?_ (exp_mono_nat 4 (by norm_num) hL)
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
      (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1) 4
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have h := mul_le_mul hc (pow_le_pow_left₀ (by positivity) (n_cost hn) 2)
    (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact congrArg _ (by ring)

lemma separation_bound (hn' : 1 ≤ n) (hL : 1 ≤ L) (hn : n ≤ L^3) :
    1 ≤ Real.exp (58 * (L : ℝ)) * separation n := by
  have hp := separation_pos hn'
  obtain ⟨⟨x, z⟩, he⟩ := peak_eq (fun u : Word n × Word n =>
    if u.1 = u.2 then 0 else overlap u.1 u.2)
  change maxOverlap n = (if x = z then 0 else overlap x z) at he
  split at he
  · rw [separation, he, sub_zero, mul_one]
    exact Real.one_le_exp (by positivity)
  next hne =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (factor_cost hL hn) hp.le)
    rw [separation, he, overlap_eq]
    exact pair_signal hne hL hn

theorem cube_budget (hn' : 1 ≤ n) (hL : 1 ≤ L) (hn : n ≤ L^3) :
    numTraces n ≤ ⌈Real.exp (64 * (L : ℝ))⌉₊ := by
  refine Nat.sInf_le (s := {j | Good n j}) (traces_of_separation ?_)
  refine (log_cost hL hn).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (separation_pos hn').le)
  rw [show 64 * (L : ℝ) = 6 * L + 58 * L by ring, Real.exp_add, mul_assoc]
  exact le_mul_of_one_le_right (Real.exp_pos _).le (separation_bound hn' hL hn)

end Arc
end TraceBound

namespace Green92
open TraceBound.Arc

/-- A direct bound in n from the generating function of the mean trace. -/
theorem green_92_mean_upper {n : ℕ} (hn : 1 ≤ n) :
    numTraces n ≤ ⌈Real.exp (128 * (n : ℝ) ^ (1/3 : ℝ))⌉₊ := by
  let r := (n : ℝ) ^ (1/3 : ℝ)
  let L := ⌈r⌉₊
  have hr : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hL : 1 ≤ L := by exact_mod_cast hr.trans (Nat.le_ceil r)
  have hcube : n ≤ L^3 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ r) (Nat.le_ceil r) 3
    unfold r at hh
    rw [← Real.rpow_mul_natCast (by positivity)] at hh
    norm_num at hh
    exact_mod_cast hh
  refine (cube_budget hn hL hcube).trans (Nat.ceil_mono (Real.exp_monotone ?_))
  have hl : (L : ℝ) < r + 1 := Nat.ceil_lt_add_one (by positivity)
  change 64 * (L : ℝ) ≤ 128 * r
  linarith

end Green92
end

/- ## 20. Affinity of two adjacent binomial laws -/

noncomputable section
namespace TraceBound.Marker
open Finset

/-- Probability of retaining i positions out of k. -/
def bin (k i : ℕ) := (k.choose i : ℝ) / 2^k

lemma bin_nn (k i : ℕ) : 0 ≤ bin k i := by unfold bin; positivity

lemma bin_zero (k : ℕ) : bin k (k+1) = 0 := by simp [bin]

lemma bin_step (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (k+2), bin (k+1) i * f i =
      ((∑ i ∈ range (k+1), bin k i * f i) +
        ∑ i ∈ range (k+1), bin k i * f (i+1)) / 2 := by
  have h (i : ℕ) : bin (k+1) (i+1) = (bin k i + bin k (i+1))/2 := by
    simp only [bin, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring
  have h0 : bin (k+1) 0 = bin k 0 / 2 := by simp [bin, pow_succ, div_mul_eq_div_div]
  have he := sum_range_succ' (fun i => bin k i * f i) (k+1)
  rw [sum_range_succ, bin_zero, zero_mul, add_zero] at he
  rw [sum_range_succ']
  simp_rw [h, div_mul_eq_mul_div, add_mul]
  rw [← sum_div, sum_add_distrib, h0, div_mul_eq_mul_div, he]
  ring

lemma bin_sum (k : ℕ) : ∑ i ∈ range (k+1), bin k i = 1 := by
  induction k with
  | zero => simp [bin]
  | succ k ih =>
    simpa [ih] using bin_step k (fun _ => 1)

lemma bin_mean (k : ℕ) : ∑ i ∈ range (k+1), bin k i * i = (k : ℝ)/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bin_step k (fun i => (i : ℝ))]
    simp only [Nat.cast_succ, mul_add, mul_one, sum_add_distrib, ih, bin_sum]
    ring

def ratio (k i : ℕ) : ℝ := 2 * ((k : ℝ)+1-i) / (k+1 : ℝ)

lemma bin_adjacent (k i : ℕ) (hi : i ≤ k+1) :
    bin k i = bin (k+1) i * ratio k i := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq k i)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi, Nat.cast_add, Nat.cast_one] at h
  rw [bin, bin, ratio, pow_succ]
  field_simp
  linarith

lemma ratio_variance (k : ℕ) :
    ∑ i ∈ range (k+2), bin (k+1) i * (ratio k i - 1)^2 = 1 / (k+1 : ℝ) := by
  have h (i : ℕ) (hi : i ∈ range (k+2)) :
      bin (k+1) i * (ratio k i - 1)^2 =
      bin (k+1) i - 2 / (k+1 : ℝ) * (bin k i * i) := by
    rw [bin_adjacent k i (Nat.le_of_lt_succ (mem_range.mp hi)), ratio]
    field_simp
    ring
  rw [sum_congr rfl h, sum_sub_distrib, bin_sum, ← mul_sum, sum_range_succ,
    bin_zero, zero_mul, add_zero, bin_mean]
  field_simp
  ring

def binAff (k : ℕ) := ∑ i ∈ range (k+2), √(bin k i * bin (k+1) i)

/-- A cubic minorant of the square root. The odd terms around one
cancel under reflection of the binomial law. -/
lemma sqrt_minorant {r : ℝ} (h : 0 ≤ r) (hu : r ≤ 2) :
    2 * √r ≥ 1 + r - 3/5 * (r - 1)^2 + 2/5 * (r - 1)^3 := by
  let s := √r
  have he : s^2 = r := Real.sq_sqrt h
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hb : 0 ≤ -2*s^3 - 4*s^2 + 3*s + 10 := by
    nlinarith [mul_le_mul_of_nonneg_left (he.le.trans hu) hs]
  have hp := mul_nonneg (mul_nonneg hs (sq_nonneg (s-1))) hb
  change 2 * s ≥ _
  rw [← he]
  linarith

lemma ratio_cube (k : ℕ) :
    ∑ i ∈ range (k+2), bin (k+1) i * (ratio k i - 1)^3 = 0 := by
  let f (i : ℕ) := bin (k+1) i * (ratio k i - 1)^3
  have hh : (∑ i ∈ range (k+2), f (k+2-1-i)) = ∑ i ∈ range (k+2), -f i := by
    refine sum_congr rfl fun i hi => ?_
    have hu : i ≤ k+1 := Nat.le_of_lt_succ (mem_range.mp hi)
    change bin (k+1) (k+1-i) * (ratio k (k+1-i) - 1)^3 = -f i
    have he : ratio k (k+1-i) - 1 = -(ratio k i - 1) := by
      rw [ratio, ratio, Nat.cast_sub hu, Nat.cast_succ]
      field_simp
      ring
    simp only [he, f, bin, Nat.choose_symm hu]
    ring
  rw [sum_range_reflect, sum_neg_distrib] at hh
  change ∑ i ∈ range (k+2), f i = 0
  linarith

lemma binAff_lower (k : ℕ) : 1 - 3/(10 * (k+1 : ℝ)) ≤ binAff k := by
  have h (i : ℕ) (hi : i ∈ range (k+2)) :
      bin k i + bin (k+1) i - 2 * √(bin k i * bin (k+1) i) ≤
        3/5 * (bin (k+1) i * (ratio k i - 1)^2) -
        2/5 * (bin (k+1) i * (ratio k i - 1)^3) := by
    have hr : 0 ≤ ratio k i := by
      have hi' : (i : ℝ) ≤ k+1 := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hi')) (by positivity)
    have hu : ratio k i ≤ 2 := by
      rw [ratio, div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [bin_adjacent _ _ (Nat.le_of_lt_succ (mem_range.mp hi)),
      mul_comm (bin (k+1) i), mul_assoc, ← sq, Real.sqrt_mul hr, Real.sqrt_sq (bin_nn _ _)]
    linarith [mul_le_mul_of_nonneg_left (sqrt_minorant hr hu) (bin_nn (k+1) i)]
  have he := sum_le_sum h
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ratio_variance, ratio_cube, bin_sum (k+1), sum_range_succ, bin_zero, add_zero, bin_sum] at he
  unfold binAff
  rw [show 3/(10 * (k+1 : ℝ)) = 3/10 * (1/(k+1 : ℝ)) by field_simp]
  linarith

end TraceBound.Marker
end

/- ## 21. Traces of a single marker among zeros -/

noncomputable section
namespace TraceBound.Marker
open Finset Green92
open scoped Classical

variable {n : ℕ}

def average : List Bool → (List Bool → ℝ) → ℝ
  | [], f => f []
  | b :: l, f => (average l f + average l (fun u => f (b :: u))) / 2

lemma average_nn (l : List Bool) {f : List Bool → ℝ} (hf : ∀ u, 0 ≤ f u) :
    0 ≤ average l f := by
  induction l generalizing f with
  | nil => exact hf []
  | cons b l ih =>
    rw [average]
    exact div_nonneg (add_nonneg (ih hf) (ih (fun u => hf (b::u)))) (by norm_num)

lemma average_one (l : List Bool) : average l (fun _ => 1) = 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [average, ih]; norm_num

lemma average_sum {Y : Type} [Fintype Y] (l : List Bool) (f : Y → List Bool → ℝ) :
    ∑ y, average l (f y) = average l (fun u => ∑ y, f y u) := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    simp only [average, ← sum_div, sum_add_distrib]
    rw [ih, ih (fun y u => f y (b::u))]

lemma average_masks (x : Word n) (f : List Bool → ℝ) :
    ∑ s : Mask n, f (Green92.trace x s) = (2 : ℝ)^n * average (List.ofFn x) f := by
  induction n generalizing f with
  | zero => simp [Green92.trace, Mask, average]
  | succ n ih =>
    rw [← (splitMask n).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [trace_split, if_true, Bool.false_eq_true, if_false, List.ofFn_succ, average]
    rw [ih _ (fun u => f (x 0 :: u)), ih, pow_succ]
    ring

def tag (n : ℕ) (u : List Bool) : Letter n :=
  if h : u ∈ alphabet n then ⟨u, h⟩ else emit (fun _ => false) ∅

def hit {Y : Type} (a b : Y) : ℝ := if a = b then 1 else 0

lemma hit_nn {Y : Type} (a b : Y) : 0 ≤ hit a b := by unfold hit; split <;> norm_num

lemma hit_sum {Y : Type} [Fintype Y] (a : Y) : ∑ b, hit a b = 1 := by simp [hit]

lemma freq_average (x : Word n) (y : Letter n) :
    freq x y = average (List.ofFn x) (fun u => hit (tag n u) y) := by
  have ht (s : Mask n) : tag n (Green92.trace x s) = emit x s := by
    rw [tag, dif_pos (show Green92.trace x s ∈ alphabet n from (emit x s).property)]
    rfl
  have h := average_masks x (fun u => hit (tag n u) y)
  simp only [ht] at h
  rw [freq, card_mask, count_sum]
  push_cast
  apply (div_eq_iff (by positivity)).mpr
  rw [mul_comm]
  refine Eq.trans ?_ h
  refine sum_congr rfl fun s _ => ?_
  by_cases he : emit x s = y <;> simp [hit, he]

def zeros (a : ℕ) := List.replicate a false

def mark (a b : ℕ) := zeros a ++ true :: zeros b

lemma zeros_succ (a : ℕ) : zeros (a+1) = false :: zeros a := List.replicate_succ

lemma average_zeros (a : ℕ) (l : List Bool) (f : List Bool → ℝ) :
    average (zeros a ++ l) f = ∑ i ∈ range (a+1), bin a i *
      average l (fun u => f (zeros i ++ u)) := by
  induction a generalizing f with
  | zero => simp [zeros, bin]
  | succ a ih =>
    rw [zeros_succ, List.cons_append, average, ih, ih, bin_step]
    simp [zeros_succ]

def visible (n a b : ℕ) (y : Letter n) : ℝ :=
  ∑ i ∈ range (a+1), bin a i *
    ∑ j ∈ range (b+1), bin b j * hit (tag n (mark i j)) y

def hidden (n k : ℕ) (y : Letter n) :=
  average (zeros k) (fun u => hit (tag n u) y)

lemma mark_law {x : Word n} {a b : ℕ} (hx : List.ofFn x = mark a b) (y : Letter n) :
    freq x y = (hidden n (a+b) y + visible n a b y)/2 := by
  rw [freq_average, hx, mark, average_zeros]
  unfold hidden
  rw [show zeros (a+b) = zeros a ++ zeros b by simp only [zeros, List.replicate_add],
    average_zeros]
  simp only [average, ← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rhs; lhs; rw [← List.append_nil (zeros b)]
  rw [average_zeros]
  simp [average, mark]

lemma hidden_nn (n k : ℕ) (y : Letter n) : 0 ≤ hidden n k y :=
  average_nn _ (fun _ => hit_nn _ _)

lemma hidden_sum (n k : ℕ) : ∑ y, hidden n k y = 1 := by
  unfold hidden
  rw [average_sum]
  simp_rw [hit_sum]
  exact average_one _

lemma visible_nn (n a b : ℕ) (y : Letter n) : 0 ≤ visible n a b y :=
  sum_nonneg fun _ _ => mul_nonneg (bin_nn _ _)
    (sum_nonneg fun _ _ => mul_nonneg (bin_nn _ _) (hit_nn _ _))

lemma visible_expand (n a b : ℕ) (y : Letter n) {A B : ℕ} (ha : a+1 ≤ A) (hb : b+1 ≤ B) :
    visible n a b y = ∑ i ∈ range A, ∑ j ∈ range B,
      (bin a i * bin b j) * hit (tag n (mark i j)) y := by
  unfold visible
  rw [sum_subset (range_mono ha) (fun i _ hi => by
    have h : a < i := by simp at hi; omega
    simp [bin, Nat.choose_eq_zero_of_lt h])]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_subset (range_mono hb) (fun j _ hj => by
    have h : b < j := by simp at hj; omega
    simp [bin, Nat.choose_eq_zero_of_lt h])]
  rw [mul_sum]
  simp only [mul_assoc]

lemma aff_image {I Y : Type} [Fintype Y] (s : Finset I) {f g : I → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (q : I → Y) :
    ∑ i ∈ s, √(f i * g i) ≤
      ∑ y, √((∑ i ∈ s, f i * hit (q i) y) * ∑ i ∈ s, g i * hit (q i) y) := by
  calc
    _ = ∑ y, ∑ i ∈ s, √(f i * g i) * hit (q i) y := by
      rw [sum_comm]
      simp_rw [← mul_sum, hit_sum, mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun y _ => ?_
      have hp (i : I) := mul_nonneg (hf i) (hit_nn (q i) y)
      have hr (i : I) := mul_nonneg (hg i) (hit_nn (q i) y)
      rw [Real.sqrt_mul (sum_nonneg (fun i _ => hp i))]
      refine le_trans ?_ (Real.sum_sqrt_mul_sqrt_le s hp hr)
      refine sum_le_sum fun i _ => ?_
      rw [← Real.sqrt_mul (hp i), mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg (hf i) (hg i)),
        Real.sqrt_mul_self (hit_nn _ _)]

lemma visible_aff (n a b : ℕ) :
    binAff a * binAff b ≤
      ∑ y, √(visible n a (b+1) y * visible n (a+1) b y) := by
  let S := range (a+2) ×ˢ range (b+2)
  let f (u : ℕ × ℕ) := bin a u.1 * bin (b+1) u.2
  let g (u : ℕ × ℕ) := bin (a+1) u.1 * bin b u.2
  have hf (u : ℕ × ℕ) : 0 ≤ f u := mul_nonneg (bin_nn _ _) (bin_nn _ _)
  have hg (u : ℕ × ℕ) : 0 ≤ g u := mul_nonneg (bin_nn _ _) (bin_nn _ _)
  have h := aff_image S hf hg (fun u => tag n (mark u.1 u.2))
  unfold S f g at h
  simp only [sum_product] at h
  refine le_trans ?_ (h.trans ?_)
  · rw [binAff, binAff, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_mul_mul_comm (bin a i), mul_comm (bin (b+1) j) (bin b j),
      Real.sqrt_mul (mul_nonneg (bin_nn _ _) (bin_nn _ _))]
  · refine sum_le_sum fun y _ => ?_
    rw [visible_expand n a (b+1) y (A := a+2) (B := b+2) (by omega) le_rfl,
      visible_expand n (a+1) b y (A := a+2) (B := b+2) le_rfl (by omega)]

lemma mixture {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + √(b*c))/2 ≤ √(((a+b)/2) * ((a+c)/2)) := by
  have hs : 2 * √(b*c) ≤ b+c := by
    rw [Real.sqrt_mul hb]
    nlinarith [sq_nonneg (√b-√c), Real.sq_sqrt hb, Real.sq_sqrt hc]
  apply Real.le_sqrt_of_sq_le
  linarith [mul_le_mul_of_nonneg_left hs ha, Real.sq_sqrt (mul_nonneg hb hc)]

lemma marker_aff {x z : Word n} {a b : ℕ} (hx : List.ofFn x = mark a (b+1))
    (hz : List.ofFn z = mark (a+1) b) :
    (1 + binAff a * binAff b) / 2 ≤ affinity (deletion n).toLaw x z := by
  refine le_trans (div_le_div_of_nonneg_right
    (add_le_add_right (visible_aff n a b) (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)) ?_
  rw [← hidden_sum n (a+(b+1)), ← sum_add_distrib, sum_div]
  refine sum_le_sum fun y _ => ?_
  change _ ≤ √(freq x y * freq z y)
  rw [mark_law hx, mark_law hz, show a+1+b = a+(b+1) by omega]
  exact mixture (hidden_nn _ _ _) (visible_nn _ _ _ _) (visible_nn _ _ _ _)

end TraceBound.Marker
end

/- ## 22. A linear lower bound from a shift at the midpoint -/

noncomputable section
namespace TraceBound.Marker
open Green92

variable {n : ℕ}

lemma exists_word {l : List Bool} (hl : l.length = n) :
    ∃ x : Word n, List.ofFn x = l := by
  subst n
  exact ⟨l.get, List.ofFn_get _⟩

lemma pair_words (a b : ℕ) (h : n = a+b+2) :
    ∃ x z : Word n, x ≠ z ∧ List.ofFn x = mark a (b+1) ∧ List.ofFn z = mark (a+1) b := by
  obtain ⟨x, hx⟩ := exists_word (l := mark a (b+1)) (n := n) (by simp [mark, zeros]; omega)
  obtain ⟨z, hz⟩ := exists_word (l := mark (a+1) b) (n := n) (by simp [mark, zeros]; omega)
  refine ⟨x, z, ?_, hx, hz⟩
  intro he
  have h' : mark a (b+1) = mark (a+1) b := hx.symm.trans ((congrArg List.ofFn he).trans hz)
  rw [mark, mark, show zeros (a+1) = zeros a ++ [false] by
    simp only [zeros, List.replicate_add, List.replicate_one], List.append_assoc] at h'
  simp at h'

lemma middle_arithmetic (a b : ℕ) (h : n = a+b+2) (ha : a ≤ b) (hb : b ≤ a+1) :
    (n : ℝ) * (1 - (1 + binAff a * binAff b)/2) ≤ 61/100 := by

  have hl (k : ℕ) : 0 ≤ 1 - 3 / (10 * (k+1 : ℝ)) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hu := mul_le_mul (binAff_lower a) (binAff_lower b) (hl b) ((hl a).trans (binAff_lower a))
  refine (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right (add_le_add_right hu _) (by norm_num)) _)
      (Nat.cast_nonneg _)).trans ?_
  rw [h]
  push_cast
  field_simp
  have ha' : (a : ℝ) ≤ b := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ a+1 := by exact_mod_cast hb
  by_cases ht : a + b < 2
  · have he : a = 0 := by omega
    have hf : b ≤ 1 := by omega
    subst a
    interval_cases b <;> norm_num
  have hv : (2 : ℝ) ≤ a + (b : ℝ) := by exact_mod_cast le_of_not_gt ht
  nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b)]

/-- The two possible locations straddle the midpoint of the word. -/
lemma midpoint (hn : 2 ≤ n) : (n : ℝ) * separation n ≤ 61/100 := by
  let a := (n-2)/2
  let b := n-2-a
  have he : n = a+b+2 := by unfold b a; omega
  obtain ⟨x, z, hne, hx, hz⟩ := pair_words a b he
  have hh := (marker_aff hx hz).trans (overlap_le hne)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) (Nat.cast_nonneg _)).trans
    (middle_arithmetic a b he (by unfold a b; omega) (by unfold a b; omega))

end TraceBound.Marker

namespace Green92
open TraceBound

theorem green_92_linear_lower (n : ℕ) : 13/20 * (n : ℝ) ≤ numTraces n := by
  by_cases hn : 2 ≤ n
  · have h₁ := mul_le_mul_of_nonneg_right (pair_budget (n := n) (by omega))
      (Nat.cast_nonneg (α := ℝ) n)
    have h₂ := mul_le_mul_of_nonneg_left (Marker.midpoint hn)
      (Nat.cast_nonneg (α := ℝ) (numTraces n))
    linarith [Nat.cast_nonneg (α := ℝ) (numTraces n)]
  · have h : n = 0 ∨ n = 1 := by omega
    rcases h with h | h
    · rw [h]
      simp
    · rw [h]
      have hh : (1 : ℝ) ≤ numTraces 1 := by
        exact_mod_cast positive_budget (by decide : 1 ≤ 1) (optimal_good 1)
      norm_num
      linarith

end Green92
end

/- ## 23. Exact checks at lengths zero and one -/

namespace Green92
open TraceBound Finset

theorem numTraces_zero : numTraces 0 = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {m | Good 0 m}) ?_)
  refine ⟨fun _ => Fin.elim0, fun x => ?_⟩
  have he : (Fin.elim0 : Word 0) = x := Subsingleton.elim _ _
  norm_num [successProb, he]

/-- For one bit the only ambiguous event is an all-empty batch. The
deterministic output on that event is wrong for one of the two inputs. -/
theorem numTraces_one : numTraces 1 = 4 := by
  have hl {m : ℕ} (hg : Good 1 m) : 4 ≤ m := by
    obtain ⟨R, hr⟩ := hg
    let y : Fin m → List Bool := fun _ => []
    let x : Word 1 := fun _ => !(R y 0)
    let S : Fin m → Mask 1 := fun _ => ∅
    have hn : R y ≠ x := by
      intro he
      exact (Bool.not_eq_self _).mp (congrFun he 0).symm
    have he : (fun i => Green92.trace x (S i)) = y := by simp [trace, S, y]
    have hsub : (univ.filter fun s : Fin m → Mask 1 => R (fun i => trace x (s i)) = x) ⊆
        univ.erase S := by
      intro s hs
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      exact hn (by rw [← he]; exact (mem_filter.mp hs).2)
    have hb := card_le_card hsub
    rw [card_erase_of_mem (mem_univ _), card_univ] at hb
    have hp := hr x
    rw [successProb, le_div_iff₀ (by positivity)] at hp
    have hc : Fintype.card (Fin m → Mask 1) = 2^m := by
      rw [Fintype.card_fun, Fintype.card_fin, card_mask, pow_one]
    have hpos := Fintype.card_pos (α := Fin m → Mask 1)
    have hs := Nat.cast_le (α := ℝ) |>.mpr hb
    rw [Nat.cast_sub hpos, Nat.cast_one] at hs
    by_contra! h
    have h8 : (Fintype.card (Fin m → Mask 1) : ℝ) ≤ 8 := by
      rw [hc]
      exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (by omega : m ≤ 3)
    linarith
  refine le_antisymm (Nat.sInf_le (s := {j | Good 1 j}) ?_) (hl (optimal_good 1))
  let R : (Fin 4 → List Bool) → Word 1 := fun t _ => decide (∃ i, t i = [true])
  let empty : Fin 4 → Mask 1 := fun _ => ∅
  have ht (x : Word 1) (s : Mask 1) :
      trace x s = if 0 ∈ s then [x 0] else [] := by
    by_cases h : 0 ∈ s <;> simp [trace, List.finRange_succ, h]
  refine ⟨R, fun x => ?_⟩
  have hsub : univ.erase empty ⊆
      (univ.filter fun s : Fin 4 → Mask 1 => R (fun i => trace x (s i)) = x) := by
    intro s hs
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (mem_erase.mp hs).1
    have hm : (0:Fin 1) ∈ s i := by
      obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hi
      rwa [Subsingleton.elim j 0] at hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    funext j
    rw [Subsingleton.elim j 0]
    change decide (∃ i, trace x (s i) = [true]) = x 0
    cases hx : x 0 with
    | false =>
      apply decide_eq_false
      rintro ⟨k, hk⟩
      rw [ht, hx] at hk
      split at hk <;> simp at hk
    | true => exact decide_eq_true ⟨i, by rw [ht, if_pos hm, hx]⟩
  have hu := card_le_card hsub
  rw [card_erase_of_mem (mem_univ _), card_univ] at hu
  have hc : Fintype.card (Fin 4 → Mask 1) = 16 := by
    rw [Fintype.card_fun, Fintype.card_fin, card_mask]
    norm_num
  rw [hc] at hu
  rw [successProb, hc]
  have h := Nat.cast_le (α := ℝ) |>.mpr hu
  push_cast at h ⊢
  exact (by norm_num : (9 : ℝ)/10 ≤ 15/16).trans (div_le_div_of_nonneg_right h (by norm_num))

end Green92

noncomputable section
namespace TraceBound
open Finset Green92
open scoped Classical

/-- The elementary bound 1 − 1/N on the mass of unequal pairs. -/
lemma pairs_decay {X : Type} [Fintype X] [Nonempty X] (a : State X) :
    pairs a ≤ decay X := by
  let w := weights a
  let N := (Fintype.card X : ℝ)
  have hp : 0 < N := by unfold N; positivity
  have hm : 0 ≤ mass w := sum_nonneg fun i _ => weights_nn _ i
  have hu : mass w ≤ 1 := weights_sum a
  have hs : mass w ^ 2 ≤ N * ∑ i, (w i)^2 := by
    simpa [mass, N] using sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1 : ℝ)) w
  have he : pairs a = mass w ^ 2 - ∑ i, (w i)^2 := by
    simp only [pairs, mass, w, mul_sub, sum_sub_distrib, ← sum_mul, ← sq]
  rw [he]
  have h : mass w ^ 2 ≤ 1 := by nlinarith
  refine le_trans ?_ (mul_le_of_le_one_left (decay_nn X) h)
  change _ ≤ mass w ^ 2 * (1 - 1/N)
  rw [mul_sub, mul_one, mul_one_div]
  exact sub_le_sub_left ((div_le_iff₀ hp).mpr (by rwa [mul_comm])) _

lemma value_upper {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq X] [Fintype Y]
    (M : Model X Y) : value M ≤ (Fintype.card X : ℝ) - 1 := by
  let N := (Fintype.card X : ℝ)
  have hp : 0 < N := by unfold N; positivity
  have hN : 1 ≤ N := by unfold N; exact_mod_cast Fintype.card_pos (α := X)
  obtain ⟨a, ha⟩ := peak_eq (potential M)
  rw [value, ha]
  apply compare (decay_lt X) (kernel_nn M) (row_bound M)
    (u := potential M) (v := fun _ => N-1) _ a
  intro i
  rw [potential_eq M i, add_sub_cancel_right]
  simp only [Matrix.mulVec, dotProduct, ← sum_mul]
  refine (pairs_decay i).trans ?_
  rw [le_sub_comm]
  refine (mul_le_mul_of_nonneg_right (row_bound M i) (sub_nonneg.mpr hN)).trans_eq ?_
  change (1 - 1/N) * (N-1) = N-1-(1-1/N)
  field_simp

lemma snap_weights {X : Type} [Fintype X] [Nonempty X] (a : State X) :
    snap (weights a) = a := by
  have hv : Valid (weights a) := ⟨weights_nn a, weights_sum a⟩
  refine Subtype.ext (funext fun x => Fin.ext ?_)
  have h := snap_def hv x
  unfold weights at h
  rw [div_mul_cancel₀ _ (mesh_pos X).ne', Nat.floor_natCast] at h
  exact Nat.cast_injective (R := ℝ) ((div_left_inj' (mesh_pos X).ne').mp h)

lemma half_weights :
    ∃ a : Grid 1, ∀ x, weights a x = 1/2 := by
  have hm : mesh (Word 1) = 32768 := by norm_num [mesh]
  let a : Grid 1 := ⟨fun _ => ⟨16384, by omega⟩, by simp [hm]⟩
  exact ⟨a, fun x => by norm_num [weights, hm, a]⟩

lemma empty_freq {n : ℕ} (y : Letter n) (hy : y.val = []) (x : Word n) :
    freq x y = 1 / 2^n := by
  have he (s : Mask n) : emit x s = y ↔ s = ∅ := by
    rw [Subtype.ext_iff, hy]
    simp [emit, Green92.trace, List.filter_eq_nil_iff, Finset.eq_empty_iff_forall_notMem]
  simp [freq, count_sum, he]

lemma potential_half (a : Grid 1) (ha : ∀ x, weights a x = 1/2) :
    1 ≤ potential (deletion 1) a := by
  let y := emit (n := 1) (fun _ => false) ∅
  have hy : y.val = [] := by simp [y, emit, Green92.trace]
  have he (x : Word 1) : raw (deletion 1) a y x = 1/4 := by
    change weights a x * freq x y = _
    rw [ha, empty_freq y hy]
    norm_num
  have hs : size (deletion 1) a y = 1/2 := by norm_num [size, mass, he]
  have hf : factor (deletion 1) a y = 1/2 :=
    (if_pos (show (deletion 1).keep y from
      (show y.val.length ≠ 1 by simp [hy]))).trans hs
  have hm : move (deletion 1) a y = a := by
    have hc : conditional (deletion 1) a y = weights a := by
      funext x
      rw [conditional, he, hs, ha]
      norm_num
    rw [move, hc, snap_weights]
  have hg : pairs a = 1/2 := by norm_num [pairs, ha, mass]
  have h := potential_eq (deletion 1) a
  rw [hg, row_eval] at h
  have hb := single_le_sum (f := fun j => factor (deletion 1) a j *
      potential (deletion 1) (move (deletion 1) a j))
    (fun _ _ => mul_nonneg (factor_nn _ _ _) (potential_nn _ _)) (mem_univ y)
  rw [hf, hm] at hb
  linarith

end TraceBound

namespace Green92
open TraceBound

theorem answer_zero : green_92.answer 0 = 0 := by
  refine le_antisymm ?_ (answer_nonneg _)
  rw [answer_eq]
  simpa using value_upper (deletion 0)

theorem answer_one : green_92.answer 1 = 1 := by
  rw [answer_eq]
  obtain ⟨a, ha⟩ := half_weights
  refine le_antisymm ?_ ((potential_half a ha).trans (le_peak _ a))
  exact (value_upper (deletion 1)).trans_eq (by norm_num)

/-- Pointwise comparison, including the empty input. -/
theorem green_92_all (n : ℕ) :
    green_92.answer n / 2 ≤ (numTraces n : ℝ) ∧
      (numTraces n : ℝ) ≤ 24 * green_92.answer n := by
  cases n with
  | zero => simp [answer_zero, numTraces_zero]
  | succ n =>
    obtain ⟨hl, hu⟩ := green_92_bounds (Nat.succ_pos n)
    exact ⟨by linarith, hu⟩

end Green92
end

/- ## 24. Rounding a randomized decision by Hall’s marriage theorem -/

noncomputable section
namespace TraceBound.Matching
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- For each input x reserve one slot for each whole unit of decision
mass assigned to it. Its first k slots will take k different observations
from every upper level set carrying mass at least k. -/
abbrev Slot (r : Y → X → ℝ) := (x : X) × Fin ⌊∑ y, r y x⌋₊

variable {r : Y → X → ℝ} (P : Law X Y)

def band (i : Slot r) : Finset Y :=
  univ.filter fun y =>
    (∑ z with P.prob i.1 y < P.prob i.1 z, r z i.1) < (i.2.val : ℝ) + 1

lemma band_mass (hr : randomized r) (i : Slot r) :
    (i.2.val : ℝ) + 1 ≤ ∑ y ∈ band P i, r y i.1 := by
  by_cases he : (univ \ band P i).Nonempty
  · obtain ⟨y, hy, htop⟩ := exists_max_image _ (P.prob i.1) he
    have h := (mem_sdiff.mp hy).2
    simp only [band, mem_filter, mem_univ, true_and, not_lt] at h
    refine h.trans (sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hr.1 z i.1)
    intro z hz
    by_contra hn
    exact (mem_filter.mp hz).2.not_ge (htop z (mem_sdiff.mpr ⟨mem_univ _, hn⟩))
  · have hu : band P i = univ := eq_univ_of_forall fun y => by
      by_contra hh
      exact he ⟨y, mem_sdiff.mpr ⟨mem_univ _, hh⟩⟩
    rw [hu]
    have h := Nat.cast_le (α := ℝ) |>.mpr (show i.2.val+1 ≤ ⌊∑ y, r y i.1⌋₊ from i.2.isLt)
    push_cast at h
    exact h.trans (Nat.floor_le (sum_nonneg fun y _ => hr.1 y _))

lemma enough (hr : randomized r) (s : Finset (Slot r)) (x : X) :
    ((s.filter fun i => i.1 = x).card : ℝ) ≤ ∑ y ∈ s.biUnion (band P), r y x := by
  let A := s.filter fun i => i.1 = x
  by_cases ha : A.Nonempty
  · obtain ⟨i, hi, htop⟩ := exists_max_image A (fun j => j.2.val) ha
    have bound : A.card ≤ i.2.val + 1 := by
      refine le_trans ?_ (card_range (i.2.val+1)).le
      refine card_le_card_of_injOn (fun j : Slot r => j.2.val)
        (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (htop _ hj))) ?_
      intro j hj k hk hjk
      have h₁ := (mem_filter.mp hj).2
      have h₂ := (mem_filter.mp hk).2
      obtain ⟨a, u⟩ := j
      obtain ⟨b, v⟩ := k
      change a = x at h₁
      change b = x at h₂
      subst a b
      exact congrArg (Sigma.mk x) (Fin.ext hjk)
    have hb := band_mass P hr i
    have hc := Nat.cast_le (α := ℝ) |>.mpr bound
    rw [Nat.cast_add, Nat.cast_one] at hc
    refine (hc.trans hb).trans ?_
    have het := (mem_filter.mp hi).2
    simp_rw [het]
    exact sum_le_sum_of_subset_of_nonneg
      (subset_biUnion_of_mem (band P) (mem_filter.mp hi).1) (fun y _ _ => hr.1 y _)
  · rw [show (s.filter fun i => i.1 = x) = ∅ from not_nonempty_iff_eq_empty.mp ha]
    simpa using sum_nonneg (s := s.biUnion (band P)) (fun y _ => hr.1 y x)

lemma allocate (hr : randomized r) :
    ∃ f : Slot r → Y, Function.Injective f ∧ ∀ i, f i ∈ band P i := by
  apply (all_card_le_biUnion_card_iff_exists_injective (band P)).mp
  intro s
  have h := sum_le_sum (s := univ) fun x _ => enough P hr s x
  rw [sum_comm (f := fun x y => r y x)] at h
  simp_rw [hr.2] at h
  have he : s.card = ∑ x, (s.filter fun i => i.1 = x).card :=
    card_eq_sum_card_fiberwise (f := fun i : Slot r => i.1) (fun _ _ => mem_univ _)
  rw [← Nat.cast_sum, ← he, sum_const, nsmul_eq_mul, mul_one] at h
  exact Nat.cast_le.mp h

variable [Nonempty X]

lemma levels (hr : randomized r) :
    ∃ d : Y → X, ∀ x (t : ℝ),
      (∑ y with t ≤ P.prob x y, (r y x - (if d y = x then (1 : ℝ) else 0))) ≤ 1 := by
  obtain ⟨f, hf, hm⟩ := allocate P hr
  let d (y : Y) := if h : ∃ i, f i = y then h.choose.1 else Classical.arbitrary X
  have hd (i : Slot r) : d (f i) = i.1 := by
    have h : ∃ j, f j = f i := ⟨i, rfl⟩
    rw [show d (f i) = h.choose.1 from dif_pos h, hf h.choose_spec]
  refine ⟨d, fun x t => ?_⟩
  let B := univ.filter fun y => t ≤ P.prob x y
  let b := ∑ y ∈ B, r y x
  have hb : ⌊b⌋₊ ≤ ⌊∑ y, r y x⌋₊ :=
    Nat.floor_mono (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun y _ _ => hr.1 y x)
  let slot (i : Fin ⌊b⌋₊) : Slot r := ⟨x, i.castLE hb⟩
  have hc : ⌊b⌋₊ ≤ (B.filter fun y => d y = x).card := by
    rw [← card_fin ⌊b⌋₊]
    refine card_le_card_of_injOn (fun i => f (slot i)) (fun i _ => ?_) ?_
    · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hd _⟩
      by_contra! ht
      have h := (mem_filter.mp (hm (slot i))).2
      change (∑ z with P.prob x (f (slot i)) < P.prob x z, r z x) < (i.val : ℝ)+1 at h
      have hi : (i.val : ℝ) + 1 ≤ b := by
        have hu := Nat.cast_le (α := ℝ) |>.mpr (show i.val+1 ≤ ⌊b⌋₊ from i.isLt)
        push_cast at hu
        exact hu.trans (Nat.floor_le (sum_nonneg fun y _ => hr.1 y x))
      exact (h.trans_le hi).not_ge (sum_le_sum_of_subset_of_nonneg
        (fun y hy => mem_filter.mpr ⟨mem_univ _, ht.trans_le (mem_filter.mp hy).2⟩)
        (fun y _ _ => hr.1 y x))
    · intro i _ j _ hij
      exact Fin.ext (congrArg (fun a : Slot r => a.2.val) (hf hij))
  rw [sum_sub_distrib, sum_boole]
  exact sub_le_iff_le_add'.mpr ((Nat.lt_floor_add_one b).le.trans
    (add_le_add_left (Nat.cast_le.mpr hc) _))

end TraceBound.Matching
end

noncomputable section
namespace TraceBound.Matching
open Finset
open scoped Classical

variable {X Y : Type}

/-- Sum a bound on upper level sets, including ties. -/
lemma layer_bound (s : Finset Y) (p e : Y → ℝ) (M : ℝ) (hm : 0 ≤ M)
    (hp : ∀ y ∈ s, 0 ≤ p y) (hu : ∀ y ∈ s, p y ≤ M)
    (h : ∀ t : ℝ, 0 < t → (∑ y ∈ s with t ≤ p y, e y) ≤ 1) :
    ∑ y ∈ s, p y * e y ≤ M := by
  induction s using Finset.strongInductionOn generalizing p M with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hs
    · simpa [he] using hm
    obtain ⟨z, hz, hmin⟩ := exists_min_image s p hs
    have ha : p z * (∑ y ∈ s, e y) ≤ p z := by
      rcases (hp z hz).eq_or_lt with he|ht
      · simp [← he]
      · have hh := h (p z) ht
        rw [filter_true_of_mem hmin] at hh
        exact mul_le_of_le_one_right ht.le hh
    have hb : (∑ y ∈ s.erase z, (p y - p z) * e y) ≤ M - p z := by
      refine ih (s.erase z) (erase_ssubset hz) (fun y => p y - p z) _
        (sub_nonneg.mpr (hu z hz)) (fun y hy => sub_nonneg.mpr (hmin y (mem_erase.mp hy).2))
        (fun y hy => sub_le_sub_right (hu y (mem_erase.mp hy).2) _) ?_
      intro t ht
      have he : ((s.erase z).filter fun y => t ≤ p y - p z) =
          (s.filter fun y => t+p z ≤ p y) := by
        ext y
        simp only [mem_filter, mem_erase, le_sub_iff_add_le]
        by_cases hy : y = z
        · simp [hy, ht.not_ge]
        · simp [hy]
      rw [he]
      exact h _ (add_pos_of_pos_of_nonneg ht (hp z hz))
    have he : (∑ y ∈ s, p y * e y) =
        (∑ y ∈ s.erase z, (p y - p z) * e y) + p z * ∑ y ∈ s, e y := by
      rw [sum_erase_eq_sub hz, sub_self, zero_mul, sub_zero]
      simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, sub_add_cancel]
    linarith

variable [Fintype X] [Fintype Y] [Nonempty X]

/-- Any randomized rule can be made deterministic with an increase in each
input's error of at most the largest atom in its own observation law. -/
theorem round (P : Law X Y) {r : Y → X → ℝ} (hr : randomized r) :
    ∃ d : Y → X, ∀ x (a : ℝ), 0 ≤ a → (∀ y, P.prob x y ≤ a) →
      err P d x ≤ loss P r x + a := by
  obtain ⟨d, hd⟩ := levels P hr
  refine ⟨d, fun x a ha hu => ?_⟩
  have hh := layer_bound univ (P.prob x)
    (fun y => r y x - if d y = x then 1 else 0) a ha (fun y _ => P.nn _ _)
    (fun y _ => hu y) (fun t _ => hd x t)
  refine sub_le_iff_le_add'.mp (le_trans ?_ hh)
  rw [err, loss, ← sum_sub_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases he : d y = x <;> simp [miss, he] <;> linarith

end TraceBound.Matching
end

/- ## 25. Necessary conditions on the average error -/

noncomputable section
namespace TraceBound
open Finset Green92
open scoped Classical

variable {n m : ℕ}

/-- Target error for the comparison with a single extra trace. -/
def cutoff (n : ℕ) : ℝ := 1/10 + 1/(24 * 2^n)

def low (n m : ℕ) : Prop :=
  ∀ p : Word n → ℝ, (∀ i, 0 ≤ p i) → mass p = 1 →
    risk (deletion n).toLaw m p ≤ cutoff n

lemma low_pair (h : low n m) (x z : Word n) :
    ∃ d, err (batch (deletion n).toLaw m) d x +
      err (batch (deletion n).toLaw m) d z ≤ 2 * cutoff n := by
  let p : Word n → ℝ := fun i =>
    ((if i = x then 1 else 0) + (if i = z then 1 else 0))/2
  have hp (i : Word n) : 0 ≤ p i := by
    unfold p
    split <;> split <;> norm_num
  have hs : mass p = 1 := by
    simp [mass, p, ← sum_div, sum_add_distrib]
  obtain ⟨d, hd⟩ := bayes_attained (batch (deletion n).toLaw m) p
  refine ⟨d, ?_⟩
  have hu := hd.ge.trans (h p hp hs)
  simp only [p, div_mul_eq_mul_div, add_mul, ite_mul, one_mul, zero_mul, ← sum_div,
    sum_add_distrib, sum_ite_eq', mem_univ, if_true] at hu
  linarith

lemma low_linear (hn : 10 ≤ n) (h : low n m) : 13 * n ≤ 20 * m := by
  have hc : cutoff n ≤ 1/10 + 1/(24*64) := by
    have hu : (64 : ℝ) ≤ 2^n :=
      (show (64 : ℝ) = 2^6 by norm_num).trans_le
        (pow_le_pow_right₀ (by norm_num) (by omega))
    unfold cutoff
    gcongr
  have hh : 397/1000 ≤ (m : ℝ) * separation n := by
    obtain ⟨⟨x, z⟩, he⟩ := peak_eq (fun u : Word n × Word n =>
      if u.1 = u.2 then 0 else overlap u.1 u.2)
    have hs := Marker.midpoint (n := n) (by omega)
    rw [separation, maxOverlap, he] at hs ⊢
    by_cases hne : x = z
    · simp [hne] at hs
      have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    obtain ⟨d, hd⟩ := low_pair h x z
    have hb := affinity_le_loss (batch (deletion n).toLaw m) hne d
    rw [affinity_batch] at hb
    have he' := one_add_mul_le_pow
      (show -2 ≤ affinity (deletion n).toLaw x z - 1 by
        linarith [affinity_nn (deletion n).toLaw x z]) m
    rw [add_sub_cancel] at he'
    simp only [if_neg hne, overlap_eq]
    linarith
  have h₁ := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_left (Marker.midpoint (n := n) (by omega))
    (Nat.cast_nonneg (α := ℝ) m)
  exact_mod_cast (show 13 * (n : ℝ) ≤ 20 * m by linarith [Nat.cast_nonneg (α := ℝ) m])

/-- Any common subdistribution of two one-trace laws tensorizes.
On its product the decoder errs on at least one of the two inputs. -/
lemma common_mass (h : low n m) {x z : Word n} (hne : x ≠ z) (g : Letter n → ℝ)
    (hg : ∀ y, 0 ≤ g y) (hx : ∀ y, g y ≤ freq x y) (hz : ∀ y, g y ≤ freq z y) :
    (∑ y, g y)^m ≤ 2 * cutoff n := by
  obtain ⟨d, hd⟩ := low_pair h x z
  refine le_trans ?_ hd
  calc
    _ = ∏ _j : Fin m, ∑ y, g y := by simp
    _ = ∑ t : Fin m → Letter n, ∏ j, g (t j) :=
      Fintype.prod_sum (ι := Fin m) (κ := fun _ => Letter n) (fun _ y => g y)
    _ ≤ _ := by
      rw [err, err, ← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      by_cases he : d t = x
      · rw [miss, miss, if_pos he, if_neg (he ▸ hne), mul_zero, zero_add, mul_one]
        exact prod_le_prod (fun i _ => hg (t i)) (fun i _ => hz (t i))
      · have hh := mul_nonneg ((batch (deletion n).toLaw m).nn z t) (miss_nn z (d t))
        rw [miss, if_neg he, mul_one]
        exact le_add_of_le_of_nonneg
          (prod_le_prod (fun i _ => hg (t i)) (fun i _ => hx (t i))) hh

end TraceBound
end

noncomputable section
namespace TraceBound
open Finset Green92 Marker
open scoped Classical

variable {n m : ℕ}

/-- Swap the first two bits, leaving all others fixed. Unless both
bits survive, the two laws have a common part of mass three quarters. -/
lemma low_six (hn : 2 ≤ n) (h : low n m) : 6 ≤ m := by
  let l := zeros (n-2)
  obtain ⟨x, hx⟩ := exists_word (l := false :: true :: l) (n := n)
    (by simp [l, zeros]; omega)
  obtain ⟨z, hz⟩ := exists_word (l := true :: false :: l) (n := n)
    (by simp [l, zeros]; omega)
  have hne : x ≠ z := by
    intro he
    rw [he, hz] at hx
    simp at hx
  let w (v : List Bool) (y : Letter n) := average l (fun u => hit (tag n (v ++ u)) y)
  have hw (v : List Bool) (y : Letter n) : 0 ≤ w v y := average_nn _ (fun _ => hit_nn _ _)
  have hw' (v : List Bool) : ∑ y, w v y = 1 := by
    unfold w
    rw [average_sum]
    simp_rw [hit_sum]
    exact average_one _
  let g (y : Letter n) := (w [] y + w [true] y + w [false] y)/4
  have hg : ∑ y, g y = 3/4 := by
    simp only [g, ← sum_div, sum_add_distrib, hw']
    norm_num
  have hu (y : Letter n) : g y ≤ freq x y := by
    have hh := hw [false, true] y
    rw [freq_average, hx, average, average, average]
    simp only [g, w, List.cons_append, List.nil_append] at *
    linarith
  have hv (y : Letter n) : g y ≤ freq z y := by
    have hh := hw [true, false] y
    rw [freq_average, hz, average, average, average]
    simp only [g, w, List.cons_append, List.nil_append] at *
    linarith
  have hb := common_mass h hne g
    (fun y => div_nonneg (add_nonneg (add_nonneg (hw _ _) (hw _ _)) (hw _ _)) (by norm_num)) hu hv
  rw [hg] at hb
  have hc : cutoff n ≤ 1/10 + 1/(24*4) := by
    have hh : (4 : ℝ) ≤ 2^n := (show (4 : ℝ) = 2^2 by norm_num).trans_le
      (pow_le_pow_right₀ (by norm_num) hn)
    unfold cutoff
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by norm_num) (by linarith))
  by_contra! hm
  have he := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 3/4)
    (by norm_num) (by omega : m ≤ 5)
  linarith

lemma low_three (h : low 1 m) : 3 ≤ m := by
  let x : Word 1 := fun _ => false
  let z : Word 1 := fun _ => true
  let a := emit x ∅
  let g := fun y : Letter 1 => if y = a then (1 : ℝ)/2 else 0
  have hne : x ≠ z := fun he => Bool.false_ne_true (congrFun he 0)
  have hu (w : Word 1) (y : Letter 1) : g y ≤ freq w y := by
    by_cases he : y = a
    · subst y
      rw [empty_freq _ (show a.val = [] by simp [a, emit, Green92.trace])]
      simp [g]
    · rw [show g y = 0 from if_neg he]
      unfold freq
      positivity
  have hb := common_mass h hne g (fun y => by unfold g; split <;> norm_num) (hu x) (hu z)
  rw [show ∑ y, g y = 1/2 by simp [g]] at hb
  by_contra! hm
  have he := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num) (by omega : m ≤ 2)
  unfold cutoff at hb
  linarith

end TraceBound
end

/- ## 26. A bound on the largest atom of a batch -/

noncomputable section
namespace TraceBound
open Finset Green92
open scoped Classical

variable {n m : ℕ}

lemma trace_card (x : Word n) (s : Mask n) : (emit x s).val.length = s.card := by
  let l := (List.finRange n).filter fun i => decide (i ∈ s)
  have he : l.toFinset = s := by ext; simp [l]
  have h := List.toFinset_card_of_nodup ((List.nodup_finRange n).filter
    (fun i => decide (i ∈ s)))
  change l.toFinset.card = l.length at h
  rw [he] at h
  change (l.map x).length = s.card
  rw [List.length_map, h]

def largest (n : ℕ) := (n.choose (n/2) : ℝ) / 2^n

lemma freq_largest (x : Word n) (y : Letter n) : freq x y ≤ largest n := by
  have hu : countSub x y ≤ n.choose y.val.length := by
    have he : ((univ : Finset (Fin n)).powersetCard y.val.length).card =
        n.choose y.val.length := by rw [card_powersetCard, card_fin]
    refine le_trans ?_ he.le
    refine card_le_card (fun s hs => mem_powersetCard.mpr ⟨subset_univ s, ?_⟩)
    rw [← trace_card x s, (mem_filter.mp hs).2]
  rw [freq, card_mask, Nat.cast_pow, Nat.cast_ofNat, largest]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hu.trans (Nat.choose_le_middle _ _)))
    (by positivity)

lemma largest_step (n : ℕ) : largest (n+1) ≤ largest n := by
  have h (i : ℕ) : (n+1).choose i ≤ n.choose (n/2) * 2 := by
    cases i with
    | zero =>
      rw [Nat.choose_zero_right]
      have hh := Nat.choose_le_middle 0 n
      rw [Nat.choose_zero_right] at hh
      omega
    | succ i =>
      rw [Nat.choose_succ_succ', mul_two]
      exact Nat.add_le_add (Nat.choose_le_middle _ _) (Nat.choose_le_middle _ _)
  unfold largest
  rw [pow_succ, div_mul_eq_div_div, div_le_iff₀ (by norm_num), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h ((n+1)/2)) (by positivity)

/-- The probability of each fixed batch is bounded by the probability
of its vector of lengths. -/
lemma atom_bound (hn : 2 ≤ n) (h : low n m) (x : Word n) (t : Fin (m+1) → Letter n) :
    (batch (deletion n).toLaw (m+1)).prob x t ≤ 1 / (32 * 2^n) := by
  change (∏ j, freq x (t j)) ≤ _
  refine (prod_le_prod (fun j _ => by unfold freq; positivity)
    (fun j _ => freq_largest x (t j))).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  by_cases he : 10 ≤ n
  · have hl : largest n ≤ 1 / 2^2 := by
      have hu := antitone_nat_of_succ_le largest_step (by omega : 9 ≤ n)
      exact hu.trans (by norm_num [largest, Nat.choose])
    have hb := low_linear he h
    refine (pow_le_pow_left₀ (by unfold largest; positivity) hl _).trans ?_
    rw [one_div_pow, ← pow_mul, show (32 : ℝ) = 2^5 by norm_num, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · have hm := low_six hn h
    have hh : largest n ≤ 1 :=
      (antitone_nat_of_succ_le largest_step (Nat.zero_le n)).trans (by norm_num [largest])
    refine (pow_le_pow_of_le_one (by unfold largest; positivity) hh
      (by omega : 7 ≤ m+1)).trans ?_
    interval_cases n <;> norm_num [largest, Nat.choose]

end TraceBound
end

/- ## 27. One extra trace suffices -/

noncomputable section
namespace TraceBound
open Finset Green92
open scoped Classical

/-- If the new observation is conclusive then it contributes zero to
the error. Otherwise one can ignore it and use an optimal old rule. -/
lemma contract_risk {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
    (M : Model X Y) (k : ℕ) (p : X → ℝ) :
    risk M.toLaw (k+1) p ≤ decay X * risk M.toLaw k p := by
  obtain ⟨d, hd⟩ := bayes_attained (batch M.toLaw k) p
  change risk M.toLaw k p = _ at hd
  rw [risk_succ, hd]
  let v := fun x => p x * err (batch M.toLaw k) d x
  calc
    _ ≤ ∑ y, ∑ x, (if M.keep y then M.prob x y else 0) * v x := by
      refine sum_le_sum fun y _ => ?_
      by_cases hy : M.keep y
      · refine (bayes_le_err _ _ d).trans_eq ?_
        refine sum_congr rfl fun x _ => ?_
        rw [if_pos hy]
        unfold v
        ring
      · obtain ⟨z, hz⟩ := M.identifies y hy
        refine (bayes_le_gap _ _).trans ?_
        simp only [if_neg hy, zero_mul, sum_const_zero]
        refine sub_nonpos.mpr (le_trans ?_ (le_peak _ z))
        exact le_of_eq (sum_eq_single_of_mem z (mem_univ _)
          (fun i _ hi => by simp [hz i hi]))
    _ = _ := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun x _ => by rw [← sum_mul, M.missing]; rfl

variable {n m : ℕ}

/-- An extra full-length observation saves enough error to pay for the
rounding of a randomized rule on batches of m+1 traces. -/
theorem within_one (h : low n m) : numTraces n ≤ m+1 := by
  by_cases hn : 2 ≤ n
  swap
  · interval_cases n
    · simp [numTraces_zero]
    · rw [numTraces_one]
      have := low_three h
      omega
  let P := batch (deletion n).toLaw (m+1)
  have hu (p : Word n → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : mass p = 1) :
      bayes P p ≤ 1/10 - 1/(18 * 2^n) := by
    refine (contract_risk (deletion n) m p).trans ?_
    refine (mul_le_mul_of_nonneg_left (h p hp hs) (decay_nn _)).trans ?_
    rw [decay, card_word, Nat.cast_pow, Nat.cast_ofNat, cutoff]
    field_simp
    linarith [show (0 : ℝ) < 2^n by positivity]
  have he : (1 : ℝ)/10 - 1/(18 * 2^n) < 1/10 - 1/(32 * 2^n) := by
    apply sub_lt_sub_left
    apply one_div_lt_one_div_of_lt (by positivity)
    gcongr
    norm_num
  obtain ⟨_, ⟨r, hr, rfl⟩, hl⟩ := box_minimax _ (convex_losses P) he
    (fun p hp hs => by
      obtain ⟨d, hd⟩ := bayes_attained P p
      exact ⟨_, err_mem P d, hd.ge.trans (hu p hp hs)⟩)
  obtain ⟨d, hd⟩ := Matching.round P hr
  refine Nat.sInf_le (s := {j | Good n j}) ((good_iff _ _).mpr ⟨d, fun x => ?_⟩)
  have hh := hd x _ (by positivity) (atom_bound hn h x)
  linarith [hl x]

end TraceBound
end

/- ## 28. Powers of the rational matrix -/

namespace TraceBound
open Finset
variable {n : ℕ}

/-- Rational form of H / (ND). -/
def transition (n : ℕ) : Matrix (Grid n) (Grid n) ℚ :=
  Matrix.of fun a b => ∑ y, (edge a b y : ℚ) / ((2 : ℚ)^n * mesh (Word n))

def fraction (a : Grid n) (x : Word n) := ((a.val x).val : ℚ) / mesh (Word n)

/-- Initial vector, the total weight of all copies outside a largest class. -/
def remainder (a : Grid n) : ℚ :=
  (∑ x, fraction a x) - univ.sup' univ_nonempty (fraction a)

/-- The orbit of the initial vector under the rational transition matrix. -/
def profile (n j : ℕ) : Grid n → ℚ := (transition n).mulVec^[j] remainder

/-- Count the vectors in the orbit with some coordinate above 1/10. -/
def indexCount (n : ℕ) : ℕ :=
  ((range (24 * 2^n)).filter fun j => ∃ a, (1 : ℚ)/10 < profile n j a).card

end TraceBound

noncomputable section
namespace TraceBound
open Finset Green92
open scoped Classical

variable {n : ℕ}

lemma transition_real (a b : Grid n) :
    (transition n a b : ℝ) = kernel (deletion n) a b := by
  simp only [transition, kernel, Matrix.of_apply, Rat.cast_sum, Rat.cast_div,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
  refine sum_congr rfl fun y _ => ?_
  have h := edge_eq a b y
  have hm : (mesh (Word n) : ℝ) = 4096 * ((2 : ℝ)^n)^3 := by simp [mesh]
  have hd := mesh_pos (Word n)
  apply (mul_left_cancel₀ (pow_ne_zero 2 hd.ne'))
  rw [← h]
  field_simp
  rw [hm]
  ring

lemma fraction_real (a : Grid n) (x : Word n) :
    (fraction a x : ℝ) = weights a x := by simp [fraction, weights]

lemma remainder_real (a : Grid n) :
    (remainder a : ℝ) = gap (weights a) := by
  rw [remainder, gap, mass, Rat.cast_sub, Rat.cast_sum]
  simp_rw [fraction_real]
  congr 1
  obtain ⟨x, _, hx⟩ := exists_mem_eq_sup' univ_nonempty (fraction a)
  obtain ⟨z, hz⟩ := peak_eq (weights a)
  refine le_antisymm ?_ ?_
  · rw [hx, fraction_real]
    exact le_peak _ _
  · rw [hz, ← fraction_real]
    exact Rat.cast_le.mpr (le_sup' _ (mem_univ z))

lemma profile_next (t : ℕ) (a : Grid n) :
    (profile n (t+1) a : ℝ) =
      ∑ y, factor (deletion n) a y * profile n t (move (deletion n) a y) := by
  rw [← row_eval (deletion n) (fun b => (profile n t b : ℝ)) a]
  have h : profile n (t+1) = (transition n).mulVec (profile n t) :=
    Function.iterate_succ_apply' _ _ _
  simp only [h, Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, transition_real]

lemma profile_le_risk (t : ℕ) (a : Grid n) :
    (profile n t a : ℝ) ≤ risk (deletion n).toLaw t (weights a) := by
  induction t generalizing a with
  | zero => rw [risk_zero]; exact (remainder_real a).le
  | succ t ih =>
    rw [risk_step, profile_next]
    refine sum_le_sum fun y _ => ?_
    let M := deletion n
    rcases (size_nn M a y).eq_or_lt with hz | hs
    · change factor M a y * _ ≤ factor M a y * _
      simp [factor, ← hz]
    have h : Valid (conditional M a y) := ⟨cond_nn M a y, (cond_mass M a y hs).le⟩
    exact mul_le_mul_of_nonneg_left ((ih _).trans (bayes_mono _ (snap_le h))) (factor_nn _ _ _)

lemma risk_le_profile (t : ℕ) {p : Word n → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : mass p = 1) :
    risk (deletion n).toLaw t p ≤
      (profile n t (snap p) : ℝ) + (t+1 : ℝ) * stepError (Word n) := by
  let M := deletion n
  induction t generalizing p with
  | zero =>
    refine (risk_snap M.toLaw 0 (show Valid p from ⟨hp, hs.le⟩)).trans ?_
    rw [risk_zero, ← remainder_real, Nat.cast_zero, zero_add, one_mul]
    exact le_rfl
  | succ t ih =>
    let a := snap p
    let e := ((t : ℝ)+1) * stepError (Word n)
    have he : 0 ≤ e := mul_nonneg (by positivity) (error_nn _)
    refine (risk_snap M.toLaw (t+1) (show Valid p from ⟨hp, hs.le⟩)).trans ?_
    have hu : risk M.toLaw (t+1) (weights a) ≤ (profile n (t+1) a : ℝ) + e := by
      rw [risk_step, profile_next]
      calc
        _ ≤ ∑ y, factor M a y * ((profile n t (move M a y) : ℝ) + e) := by
          refine sum_le_sum fun y _ => ?_
          rcases (size_nn M a y).eq_or_lt with hz|h
          · simp [factor, ← hz]
          · exact mul_le_mul_of_nonneg_left (ih (cond_nn M a y) (cond_mass M a y h))
              (factor_nn _ _ _)
        _ ≤ _ := by
          simp only [mul_add, sum_add_distrib, ← sum_mul]
          exact add_le_add le_rfl (mul_le_of_le_one_left he
            ((factor_sum M a).trans (decay_lt _).le))
    refine (add_le_add_left hu _).trans_eq ?_
    unfold a e
    push_cast
    ring

end TraceBound
end

/- ## 29. Two consecutive integers and asymptotic equivalence -/

noncomputable section
namespace TraceBound
open Finset Green92

variable {n j : ℕ}

lemma profile_upper (hj : numTraces n ≤ j) (a : Grid n) : profile n j a ≤ 1/10 := by
  obtain ⟨d, hd⟩ := (good_iff n _).mp (optimal_good n)
  have h := (profile_le_risk j a).trans
    (risk_le_rule _ (weights_nn a) (weights_sum a) d (by norm_num) hd hj)
  apply (Rat.cast_le (K := ℝ)).mp
  simpa using h

lemma profile_error (hj : j < 24 * 2^n) :
    ((j : ℝ)+1) * stepError (Word n) ≤ 1/(24 * 2^n) := by
  have hu : (j : ℝ)+1 ≤ 24 * 2^n := by exact_mod_cast Nat.succ_le_of_lt hj
  refine (mul_le_mul_of_nonneg_right hu (error_nn _)).trans ?_
  rw [stepError, mesh, card_word]
  push_cast
  field_simp
  norm_num

lemma profile_lower (hj : j+1 < numTraces n) (ht : j < 24 * 2^n) :
    ∃ a, (1 : ℚ)/10 < profile n j a := by
  by_contra! h
  refine hj.not_ge (within_one (n := n) (m := j) fun p hp hs => ?_)
  have hb : (profile n j (snap p) : ℝ) ≤ 1 / 10 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (h (snap p))
  exact (risk_le_profile _ hp hs).trans (add_le_add hb (profile_error ht))

lemma budget_limit (n : ℕ) : numTraces n ≤ 24 * 2^n := by
  by_cases hn : 1 ≤ n
  swap
  · simp [show n = 0 by omega, numTraces_zero]
  have hu := (green_92_bounds hn).2
  rw [answer_eq] at hu
  have h := hu.trans (mul_le_mul_of_nonneg_left (value_bounds (deletion n)).2 (by norm_num))
  rw [card_word] at h
  exact_mod_cast h

lemma index_upper (n : ℕ) : indexCount n ≤ numTraces n := by
  unfold indexCount
  refine le_trans ?_ (card_range (numTraces n)).le
  refine card_le_card fun j hj => mem_range.mpr ?_
  obtain ⟨a, ha⟩ := (mem_filter.mp hj).2
  exact lt_of_not_ge fun hu => ha.not_ge (profile_upper hu a)

lemma index_lower (n : ℕ) : numTraces n ≤ indexCount n + 1 := by
  have h : numTraces n - 1 ≤ indexCount n := by
    refine le_trans (card_range (numTraces n - 1)).symm.le (card_le_card ?_)
    intro j hj
    have hu := budget_limit n
    have hj' := mem_range.mp hj
    have ht : j < 24 * 2^n := by omega
    exact mem_filter.mpr ⟨mem_range.mpr ht, profile_lower (by omega) ht⟩
  omega

end TraceBound

namespace Green92
open TraceBound Filter Asymptotics

/-- The trace count is one of two consecutive integers given by an
explicit rational matrix and a vector of the same dimension. -/
theorem green_92_additive (n : ℕ) :
    indexCount n ≤ numTraces n ∧ numTraces n ≤ indexCount n + 1 :=
  ⟨index_upper n, index_lower n⟩

/-- The ratio tends to one. -/
theorem green_92_equivalent :
    (fun n ↦ (numTraces n : ℝ)) ~[atTop] (fun n ↦ (indexCount n : ℝ)) := by
  apply IsEquivalent.symm
  apply IsLittleO.of_bound
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (c * (13/20)))
  filter_upwards [eventually_ge_atTop k] with n hkn
  obtain ⟨hl, hu⟩ := green_92_additive n
  have hl' : (indexCount n : ℝ) ≤ numTraces n := by exact_mod_cast hl
  have hu' : (numTraces n : ℝ) ≤ indexCount n + 1 := by exact_mod_cast hu
  have hh := (div_lt_iff₀ (by positivity : (0 : ℝ) < c * (13/20))).mp
    (hk.trans_le (Nat.cast_le.mpr hkn))
  change ‖(indexCount n : ℝ) - numTraces n‖ ≤ c * ‖(numTraces n : ℝ)‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs, abs_of_nonpos
    (sub_nonpos.mpr hl')]
  linarith [mul_le_mul_of_nonneg_left (green_92_linear_lower n) hc.le]

end Green92
end

/- ## 30. Estimating the trace count by integer weight updates -/

namespace TraceBound.Estimate
open Finset

abbrev Weights (n : ℕ) := Word n → ℕ
abbrev Block (n m : ℕ) := Fin m → Mask n
abbrev Tape (n m k : ℕ) := Fin k → Block n m

variable {n m k : ℕ}

/-- Break ties lexicographically. -/
def best (f : Word n → ℕ) : Word n :=
  let s := univ.image fun x => toLex (f x, List.ofFn x)
  fun i => (ofLex (s.max' (univ_nonempty.image _))).2[i.val]?.getD false

lemma best_spec (f : Word n → ℕ) (x : Word n) : f x ≤ f (best f) := by
  let g := fun i => toLex (f i, List.ofFn i)
  let s := univ.image g
  have hs : s.Nonempty := univ_nonempty.image g
  have h := Prod.Lex.monotone_fst _ _ (le_max' s (g x) (mem_image_of_mem _ (mem_univ _)))
  obtain ⟨i, _, hi⟩ := mem_image.mp (max'_mem s hs)
  change (ofLex (g x)).1 ≤ f (fun j => (ofLex (s.max' hs)).2[j.val]?.getD false)
  rw [← hi] at h ⊢
  change f x ≤ f (fun j => (List.ofFn i)[j.val]?.getD false)
  have he : (fun j : Fin n => (List.ofFn i)[j.val]?.getD false) = i := by
    funext j
    simp
  rw [he]
  exact h

def points (w : Weights n) (t : Fin m → Letter n) (x : Word n) : ℕ :=
  w x * ∏ j, countSub x (t j)

def pick (w : Weights n) (t : Fin m → Letter n) : Word n :=
  best (points w t)

/-- Use base or base+1 as multiplier. Compare total weight with
(num/den)^k after period · (2n+14) rounds. -/
structure Plan where
  base : ℕ
  num : ℕ
  den : ℕ
  period : ℕ

def coarse : Plan := ⟨4, 121, 30, 1210⟩

def precise (n : ℕ) : Plan :=
  let b := 6 * 2^n
  ⟨b, 80 * b^2 + 8 * b + 5, 80 * b, 20 * b^2⟩

/-- All inputs in one round use the same masks. Use the
larger multiplier on a wrong prediction. -/
def factor (C : Plan) (w : Weights n) (s : Block n m) (x : Word n) : ℕ :=
  if pick w (seen x s) = x then C.base else C.base + 1

def update (C : Plan) (w : Weights n) (s : Block n m) : Weights n := fun x => w x * factor C w s x

/-- Materialize all entries before the next round to avoid recursively
recomputing the weights for earlier rounds. -/
def pack (w : Weights n) : Finset (Word n × ℕ) :=
  univ.map (⟨fun x => (x, w x), fun _ _ h => congrArg Prod.fst h⟩ :
    Word n ↪ Word n × ℕ)

def unpack (pairs : Finset (Word n × ℕ)) : Weights n :=
  fun x => ∑ p ∈ pairs, if p.1 = x then p.2 else 0

lemma unpack_pack (w : Weights n) : unpack (pack w) = w := by
  funext x
  unfold unpack pack
  rw [sum_map]
  change (∑ y : Word n, if y = x then w y else 0) = _
  simp

def play (C : Plan) (n m k : ℕ) (s : Tape n m k) : Weights n :=
  unpack ((List.finRange k).reverse.foldl
    (fun ws i => pack (update C (unpack ws) (s i))) (pack (fun _ => 1)))

variable (C : Plan)

lemma play_zero (s : Tape n m 0) : play C n m 0 s = fun _ => 1 := unpack_pack _

lemma play_next (s : Tape n m (k+1)) :
    play C n m (k+1) s = update C (play C n m k (fun i => s i.succ)) (s 0) := by
  simp only [play, List.finRange_succ, List.reverse_cons, ← List.map_reverse,
    List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil, unpack_pack]

def accepts (s : Tape n m k) : Bool :=
  decide (C.den^k * (∑ x, play C n m k s x) ≤ C.num^k)

def rounds (n : ℕ) := C.period * (2*n+14)

def budgets (n : ℕ) := 72 * 2^n + 1

abbrev Table (n : ℕ) := (j : Fin (budgets n)) → Tape n j.val (rounds C n)

/-- Return the first accepted budget, with zero as the fallback. -/
def estimate (s : Table C n) : ℕ :=
  ((List.finRange (budgets n)).find? fun j => accepts C (s j)).getD ⟨0, by
    unfold budgets
    omega⟩ |>.val

lemma first_le {k : ℕ} (l : List (Fin k)) (hl : l.Pairwise (· < ·))
    (f : Fin k → Bool) {i : Fin k} (hi : i ∈ l) (hf : f i) :
    ∃ j, l.find? f = some j ∧ j ≤ i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.find?_cons]
    by_cases h : f a
    · refine ⟨a, by simp [h], ?_⟩
      rcases List.mem_cons.mp hi with he|hh
      · exact he.ge
      · exact (hl.1 _ hh).le
    · rw [Bool.eq_false_iff.mpr h]
      rcases List.mem_cons.mp hi with he|hh
      · exact False.elim (h (he ▸ hf))
      · exact ih hl.2 hh

end TraceBound.Estimate

noncomputable section
namespace TraceBound.Estimate
open Finset
open scoped BigOperators

variable {n m k : ℕ}

abbrev experiment (n m : ℕ) := batch (deletion n).toLaw m

lemma weighted (w : Weights n) (t : Fin m → Letter n) (x : Word n) :
    (w x : ℝ) * (experiment n m).prob x t =
    (points w t x : ℝ) / ((Fintype.card (Mask n) : ℝ)^m) := by
  change w x * ∏ j, freq x (t j) = _
  simp only [points, freq, Nat.cast_mul, Nat.cast_prod, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fin, mul_div_assoc]

lemma optimal_pick (w : Weights n) (d : (Fin m → Letter n) → Word n) :
    ∑ x, (w x : ℝ) * err (experiment n m) (pick w) x ≤
      ∑ x, (w x : ℝ) * err (experiment n m) d x := by
  rw [decompose, decompose]
  refine sum_le_sum fun t _ => sub_le_sub_left ?_ _
  rw [weighted, weighted]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (best_spec _ _)) (by positivity)

lemma mean_miss (d : (Fin m → Letter n) → Word n) (x : Word n) :
    (𝔼 s : Block n m, miss x (d (seen x s))) = err (experiment n m) d x := by
  rw [expect_eq_sum_div_card, card_univ]
  unfold err experiment
  simp only [batch_counts, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp [ite_mul, Block]

variable {C : Plan}

def scale (C : Plan) : ℝ := C.num / (C.den : ℝ)
def rate (C : Plan) : ℝ := 1 - 1/(C.period : ℝ)

/-- The conditions on the two error thresholds needed to control
the total weight and its dual. -/
structure Certified (C : Plan) (u v : ℝ) : Prop where
  pos : 0 < C.base
  num : 0 < C.num
  den : 0 < C.den
  period : 0 < C.period
  nn : 0 ≤ u
  head : (C.base : ℝ) + u ≤ rate C * scale C
  tail : 1/(C.base : ℝ) - v / (C.base * (C.base+1 : ℝ)) ≤ rate C / scale C

lemma coarse_certified : Certified coarse (3/100) (49/1000) := by
  constructor <;> norm_num [coarse, rate, scale]

lemma precise_certified (n : ℕ) : Certified (precise n) (1/10) (cutoff n) := by
  have hn : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hp : 0 < (2 : ℝ)^n := by positivity
  constructor
  · unfold precise; dsimp; positivity
  · unfold precise; dsimp; positivity
  · unfold precise; dsimp; positivity
  · unfold precise; dsimp; positivity
  · norm_num
  · simp only [rate, scale, precise]
    push_cast
    field_simp
    nlinarith [one_le_pow₀ hn (n := 2)]
  · simp only [rate, scale, precise, cutoff]
    push_cast
    field_simp
    nlinarith [one_le_pow₀ hn (n := 2), one_le_pow₀ hn (n := 3)]

variable {u v : ℝ}

lemma Certified.scale_pos (hc : Certified C u v) : 0 < scale C := by
  exact div_pos (by exact_mod_cast hc.num) (by exact_mod_cast hc.den)

lemma Certified.rate_nn (hc : Certified C u v) : 0 ≤ rate C := by
  have h : (1 : ℝ) ≤ C.period := by exact_mod_cast hc.period
  rw [rate, sub_nonneg, div_le_iff₀ (by linarith)]
  linarith

lemma factor_eq (C : Plan) (w : Weights n) (s : Block n m) (x : Word n) :
    (factor C w s x : ℝ) = C.base + miss x (pick w (seen x s)) := by
  by_cases h : pick w (seen x s) = x <;> simp [factor, miss, h]

lemma factor_inv_eq (hc : Certified C u v) (w : Weights n) (s : Block n m) (x : Word n) :
    (factor C w s x : ℝ)⁻¹ =
    1/C.base - (1 / (C.base * (C.base+1 : ℝ))) * miss x (pick w (seen x s)) := by
  have hb : (0 : ℝ) < C.base := by exact_mod_cast hc.pos
  by_cases h : pick w (seen x s) = x <;> simp [factor, miss, h, one_div]
  field_simp
  ring

lemma factor_pos (hc : Certified C u v) (w : Weights n) (s : Block n m) (x : Word n) :
    0 < factor C w s x := by
  have := hc.pos
  unfold factor
  split <;> omega

lemma play_pos (hc : Certified C u v) (s : Tape n m k) (x : Word n) :
    0 < play C n m k s x := by
  induction k with
  | zero => rw [play_zero]; exact Nat.zero_lt_one
  | succ k ih =>
    rw [play_next]
    exact Nat.mul_pos (ih _) (factor_pos hc _ _ _)

end TraceBound.Estimate
end

/- ## 31. The two weight estimates -/

noncomputable section
namespace TraceBound.Estimate
open Finset
open scoped BigOperators

variable {n m : ℕ} {C : Plan} {u v : ℝ}

def total (w : Weights n) : ℝ := ∑ x, (w x : ℝ)

lemma total_nn (w : Weights n) : 0 ≤ total w := sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma total_step (hc : Certified C u v) (w : Weights n) (d : (Fin m → Letter n) → Word n)
    (hd : ∀ x, err (experiment n m) d x ≤ u) :
    𝔼 s : Block n m, total (update C w s) ≤ rate C * scale C * total w := by
  have hs := optimal_pick w d
  have hb : ∑ x, (w x : ℝ) * err (experiment n m) d x ≤ total w * u := by
    rw [total, sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hd x) (Nat.cast_nonneg _)
  unfold total at *
  rw [expect_sum_comm]
  simp only [update, Nat.cast_mul, ← mul_expect, factor_eq, expect_add_distrib,
    Fintype.expect_const,
    mean_miss, mul_add, sum_add_distrib, ← sum_mul]
  have hh := mul_le_mul_of_nonneg_right hc.head (total_nn w)
  unfold total at hh
  linarith

def dual (p : Word n → ℝ) (w : Weights n) : ℝ :=
  Real.exp (∑ x, p x * Real.log (w x : ℝ)⁻¹)

lemma dual_step (hc : Certified C u v) {p : Word n → ℝ} (hp : ∀ x, 0 ≤ p x) (hs : mass p = 1)
    (hh : ∀ d, v ≤ ∑ x, p x * err (experiment n m) d x)
    (w : Weights n) (hw : ∀ x, 0 < w x) :
    𝔼 s : Block n m, dual p (update C w s) ≤ (rate C / scale C) * dual p w := by
  have h (s : Block n m) :
      dual p (update C w s) ≤ (∑ x, p x * (factor C w s x : ℝ)⁻¹) * dual p w := by
    have hn (x : Word n) : (0 : ℝ) < (factor C w s x : ℝ) := by exact_mod_cast factor_pos hc w s x
    have hlog (x : Word n) : Real.log (update C w s x : ℝ)⁻¹ =
        Real.log (factor C w s x : ℝ)⁻¹ + Real.log (w x : ℝ)⁻¹ := by
      have hx := hn x
      have hx' : (0 : ℝ) < w x := by exact_mod_cast hw x
      rw [update, Nat.cast_mul, mul_inv_rev, Real.log_mul (by positivity) (by positivity)]
    have hJ := convexOn_exp.map_sum_le (t := univ)
      (p := fun x => Real.log (factor C w s x : ℝ)⁻¹)
      (fun i _ => hp i) hs (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, Real.exp_log (inv_pos.mpr (hn _))] at hJ
    unfold dual
    simp_rw [hlog, mul_add, sum_add_distrib, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hJ (Real.exp_pos _).le
  refine (expect_le_expect (fun s _ => h s)).trans ?_
  rw [← expect_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [expect_sum_comm]
  simp only [← mul_expect, factor_inv_eq hc, expect_sub_distrib, Fintype.expect_const, mean_miss,
    mul_sub, sum_sub_distrib, ← sum_mul, mul_left_comm _ (1 / (C.base * (C.base+1 : ℝ))), ← mul_sum]
  unfold mass at hs
  rw [hs]
  have h' := mul_le_mul_of_nonneg_left (hh (pick w))
    (by positivity : 0 ≤ 1 / (C.base * (C.base+1 : ℝ)))
  refine le_trans ?_ hc.tail
  rw [div_eq_mul_one_div v, mul_comm v]
  linarith

end TraceBound.Estimate
end

/- ## 32. Uniform probability bounds for accepting and rejecting -/

noncomputable section
namespace TraceBound.Estimate
open Finset Green92
open scoped BigOperators

lemma reindex {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    (𝔼 y, f y) = 𝔼 x, f (e x) := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, card_univ,
    Fintype.card_congr e, e.sum_comp]

lemma expect_pair {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 xy, f xy) = 𝔼 x, 𝔼 y, f (x, y) := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.sum_prod_type,
    Fintype.card_prod, Nat.cast_mul, ← sum_div]
  rw [mul_comm (Fintype.card X : ℝ), div_mul_eq_div_div]

lemma coordinate {I : Type} [DecidableEq I] [Fintype I]
    {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (i : I) (f : X i → ℝ) :
    (𝔼 s : (j : I) → X j, f (s i)) = 𝔼 a, f a := by
  rw [reindex (Equiv.piSplitAt i X).symm, expect_pair]
  simp [Equiv.piSplitAt_symm_apply]

variable {n m k : ℕ} {C : Plan} {u v : ℝ}

lemma rounds_bound (hc : Certified C u v) (V : Weights n → ℝ) {c : ℝ} (hc' : 0 ≤ c)
    (h : ∀ w : Weights n, (∀ x, 0 < w x) → (𝔼 s : Block n m, V (update C w s)) ≤ c * V w)
    (k : ℕ) :
    (𝔼 s : Tape n m k, V (play C n m k s)) ≤ c^k * V (fun _ => 1) := by
  induction k with
  | zero => simp [play_zero]
  | succ k ih =>
    rw [reindex (Fin.consEquiv (fun _ : Fin (k+1) => Block n m)), expect_pair, expect_comm]
    simp only [play_next, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    refine le_trans (expect_le_expect (fun s _ => h (play C n m k s) (play_pos hc s))) ?_
    rw [← mul_expect, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih hc'

lemma accepts_iff (hc : Certified C u v) (s : Tape n m k) :
    accepts C s ↔ total (play C n m k s) ≤ scale C ^ k := by
  have hd : (0 : ℝ) < C.den := by exact_mod_cast hc.den
  rw [accepts, decide_eq_true_eq, total, scale, div_pow, le_div_iff₀ (by positivity), mul_comm]
  norm_cast

/-- A rule with worst-case error at most u ensures rare rejection. -/
lemma rejection (hc : Certified C u v) (d : (Fin m → Letter n) → Word n)
    (hd : ∀ x, err (experiment n m) d x ≤ u) (k : ℕ) :
    (𝔼 s : Tape n m k, if accepts C s then (0 : ℝ) else 1) ≤ (2 : ℝ)^n * rate C ^ k := by
  have h := rounds_bound hc total (mul_nonneg hc.rate_nn hc.scale_pos.le)
    (fun w _ => total_step hc w d hd) k
  have he : total (fun _ : Word n => 1) = (2 : ℝ)^n := by simp [total]
  rw [he] at h
  have hp := pow_pos hc.scale_pos k
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [expect_mul]
  refine le_trans ?_ (h.trans ?_)
  · refine expect_le_expect fun s _ => ?_
    split
    next => rw [zero_mul]; exact total_nn _
    next hn => rw [one_mul]; exact le_of_not_ge (fun hle => hn ((accepts_iff hc s).mpr hle))
  · rw [mul_comm _ ((2 : ℝ)^n), mul_assoc, ← mul_pow]

lemma dual_large (hc : Certified C u v) {p : Word n → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : mass p = 1)
    (s : Tape n m k) (ha : accepts C s) :
    1 ≤ dual p (play C n m k s) * scale C ^ k := by
  have h (x : Word n) : Real.log (scale C ^ k)⁻¹ ≤ Real.log (play C n m k s x : ℝ)⁻¹ := by
    have hx : 0 < (play C n m k s x : ℝ) := by exact_mod_cast play_pos hc s x
    have ht : (play C n m k s x : ℝ) ≤ total (play C n m k s) :=
      single_le_sum (f := fun i => (play C n m k s i : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (mem_univ x)
    have he := ht.trans ((accepts_iff hc s).mp ha)
    exact Real.log_le_log (inv_pos.mpr (hx.trans_le he)) (inv_anti₀ hx he)
  have hh := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x)
  rw [← sum_mul, show ∑ x, p x = 1 from hs, one_mul] at hh
  have hx := Real.exp_monotone hh
  rw [Real.exp_log (inv_pos.mpr (pow_pos hc.scale_pos _))] at hx
  rwa [← div_le_iff₀ (pow_pos hc.scale_pos _), one_div, dual]

/-- A prior with error at least v against every rule ensures rare acceptance. -/
lemma false_accept (hc : Certified C u v) {p : Word n → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : mass p = 1)
    (hh : ∀ d, v ≤ ∑ x, p x * err (experiment n m) d x) (k : ℕ) :
    (𝔼 s : Tape n m k, if accepts C s then (1 : ℝ) else 0) ≤ rate C ^ k := by
  have hr := rounds_bound hc (dual p) (div_nonneg hc.rate_nn hc.scale_pos.le)
    (dual_step hc hp hs hh) k
  rw [show dual p (fun _ => 1) = 1 by simp [dual], mul_one, div_pow, le_div_iff₀
    (pow_pos hc.scale_pos _), expect_mul] at hr
  refine le_trans (expect_le_expect fun s _ => ?_) hr
  split
  next h => exact dual_large hc hp hs s h
  next => exact mul_nonneg (Real.exp_pos _).le (pow_pos hc.scale_pos _).le

lemma rate_bound (hc : Certified C u v) (n : ℕ) :
    (2 : ℝ)^n * rate C ^ rounds C n ≤ 1 / (2 : ℝ)^(n+14) := by
  have hp : (0 : ℝ) < C.period := by exact_mod_cast hc.period
  have he : rate C ≤ Real.exp (-(1/(C.period : ℝ))) := by
    unfold rate
    linarith [Real.add_one_le_exp (-(1/(C.period : ℝ)))]
  have h₁ := pow_le_pow_left₀ hc.rate_nn he (rounds C n)
  rw [← Real.exp_nat_mul, rounds, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_ofNat,
    show (C.period : ℝ) * (2 * n + 14) * -(1 / C.period) = -((2 * n + 14) * 1) by field_simp,
    Real.exp_neg, ← one_div] at h₁
  have h₂ : (2 : ℝ)^(2*n+14) ≤ Real.exp ((2*n+14)*1) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1) (2*n+14)
    rw [← Real.exp_nat_mul] at h
    push_cast at h
    exact h
  refine (mul_le_mul_of_nonneg_left (h₁.trans (one_div_le_one_div_of_le (by positivity) h₂))
    (by positivity : (0 : ℝ) ≤ 2^n)).trans_eq ?_
  rw [show 2*n + 14 = n + (n+14) by omega, pow_add]
  field_simp

end TraceBound.Estimate
end

/- ## 33. Two estimates with confidence at least 99 percent -/

noncomputable section
namespace TraceBound.Estimate
open Finset Green92
open scoped BigOperators

variable {n : ℕ}

lemma amplified (n : ℕ) :
    ∃ d : (Fin (3 * numTraces n) → Letter n) → Word n,
      ∀ x, err (experiment n (3 * numTraces n)) d x ≤ 3/100 := by
  rw [show 3 * numTraces n = numTraces n + (numTraces n + numTraces n) by omega]
  obtain ⟨d, hd⟩ := (good_iff n _).mp (optimal_good n)
  obtain ⟨d', hd'⟩ := amplify (deletion n).toLaw d
  refine ⟨d', fun x => (hd' x).trans ?_⟩
  nlinarith [hd x, err_nn (batch (deletion n).toLaw (numTraces n)) d x]

variable {C : Plan} {u v : ℝ} {L U : ℕ}

/-- The target budget U is sufficient for worst-case error u.
Every budget below L has some prior under which even the best error is at least v. -/
structure Window (n L U : ℕ) (u v : ℝ) : Prop where
  order : L ≤ U
  bound : U < budgets n
  top : ∃ d, ∀ x, err (experiment n U) d x ≤ u
  bottom : ∀ m, m < L → ∃ p : Word n → ℝ, (∀ x, 0 ≤ p x) ∧ mass p = 1 ∧
    ∀ d, v ≤ ∑ x, p x * err (experiment n m) d x

lemma coarse_window (n : ℕ) : Window n (numTraces n) (3 * numTraces n) (3/100) (49/1000) := by
  have hh := budget_limit n
  refine ⟨by omega, by unfold budgets; omega, amplified n, fun m hm => ?_⟩
  have hno : ¬ ∀ p : Word n → ℝ, (∀ x, 0 ≤ p x) → mass p = 1 →
      ∃ d, ∑ x, p x * err (experiment n m) d x ≤ 49/1000 := by
    intro ha
    have hg := (good_iff n m).mpr (deterministic _ (by norm_num) ha)
    exact hm.not_ge (Nat.sInf_le (s := {j | Good n j}) hg)
  push Not at hno
  obtain ⟨p, hp, hs, h⟩ := hno
  exact ⟨p, hp, hs, fun d => (h d).le⟩

lemma precise_window (n : ℕ) :
    Window n (numTraces n - 1) (numTraces n) (1/10) (cutoff n) := by
  have hh := budget_limit n
  refine ⟨by omega, by unfold budgets; omega, (good_iff _ _).mp (optimal_good n), fun m hm => ?_⟩
  have hno : ¬ low n m := fun h => by have := within_one h; omega
  unfold low at hno
  push Not at hno
  obtain ⟨p, hp, hs, h⟩ := hno
  exact ⟨p, hp, hs, fun d => h.le.trans (bayes_le_err _ _ _)⟩

def bad (C : Plan) (L U n m : ℕ) (t : Tape n m (rounds C n)) : ℝ :=
  if m < L then if accepts C t then 1 else 0
  else if m = U then if accepts C t then 0 else 1
  else 0

lemma bad_nn (C : Plan) (L U n m : ℕ) (t : Tape n m (rounds C n)) :
    0 ≤ bad C L U n m t := by
  unfold bad
  split_ifs <;> norm_num

lemma bad_bound (hc : Certified C u v) (hw : Window n L U u v) (m : ℕ) :
    (𝔼 t, bad C L U n m t) ≤ 1/(2 : ℝ)^(n+14) := by
  by_cases hm : m < L
  · simp only [bad, if_pos hm]
    obtain ⟨p, hp, hs, hh⟩ := hw.bottom _ hm
    refine (false_accept hc hp hs hh (rounds C n)).trans (le_trans ?_ (rate_bound hc n))
    exact le_mul_of_one_le_left (pow_nonneg hc.rate_nn _) (one_le_pow₀ (by norm_num))
  by_cases he : m = U
  · subst m
    simp only [bad, if_neg hm, if_true]
    obtain ⟨d, hd⟩ := hw.top
    exact (rejection hc d hd (rounds C n)).trans (rate_bound hc n)
  · simp only [bad, if_neg hm, if_neg he, Fintype.expect_const]
    positivity

lemma succeeds_if (hw : Window n L U u v) (s : Table C n)
    (h : ∀ j : Fin (budgets n), bad C L U n j.val (s j) < 1) :
    L ≤ estimate C s ∧ estimate C s ≤ U := by
  let i : Fin (budgets n) := ⟨U, hw.bound⟩
  have hi : accepts C (s i) := by
    by_contra hf
    have hb := h i
    simp only [bad, show i.val = U from rfl, if_neg hw.order.not_gt, if_true, if_neg hf] at hb
    linarith
  obtain ⟨j, hj, hji⟩ := first_le _ (List.pairwise_lt_finRange _) (fun a => accepts C (s a))
    (List.mem_finRange i) hi
  unfold estimate
  rw [hj]
  refine ⟨?_, Fin.val_le_of_le hji⟩
  change L ≤ j.val
  by_contra! hu
  have ht : accepts C (s j) := List.find?_some (p := fun a => accepts C (s a)) hj
  have hb := h j
  rw [bad, if_pos hu, if_pos ht] at hb
  linarith

lemma bad_total (n : ℕ) : (budgets n : ℝ) * (1/(2 : ℝ)^(n+14)) ≤ 1/100 := by
  rw [budgets, pow_add, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  push_cast
  linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]

lemma table_bound (hc : Certified C u v) (hw : Window n L U u v) :
    (𝔼 s : Table C n, if L ≤ estimate C s ∧ estimate C s ≤ U
      then (0 : ℝ) else 1) ≤ 1/100 := by
  calc
    _ ≤ 𝔼 s : Table C n, ∑ j : Fin (budgets n), bad C L U n j.val (s j) := by
      refine expect_le_expect fun s _ => ?_
      split
      · exact sum_nonneg fun _ _ => bad_nn _ _ _ _ _ _
      next hf =>
        have h := mt (succeeds_if hw s) hf
        push Not at h
        obtain ⟨i, hi⟩ := h
        exact hi.trans (single_le_sum (f := fun j : Fin (budgets n) => bad C L U n j.val (s j))
          (fun _ _ => bad_nn _ _ _ _ _ _) (mem_univ i))
    _ ≤ ∑ _j : Fin (budgets n), 1/(2 : ℝ)^(n+14) := by
      rw [expect_sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [coordinate (X := fun i : Fin (budgets n) => Tape n i.val (rounds C n))
        j (bad C L U n j.val)]
      exact bad_bound hc hw _
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact bad_total _

theorem certified_window (hc : Certified C u v) (hw : Window n L U u v) :
    (99/100 : ℝ) ≤
      (univ.filter fun s : Table C n => L ≤ estimate C s ∧ estimate C s ≤ U).card /
      (Fintype.card (Table C n) : ℝ) := by
  have h := table_bound hc hw
  have he (s : Table C n) : (if L ≤ estimate C s ∧ estimate C s ≤ U
      then (0 : ℝ) else 1) =
      1 - (if L ≤ estimate C s ∧ estimate C s ≤ U then 1 else 0) := by
    split <;> norm_num
  simp_rw [he] at h
  rw [expect_sub_distrib, Fintype.expect_const, expect_eq_sum_div_card, sum_boole, card_univ] at h
  linarith

end TraceBound.Estimate

namespace Green92
open Finset TraceBound.Estimate

/-- The faster schedule gives a factor-three estimate. -/
theorem green_92_estimator (n : ℕ) :
    (99/100 : ℝ) ≤
      (univ.filter fun s : Table coarse n =>
        numTraces n ≤ estimate coarse s ∧ estimate coarse s ≤ 3 * numTraces n).card /
      (Fintype.card (Table coarse n) : ℝ) :=
  certified_window coarse_certified (coarse_window n)

/-- With probability at least 99%, the estimate and its successor
include the true count. This holds for every length. -/
theorem green_92_estimator_precise (n : ℕ) :
    (99/100 : ℝ) ≤
      (univ.filter fun s : Table (precise n) n =>
        estimate (precise n) s ≤ numTraces n ∧ numTraces n ≤ estimate (precise n) s + 1).card /
      (Fintype.card (Table (precise n) n) : ℝ) := by
  have he (s : Table (precise n) n) :
      (estimate (precise n) s ≤ numTraces n ∧ numTraces n ≤ estimate (precise n) s + 1) ↔
      (numTraces n - 1 ≤ estimate (precise n) s ∧ estimate (precise n) s ≤ numTraces n) := by omega
  simp_rw [he]
  exact certified_window (precise_certified n) (precise_window n)

end Green92
end

/- ## 34. Both endpoints occur. The first three trace counts -/

namespace TraceBound.Two
open Green92 Finset

/-- Information retained while inspecting traces of a two-bit word. -/
inductive Seen where
  | none
  | same (bit : Bool) (count : ℕ)
  | both (first : Bool)
  | full (a b : Bool)

/-- Record a full trace whenever one appears. Otherwise remember the first
singleton, its count while all agree, and whether both bits have appeared. -/
def step (s : Seen) (y : List Bool) : Seen :=
  match y with
  | [] => s
  | [a] =>
    match s with
    | .none => .same a 1
    | .same b k => if a = b then .same a (k+1) else .both b
    | _ => s
  | a :: b :: _ => .full a b

/-- Four or more identical singletons and no contrary evidence suggest
a constant word. For a mixed word, break the tie using the first singleton. -/
def output : Seen → Bool × Bool
  | .none => (false, true)
  | .same b k => if 4 ≤ k then (b, b) else (b, !b)
  | .both b => (b, !b)
  | .full a b => (a, b)

def decode {m : ℕ} (s : Seen) (t : Fin m → List Bool) : Word 2 :=
  let u := output ((List.ofFn t).foldl step s)
  ![u.1, u.2]

/-- Count successful continuations by branching over the four masks. -/
def wins (x : Word 2) : ℕ → Seen → ℕ
  | 0, s => if output s = (x 0, x 1) then 1 else 0
  | m+1, s => wins x m s + wins x m (step s [x 0]) +
      wins x m (step s [x 1]) + wins x m (step s [x 0, x 1])

lemma wins_bound (x : Word 2) : 3709 ≤ wins x 6 .none := by
  have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  rw [hx]
  cases x 0 <;> cases x 1 <;> decide +kernel

lemma step_fin {m : ℕ} (s : Seen) (x : Word 2) (S : Mask 2) (t : Fin m → Mask 2) :
    decode s (fun i => trace x (Fin.cons (α := fun _ : Fin (m+1) => Mask 2) S t i)) =
      decode (step s (trace x S)) (fun i => trace x (t i)) := by
  simp [decode, List.ofFn_succ]

lemma four_masks (x : Word 2) (f : List Bool → ℕ) :
    ∑ s : Mask 2, f (trace x s) = f [] + f [x 0] + f [x 1] + f [x 0, x 1] := by
  have hu : (univ : Finset (Mask 2)) = {∅, {0}, {1}, {0, 1}} := by decide
  have h0 : (∅ : Mask 2) ∉ ({ {0}, {1}, {0, 1} } : Finset (Mask 2)) := by decide
  have h1 : ({0} : Mask 2) ∉ ({ {1}, {0, 1} } : Finset (Mask 2)) := by decide
  have h2 : ({1} : Mask 2) ∉ ({ {0, 1} } : Finset (Mask 2)) := by decide
  rw [hu, sum_insert h0, sum_insert h1, sum_insert h2, sum_singleton]
  simp only [add_assoc]
  rfl

lemma wins_eq (x : Word 2) (m : ℕ) (s : Seen) :
    (∑ t : Fin m → Mask 2, if decode s (fun i => trace x (t i)) = x then 1 else 0) =
      wins x m s := by
  induction m generalizing s with
  | zero =>
    have he (u : Bool × Bool) : ![u.1, u.2] = x ↔ u = (x 0, x 1) := by
      constructor
      · intro h
        exact Prod.ext (congrFun h 0) (congrFun h 1)
      · intro h
        rw [h]
        funext i
        fin_cases i <;> rfl
    rw [Fintype.sum_unique]
    simp [wins, decode, he]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Mask 2)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, step_fin, ih]
    rw [wins]
    exact four_masks x (fun y => wins x m (step s y))

lemma six_good : Good 2 6 := by
  refine ⟨decode .none, fun x => ?_⟩
  have h := wins_eq x 6 .none
  rw [sum_boole, Nat.cast_id] at h
  have hc : Fintype.card (Fin 6 → Mask 2) = 4096 := by
    rw [Fintype.card_fun, Fintype.card_fin, card_mask]
    norm_num
  rw [successProb, h, hc]
  have hu : (3709 : ℝ) ≤ wins x 6 .none := by exact_mod_cast wins_bound x
  push_cast
  linarith

end TraceBound.Two

namespace Green92
open TraceBound Finset

theorem indexCount_zero : indexCount 0 = 0 :=
  Nat.eq_zero_of_le_zero ((index_upper 0).trans numTraces_zero.le)

theorem indexCount_one : indexCount 1 = 3 := by
  have hl := index_lower 1
  rw [numTraces_one] at hl
  refine le_antisymm ?_ (by omega)
  unfold indexCount
  refine le_trans ?_ (card_range 3).le
  refine card_le_card fun j hj => mem_range.mpr ?_
  obtain ⟨a, ha⟩ := (mem_filter.mp hj).2
  by_contra! h
  let M := deletion 1
  let p := weights a
  have hsum : mass p ≤ 2 * peak p := by
    have ht := sum_le_sum (s := univ) fun x _ => le_peak p x
    rw [sum_const, card_univ, card_word, nsmul_eq_mul] at ht
    simpa [mass] using ht
  have heb : risk M.toLaw 0 p ≤ 1/2 := by
    have hb : mass p ≤ 1 := weights_sum a
    rw [risk_zero, gap]
    linarith
  have he : decay (Word 1) = 1/2 := by norm_num [decay]
  have step (k : ℕ) := contract_risk M k p
  simp_rw [he] at step
  have hd : Antitone (fun i => risk M.toLaw i p) := antitone_nat_of_succ_le (risk_down _ _)
  have hu : (profile 1 j a : ℝ) ≤ risk M.toLaw 3 p := (profile_le_risk j a).trans (hd h)
  have hb : (1 : ℝ)/10 < profile 1 j a := by simpa using (Rat.cast_lt (K := ℝ)).mpr ha
  linarith [step 0, step 1, step 2]

theorem indexCount_two : indexCount 2 = 6 := by
  have ht : numTraces 2 ≤ 6 := Nat.sInf_le (s := {j | Good 2 j}) Two.six_good
  refine le_antisymm ((index_upper 2).trans ht) ?_
  refine le_trans (card_range 6).symm.le (card_le_card ?_)
  intro j hj
  have hm := mem_range.mp hj
  have hb : j < 24 * 2^2 := by omega
  refine mem_filter.mpr ⟨mem_range.mpr hb, ?_⟩
  by_contra! h
  refine hm.not_ge (low_six (by decide : 2 ≤ 2) (m := j) fun p hp hs => ?_)
  have hu : (profile 2 j (snap p) : ℝ) ≤ 1/10 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (h (snap p))
  exact (risk_le_profile j hp hs).trans (add_le_add hu (profile_error hb))

theorem numTraces_two : numTraces 2 = 6 :=
  le_antisymm (Nat.sInf_le (s := {j | Good 2 j}) Two.six_good)
    (indexCount_two.symm.le.trans (index_upper 2))

end Green92

/- ## Kernel dependencies -/

#print axioms Green92.green_92.answer
#print axioms Green92.green_92_bounds
#print axioms Green92.green_92
#print axioms Green92.green_92_norm
#print axioms TraceBound.normValue_le_iff
#print axioms Green92.green_92_pair_bounds
#print axioms Green92.green_92_mean_upper
#print axioms Green92.green_92_linear_lower
#print axioms Green92.numTraces_one
#print axioms Green92.answer_one
#print axioms Green92.green_92_all
#print axioms TraceBound.within_one
#print axioms Green92.green_92_additive
#print axioms Green92.green_92_equivalent
#print axioms Green92.green_92_estimator
#print axioms Green92.green_92_estimator_precise
#print axioms Green92.indexCount_one
#print axioms Green92.numTraces_two

# Proof

The same proof is formalised in [`CountingSelections.lean`](CountingSelections.lean). The names of the
matching Lean theorems are given in brackets.

## 1. Statement

All spaces are Hausdorff. **F₂(X)** is the family of the subsets of X with one or two points, with the
Vietoris topology. A *weak selection* for X is a map f : F₂(X) → X with f(S) ∈ S for every S. X is

* *weakly orderable* if there is a linear order on X whose order topology is contained in the topology
  of X;
* *zero-dimensional* if it has a base of clopen sets;
* *strongly zero-dimensional* if for every continuous f : X → ℝ there is a clopen set that contains
  {f ≤ 0} and does not meet {f ≥ 1}. (See section 8 for this definition.)

**Theorem** [`exists_space`]. There are a separable locally compact space X that is zero-dimensional,
strongly zero-dimensional and weakly orderable, and a closed discrete set Z ⊂ X, such that not every weak
selection for Z can be extended to a continuous weak selection for X.

So the answer to Question 7 of V. Gutev, *Extension of hyperspace selections* (arXiv:2310.19085v2), is no
[`question_7`].

## 2. The space

The points of X are

* the pairs node(n,k) with n ∈ {0, 1, 2, …} and k ∈ ℤ, which stand for the dyadic intervals from k/2ⁿ to
  (k+1)/2ⁿ, and
* all irrational numbers.

For an irrational number x let near(n,x) = node(n, ⌊2ⁿx⌋); this is the interval of level n that contains
x. A set U ⊂ X is open if for every irrational x ∈ U it contains near(n,x) for all large n. This is a
topology. The points node(n,k) are isolated, and near(n,x) converges to x for every irrational x
[`tendsto_near`].

**Hausdorff and weakly orderable** [`continuous_val`, `injective_val`]. Let val(node(n,k)) = (2k+1)/2ⁿ⁺¹,
the middle of the interval, and val(x) = x for irrational x. The map val : X → ℝ is injective: the middles
are rational, and a number (2k+1)/2ⁿ⁺¹ determines n and k because 2k+1 is odd. Both x and
val(near(n,x)) are in the interval near(n,x), so |val(near(n,x)) − x| ≤ 2⁻ⁿ and val(near(n,x)) → x. Hence
val is continuous. So X is Hausdorff. Order X by the values of val. The open rays of this order are
preimages of open rays of ℝ, so they are open in X, and X is weakly orderable.

**Zero-dimensional, locally compact, separable** [`isTopologicalBasis_clopen`]. The sets {node(n,k)} are
clopen. For irrational x the set {x} ∪ {near(n,x) : n ≥ N} is open by definition. It is compact, because
it is a convergent sequence with its limit, and so it is closed. These compact clopen sets form a base, so
X is zero-dimensional and locally compact, and in particular completely regular. Every nonempty open set
contains a point node(n,k), and there are only countably many of these points, so X is separable.

## 3. The space is strongly zero-dimensional

[`eventually_dec`, `stronglyZeroDimensional`] Let f : X → ℝ be continuous. We decide "yes" or "no" for the
points node(n,k), one level after the other. For p = node(0,k) the decision is "yes" if f(p) ≤ 1/3, and
otherwise "no". For p = node(n+1,k) it is

* "yes" if f(p) ≤ 1/3;
* "no" if f(p) ≥ 2/3;
* the decision for node(n,⌊k/2⌋) if 1/3 < f(p) < 2/3. This is the interval of level n that contains the
  interval of p.

For irrational x the interval of level n that contains near(n+1,x) is near(n,x).

*Claim: for every irrational x the decision for near(n,x) is the same for all large n.* Note that
f(near(n,x)) → f(x). If f(x) < 2/3, then there is an N with f(near(n,x)) < 2/3 for all n ≥ N. If the
decision is "yes" for some n ≥ N, then it stays "yes" for all later n; if there is no such n, then it is
"no" for all n ≥ N. If f(x) ≥ 2/3, then there is an N with f(near(n,x)) > 1/3 for all n ≥ N. If the
decision is "no" for some n ≥ N, then it stays "no" for all later n; if there is no such n, then it is
"yes" for all n ≥ N.

Let C be the set of all points node(n,k) with the decision "yes" and of all irrational x such that the
decision for near(n,x) is "yes" for all large n. C is open by definition, and X \ C is open by the claim.
If f(p) ≤ 0, then p ∈ C: this is clear for p = node(n,k), and for irrational p we have f(near(n,p)) < 1/3
for all large n. In the same way f(p) ≥ 1 implies p ∉ C. So C is the clopen set that we need.

## 4. The closed discrete set and its weak selections

Let Z be the set of all irrational numbers in X. The complement of Z consists of isolated points, so Z is
closed [`isClosed_Z`]. For x ∈ Z the set {x} ∪ (X \ Z) is open, so Z is discrete.

For every set A of irrational numbers there is a weak selection η_A for Z with

  η_A({x, x+1}) = x if x ∈ A, and η_A({x, x+1}) = x+1 if x ∉ A   [`exists_weakSelection`].

There is no conflict, because the set {x, x+1} determines x; for all other sets in F₂(Z) any choice will
do. (Every weak selection for Z is continuous, because Z is discrete.)

## 5. The main step

[`eventually_chosen`, `not_extend`] Suppose that every weak selection for Z can be extended to a continuous
weak selection for X. For every set A of irrational numbers let f_A be such an extension of η_A.

*Claim: x ∈ A if and only if f_A({near(n,x), near(n,x+1)}) = near(n,x) for all large n.* The sets
Sₙ = {near(n,x), near(n,x+1)} converge to S = {x, x+1} in F₂(X), so f_A(Sₙ) converges to f_A(S) = η_A(S). The
points x and x+1 have disjoint neighbourhoods U and V, and near(n,x) ∈ U and near(n,x+1) ∈ V for all large
n. If x ∈ A, then f_A(Sₙ) ∈ U for all large n, and so f_A(Sₙ) = near(n,x). If x ∉ A, then f_A(Sₙ) ∈ V for all
large n, and so f_A(Sₙ) = near(n,x+1) ≠ near(n,x).

Let P be the countable set of all points node(n,k), and let c_A : P × P → {0, 1} be the function with
c_A(p,q) = 1 if and only if f_A({p,q}) = p. By the claim, c_A determines A. So A ↦ c_A is an injective map
from the family of all sets of irrational numbers to the family of all functions P × P → {0, 1}. The first
family has 2^𝔠 members, where 𝔠 is the cardinality of the continuum, and the second one has 𝔠 members. This
contradicts Cantor's theorem 𝔠 < 2^𝔠. ∎

## 6. A second view

The following argument is essentially the one in the proof of Theorem 4.1 of the survey, used for closed
discrete sets. It is not in the Lean file.

Let X be a Hausdorff space and Z ⊂ X a closed discrete set such that every weak selection for Z can be
extended to a continuous weak selection for X. *Then any two disjoint sets A, B ⊂ Z with A ∪ B ≠ Z have
disjoint open neighbourhoods.* Take p ∈ Z \ (A ∪ B), a weak selection for Z that chooses a from {a, p} for
a ∈ A and p from {b, p} for b ∈ B, and a continuous extension f. The sets {x ≠ p : f({x, p}) = x} and
{x ≠ p : f({x, p}) = p} are disjoint, and they are open because f is continuous. The first one contains A
and the second one contains B.

So every weakly orderable (strongly) zero-dimensional space with two such sets A, B that do not have
disjoint open neighbourhoods gives the answer "no". The space X above contains such sets by the proof of
the lemma of F. B. Jones, applied to Z without one point p; this is the same counting as in section 5. The
square of the Sorgenfrey line is another space of this kind, if one uses the known theorem that it is
strongly zero-dimensional; we did not look this theorem up.

## 7. What this does not answer

The space X is not normal, by the lemma of Jones: it is separable, and Z is a closed discrete set of the
size 𝔠. For zero-dimensional *normal* spaces with a continuous weak selection the survey proves that weak
selections for *countable* closed discrete sets can be extended (Corollary 3.6). We do not know the answer
to Question 7 for normal spaces. If X is normal and strongly zero-dimensional, that is, ultranormal, this
is a special case of Question 12 of the survey.

*Added later on 30 December 2026:* the answer for normal spaces is also no, see
[weak-selections-normal-space](https://github.com/m5991/weak-selections-normal-space).

## 8. The words "strongly zero-dimensional"

The survey calls a space strongly zero-dimensional "if its covering dimension is zero". For completely
regular spaces that need not be normal, the covering dimension is usually defined with finite covers by
functionally open sets. Then dim X = 0 means the same as the definition in section 1 (R. Engelking, *General
Topology*, section 6.2). We think that this is meant in the survey, because it says before Corollary 3.7 that
"In the realm of normal spaces, X is ultranormal if and only if it is strongly zero-dimensional."

If one defines the covering dimension with *all* finite open covers, then every space with dim X = 0 is
normal, and X does not have dim X = 0. With this definition the theorem answers the question for
zero-dimensional spaces, but not for strongly zero-dimensional ones.

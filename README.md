# A strongly zero-dimensional weakly orderable space with few continuous weak selections

For a Hausdorff space X let F₂(X) be the family of its subsets with one or two points, with the Vietoris
topology. A *weak selection* for X is a map f : F₂(X) → X with f(S) ∈ S for every S. If Z is a closed
discrete subset of X, then every weak selection for Z is continuous, and one can ask whether it can be
extended to a continuous weak selection for X. V. Gutev, *Extension of hyperspace selections*
([arXiv:2310.19085v2](https://arxiv.org/abs/2310.19085v2)), asks as Question 7:

> If X is a (strongly) zero-dimensional weakly orderable space, then is it true that for every discrete Z
> ∈ F(X), each weak selection for Z can be extended to a continuous weak selection for X?

Here F(X) is the family of the nonempty closed subsets of X, and X is *weakly orderable* if it has a
coarser orderable topology.

**Theorem.** There are a separable locally compact space X that is strongly zero-dimensional and weakly
orderable, and a closed discrete set Z ⊂ X, such that not every weak selection for Z can be extended to a
continuous weak selection for X.

**So the answer is no**, for zero-dimensional spaces and also for strongly zero-dimensional spaces in the
usual sense for completely regular spaces (see below). We found no earlier answer. The space is not
normal. For normal spaces the answer is also no, by a different example and a different argument: see
[weak-selections-normal-space](https://github.com/m5991/weak-selections-normal-space) (added later on 30
December 2026).

* [PROOF.md](PROOF.md): the complete proof, about two pages.
* [CountingSelections.lean](CountingSelections.lean): the same proof in Lean 4 with Mathlib. The theorem
  is `exists_space`; the answer to the question is `question_7`.

## The idea in a few words

A continuous weak selection for a separable space is determined by its values on the pairs of points of a
countable dense set. So there are at most 𝔠 of them, where 𝔠 is the cardinality of the continuum. A closed
discrete set of the size 𝔠 has 2^𝔠 weak selections. So most of them cannot be extended, if there is a
separable space with such a set that is also strongly zero-dimensional and weakly orderable.

The space X consists of the dyadic intervals of length at most 1 and of the irrational numbers. The
intervals are isolated points, and the intervals that contain an irrational number x converge to x when
their length goes to 0. The usual order (an interval is represented by its middle) shows that X is weakly
orderable. The irrational numbers are a closed discrete set of the size 𝔠. The space is strongly
zero-dimensional because the intervals form a tree: one can decide for one interval after the other on
which side of a clopen partition it lies, and change the decision along a branch only when it is
necessary.

## What is proved, assumed and unchecked

| | |
|---|---|
| Proved | The theorem and the answer to the question. Both are formalised, without `sorry` and without `native_decide`. |
| Assumed | Only the three standard axioms of Lean: `propext`, `Classical.choice`, `Quot.sound`. |
| Checked by program | Lean 4.36.0; Lean's kernel again on the compiled file (`leanchecker-paranoid`); [nanoda](https://github.com/ammkrn/nanoda_lib), an independent kernel written in Rust. |
| Not formalised | The remarks in sections 6, 7 and 8 of PROOF.md, among them that the space is not normal. |
| Not checked | No mathematician has reviewed the text yet. That we found no earlier answer does not prove that there is none. |

**The meaning of "strongly zero-dimensional".** The survey says "if its covering dimension is zero". In
the Lean file and here it means: for every continuous function f : X → ℝ a clopen set separates {f ≤ 0}
from {f ≥ 1}. For completely regular spaces this is the usual definition with finite covers by
functionally open sets. If one uses *all* finite open covers, then only normal spaces can have the
covering dimension zero. With that definition the theorem answers the question for zero-dimensional
spaces, but not for strongly zero-dimensional ones. See section 8 of PROOF.md.

## How to check it

With [elan](https://github.com/leanprover/elan) and git installed:

```
./check/run.sh                  # downloads the compiled Mathlib (about 7 GB), then runs all three checks
python3 check/definitions.py    # compares the copied definitions with those of Formal Conjectures
```

The checks take a few minutes after the download. [check/results.txt](check/results.txt) is the output of
our run. The definitions of a selection and of F_n(X) are copied unchanged from [Formal
Conjectures](https://github.com/google-deepmind/formal-conjectures) (`Chapter17.lean`). The definitions of
a weakly orderable space (`WeaklyOrderable`), of the extension property (`WeakSelectionsExtend`) and of a
strongly zero-dimensional space are ours; they stand at the top of the Lean file.

## What is not ours

**The question** is from Gutev's survey.

**The method.** The proof is short, and its parts are known. The counting is the one of the lemma of F. B.
Jones (1937): a separable space with a closed discrete set of the size 𝔠 is not normal. Also the argument
in Gutev's proof of Theorem 4.1 of the survey, used for closed discrete sets, gives the answer as soon as
one has a suitable space that is not normal; see section 6 of PROOF.md.

**The space** is of a well-known type. It is a variant of the "rational sequence topology", in which every
irrational number is the limit of a sequence of isolated rational points, and of the spaces of Isbell and
Mrówka, here for the branches of the dyadic tree.

**What we add** is the observation that this answers the question, and a proof, also in Lean, that the
space is strongly zero-dimensional. We do not know whether this property of the space is already in the
literature.

Our repository
[weak-selections-closed-discrete-sets](https://github.com/m5991/weak-selections-closed-discrete-sets)
answers Questions 3, 5 and 6 of the same survey, which are about totally disconnected spaces. The
definitions `WeaklyOrderable` and `WeakSelectionsExtend` and some lemmas in the Lean file are taken from
it.

## Sources, and how we know them

| Source | Used for | How |
|---|---|---|
| V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085v2 (2024); Questions Answers Gen. Topology 43 (2025) | the question, what was known (Corollaries 3.5, 3.6 and 3.7), and the method of Theorem 4.1 | the arXiv version read, the journal version not |
| F. B. Jones, *Concerning normal and completely normal spaces*, Bull. Amer. Math. Soc. 43 (1937) | the counting argument | known from textbooks, not opened for this work |
| R. Engelking, *General Topology*; L. A. Steen and J. A. Seebach, *Counterexamples in Topology* | the definition of strongly zero-dimensional spaces; the rational sequence topology | the same |

On 30 December 2026 we also searched the issues and pull requests of the public collections
topology-by-example, solved-conjectures, open-math-agents, atlas-lean and topology-selection-and-covering.

## How this was made

AI agents (Claude, by Anthropic) found this proof, wrote the Lean file and wrote this text, on 30 December
2026. Another AI agent (also Claude) that had not taken part in the work got the survey, the proof and the
Lean file, searched the proof line by line for an error and compared the Lean statements with the
question. It found no error in the proof; its corrections to the wording and to the credits are worked in.
No human mathematician has taken part yet. Corrections and references to earlier work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).

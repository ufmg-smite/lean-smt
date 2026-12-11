Dear Tomaz Mascarenhas,

We regret to inform you that your paper

4693: Proofs for Univariate Cylindrical Algebraic Coverings

has not been accepted to be presented at TACAS 2027.

This year, TACAS received a total of 310 submissions - a record number. Due to the high number of submissions, we decided to employ a two-stage reviewing process. In the first stage, every paper was assigned two reviewers. A paper only advanced to the second stage if it received sufficient support from the PC, defined as:

- one positive score in case of two reviews
- no strongly negative score (-3 or -2) with higher confidence in case of one review

In a few borderline cases, both reviewers agreed that the paper is not sufficiently strong even with one "weak accept" score assigned.

Implementing this process was not an easy choice, but we expect that a paper will need even stronger support from the PC than usual this year.

We thank you for submitting your work to TACAS and hope to still see you at the conference.

Best regards,
Christian & Naijun

SUBMISSION: 4693
TITLE: Proofs for Univariate Cylindrical Algebraic Coverings

-------------------------  METAREVIEW  ------------------------
While one of the reviewers argued in favor of this paper, both reviewers agreed after a discussion that the paper did not receive enough support to advance to the next reviewing round.


----------------------- REVIEW 1 ---------------------

SUBMISSION: 4693
TITLE: Proofs for Univariate Cylindrical Algebraic Coverings

----------- Overall evaluation -----------
SCORE: 1 (weak accept)
----- TEXT:
# Summary
In their work "Proofs for Univariate Cylindrical Algebraic Coverings", the authors present a new proof calculus to certify univariate quantifier-free nonlinear real arithmetic. This proof calculus is specifically designed to be used in SMT solvers like cvc5 which implement the Cylindrical Algebraic Covering algorithm.
They validate their approach by extending cvc5 to produce certificates for the univariate fragment and reconstructing the proofs in both Carcara and Lean4.

# Review
## Strengths
- Producing proof certificates for nonlinear real arithmetic is a well-motivated problem and addresses a real gap in SMT solving.
- Extending cvc5 and reconstructing the proofs in Lean4 and Carcara is a serious engineering effort.

## Weaknesses
- While the Lean formalization makes clear that the authors handle edge cases, the presentation of the proof calculus is overly informal and difficult to verify in isolation. In particular, non-trivial side conditions are not specified in the calculus section. For instance, the COVER rule requires each interval end-point to be well-defined, which is non-trivial for algebraic numbers. Secondly, two consecutive intervals must either overlap or connect without creating gaps (e.g., open intervals (l_1, r_1) and (l_2, r_2) need to satisfy l_2 < r_1), which is not addressed in the proof calculus section. The authors touch on these points later in sections 3.3 and 4.2 in the main body of the text, but not at the appropriate place in the proof calculus section.
- The authors do not present a formal soundness theorem, nor do they comment on completeness. While the Lean formalization allows checking of individual instances, an explicit soundness statement is important for Carcara, where these rules are part of the trusted code base.

## Verdict
Overall, the authors do solid engineering work on the univariate verification problem, and the presentation issues are fixable. I recommend a weak accept, provided that the authors formalize the calculus more rigorously. In particular, I would like to see side conditions made explicit as computable functions and a clear soundness statement.

## Minor remarks
- Abstract: "We also relate our rules to an existing proof system for CAD-based reasoning, ..." is somewhat overstated considering the main body only contains a brief informal discussion of the multivariate case.
- p.2,  "... and such a wrong answer can certify a system as safe when it is, in reality, unsafe." Sounds a bit convoluted.
- p.2, "In the univariate case, CAD splits the real line at all the roots of all the polynomials...". This refers to the original CAD algorithm not necessarily modern variants of it.
- p.2, "...and concludes unsatisfiability if the union of such intervals is the whole line." In the conjunctive case.
- p.3, "Upon acceptance, we intend to upstream this result to Mathlib" Remove.
- p.3, Related work does not mention Positivstellensatz-based approaches.
- p.4, Q[x_1,...x_n] notation not introduced.
- p.4, "Note that we needed to compute up to 14 signs of polynomials, 4 of them on irrational points (see Section 2.4), to decide this formula." Why is this relevant?
- p.5, "each interval here involves only one polynomial" involves -> is associated with
- p.5, I am a bit unsure if it is useful to introduce multivariate coverings, if the main focus of the paper is the univariate case.
- p.6-7 are pretty dense: two definitions and a theorem with no explanatory text in between.
- p. 7, Theorem 1, What does p' denote? The derivative?
- p. 7, It would be nice to provide a standard reference for these results.
- p. 8, COVER rule, In the prose, you say that \phi_j may also denote the point interval x = l_j. So each lower bound is associated with the closed interval [l_1,l_1] and the open interval (l_1,r_1). So the number of tuples (l_j,r_j) would not match the number of formulas.
- p. 8, IS_ROOT_INTRO, using p(a) = 0 as a side condition is ambiguous and mixes up the syntax of a formula with the computable side condition.
- p. 9, SGN_INV_ELIM, Does ▷◁ denote an arbitrary connective in this rule?
- p. 11, The remarks about instrumentation in cvc5 should be part of the side conditions in the proof calculus.
- p. 11, "recomputing the sequence is cheap compared to the total solving time". This ablation is not reported in the paper.
- p. 12, "3.4 Towards ..." To me this is more of an informal discussion which could be moved to the future work section.
- p. 14, "... its well-definedness proof that q(a) = 0" should be one of the side conditions in the COVER rule.
- p. 15, "A later version of their implementation, ..." Did you compare your version to the actual current implementation?
----------- Reviewer's confidence -----------
SCORE: 3 ((medium))
----------- Questions for the rebuttal -----------
## Questions about the Benchmark
- What are the main bottlenecks in `lean-smt` proof checking, considering the ~100x overhead?
- What does the degree distribution of your benchmark problems look like?
- How many of the generated proofs contain irrational algebraic endpoints?


----------------------- REVIEW 2 ---------------------

SUBMISSION: 4693
TITLE: Proofs for Univariate Cylindrical Algebraic Coverings

----------- Overall evaluation -----------
SCORE: -2 (reject)
----- TEXT:
The paper addresses the problem of producing independently checkable proofs for nonlinear real arithmetic (NRA) reasoning in SMT solvers, focusing on the univariate case of cylindrical algebraic coverings.

The paper is in the scope of TACAS. It is generally well written, logically organized, and accessible to readers familiar with SMT solving, in particular, and automated reasoning, in general.

The problem is trying to solve is important. About dificulty, it seems is more difficult at the technical side rather than theoretical side. For instance, the authors claim a fine-grained proof calculus that captures the reasoning of the coverings algorithm for univariate problems (Section 3) but they don't mention the paper

Nalbach (2025), Cylindrical Algebraic Decomposition Based Methods in Satisfiability Modulo Non-linear Real Arithmetic.

and how their calculus compare to this paper.

The technical contributions look substantial. However, I believe that for a research paper, the thoretical contribution should be clearer/higher.
----------- Reviewer's confidence -----------
SCORE: 3 ((medium))
----------- Questions for the rebuttal -----------
The statement regarding the use of generative AI mentions that parts of the manuscript were revised with a coding agent. The word "revised" is ambigous. Could the authors clarify whether this use was restricted to linguistic and stylistic improvements or whether it also involved generating or modifying theoretical content?

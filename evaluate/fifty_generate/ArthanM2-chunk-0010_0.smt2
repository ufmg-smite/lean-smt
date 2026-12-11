;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/Arthan/M2/ArthanM2-chunk-0010.smt2 at level 0 (skoM) under []
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (not (= x 0.0)))
(assert (>= x 2))
(assert (not (= (* x x) 0.0)))
(assert (not (>= (* (- 1) (* x x)) 0)))
(assert (>= (* (- 1) (* x x x)) 0))
(check-sat)

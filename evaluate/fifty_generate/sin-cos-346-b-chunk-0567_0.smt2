;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/sin/cos/sin-cos-346-b-chunk-0567.smt2 at level 0 (skoSQ3) under []
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (not (>= (* (- 1) x) 0)))
(assert (= (* x x) 3.0))
(assert (= (* x x x x x x x x) 0.0))
(check-sat)

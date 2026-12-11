;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/Lyapunov/Lyapunov1a-chunk-0006.smt2 at level 0 (skoY) under []
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (not (= x 0.0)))
(assert (>= (* (- 1) (* x x)) 0))
(assert (not (>= (* x x) (/ 147920000 2084795939))))
(assert (not (>= (* (- 1) x) 0)))
(check-sat)

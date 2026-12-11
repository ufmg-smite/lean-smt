;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/log/fun-ineq/log-fun-ineq-g-chunk-0035.smt2 at level 1 (skoB) under [skoX -> 1]
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (not (>= (* (- 1) x) 0)))
(assert (not (>= (* (- 1) (* x x)) 0)))
(assert (>= (* (- 1) x) (/ 3 2)))
(check-sat)

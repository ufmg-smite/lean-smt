;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/Lyapunov/Lyapunov1a-chunk-0041.smt2 at level 0 (skoZ) under []
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (not (>= (* (- 1) x) 0)))
(assert (not (= x 0.0)))
(assert (not (>= (+ x (* (/ 3 20) (* x x))) (/ (- 20) 9))))
(check-sat)

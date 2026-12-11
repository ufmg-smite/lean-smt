;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/RL-high-pass-circuit/RL-high-pass-circuit-gain-chunk-0013.smt2 at level 0 (skoX) under []
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (>= (* (- 1) x) (/ (- 4) 5)))
(assert (>= x (/ 1 500)))
(assert (>= (+ (* (- 1) x) (* (/ (- 500) 3) (* x x))) (/ 1 500)))
(check-sat)

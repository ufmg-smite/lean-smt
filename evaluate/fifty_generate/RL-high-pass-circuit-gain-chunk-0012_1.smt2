;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/RL-high-pass-circuit/RL-high-pass-circuit-gain-chunk-0012.smt2 at level 2 (skoS) under [skoX -> 1/2, skoC -> -2]
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (= (* x x) (- 3.0)))
(assert (not (>= x (/ (- 2040469509) 98042150))))
(check-sat)

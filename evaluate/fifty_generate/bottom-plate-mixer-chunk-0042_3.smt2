;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/bottom-plate-mixer/bottom-plate-mixer-chunk-0042.smt2 at level 1 (skoS) under [skoC -> 2]
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (= (* x x) (- 3.0)))
(assert (>= x (/ 753200 7383)))
(check-sat)

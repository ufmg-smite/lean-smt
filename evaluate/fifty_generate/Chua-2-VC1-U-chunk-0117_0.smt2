;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/Chua/2/VC1/U/Chua-2-VC1-U-chunk-0117.smt2 at level 0 (skoX) under []
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (not (>= (* (- 1) x) 0)))
(assert (>= (* (- 1) x) (- 75)))
(assert (>= (+ (* (- 1) x) (* (/ (- 29) 30000) (* x x))) (/ 10000 29)))
(check-sat)

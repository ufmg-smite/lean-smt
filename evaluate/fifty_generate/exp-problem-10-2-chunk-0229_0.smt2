;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/exp/problem/10/2/exp-problem-10-2-chunk-0229.smt2 at level 0 (skoSP1) under []
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (not (>= (* (- 1) x) 0)))
(assert (not (>= (* (- 1) (* x x)) (- 2))))
(assert (not (>= (* x x) 6)))
(assert (>= (+ (* (- 1) x) (* 5 (* x x)) (* (- 10) (* x x x))) (/ (- 1) 12)))
(check-sat)

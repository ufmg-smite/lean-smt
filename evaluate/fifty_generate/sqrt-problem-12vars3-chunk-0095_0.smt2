;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/sqrt/problem/12vars3/sqrt-problem-12vars3-chunk-0095.smt2 at level 0 (skoSX) under []
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (>= x 0))
(assert (not (>= (* (- 1) (* x x)) (- 1))))
(assert (>= (* (- 1) (* x x)) (- 2)))
(assert (not (>= (+ (* x x) (* (/ 21 10) (* x x x x)) (* (/ (- 47) 35) (* x x x x x x)) (* (/ (- 33) 28) (* x x x x x x x x)) (* (/ 29 35) (* x x x x x x x x x x)) (* (/ (- 1) 14) (* x x x x x x x x x x x x)) (* (/ (- 1) 35) (* x x x x x x x x x x x x x x)) (* (/ 1 280) (* x x x x x x x x x x x x x x x x))) (/ (- 17) 280))))
(check-sat)

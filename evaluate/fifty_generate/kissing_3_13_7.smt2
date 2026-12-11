;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/kissing/kissing_3_13.smt2 at level 16 (x_11_2) under [x_0_2 -> 0, x_0_1 -> 1, x_0_0 -> 0, x_5_2 -> 0, x_5_1 -> 0, x_7_2 -> 1, x_7_1 -> 0, x_7_0 -> 0, x_10_2 -> 0, x_10_1 -> -1, x_10_0 -> 0, x_11_1 -> -15/16, x_11_0 -> 0, x_12_2 -> -1, x_12_1 -> 0, x_12_0 -> 0]
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (= (* x x) (/ 31 256)))
(assert (>= (* x x) (/ 255 256)))
(assert (>= (+ x (* (/ 1 2) (* x x))) (/ (- 225) 512)))
(assert (>= (+ (* (- 1) x) (* (/ 1 2) (* x x))) (/ (- 225) 512)))
(assert (>= (* x x) (/ (- 705) 256)))
(check-sat)

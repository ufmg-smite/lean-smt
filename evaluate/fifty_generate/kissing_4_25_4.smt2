;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/kissing/kissing_4_25.smt2 at level 19 (x_0_0) under [x_0_3 -> 0, x_0_2 -> 0, x_0_1 -> -15/16, x_8_3 -> 0, x_8_2 -> 0, x_8_1 -> -1, x_8_0 -> 0, x_13_3 -> 0, x_13_2 -> 0, x_13_1 -> 0, x_13_0 -> -1, x_16_3 -> 0, x_16_2 -> 0, x_16_1 -> 0, x_16_0 -> 1, x_18_3 -> -1, x_18_2 -> 0, x_18_1 -> 0, x_18_0 -> 0]
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (>= (* x x) (/ (- 225) 256)))
(assert (>= (+ x (* (/ 1 2) (* x x))) (/ (- 225) 512)))
(assert (= (* x x) (/ 31 256)))
(assert (>= (* x x) (/ 255 256)))
(assert (>= (+ (* (- 1) x) (* (/ 1 2) (* x x))) (/ (- 225) 512)))
(check-sat)

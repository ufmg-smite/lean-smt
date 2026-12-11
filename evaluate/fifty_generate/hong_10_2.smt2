;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/hong/hong_10.smt2 at level 9 (x_9) under [x_8 -> 1, x_7 -> -1/8, x_6 -> -1/4, x_5 -> -1/4, x_4 -> -1/4, x_3 -> -1/4, x_2 -> -1/4, x_1 -> -1/2, x_0 -> -1/2]
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (not (>= (* x x) (/ (- 53) 64))))
(assert (not (>= (* (- 1) x) (- 32768))))
(check-sat)

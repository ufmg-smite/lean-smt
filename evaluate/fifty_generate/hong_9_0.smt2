;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/hong/hong_9.smt2 at level 8 (x_8) under [x_7 -> -1, x_6 -> -1/4, x_5 -> -1/4, x_4 -> -1/4, x_3 -> -1/4, x_2 -> -1/4, x_1 -> -1/2, x_0 -> -1/2]
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (not (>= (* x x) (/ (- 13) 16))))
(assert (not (>= (* (- 1) x) (- 4096))))
(check-sat)

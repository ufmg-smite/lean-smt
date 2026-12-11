;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/hycomp/ball_count_2d_slope.03.seq_lazy_lemmas_global_8.smt2 at level 0 (b.delta__AT4) under []
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (not (>= (* (- 1) x) 0)))
(assert (not (= x 0.0)))
(assert (= (* x x x x) 0.0))
(assert (not (= (* x x) 0.0)))
(assert (not (>= (* (- 1) (* x x)) 0)))
(check-sat)

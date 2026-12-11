;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/CMOS/CMOS-opamp-chunk-0239.smt2 at level 1 (skoX) under [skoY -> 0]
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (>= (* (- 1) x) (- 120)))
(assert (>= x 100))
(assert (>= (* (- 1) (* x x)) 1000000000000000))
(check-sat)

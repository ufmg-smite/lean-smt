;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/polypaver/bench-sqrt-3d/polypaver-bench-sqrt-3d-chunk-0294.smt2 at level 1 (skoX) under [skoY -> 2]
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (>= (* (- 1) x) (- 2)))
(assert (not (>= (* (- 1) x) (- 1))))
(assert (>= (* (- 1) x) (/ 1 2)))
(assert (not (>= (+ x (* (/ (- 12) 17) (* x x))) (/ 3 17))))
(check-sat)

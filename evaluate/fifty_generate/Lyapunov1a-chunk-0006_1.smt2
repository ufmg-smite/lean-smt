;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/Lyapunov/Lyapunov1a-chunk-0006.smt2 at level 1 (skoY) under [skoX -> 1]
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (not (= x 0.0)))
(assert (not (>= x (/ (- 2540) 493))))
(assert (not (= x (/ (- 2540) 493))))
(assert (>= (+ (* (- 1) x) (* (/ (- 148041632467) 1252687520) (* x x))) (/ 1889316785 15658594)))
(assert (not (>= (+ x (* (/ 2084795939 1544123638) (* x x))) (/ (- 1844745020) 772061819))))
(check-sat)

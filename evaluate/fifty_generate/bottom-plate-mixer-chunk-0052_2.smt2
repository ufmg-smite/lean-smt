;; univariate subproblem of /barrett/scratch/benchmarks/benchmark_repos/SMT-LIB/non-incremental/QF_NRA/meti-tarski/bottom-plate-mixer/bottom-plate-mixer-chunk-0052.smt2 at level 3 (skoS) under [skoCB -> -1, skoC -> -1, skoSB -> 0]
(set-logic QF_NRA)
(declare-fun x () Real)
(assert (not (>= (* (- 1) x) (/ (- 75071) 52000))))
(assert (= (* x x) 0.0))
(check-sat)

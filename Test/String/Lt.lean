import Smt

theorem lt : "a" < "b" := by
  smt_show
  decide

theorem gt : "b" > "a" := by
  smt_show
  decide

theorem le : "a" ≤ "b" := by
  smt_show
  decide

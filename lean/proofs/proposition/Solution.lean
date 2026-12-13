import Target
import IndexTwo

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i _ dY dR f blowup minimum indexTwo keepRed
  subst i
  subst dR
  exact VegaIndexTwo.sparseHalfForFullOrDeletedIndexTwo G dY f blowup minimum

import Target
import SextupleDiscreteness
import SextupleCutBridge
import CutSix.Contraction

theorem wishpool_solution : wishpool_target_prop := by
  intro u unit bound
  exact Sextuple.classification u unit
    (Sextuple.tight_of_original (Sextuple.finiteFacetDescription CutSix.mclaim_last) u unit bound)
    (Sextuple.discrete_of_original (Sextuple.finiteFacetDescription CutSix.mclaim_last) u unit bound)

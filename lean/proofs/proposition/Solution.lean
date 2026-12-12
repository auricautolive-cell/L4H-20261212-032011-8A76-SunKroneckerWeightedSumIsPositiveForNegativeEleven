import Target
import SunWitness11

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  SunSum.cutoff11_disproves SunSum.witness11_value

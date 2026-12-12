import MetaOntology
open MetaOntology

theorem held_0 : Entails [.disj 0 4, .rng 12 4, .isA 1 0, .edge 12 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_1 : Entails [.disj 0 4, .dom 12 0, .isA 0 4, .edge 12 0 1] (.incons) :=
  proved_sound' (by decide +kernel)


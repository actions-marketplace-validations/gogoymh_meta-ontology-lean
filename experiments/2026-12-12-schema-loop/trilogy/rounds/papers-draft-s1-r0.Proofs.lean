import MetaOntology
open MetaOntology

theorem held_0 : Entails [.disj 0 1, .rng 11 1, .isA 1 0, .edge 11 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_1 : Entails [.disj 1 4, .dom 12 1, .isA 0 4, .edge 12 0 1] (.incons) :=
  proved_sound' (by decide +kernel)


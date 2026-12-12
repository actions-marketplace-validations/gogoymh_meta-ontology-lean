import MetaOntology
open MetaOntology

theorem held_0 : Entails [.disj 1 3, .rng 8 1, .isA 1 3, .edge 8 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_1 : Entails [.disj 0 4, .dom 11 4, .isA 0 0, .edge 11 0 1] (.incons) :=
  proved_sound' (by decide +kernel)


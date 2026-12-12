import MetaOntology
open MetaOntology

theorem held_0 : Entails [.disj 2 3, .rng 6 3, .isA 1 2, .edge 6 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_1 : Entails [.disj 1 2, .dom 8 2, .isA 0 1, .edge 8 0 1] (.incons) :=
  proved_sound' (by decide +kernel)


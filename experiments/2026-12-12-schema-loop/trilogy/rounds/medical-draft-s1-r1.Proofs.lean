import MetaOntology
open MetaOntology

theorem held_0 : Entails [.disj 2 3, .rng 9 3, .isA 1 2, .edge 9 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_1 : Entails [.disj 2 3, .dom 9 2, .isA 0 3, .edge 9 0 1] (.incons) :=
  proved_sound' (by decide +kernel)


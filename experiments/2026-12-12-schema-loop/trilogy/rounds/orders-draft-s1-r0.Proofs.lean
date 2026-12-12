import MetaOntology
open MetaOntology

theorem held_0 : Entails [.disj 0 4, .dom 6 4, .isA 0 0, .edge 6 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_1 : Entails [.disj 3 5, .rng 11 5, .isA 1 3, .edge 11 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_2 : Entails [.disj 0 2, .rng 13 0, .isA 1 2, .edge 13 0 1] (.incons) :=
  proved_sound' (by decide +kernel)


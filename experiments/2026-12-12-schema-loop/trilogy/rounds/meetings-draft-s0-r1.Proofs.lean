import MetaOntology
open MetaOntology

theorem held_0 : Entails [.disj 1 5, .rng 11 5, .isA 1 1, .edge 11 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_1 : Entails [.disj 1 5, .dom 11 1, .isA 0 5, .edge 11 0 1] (.incons) :=
  proved_sound' (by decide +kernel)


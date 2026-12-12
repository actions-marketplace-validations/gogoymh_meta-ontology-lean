import MetaOntology
open MetaOntology

theorem held_0 : Entails [.disj 4 5, .rng 13 4, .isA 1 5, .edge 13 0 1] (.incons) :=
  proved_sound' (by decide +kernel)


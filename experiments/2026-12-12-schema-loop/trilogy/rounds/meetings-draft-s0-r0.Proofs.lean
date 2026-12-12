import MetaOntology
open MetaOntology

theorem held_0 : Entails [.disj 1 5, .dom 6 5, .isA 0 1, .edge 6 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_1 : Entails [.disj 1 2, .dom 7 2, .isA 0 1, .edge 7 0 1] (.incons) :=
  proved_sound' (by decide +kernel)


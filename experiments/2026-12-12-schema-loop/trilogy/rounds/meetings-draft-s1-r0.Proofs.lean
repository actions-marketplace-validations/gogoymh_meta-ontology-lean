import MetaOntology
open MetaOntology

theorem held_0 : Entails [.disj 1 5, .dom 8 5, .isA 0 1, .edge 8 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_1 : Entails [.disj 1 2, .dom 9 1, .isA 0 2, .edge 9 0 1] (.incons) :=
  proved_sound' (by decide +kernel)


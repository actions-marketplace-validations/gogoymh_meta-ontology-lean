import MetaOntology
open MetaOntology

theorem held_0 : Entails [.disj 0 2, .dom 8 2, .isA 0 0, .edge 8 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_1 : Entails [.disj 0 1, .dom 6 0, .isA 0 1, .edge 6 0 1] (.incons) :=
  proved_sound' (by decide +kernel)


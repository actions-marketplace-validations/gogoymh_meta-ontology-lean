import MetaOntology
open MetaOntology

theorem held_0 : Entails [.disj 0 3, .rng 8 0, .isA 1 3, .edge 8 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_1 : Entails [.disj 0 3, .dom 8 3, .isA 0 0, .edge 8 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_2 : Entails [.disj 0 2, .dom 9 2, .isA 0 0, .edge 9 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_3 : Entails [.disj 0 4, .rng 10 0, .isA 1 4, .edge 10 0 1] (.incons) :=
  proved_sound' (by decide +kernel)


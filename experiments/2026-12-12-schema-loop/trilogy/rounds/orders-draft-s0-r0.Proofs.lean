import MetaOntology
open MetaOntology

theorem held_0 : Entails [.disj 1 2, .rng 7 1, .isA 1 2, .edge 7 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_1 : Entails [.disj 3 4, .rng 11 4, .isA 1 3, .edge 11 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_2 : Entails [.disj 3 4, .dom 11 3, .isA 0 4, .edge 11 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_3 : Entails [.disj 0 4, .rng 12 4, .isA 1 0, .edge 12 0 1] (.incons) :=
  proved_sound' (by decide +kernel)

theorem held_4 : Entails [.disj 0 4, .dom 12 0, .isA 0 4, .edge 12 0 1] (.incons) :=
  proved_sound' (by decide +kernel)


import MetaOntology
open MetaOntology

theorem item_12f435adebe2 : Entails [.disj 2663 2668, .sub 0 2663, .sub 12 2668] (.disj 12 0) :=
  proved_sound' (by decide +kernel)

theorem item_3104327ee492 : Entails [.disj 2664 2665, .sub 810 2664, .sub 778 2665] (.disj 778 810) :=
  proved_sound' (by decide +kernel)

theorem item_a56f423897a4 : Entails [.disj 90 98, .sub 356 90, .sub 778 98] (.disj 778 356) :=
  proved_sound' (by decide +kernel)

theorem item_dbd70ca92591 : Entails [.disj 90 101, .sub 356 90, .sub 860 101] (.disj 860 356) :=
  proved_sound' (by decide +kernel)

theorem item_dbd8cad9ed20 : Entails [.disj 90 98, .sub 92 90, .sub 2667 92, .sub 2665 98] (.disj 2665 2667) :=
  proved_sound' (by decide +kernel)

theorem item_fab9ceeaac81 : Entails [.disj 2663 2668, .sub 2664 2663, .sub 810 2664, .sub 822 2668] (.disj 822 810) :=
  proved_sound' (by decide +kernel)


theorem ok_chain : Entails [.sub 1 2, .sub 2 3, .disj 3 4] (.disj 1 4) :=
  proved_sound' (by decide +kernel)

/-!
# When AI-typed cases alone downgrade a 'same' proposal

AI-typed cases are one more AI judgment: they test a mapping, they never ground it
(`MatchRule`). A downgrade is a ground too. The engine decides every candidate as
before; this rule only changes the status it reports (`bench/realdata/match-rules.md`,
Part 4, rule `S`).

For an AI 'same' proposal between two classes that no person or declaration vouches
for: when all cases refute 'same' and the facts (the cases that are not an AI's
typing) do not, and nothing refutes or weakens 'same' without an AI-typed case, the
downgrade rests on AI-typed cases alone. A `difference` or a discard is then reported
as an unconfirmed 'same' (`ai_cases_disagree`), which is not exported. Every other
status stays as it was.

`status` is that rule. The theorems say that a downgrade resting on AI-typed cases
alone is never reported as a `difference` or a discard (`ai_only_not_confirmed`), that
without AI-typed cases nothing changes (`no_ai_unchanged`), that the rule neither makes
nor removes a match (`match_unchanged`), and that it does not depend on which ontology
comes first (`status_swap`).
-/

namespace MetaOntology
namespace DataRule

/-- The statuses of a mapping (`MetaOntology.Status` in the engine). -/
inductive Status where
  | matched
  | difference
  | conflict
  | unconfirmed
  | discarded
  deriving DecidableEq, Repr, Inhabited

/-- What cases say about X and Y: things in both, in X only, in Y only. -/
structure Ev where
  both : Nat := 0
  onlyX : Nat := 0
  onlyY : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- The cases refute 'same': a thing in one class and not the other. -/
def Ev.against (e : Ev) : Bool := e.onlyX != 0 || e.onlyY != 0

def Ev.swap (e : Ev) : Ev := { both := e.both, onlyX := e.onlyY, onlyY := e.onlyX }

/-- What the rule reads about one proposal X = Y. -/
structure Input where
  /-- an AI proposed 'same' between two classes, and no person or declaration
  vouches for it -/
  aiSame : Bool := false
  /-- every case, whoever typed it -/
  all : Ev := {}
  /-- the cases that are not an AI's typing -/
  fact : Ev := {}
  /-- something refutes or weakens 'same' without any AI-typed case (the engine's
  check with the data left out and AI-backed rules not counted) -/
  otherGround : Bool := false
  deriving DecidableEq, Repr, Inhabited

def Input.swap (i : Input) : Input := { i with all := i.all.swap, fact := i.fact.swap }

/-- All cases refute 'same' and the facts do not. -/
def disagreeAiOnly (i : Input) : Bool := i.all.against && !i.fact.against

/-- The downgrade of this proposal can rest on AI-typed cases alone. -/
def aiOnly (i : Input) : Bool := i.aiSame && disagreeAiOnly i && !i.otherGround

def downgraded (s : Status) : Bool := s == .difference || s == .discarded

/-- The status reported, from the status the decision gave, and whether it is
`ai_cases_disagree`. -/
def status (i : Input) (s : Status) : Status × Bool :=
  if aiOnly i && downgraded s then (.unconfirmed, true) else (s, false)

/-- A downgrade that rests on AI-typed cases alone is reported neither as a
difference nor as a discard. -/
theorem ai_only_not_confirmed (i : Input) (s : Status) (h : aiOnly i = true) :
    (status i s).1 ≠ .difference ∧ (status i s).1 ≠ .discarded := by
  unfold status
  cases s <;> simp [h, downgraded]

/-- Without AI-typed cases (the facts are all the cases) the status is the old one. -/
theorem no_ai_unchanged (i : Input) (s : Status) (h : i.fact = i.all) :
    status i s = (s, false) := by
  have : aiOnly i = false := by simp [aiOnly, disagreeAiOnly, h]
  simp [status, this]

/-- The rule neither makes nor removes a match. -/
theorem match_unchanged (i : Input) (s : Status) :
    (status i s).1 = .matched ↔ s = .matched := by
  unfold status
  cases s <;> cases aiOnly i <;> simp [downgraded]

theorem Ev.against_swap (e : Ev) : e.swap.against = e.against := by
  simp [Ev.against, Ev.swap, Bool.or_comm]

/-- The verdict does not depend on which ontology comes first. -/
theorem status_swap (i : Input) (s : Status) : status i.swap s = status i s := by
  have : aiOnly i.swap = aiOnly i := by
    simp [aiOnly, disagreeAiOnly, Input.swap, Ev.against_swap]
  simp [status, this]

end DataRule
end MetaOntology

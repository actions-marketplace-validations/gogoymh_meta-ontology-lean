import MetaOntology.Engine.Cache
import MetaOntology.Engine.Certificate
import MetaOntology.Engine.Check
import MetaOntology.Engine.CheckCmd
import MetaOntology.Engine.ClosedWorldProofs
import MetaOntology.Engine.Concepts
import MetaOntology.Engine.ContextCheck
import MetaOntology.Engine.Conversion
import MetaOntology.Engine.Evidence
import MetaOntology.Engine.Export
import MetaOntology.Engine.Expressivity
import MetaOntology.Engine.Facts
import MetaOntology.Engine.Incremental
import MetaOntology.Engine.Items
import MetaOntology.Engine.KB
import MetaOntology.Engine.ModelFinder
import MetaOntology.Engine.OaLoss
import MetaOntology.Engine.Patch
import MetaOntology.Engine.PatchRun
import MetaOntology.Engine.PropRules
import MetaOntology.Engine.Provenance
import MetaOntology.Engine.Prover
import MetaOntology.Engine.Query
import MetaOntology.Engine.Report
import MetaOntology.Engine.RoundTrip
import MetaOntology.Engine.Run
import MetaOntology.Engine.Schema
import MetaOntology.Engine.SemDiff
import MetaOntology.Engine.Text
import MetaOntology.Logic.ClosedWorld
import MetaOntology.Logic.Context
import MetaOntology.Logic.DataRule
import MetaOntology.Logic.JsonCanon
import MetaOntology.Logic.Judge
import MetaOntology.Logic.MatchRule
import MetaOntology.Logic.Memo
import MetaOntology.Logic.Minimal
import MetaOntology.Logic.Preserve
import MetaOntology.Logic.Proof
import MetaOntology.Logic.ProofJson
import MetaOntology.Logic.ProofSoundness
import MetaOntology.Logic.Query
import MetaOntology.Logic.Regex
import MetaOntology.Logic.Sha256
import MetaOntology.Logic.Soundness
import MetaOntology.Logic.Syntax
import MetaOntology.Read.AomExport
import MetaOntology.Read.GraphqlSdl
import MetaOntology.Read.JsonLd
import MetaOntology.Read.JsonSchema
import MetaOntology.Read.LinkMl
import MetaOntology.Read.NTriples
import MetaOntology.Read.Ogs
import MetaOntology.Read.OwlFunctional
import MetaOntology.Read.OwlManchester
import MetaOntology.Read.OwlXml
import MetaOntology.Read.PropertyGraph
import MetaOntology.Read.Rdf
import MetaOntology.Read.RdfXml
import MetaOntology.Read.Relation
import MetaOntology.Read.Shacl
import MetaOntology.Read.SqlDdl
import MetaOntology.Read.Turtle
import MetaOntology.Read.Types
import MetaOntology.Read.Util
import MetaOntology.Read.Workspace
import MetaOntology.Read.Yaml
import MetaOntology.Theorems

/-!
# The engine's source hash

Every result `check` keeps for a later run (`Cache.lean`) is keyed by this hash
too, so a result made by another engine is never reused. The text of every
source file of the library is put into the program when it is built (this file
imports them all, so it is built again whenever one changes) and hashed when a
check needs it, with the Lean version. The test `incremental_matches_full`
fails when a file of `MetaOntology/` is missing from the list.
-/

namespace MetaOntology

/-- Every source file of the library, as built: path under `MetaOntology/` and text. -/
def engineSources : Array (String × String) := #[
  ("Engine/Cache.lean", include_str "Engine/Cache.lean"),
  ("Engine/Certificate.lean", include_str "Engine/Certificate.lean"),
  ("Engine/Check.lean", include_str "Engine/Check.lean"),
  ("Engine/CheckCmd.lean", include_str "Engine/CheckCmd.lean"),
  ("Engine/ClosedWorldProofs.lean", include_str "Engine/ClosedWorldProofs.lean"),
  ("Engine/Concepts.lean", include_str "Engine/Concepts.lean"),
  ("Engine/ContextCheck.lean", include_str "Engine/ContextCheck.lean"),
  ("Engine/Conversion.lean", include_str "Engine/Conversion.lean"),
  ("Engine/Evidence.lean", include_str "Engine/Evidence.lean"),
  ("Engine/Export.lean", include_str "Engine/Export.lean"),
  ("Engine/Expressivity.lean", include_str "Engine/Expressivity.lean"),
  ("Engine/Facts.lean", include_str "Engine/Facts.lean"),
  ("Engine/Incremental.lean", include_str "Engine/Incremental.lean"),
  ("Engine/Items.lean", include_str "Engine/Items.lean"),
  ("Engine/KB.lean", include_str "Engine/KB.lean"),
  ("Engine/ModelFinder.lean", include_str "Engine/ModelFinder.lean"),
  ("Engine/OaLoss.lean", include_str "Engine/OaLoss.lean"),
  ("Engine/Patch.lean", include_str "Engine/Patch.lean"),
  ("Engine/PatchRun.lean", include_str "Engine/PatchRun.lean"),
  ("Engine/PropRules.lean", include_str "Engine/PropRules.lean"),
  ("Engine/Provenance.lean", include_str "Engine/Provenance.lean"),
  ("Engine/Prover.lean", include_str "Engine/Prover.lean"),
  ("Engine/Query.lean", include_str "Engine/Query.lean"),
  ("Engine/Report.lean", include_str "Engine/Report.lean"),
  ("Engine/RoundTrip.lean", include_str "Engine/RoundTrip.lean"),
  ("Engine/Run.lean", include_str "Engine/Run.lean"),
  ("Engine/Schema.lean", include_str "Engine/Schema.lean"),
  ("Engine/SemDiff.lean", include_str "Engine/SemDiff.lean"),
  ("Engine/Text.lean", include_str "Engine/Text.lean"),
  ("Logic/ClosedWorld.lean", include_str "Logic/ClosedWorld.lean"),
  ("Logic/Context.lean", include_str "Logic/Context.lean"),
  ("Logic/JsonCanon.lean", include_str "Logic/JsonCanon.lean"),
  ("Logic/Judge.lean", include_str "Logic/Judge.lean"),
  ("Logic/DataRule.lean", include_str "Logic/DataRule.lean"),
  ("Logic/MatchRule.lean", include_str "Logic/MatchRule.lean"),
  ("Logic/Memo.lean", include_str "Logic/Memo.lean"),
  ("Logic/Minimal.lean", include_str "Logic/Minimal.lean"),
  ("Logic/Preserve.lean", include_str "Logic/Preserve.lean"),
  ("Logic/Proof.lean", include_str "Logic/Proof.lean"),
  ("Logic/ProofJson.lean", include_str "Logic/ProofJson.lean"),
  ("Logic/ProofSoundness.lean", include_str "Logic/ProofSoundness.lean"),
  ("Logic/Query.lean", include_str "Logic/Query.lean"),
  ("Logic/Regex.lean", include_str "Logic/Regex.lean"),
  ("Logic/Sha256.lean", include_str "Logic/Sha256.lean"),
  ("Logic/Soundness.lean", include_str "Logic/Soundness.lean"),
  ("Logic/Syntax.lean", include_str "Logic/Syntax.lean"),
  ("Read/AomExport.lean", include_str "Read/AomExport.lean"),
  ("Read/GraphqlSdl.lean", include_str "Read/GraphqlSdl.lean"),
  ("Read/JsonLd.lean", include_str "Read/JsonLd.lean"),
  ("Read/JsonSchema.lean", include_str "Read/JsonSchema.lean"),
  ("Read/LinkMl.lean", include_str "Read/LinkMl.lean"),
  ("Read/NTriples.lean", include_str "Read/NTriples.lean"),
  ("Read/Ogs.lean", include_str "Read/Ogs.lean"),
  ("Read/OwlFunctional.lean", include_str "Read/OwlFunctional.lean"),
  ("Read/OwlManchester.lean", include_str "Read/OwlManchester.lean"),
  ("Read/OwlXml.lean", include_str "Read/OwlXml.lean"),
  ("Read/PropertyGraph.lean", include_str "Read/PropertyGraph.lean"),
  ("Read/Rdf.lean", include_str "Read/Rdf.lean"),
  ("Read/RdfXml.lean", include_str "Read/RdfXml.lean"),
  ("Read/Relation.lean", include_str "Read/Relation.lean"),
  ("Read/Shacl.lean", include_str "Read/Shacl.lean"),
  ("Read/SqlDdl.lean", include_str "Read/SqlDdl.lean"),
  ("Read/Turtle.lean", include_str "Read/Turtle.lean"),
  ("Read/Types.lean", include_str "Read/Types.lean"),
  ("Read/Util.lean", include_str "Read/Util.lean"),
  ("Read/Workspace.lean", include_str "Read/Workspace.lean"),
  ("Read/Yaml.lean", include_str "Read/Yaml.lean"),
  ("Theorems.lean", include_str "Theorems.lean")]

/-- The engine's source hash: SHA-256 of the Lean version and a 64-bit hash of
each source file's text. -/
def engineHash (_ : Unit) : String :=
  sha256Hex (String.join (s!"lean {Lean.versionString}\n" ::
    engineSources.toList.map fun (f, t) => s!"{f} {String.ofList (Nat.toDigits 16 (hash t).toNat)} {t.length}\n"))

end MetaOntology

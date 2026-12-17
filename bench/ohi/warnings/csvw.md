## Not imported into LinkML

What the import from OWL into LinkML could not express. The derived files and the statistics don't include these.

- Import that is not mapped to a LinkML schema (see \`imports\` in the config) (1 item): http://www.w3.org/ns/prov
- Range that is not supported by the importer yet (2 items): group\_char: (csvw:NumericFormat or xsd:string) (LinkML: \`any\_of\`); datatype: (csvw:Datatype or xsd:string) (LinkML: \`any\_of\`)
- Subproperty of an annotation or built-in property (2 items): row: rdfs:member; table: rdfs:member
- Individual, which is not part of an enum (2 items): http://www.w3.org/ns/csvw#csvEncodedTabularData: prov:Role; http://www.w3.org/ns/csvw#tabularMetadata: prov:Role

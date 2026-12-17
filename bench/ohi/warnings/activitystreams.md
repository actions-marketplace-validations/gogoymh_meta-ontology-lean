## Not imported into LinkML

What the import from OWL into LinkML could not express. The derived files and the statistics don't include these.

- Import that is not mapped to a LinkML schema (see \`imports\` in the config) (1 item): http://www.w3.org/ns/prov#
- Renamed to avoid a clash (1 item): http://www.w3.org/2001/XMLSchema#duration is named 'Xsdduration'
- Range that is not supported by the importer yet (2 items): items: ((activitystreams:Object or activitystreams:Link) or activitystreams:OrderedItems) (LinkML: \`any\_of\`); units: ({"inches", "feet", "miles", "cm", "m", "km"} or xsd:anyURI) (LinkML: \`any\_of\`)
- Subproperty of an annotation or built-in property (2 items): subject: rdf:subject; relationship: rdf:predicate
- Superclass inexpressible in LinkML (2 items): OrderedItems: rdf:first only (activitystreams:Object or activitystreams:Link); OrderedItems: rdf:rest only activitystreams:OrderedItems
- Restriction that is not supported by the importer yet (1 item): OrderedCollection: activitystreams:items only (activitystreams:OrderedItems and not (activitystreams:Object or activitystreams:Link)) (LinkML: \`all\_of\`)
- Individual, which is not part of an enum (1 item): http://www.w3.org/1999/02/22-rdf-syntax-ns#nil: activitystreams:OrderedItems
- RDF that is not OWL (1 item): 3 triples with http://www.w3.org/1999/02/22-rdf-syntax-ns#type

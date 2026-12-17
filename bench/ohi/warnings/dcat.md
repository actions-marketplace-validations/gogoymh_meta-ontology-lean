## Not imported into LinkML

What the import from OWL into LinkML could not express. The derived files and the statistics don't include these.

- Import that is not mapped to a LinkML schema (see \`imports\` in the config) (3 items): http://www.w3.org/ns/prov-o#; http://purl.org/dc/terms/; http://www.w3.org/2004/02/skos/core
- Renamed to avoid a clash (5 items): http://purl.org/dc/terms/hasVersion is named 'dcterms\_has\_version'; http://purl.org/pav/hasVersion is named 'pav\_has\_version'; http://www.w3.org/1999/xhtml/vocab#first is named 'vocab\_first'; http://www.w3.org/1999/xhtml/vocab#last is named 'vocab\_last'; http://www.w3.org/1999/xhtml/vocab#prev is named 'vocab\_prev'
- Property chain that is not supported by the importer yet (1 item): access\_url: dcat:accessService o dcat:endpointURL (LinkML: \`path\_rule\`)
- RDF that is not OWL (10 items): 1 triples with http://purl.org/dc/terms/contributor; 1 triples with http://purl.org/dc/terms/publisher; 6 triples with http://purl.org/ontology/bibo/editor; 5 triples with http://purl.org/ontology/bibo/translator; 13 triples with http://www.w3.org/1999/02/22-rdf-syntax-ns#type; and 5 more

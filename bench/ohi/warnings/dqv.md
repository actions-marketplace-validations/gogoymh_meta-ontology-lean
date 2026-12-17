## Not imported into LinkML

What the import from OWL into LinkML could not express. The derived files and the statistics don't include these.

- Renamed to avoid a clash (4 items): http://purl.org/eis/vocab/daq#Category is named 'DaqCategory'; http://purl.org/eis/vocab/daq#Dimension is named 'DaqDimension'; http://purl.org/eis/vocab/daq#Metric is named 'DaqMetric'; http://purl.org/linked-data/cube#Observation is named 'CubeObservation'
- Class defined by an equivalence, kept as superclasses only, as \`classification\_rules\` are not supported by the importer yet (1 item): QualityAnnotation: oa:motivation value dqv:qualityAssessment
- Individual, which is not part of an enum (6 items): http://www.w3.org/ns/dqv#computedOn: cube:DimensionProperty; http://www.w3.org/ns/dqv#qualityAssessment: oa:Motivation; http://www.w3.org/ns/dqv#precision: dqv:Dimension; http://www.w3.org/ns/dqv#isMeasurementOf: cube:DimensionProperty; http://www.w3.org/ns/dqv#value: cube:MeasureProperty; and 1 more
- RDF that is not OWL (5 items): 6 triples with http://purl.org/dc/terms/contributor; 2 triples with http://purl.org/dc/terms/creator; 2 triples with http://www.w3.org/2000/01/rdf-schema#subPropertyOf; 2 triples with http://www.w3.org/2002/07/owl#inverseOf; 8 triples with http://xmlns.com/foaf/0.1/name

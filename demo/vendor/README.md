# Public standard files

These files are kept exactly as published, apart from `foaf/foaf.nt`, which is
the same triples as `foaf/index.rdf` written as N-Triples. The demo reads
`foaf.nt`; `check` reads `index.rdf` as it is too, with the same terms, rules,
unread rules and declarations (a test of `lake test` compares them). They are data, not code, and keep their own licenses, which are
not the MIT license of this repository. `scripts/vendor.sh` downloads them again
and checks `SHA256SUMS`.

| File | Standard | Version | Source | License |
|---|---|---|---|---|
| `schema.org/schemaorg-current-https.nt` | Schema.org | 30.1 | https://schema.org/version/30.1/schemaorg-current-https.nt | [CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0/), Schema.org |
| `foaf/index.rdf` | FOAF Vocabulary | 0.99 (2014-01-14) | https://xmlns.com/foaf/spec/index.rdf | [CC BY 1.0](https://creativecommons.org/licenses/by/1.0/), Dan Brickley and Libby Miller |
| `foaf/foaf.nt` | FOAF Vocabulary | 0.99 | converted from `foaf/index.rdf` with rdflib 7.6.0 (sorted, one triple per line) | [CC BY 1.0](https://creativecommons.org/licenses/by/1.0/), Dan Brickley and Libby Miller |
| `dcterms/dublin_core_terms.nt` | DCMI Metadata Terms | 2020-01-20 | https://www.dublincore.org/specifications/dublin-core/dcmi-terms/dublin_core_terms.nt | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), DCMI |

SHA-256 checksums are in `SHA256SUMS`.

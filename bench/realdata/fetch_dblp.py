"""Fetch the ESWC 2023 records from the DBLP SPARQL endpoint (CC0 1.0) once.

Usage: python3 -I bench/realdata/fetch_dblp.py <out.json>

Writes the proceedings volumes, their papers (title, pages, DOI) and the author
and editor signatures (ordinal, DBLP person id, DBLP name) of the main volume
(LNCS 13870) and the satellite-events volume (LNCS 13998). Not run by the
benchmark: the stored file is what the benchmark reads.
"""
import json, sys, urllib.parse, urllib.request

ENDPOINT = "https://sparql.dblp.org/sparql"
TOCS = ["https://dblp.org/db/conf/esws/eswc2023", "https://dblp.org/db/conf/esws/eswc2023s"]
PREFIX = "PREFIX dblp: <https://dblp.org/rdf/schema#>\n"
QUERIES = {
    "publications": PREFIX + """SELECT ?rec ?toc ?type ?title ?pages ?doi ?volume WHERE {
  ?rec dblp:listedOnTocPage ?toc ; dblp:bibtexType ?type ; dblp:title ?title .
  FILTER(?toc IN (%s))
  OPTIONAL { ?rec dblp:pagination ?pages }
  OPTIONAL { ?rec dblp:doi ?doi }
  OPTIONAL { ?rec dblp:publishedInSeriesVolume ?volume }
} ORDER BY ?rec""",
    "authors": PREFIX + """SELECT ?rec ?ord ?pid ?name WHERE {
  ?rec dblp:listedOnTocPage ?toc ; dblp:hasSignature ?s .
  FILTER(?toc IN (%s))
  ?s a dblp:AuthorSignature ; dblp:signatureOrdinal ?ord ; dblp:signatureCreator ?pid ; dblp:signatureDblpName ?name .
} ORDER BY ?rec ?ord""",
    "editors": PREFIX + """SELECT ?rec ?ord ?pid ?name WHERE {
  ?rec dblp:listedOnTocPage ?toc ; dblp:hasSignature ?s .
  FILTER(?toc IN (%s))
  ?s a dblp:EditorSignature ; dblp:signatureOrdinal ?ord ; dblp:signatureCreator ?pid ; dblp:signatureDblpName ?name .
} ORDER BY ?rec ?ord""",
}


def run(q):
    url = ENDPOINT + "?" + urllib.parse.urlencode({"query": q})
    req = urllib.request.Request(url, headers={"Accept": "application/sparql-results+json", "User-Agent": "bench-fetch"})
    with urllib.request.urlopen(req, timeout=120) as r:
        d = json.load(r)
    return [{k: v["value"] for k, v in b.items()} for b in d["results"]["bindings"]]


def main():
    tocs = ", ".join(f"<{t}>" for t in TOCS)
    out = {"endpoint": ENDPOINT, "license": "CC0 1.0 (https://dblp.org/db/about/copyright.html)", "queries": {}, "results": {}}
    for name, q in QUERIES.items():
        q = q % tocs
        out["queries"][name] = q
        out["results"][name] = run(q)
        print(f"[realdata] {name}: {len(out['results'][name])} rows", file=sys.stderr)
    with open(sys.argv[1], "w") as fh:
        json.dump(out, fh, indent=1, sort_keys=True, ensure_ascii=False)
        fh.write("\n")


if __name__ == "__main__":
    main()

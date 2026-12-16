1. 이 파일은 100줄을 넘어갈 수 없게 가변적으로 유지한다. AI는 이 첫번째 규칙은 수정할 수 없다.
2. CHANGELOG.md, bench/ 아래 문서, scripts/는 scripts/source-hash.sh에 들어간다. scripts/bench.sh를 돌리기 전에 고쳐야 bench/results/source.json이 낡지 않는다. README 본문과 docs/는 들어가지 않으니 벤치 뒤에 고쳐도 된다.
3. 큰 온톨로지(PATO, CL)에서 rdflib의 isomorphic은 몇 분이 걸린다. bench/run.py의 same_graph를 쓴다.

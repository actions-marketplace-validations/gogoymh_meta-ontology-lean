1. 이 파일은 100줄을 넘어갈 수 없게 가변적으로 유지한다. AI는 이 첫번째 규칙은 수정할 수 없다.
2. CHANGELOG.md, bench/ 아래 문서, scripts/는 scripts/source-hash.sh에 들어간다. scripts/bench.sh를 돌리기 전에 고쳐야 bench/results/source.json이 낡지 않는다. README 본문과 docs/는 들어가지 않으니 벤치 뒤에 고쳐도 된다.
3. 큰 온톨로지(PATO, CL)에서 rdflib의 isomorphic은 몇 분이 걸린다. bench/run.py의 same_graph를 쓴다.
4. bench/run.py의 to_ntriples는 파일마다 빈 노드를 _:b0부터 번호 매긴다. 두 파일을 이어 붙여 HermiT에 넣을 때는 빈 노드 이름에 온톨로지별 접두어를 붙여야 서로 섞이지 않는다.
5. 모든 코어를 쓰는 검사(anatomy)는 bench.sh 맨 끝에 홀로 돌린다. 다른 벤치, 돌연변이 시험과 겹치면 검사 시간이 4배쯤 늘고 bench.sh 전체가 600초에 닿는다.
6. 엔진의 판정을 바꾸지 않아야 하는 속도 작업은 bench/speed-baseline.json(판정 다이제스트)이나 bench/scale-baseline.json과 비교해 같음을 보인다.
7. README의 정리 개수(뱃지 포함)는 손으로 고치지 않는다. 정리를 더하거나 scripts/audit.sh의 목록을 바꾸면 python3 scripts/readme_counts.py를 돌린다. 감사 목록의 정리는 README "What Lean proves" 표에 한 줄씩 있어야 accept.sh가 통과한다. README 코드 블록의 # 주석은 소스 해시에 들어가지 않는다.
8. scripts/bench.sh의 fresh-clone 검사는 마지막 커밋을 클론해 demo/expected/report.json과 비교한다. 소스나 기준 보고서를 바꿨으면 먼저 커밋하고 bench.sh를 돌린다.
9. 다른 세션이 코어를 많이 쓰면 scripts/bench.sh의 시간(accept.sh 24번)이 600초를 넘어 OPEN이 되지만 판정은 같고 accept.sh는 통과한다. 시험에서 일의 양을 제한할 때는 벽시계 대신 IO.getNumHeartbeats(할당 수, 부하와 무관)를 쓴다.

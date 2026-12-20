1. 이 파일은 100줄을 넘어갈 수 없게 가변적으로 유지한다. AI는 이 첫번째 규칙은 수정할 수 없다.
2. CHANGELOG.md, bench/ 아래 문서, scripts/는 scripts/source-hash.sh에 들어간다. scripts/bench.sh를 돌리기 전에 고쳐야 bench/results/source.json이 낡지 않는다. README 본문과 docs/는 들어가지 않으니 벤치 뒤에 고쳐도 된다.
3. 큰 온톨로지(PATO, CL)에서 rdflib의 isomorphic은 몇 분이 걸린다. bench/run.py의 same_graph를 쓴다.
4. bench/run.py의 to_ntriples는 파일마다 빈 노드를 _:b0부터 번호 매긴다. 두 파일을 이어 붙여 HermiT에 넣을 때는 빈 노드 이름에 온톨로지별 접두어를 붙여야 서로 섞이지 않는다.
5. 모든 코어를 쓰는 검사(anatomy)는 bench.sh 맨 끝에 홀로 돌린다. 다른 벤치, 돌연변이 시험과 겹치면 검사 시간이 4배쯤 늘고 bench.sh 전체가 600초에 닿는다.
6. 엔진의 판정을 바꾸지 않아야 하는 속도 작업은 bench/speed-baseline.json(판정 다이제스트)이나 bench/scale-baseline.json과 비교해 같음을 보인다.
7. README의 정리 개수(뱃지 포함)는 손으로 고치지 않는다. 정리를 더하거나 scripts/audit.sh의 목록을 바꾸면 python3 scripts/readme_counts.py를 돌린다. 감사 목록의 정리는 README "What Lean proves" 표에 한 줄씩 있어야 accept.sh가 통과한다. README 코드 블록의 # 주석은 소스 해시에 들어가지 않는다.
8. scripts/bench.sh의 fresh-clone 검사는 마지막 커밋을 클론해 demo/expected/report.json과 비교한다. 소스나 기준 보고서를 바꿨으면 먼저 커밋하고 bench.sh를 돌린다.
9. 다른 세션이 코어를 많이 쓰면 scripts/bench.sh의 시간(accept.sh 24번)이 600초를 넘어 OPEN이 되지만 판정은 같고 accept.sh는 통과한다. 시험에서 일의 양을 제한할 때는 벽시계 대신 IO.getNumHeartbeats(할당 수, 부하와 무관)를 쓴다.
10. 이 기계는 다른 에이전트들과 같이 쓴다. 부하가 10에서 50까지 오르내려 같은 검사의 벽시계 시간이 2배 넘게 달라진다(바쁜 성능 코어 대신 효율 코어로 밀려서 CPU 초도 흔들린다). 속도 변경의 효과는 `/usr/bin/time -l`의 instructions retired로 비교한다.
11. 엔진의 병렬 경로(규칙 4,000개 이상, `parMinRules`)는 태스크마다 `KB.private` 사본을 쓴다. 한 KB를 태스크끼리 나누면 참조 카운트가 원자 연산이 되어 CPU가 4배 든다. 병렬로 바꾼 단계는 7개 온톨로지 합동 작업 폴더(`bench/joint-baseline.json`)에서 출력 파일이 바이트 단위로 같은지, `META_ONTOLOGY_THREADS=1`과 판정이 같은지 본다.
12. 실데이터(`bench/realdata`)를 새로 받을 때: dblp.org 페이지와 API는 봇 검사(Anubis)로 막히니 `https://sparql.dblp.org/sparql`을 쓴다(ESWC는 `conf/esws`). MiniMax는 `api.minimax.io`의 `MiniMax-M4`만 된다(M2, M2.5는 없어짐). 실제 개체가 많으면 iasted(someValuesFrom 133개)가 낀 쌍이 검사 시간의 9할을 쓴다.
13. ohi.dev 패키지는 `https://api.ohi.dev/files/packages/<owner>/<name>/<version>/`의 JSON이 파일 목록·SHA-256·라이선스를 준다. 페이지는 `Accept: text/markdown`으로 받으면 "Not imported into LinkML" 경고 목록이 나온다. 공개되는 경고는 OWL→LinkML 가져오기 것뿐이고 LinkML→OGS 생성 경고는 없다. 경고 사본은 bench/ohi/warnings/에 커밋해 두고, 벤치는 고정 버전만 받는다.
14. 커널은 반례 모델의 문자열을 글자 단위로 비교한다. 온톨로지 설명 같은 긴 다국어 리터럴이 든 반례 하나가 몇 분을 쓴다(`kernelWorkOk`는 통과). 변환 검사는 모델의 Lean 문자열 길이로 막는다(`maxModelText`).
15. W3C 원본을 HermiT에 넣을 때: `rdfs:Resource`는 데이터 타입으로 읽혀 실패하니 `owl:Thing`으로 바꾸고, `a owl:Class` 없이 쓴 빈 노드 `owl:unionOf`는 OWL API가 버리니 타입을 붙인다(우리 리더는 둘 다 그렇게 읽는다). 기존 reasoner_input은 다른 벤치 캐시 때문에 건드리지 않는다.
16. 두 파일을 한 Sig에 읽으면 같은 IRI의 항이 공유되어, 나중 리더의 `setTerm`이 앞 파일 항의 kind(data/prop)를 덮어쓴다. 원본 쪽 성질이 필요하면 원본 파일의 선언에서 다시 읽는다.
17. `/usr/bin/time -l`은 그 프로세스만 센다. 커널 단계의 lake와 lean은 손자 프로세스라 빠지니, bench/incremental_bench.py처럼 PATH에 lake 래퍼를 두고 같이 센다.
18. MetaOntology/ 아래에 모듈을 새로 만들면 MetaOntology/EngineId.lean의 import와 engineSources에도 넣는다. 엔진 해시가 그 목록으로 정해지고, 빠진 파일은 lake test의 incremental_matches_full이 잡는다.
19. 용어 id는 읽는 순서(온톨로지 폴더 알파벳순)로 붙는다. 앞쪽 온톨로지에 용어가 하나 늘면 뒤쪽 온톨로지의 증명 문장과 캐시 키가 모두 바뀌어 --incremental이 재사용할 것이 없다. 실행 전체 재사용은 폴더 경로와 기준 실행의 prior(모든 매핑 행, 그중 'same' 표시)까지 같아야 맞는다.
20. `--baseline` 재검사는 기준 실행이 'same'으로 둔 매핑을 다른 선택지가 있는 동안 약화하지 않는다(MOL-161). 그 전에는 약화된 매핑만 prior에 들어가 'same' 매핑과 자리를 맞바꿔 합동 폴더에서 매번 88~145건이 뒤집혔다. 지금은 합동 폴더 주석만 바꾼 재검사가 바뀐 판정 0건, 실행 전체 재사용(57초 → 0.3초, 명령어 0.0009)이다. 증분 벤치의 `rule_free`는 기준 사슬이 수렴했을 때(`prior_settled`)만 참이다. 수렴 여부는 합동 폴더(실행당 약 1분) 전에 `bench/data/work/oaei-*` 쌍 폴더에서 `--no-kernel` 연속 실행으로 먼저 본다.
21. 매핑 지도(bench/atlas.py)는 머지 검사에 넣지 않는다. 잰 시간(--no-kernel): 작은 묶음 7개(3~23개 온톨로지)는 각 0.1~0.6 s, 합 1.6 s. 커널을 켜면 w3c-data-catalog 하나가 1189 s를 쓰고 커널 단계가 실패했다("lean failed", 최대 16.3 GB). obo-behaviour-disease(8개, 4.5 MB)는 --no-kernel로 2785 s(CPU 8122 s, 16태스크) 돌고도 끝나지 않아 멈췄다(병합 단계). 큰 묶음은 배경에서 돌리고 publish로 결과만 올린다.
22. RDF 리더는 파일의 주 네임스페이스(mainNs) 항에 대한 규칙만 읽는다. 다른 어휘 항을 주어로 쓴 트리플은 버려진다. 그래서 패치는 규칙의 주어를 정의한 파일에만 쓰고, 읽어 보기 문맥에는 그 파일 자기 항을 선언해 넣는다(Patch.Target.home). 이 문맥이 없으면 http/https 정렬 때문에 주 네임스페이스가 뒤바뀐다.
23. semdiff·roundtrip처럼 규칙 수천 개를 비교할 때는 글자 그대로 같은 규칙은 판정을 건너뛰고 다른 규칙만 judge에 넣는다. 데모 roundtrip이 전부 판정하면 8분 반, 건너뛰면 3.5초였다.
24. Python에서 `open(f, "w").write(g(open(f).read()))`는 쓰기용 open이 먼저 실행되어 파일을 비운다. 읽기를 먼저 끝내고 쓴다(README가 한 번 지워졌다).
25. 외부 레포를 참고할 때는 코드, 정의, 정리 문장, 파일 구조를 가져오거나 의존성으로 넣지 않고 아이디어만 참고해 Lean으로 직접 구현하며, 무엇을 참고했고 무엇을 새로 만들었는지 결과 보고에만 적는다. 참고만 한 레포의 이름·링크·감사 문구는 README, CHANGELOG, docs, 코드 주석, GitHub 글에 쓰지 않는다(2026-12-18 사용자 정정). 지원하는 입력 형식, 의존성, 검증 데이터의 출처는 남기고, 라이선스상 필요한 표기는 고지 파일(LICENSE, NOTICE)에만 둔다.
26. README 제목 아래 슬로건과 GitHub 저장소 소개(About)는 같아야 한다. 슬로건을 바꾸면 둘을 함께 바꾸고 `python3 scripts/repo_about.py --check`로 확인한다(2026-12-17 슬로건: "Connect ontologies across communities, with Lean as a judge").
27. Ontology Trilogy 세 레포(ontology-anything I, meta-ontology-lean II, auto-ontology-mcp III)의 인용 정보(README Citation 섹션, CITATION.cff)는 같은 형식(BibTeX 키 `<레포이름>2026`, `이름: 태그라인` 제목, chapter 한 줄)으로 맞추고, 저자는 CITATION.cff에 적힌 영어 이름 한 명만 쓰며 한글 이름·아이디·회사명은 저자로 쓰지 않는다(2026-12-18 사용자 정정).
28. Ontology Anything는 그 체크아웃에 쓰지 않는다: `CARGO_TARGET_DIR`를 scratch에 두고 `cargo build --release --bin ontology-anything`(부하 40에서 약 10분). `--loss-report`는 stderr에 JSON 한 줄을 쓰는데 `neo4j_csv`는 뒤에 안내 문장을 더 쓰니 `bench/oa_loss.py`처럼 JSON 줄만 고른다.
29. RDF 리더는 그 파일이 선언한 클래스의 `rdf:type`만 isA로 읽는다. `schema:Person`처럼 동치로만 나오는 클래스의 타입은 버려지니, 출력의 사실을 볼 때는 타입 트리플을 직접 읽는다(`OaLoss.lean`).
30. 보고서 문구(report.md)를 바꾸면 README의 예시 보고서(```text 블록)도 같이 고친다. 이 블록은 소스 해시에 들어가니 bench.sh 전에 고친다(2026-12-18에 벤치를 한 번 더 돌렸다).
31. 확장 규칙에서 판정기가 못 증명한 것을 '필요한 규칙'으로 보지 않는다. 항목의 규칙은 `confirmMinimal`(`sharpen`)이 규칙마다 반례 모델로 정한다(`minimal_of_witnesses`). 예전 방식의 잘못을 보이는 사례는 무작위 규칙 묶음 탐색으로 찾았고, Turtle로 쓸 수 있는 묶음에서는 20분 탐색 6번에 1건뿐이었다.
32. RDF의 개체 IRI는 규칙으로 바꾸면 iriKey가 http와 https, #과 /를 합친다. query에서 관측한 키를 비교할 때는 Onto.observedRdf의 원래 IRI를 쓴다. 속성 그래프의 FactRec.value는 비교용으로 공백을 잘라 두므로 리터럴은 Onto.graphAttrs에서 읽는다.

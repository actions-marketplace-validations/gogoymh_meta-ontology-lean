# One Ontology Anything run, for `meta-ontology oa-loss`

- `input/`: the input (this repository's, MIT): a schema with every feature Ontology
  Anything's `loss_report` counts, a short text and an offline plugin that returns its facts.
- `run/`: what [Ontology Anything](https://github.com/gogoymh/ontology-anything) commit
  `54bdeea620960f87225f2f333e4e6a81e3d9fc94` wrote for it in four formats, unmodified, with
  the `loss_report` each format printed (`run/loss_report/`) and the commands (`run/SOURCE.json`).

Ontology Anything, Copyright its authors, is licensed under the Apache License, Version 2.0
([`contracts/LICENSE-APACHE-2.0`](../../contracts/LICENSE-APACHE-2.0)).

```sh
sh scripts/check-oa-loss.sh                                          # the stored verdicts
python3 bench/oa_loss.py make --oa <binary> --out bench/oa-loss/run --commit <sha>
python3 bench/oa_loss.py repro --oa <binary>                         # out/oa-loss-report/
```

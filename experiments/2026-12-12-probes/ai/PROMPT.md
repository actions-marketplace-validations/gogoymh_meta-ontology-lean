# Prompt given to the AI matcher

One run per pair. `<A>` and `<B>` are the two summary files written by `summarize.py`, and `<out>` is the JSON file in this folder.

```text
You are acting as an automatic ontology matcher in a small experiment. Two ontologies describe the same domain (organising academic conferences). They were written by different groups.

Read exactly these two files and nothing else (do not search the web, do not read other files in that folder or its parent folders, do not look for any reference alignment):
- <A>  (ontology A)
- <B>  (ontology B)

Each file lists classes (name; parents; optional comment) and properties (name; domain -> range).

Task: list the pairs of CLASSES (one from A, one from B) that you judge to mean the same thing (equivalent classes). Use the names, the parents and how the properties use each class. Do not match properties. Only list a pair when you believe the two classes are equivalent, not merely related or broader/narrower. Names can mislead: the same name may mean different things, and different names may mean the same thing.

Write the result as JSON to <out> in this exact shape:
[{"a": "<class name in A>", "b": "<class name in B>", "confidence": <0..1>}]
Use the class names exactly as written in the files. Then reply with only the number of pairs you wrote.
```

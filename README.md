\# SDG Weil Nilideal Faithfulness — Lean Formalisation



Dieses Repository enthält eine formale Lean‑Formalisierung der Aussage:



> Die Multiplikationsabbildung \\(\\mu : A \\to \\operatorname{End}\_A(N)\\) ist injektiv genau dann, wenn \\(\\operatorname{Ann}\_A(N)=0\\).



Enthaltene Artefakte:

\- `defs.lean`: Definitionen `ann` und `faithful\_nilideal`.

\- `mu\_and\_faithful.lean`: `mu\_map`, Kernaussage `mu\_injective\_iff\_ann\_zero`.

\- `weil\_examples\_full.lean`: Konstruktion von `W\_k = A\[X]/(X^{k+1})`, Basis und Gradlemma.

\- `ann\_N\_eq\_ann\_A.lean`: `ann\_submodule` und `ann\_N\_eq\_ann\_A` (k ≤ 3).

\- `examples\_t2.lean`: Gegenbeispiel (Nullteiler).

\- `kl\_uniqueness\_patch.lean`: Beispiel‑Lemma, das `faithful\_nilideal` verlangt.

\- `ci\_regressions.lean`: kleine CI‑Tests.



\## Build / Test



Voraussetzungen: Lean + mathlib (oder Lake). Beispiel mit `lean --make`:



```bash

\# im Projektstamm

lean --make

\# oder mit lake

lake build




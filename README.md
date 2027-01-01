# Suture

Suture prüft C++26-Verträge statisch mit GCC 16 und Z3. Ein GCC-Plugin liest die
C++-Syntaxbäume vor der Umwandlung in GENERIC. Der Treiber ruft GCC mit
`-fsyntax-only` und `-fcontract-evaluation-semantic=ignore` auf. Die Anwendung
braucht weder zusätzliche Annotationen noch eine Laufzeitbibliothek von Suture.

## Bauen und prüfen

Vorausgesetzt werden CMake ab 3.20, GCC 16 mit passenden Plugin-Headern,
GMP-Header und Z3 mit C++-Headern und Bibliothek. Der Build erzeugt einen
Shell-Treiber, der denselben Compiler wie das Plugin verwendet.

```sh
cmake -S . -B build -DCMAKE_CXX_COMPILER=g++-16
cmake --build build --target check
./build/suture examples/checked.cpp
```

Das Target `check` baut das Plugin und führt die Tests aus. Das Target
`verify` prüft nur das gültige Beispiel mit `-Werror`. Eigene Dateien,
Include-Pfade und Präprozessor-Definitionen gehen direkt an `./build/suture`.

## Gegenbeispiele

```sh
./build/suture examples/violation.cpp
./build/suture examples/postcondition.cpp
```

Beide Befehle sollen fehlschlagen. Im ersten Beispiel erkennt Suture, dass
der erste Aufruf durch `if (x >= 0)` geschützt ist. Auf dem verbleibenden Pfad
gilt `x < 0`. Auch der konstante Aufruf in `main` verletzt den Vertrag.

```text
examples/violation.cpp:11:19: error: precondition violation
   11 |     auto result = twice(-1);
      |                   ^~~~~~~~~
examples/violation.cpp:2:5: note: required: x >= 0
examples/violation.cpp:11:19: note: actual: x = -1
```

Im zweiten Beispiel liefert `x + 1` für `x = 0` den Wert 1, während die
Nachbedingung 0 verlangt. Das gültige Beispiel begrenzt `x` auf
`INT_MAX / 2`, damit auch die Verdopplung selbst definiert bleibt.

## Was ein Ergebnis bedeutet

- Suture nimmt beim Funktionseintritt die Vorbedingungen an und prüft beim
  Rücksprung die Nachbedingungen. Bei direkten Aufrufen prüft es die
  Vorbedingungen und nimmt die deklarierten Nachbedingungen an. Ohne passende
  Nachbedingung kann der Rückgabewert jeden Wert seines Typs annehmen. Ein
  Gegenbeispiel kann daher auch auf einen zu schwachen Vertrag hinweisen.
- Z3 prüft Pfade durch `if`, frühe Rückgaben, `?:`, `&&` und `||`. Suture
  unterstützt lokale Ganzzahlen und boolesche Werte bis 64 Bit, Zuweisungen,
  Vergleiche, `+`, `-`, `*`, `/`, `%` und `contract_assert`. Bitvektoren
  bilden die Typbreite und den Überlauf vorzeichenloser Zahlen ab.
- Vertragsverletzungen, vorzeichenbehafteter Überlauf und Division durch null
  sind Compilerfehler. Nach einer Verletzung prüft Suture nur die Pfade weiter,
  auf denen die bisher geprüften Bedingungen gelten.
- Schleifen, direkte Rekursion, Zeiger, Heap-Zugriffe und weitere unbekannte
  Ausdrücke führen zu einer Warnung mit `unverified`. Die Analyse des betroffenen
  Pfads endet dort. Auch eine ergebnislose Z3-Abfrage (Zeitlimit 2 Sekunden)
  erzeugt eine Warnung. Mit `./build/suture -Werror DATEI.cpp` brechen auch
  Warnungen die Prüfung ab.
- Der Prototyp analysiert die von GCC bereitgestellten Funktionskörper außerhalb
  von Systemheadern. Bereits von GCC weggefaltete Aufrufe, etwa in konstanten
  globalen Initialisierungen, können fehlen. Suture prüft keine Terminierung
  und löst keine Aufrufzyklen über mehrere Funktionen auf.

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
`verify` prüft die beiden gültigen Beispiele mit `-Werror`. Eigene Dateien,
Include-Pfade und Präprozessor-Definitionen gehen direkt an `./build/suture`.

## Optionale Beweishilfen

Suture prüft einfache Zählschleifen und direkte Rekursion auch ohne zusätzliche
Annotationen. Beispiele dafür stehen in [tests/valid.cpp](tests/valid.cpp).
Wenn der Zusammenhang zwischen Variablen fehlt, kannst du ihn mit
[`<suture/proof.hpp>`](include/suture/proof.hpp) angeben.

```cpp
#include <suture/proof.hpp>

int count_to(const int n)
    pre (n >= 0)
    post (result: result == n)
{
    int i = 0;
    while (i < n) {
        SUTURE_INVARIANT(i >= 0);
        SUTURE_INVARIANT(i <= n);
        SUTURE_DECREASES(n - i);
        ++i;
    }
    return i;
}
```

Schreibe die Schleifenhinweise ganz an den Anfang des Schleifenkörpers.
Suture prüft jede Invariante beim Eintritt (auch bei null Durchläufen) und
nach einem beliebigen Durchlauf einschließlich des Updates einer
`for`-Schleife. Am Ausgang gelten die Invarianten und die negierte
Schleifenbedingung. Das Terminierungsmaß muss nichtnegativ bleiben und
bei jedem Schritt strikt abnehmen.

| Syntax | Verwendung |
| --- | --- |
| `SUTURE_INVARIANT(expr)` | Behauptung am Schleifenkopf |
| `SUTURE_DECREASES(expr)` | Terminierungsmaß der Schleife oder als erste Anweisung einer direkt rekursiven Funktion |
| `SUTURE_ASSERT(expr)` | Statische Beweispflicht an dieser Stelle |
| `SUTURE_GHOST(name, expr)` | Unveränderliche Kopie eines Werts an dieser Stelle, nur für Beweise |
| `proof::old(expr)` | Ausdruck über Parametern beim Funktionseintritt, in Beweisausdrücken und Nachbedingungen |
| `SUTURE_SPEC` | Markiert eine reine `constexpr`-Funktion mit einem einzelnen Rückgabeausdruck |
| `SUTURE_PROOF(...)` | Umschließt ganze Beweisdeklarationen oder Anweisungen, etwa ein `[[proof::lemma]]` und seine Aufrufe |

[examples/proof.cpp](examples/proof.cpp) zeigt die Kombination mit einem
Kontostand, einer Spezifikationsfunktion und einem Lemma. Ein Lemma ist
eine `void`-Funktion mit Vertrag. Suture prüft seinen Körper vor der ersten
Verwendung. Am Aufruf müssen die Vorbedingungen gelten. Danach darf Suture
die Nachbedingungen verwenden. Spezifikationsfunktionen und Lemmata müssen
vor ihrer Verwendung im selben Übersetzungsmodul definiert sein.

### Normaler Build

```sh
./build/suture -Werror examples/proof.cpp
g++-16 -Iinclude -std=c++26 -fcontracts -fcontract-evaluation-semantic=ignore \
  -c examples/proof.cpp -o build/proof.o
```

Nur der Prüftreiber setzt `SUTURE_VERIFY`. Im normalen Build entfernt der
Präprozessor die Beweisanweisungen samt Argumenten und Ghost-Initialisierern.
Die Funktion hinter `SUTURE_SPEC` bleibt als gewöhnliche `constexpr`-Funktion
verfügbar. Für native C++-Verträge entscheidet die GCC-Auswertungssemantik,
ob sie zur Laufzeit ausgeführt werden. Der Test `no-overhead` vergleicht die
Objektdateien eines Beispiels mit und ohne Beweishilfen bei `-O0` und `-O2`.

Die direkte Syntax wie `proof::invariant(i >= 0);` oder
`[[proof::ghost]] const auto start = i;` gehört in `SUTURE_PROOF(...)`.
Ein Attribut allein entfernt keine Initialisierung. Verwende den Block nur
für Beweiscode, da sein kompletter Inhalt im normalen Build entfällt.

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
- Bei `while` und `for` mit einem einfachen Vergleich (`i < n` oder `i > n`)
  kann Suture Grenzen und lineare Beziehungen zwischen Zählern mit konstanten
  Schritten ableiten. Es prüft, dass die Beziehungen erhalten bleiben. Bei
  direkter Rekursion verwendet es den Funktionsvertrag und prüft ohne explizites
  Maß die Abnahme des ersten ganzzahligen Parameters im nichtnegativen Bereich.
- Suture unterstützt eine Ganzzahlreferenz pro Funktion und eigenständige
  Aufrufe mit einem solchen Argument. `do-while`, `break`, `continue`, mehrere
  potenziell überlappende Referenzen, Zeiger und Heap-Zugriffe liegen außerhalb
  des unterstützten Bereichs.
- Unbekannte Ausdrücke und fehlende Schleifen- oder Terminierungsbeweise
  erzeugen eine Warnung mit `unverified`. Die Analyse des betroffenen
  Pfads endet dort. Auch eine ergebnislose Z3-Abfrage (Zeitlimit 2 Sekunden)
  erzeugt eine Warnung. Mit `./build/suture -Werror DATEI.cpp` brechen auch
  Warnungen die Prüfung ab.
- Der Prototyp analysiert die von GCC bereitgestellten Funktionskörper außerhalb
  von Systemheadern. Bereits von GCC weggefaltete Aufrufe, etwa in konstanten
  globalen Initialisierungen, können fehlen. Gegenseitige Rekursion und die
  verfügbare Stackgröße werden nicht geprüft.

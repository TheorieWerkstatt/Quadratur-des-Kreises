Diese Arbeit befasst sich mit dem klassischen geometrischen Problem der Quadratur des Kreises. Ziel der Untersuchung ist die Herleitung einer Näherungsformel zur Bestimmung des Flächeninhalts eines Kreises, die unmittelbar auf der Flächenberechnung eines Quadrats aufbaut. Die entwickelte Approximation erreicht dabei eine außerordentlich hohe Präzision: Selbst bei einer Skalierung auf die Dimensionen des beobachtbaren Universums liegt die resultierende Abweichung in einer Größenordnung unterhalb der Planck-Länge.

## Formale Verifikation (Lean 4)

Die Datei [`QuadraturDesKreises.lean`](QuadraturDesKreises.lean) enthält die vollständige formale Verifikation der zugrunde liegenden Sätze mithilfe von **Lean 4** und **Mathlib**, darunter:

* **Symbolische Kreisgeometrie:** Herleitung der Kreisfläche über die Quadratfläche ($A = d^2 \cdot \frac{25\pi}{100}$) sowie die Potenzreihendarstellung.
* **Kettenbruch- & Fehleranalyse:** Formale Beweise der oberen Fehlerschranken sowie der Sicherheitskorridore für 761 und 10.000 Nachkommastellen.
* **Exakte Spiralkonstruktionen:** Beweis der Quadratur des Kreises über die Archimedische Spirale (inklusive Euklidischem Höhensatz) sowie der Würfelverdopplung über die logarithmische Spirale.


## Lizenz

Copyright (c) 2026 [Ihr Name]

Dieses Werk ist lizenziert unter einer [Creative Commons Namensnennung - Nicht-kommerziell 4.0 International Lizenz (CC BY-NC 4.0)](https://creativecommons.org).

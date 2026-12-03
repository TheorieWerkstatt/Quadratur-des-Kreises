"""
Numerische Verifikation: Quadratur des Kreises (Prozent-Approximation)
Ergänzendes Skript zum formalen Lean-4-Beweis (QuadraturDesKreises.lean).

Autor:   Arton Duraku (ORCID: 0009-0005-8245-2848)
Lizenz:  CC BY-NC 4.0 (https://creativecommons.org)
Copyright (c) 2026 Arton Duraku

Prüft die Flächenformel A = d^2 * (prozent_761 / 100) auf der Skala des
beobachtbaren Universums und vergleicht die Abweichung mit der Planck-Länge.
"""

"""
Numerische Verifikation: Quadratur des Kreises (Prozent-Approximation)
Ergänzendes Skript zum formalen Lean-4-Beweis (QuadraturDesKreises.lean).

Prüft die Flächenformel A = d^2 * (prozent_761 / 100) auf der Skala des
beobachtbaren Universums und vergleicht die Abweichung mit der Planck-Länge.
"""

from decimal import Decimal, getcontext, ROUND_HALF_UP

# 850 Stellen Präzision für exakte Berechnung der 761-stelligen Rundung
getcontext().prec = 850

# Referenzwert für 25 * Pi (800 Nachkommastellen)
PROZENT_EXAKT = Decimal(
    "78."
    "53981633974483096156608458198757210492923498437764"
    "55243736148076954101571552249657008706335529266995"
    "53702162832057666177346115238764555793133985203212"
    "02793625710256754846302763899111557372387325954911"
    "07202743916483361532118912058446695791317800477286"
    "41214173086508715261358166205334840181506228531843"
    "11467516515788970437203802302407073135229288410919"
    "73147590002832632637205116630346036737985377902358"
    "26431759143989798827304652934548315294827627963701"
    "86155949906873918379714381812228069845457529872824"
    "58418340610164160771505348736598806184297675544965"
    "23592569263480429407329418809616870461691735128300"
    "01420317863158902069464428356894474022934092946803"
    "67110225306238357536637396342762698069922314730885"
    "50498902803225549021600860453995340744369282749012"
    "96768028374999995932445124877649329332040240796487"
)

# Auf 761 Nachkommastellen gerundeter Prozentwert (endet auf ...8028375)
PROZENT_761 = PROZENT_EXAKT.quantize(Decimal("1e-761"), rounding=ROUND_HALF_UP)

# Physikalische Konstanten
DURCHMESSER_UNIVERSUM_M = Decimal("8.8e26")   # Durchmesser des beobachtbaren Universums (~93 Mrd. Lj)
PLANCK_LAENGE_M = Decimal("1.616255e-35")     # Planck-Länge in Metern


def flaeche_naeherung(d: Decimal) -> Decimal:
    """Berechnet die Kreisfläche über die Quadratfläche d^2 und den 761-stelligen Prozentwert."""
    return (d ** 2) * (PROZENT_761 / Decimal("100"))


def flaeche_exakt(d: Decimal) -> Decimal:
    """Referenz-Flächeninhalt (A = d^2 * (25 * pi / 100))."""
    return (d ** 2) * (PROZENT_EXAKT / Decimal("100"))


def verifiziere():
    a_approx = flaeche_naeherung(DURCHMESSER_UNIVERSUM_M)
    a_exact = flaeche_exakt(DURCHMESSER_UNIVERSUM_M)

    # Absoluter Flächenfehler (Delta A in m^2)
    flaechen_abweichung = abs(a_exact - a_approx)

    # Seitenlängen der flächengleichen Quadrate (a = sqrt(A)) und deren Differenz (Delta a in m)
    seite_approx = a_approx.sqrt()
    seite_exact = a_exact.sqrt()
    seiten_abweichung_m = abs(seite_exact - seite_approx)

    # Prüfung des Lean-4-Sicherheitskorridors (P = 10^767)
    p_faktor = Decimal("1e767")
    lean_schranke = (DURCHMESSER_UNIVERSUM_M ** 2) * (Decimal("4.07") / (Decimal("100") * p_faktor))

    # Verhältnis zur Planck-Länge
    verhaeltnis_planck = seiten_abweichung_m / PLANCK_LAENGE_M

    print("=== NUMERISCHE VERIFIKATION: QUADRATUR DES KREISES ===")
    print(f"Prozentwert (761 Stellen):      78.539816...{str(PROZENT_761)[-15:]} %")
    print(f"Durchmesser Universum (d):      {DURCHMESSER_UNIVERSUM_M:.2e} m")
    print(f"Flächenabweichung (Delta A):    {flaechen_abweichung:.10e} m²")
    print(f"Lean-4 Fehlerschranke:          {lean_schranke:.10e} m²")
    print(f"Seitenabweichung Quadrat (Δa):  {seiten_abweichung_m:.10e} m")
    print(f"Planck-Länge zum Vergleich:     {PLANCK_LAENGE_M:.10e} m")
    print("-" * 55)
    print(f"Abweichung in Planck-Längen:    {verhaeltnis_planck:.10e} l_P")

    assert flaechen_abweichung < lean_schranke, "Lean-4-Schranke überschritten!"
    assert seiten_abweichung_m < PLANCK_LAENGE_M, "Abweichung größer als Planck-Länge!"
    print("BESTÄTIGT: Lean-4-Korridor eingehalten & Abweichung weit unterhalb der Planck-Länge!")


if __name__ == "__main__":
    verifiziere()

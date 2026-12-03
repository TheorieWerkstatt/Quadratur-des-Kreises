/-
Formale Verifikation: Quadratur des Kreises
Maschinengestützter mathematischer Beweis in Lean 4 (Mathlib).

Autor:   Arton Duraku (ORCID: 0009-0005-8245-2848)
Lizenz:  CC BY-NC 4.0 (https://creativecommons.org)
Copyright (c) 2026 Arton Duraku
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Real

-- TEIL A: Symbolisch exakte Kreisgeometrie & Prozentdarstellung (Stufe 3)

-- 1. Symbolisch exakte Kreisfläche für d = 10
theorem circle_area_symbolic_d10 :
    let d : ℝ := 10
    let A : ℝ := Real.pi / 4 * d ^ 2
    A = 25 * Real.pi := by
  intro d A
  dsimp [A, d]
  ring

-- 2. Relativer Fehler ist exakt 0 (mit aktivem Nachweis für d ≠ 0)
theorem circle_area_zero_relative_error (d : ℝ) (hd : d ≠ 0) :
    let true_area : ℝ := Real.pi / 4 * d ^ 2
    let symbolic_area : ℝ := Real.pi * (d / 2) ^ 2

    |true_area - symbolic_area| / |true_area| = 0 := by
  intro true_area symbolic_area
  have h_area_ne_zero : |true_area| ≠ 0 := by
    dsimp [true_area]
    simp [Real.pi_ne_zero, hd]
  have h_eq : true_area = symbolic_area := by
    dsimp [true_area, symbolic_area]
    ring
  rw [h_eq, sub_self, abs_zero, zero_div]

-- 3. Symbolisch exakte Potenzreihen-Darstellung für sin(x)
theorem sin_power_series_exact (x : ℝ) :
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) (Real.sin x) :=
  Real.hasSum_sin x

-- 4. Synthese: Symbolische Prozentzahl (25 * π %) & Sinus-Reihe (HasSum)
theorem circle_area_percentage_via_sin_series (d : ℝ) :
    let exact_percent : ℝ := 25 * Real.pi
    HasSum
      (fun n : ℕ => exact_percent * ((-1) ^ n * (Real.pi / 2) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)))
      exact_percent ∧
    d ^ 2 * (exact_percent / 100) = Real.pi * (d / 2) ^ 2 := by
  intro exact_percent
  constructor
  · have h_sin_series := sin_power_series_exact (Real.pi / 2)
    rw [Real.sin_pi_div_two] at h_sin_series
    simpa [mul_one] using h_sin_series.mul_left exact_percent
  · dsimp [exact_percent]
    ring

-- TEIL B: Kettenbruch-Fehlerabschätzung

-- 5. Verschärfte obere Fehlerschranke der Kettenbruch-Theorie
theorem kettenbruch_schranke_korrektur
    (a_n q_prev q_prev2 : ℝ)
    (ha : 0 < a_n) (hq1 : 0 < q_prev) (hq2 : 0 < q_prev2) :
    1 / (a_n * q_prev ^ 2 + q_prev * q_prev2) < 1 / (a_n * q_prev ^ 2) := by
  have h_prod : 0 < q_prev * q_prev2 := mul_pos hq1 hq2
  have h_denom1 : 0 < a_n * q_prev ^ 2 := mul_pos ha (sq_pos_of_pos hq1)
  have h_denom2 : 0 < a_n * q_prev ^ 2 + q_prev * q_prev2 := by linarith
  exact one_div_lt_one_div_of_lt h_denom1 (by linarith)

-- 6. Sprung-Garantie bei großen Teilnennern (wie a_26 = 60)
theorem sprung_garantie_kettenbruch
    (x p_prev q_prev q_prev2 a_n : ℝ)
    (ha : 60 ≤ a_n) (hq1 : 0 < q_prev) (hq2 : 0 < q_prev2)
    (h_ober : abs (x - p_prev / q_prev) < 1 / (a_n * q_prev ^ 2 + q_prev * q_prev2)) :
    abs (x - p_prev / q_prev) < 1 / (60 * q_prev ^ 2) := by
  have h_korr := kettenbruch_schranke_korrektur a_n q_prev q_prev2 (by linarith) hq1 hq2
  have h_60 : 1 / (a_n * q_prev ^ 2) ≤ 1 / (60 * q_prev ^ 2) := by
    have hq_sq : 0 < q_prev ^ 2 := sq_pos_of_pos hq1
    have h_60_pos : 0 < 60 * q_prev ^ 2 := by linarith
    exact one_div_le_one_div_of_le h_60_pos (mul_le_mul_of_nonneg_right ha (le_of_lt hq_sq))
  exact lt_of_lt_of_le (lt_trans h_ober h_korr) h_60

-- TEIL C: Hochpräzisions-Sicherheitskorridor (761-stellige Rundung)

-- 7. Sicherheitskorridor für die 761-stellige Rundung
theorem sicherheitskorridor_761_stellen (prozent_761_stellen d P : ℝ)
    (hd : d ≠ 0) (hP : 0 < P)
    (h_unten : prozent_761_stellen - 4.07 / P < 25 * Real.pi)
    (h_oben  : 25 * Real.pi < prozent_761_stellen) :
    let approx_area : ℝ := d ^ 2 * (prozent_761_stellen / 100)
    let true_area   : ℝ := Real.pi * (d / 2) ^ 2

    |true_area - approx_area| < d ^ 2 * (4.07 / (100 * P)) := by
  intro approx_area true_area
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have h_diff : true_area - approx_area = d ^ 2 * ((25 * Real.pi - prozent_761_stellen) / 100) := by
    dsimp [true_area, approx_area]
    ring
  rw [h_diff, abs_mul, abs_of_pos hd2]
  have h_kern : abs ((25 * Real.pi - prozent_761_stellen) / 100) < 4.07 / (100 * P) := by
    rw [abs_lt]
    constructor
    · have h1 : -(4.07 / P) < 25 * Real.pi - prozent_761_stellen := by linarith
      calc -(4.07 / (100 * P))
        _ = (-(4.07 / P)) / 100 := by ring
        _ < (25 * Real.pi - prozent_761_stellen) / 100 := div_lt_div_of_pos_right h1 (by norm_num)
    · have h2 : 25 * Real.pi - prozent_761_stellen < 0 := by linarith
      have h3 : (25 * Real.pi - prozent_761_stellen) / 100 < 0 := div_neg_of_neg_of_pos h2 (by norm_num)
      have h4 : 0 < 4.07 / (100 * P) := by positivity
      linarith
  exact mul_lt_mul_of_pos_left h_kern hd2

-- TEIL D: Ultrapräzisions-Sicherheitskorridor (10.000 Nachkommastellen)

-- 8. Sicherheitskorridor für 10.000 exakte Nachkommastellen
theorem sicherheitskorridor_10000_stellen (prozent_10k d P_10k : ℝ)
    (hd : d ≠ 0) (hP : 0 < P_10k)
    (h_unten : prozent_10k ≤ 25 * Real.pi)
    (h_oben  : 25 * Real.pi < prozent_10k + 1 / P_10k) :
    let approx_area : ℝ := d ^ 2 * (prozent_10k / 100)
    let true_area   : ℝ := Real.pi * (d / 2) ^ 2

    |true_area - approx_area| < d ^ 2 * (1 / (100 * P_10k)) := by
  intro approx_area true_area
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have h_diff : true_area - approx_area = d ^ 2 * ((25 * Real.pi - prozent_10k) / 100) := by
    dsimp [true_area, approx_area]
    ring
  rw [h_diff, abs_mul, abs_of_pos hd2]
  have h_kern : abs ((25 * Real.pi - prozent_10k) / 100) < 1 / (100 * P_10k) := by
    rw [abs_lt]
    constructor
    · have h1 : 0 ≤ (25 * Real.pi - prozent_10k) / 100 := by
        have h_nonneg : 0 ≤ 25 * Real.pi - prozent_10k := by linarith
        exact div_nonneg h_nonneg (by norm_num)
      have h2 : 0 < 1 / (100 * P_10k) := by positivity
      linarith
    · have h3 : 25 * Real.pi - prozent_10k < 1 / P_10k := by linarith
      calc (25 * Real.pi - prozent_10k) / 100
        _ < (1 / P_10k) / 100 := div_lt_div_of_pos_right h3 (by norm_num)
        _ = 1 / (100 * P_10k) := by ring
  exact mul_lt_mul_of_pos_left h_kern hd2

-- TEIL E: Exakte geometrische Konstruktionen mit Spiralen

-- 9. Quadratur des Kreises mit der Archimedischen Spirale
theorem archimedische_spirale_quadratur (a : ℝ) :
    let r_spirale : ℝ → ℝ := fun φ => a * φ
    let volle_umdrehung : ℝ := 2 * Real.pi
    let abgegriffene_strecke : ℝ := r_spirale volle_umdrehung
    (abgegriffene_strecke / 2) * a = Real.pi * a ^ 2 := by
  intro r_spirale volle_umdrehung abgegriffene_strecke
  dsimp [abgegriffene_strecke, r_spirale, volle_umdrehung]
  ring

-- 10. Würfelverdopplung mit der logarithmischen Spirale
theorem logarithmische_spirale_wuerfelverdopplung :
    let r_log : ℝ → ℝ := fun φ => (2 : ℝ) ^ (φ / (2 * Real.pi))
    let drittel_kreis : ℝ := (2 * Real.pi) / 3
    let kantenlaenge : ℝ := r_log drittel_kreis
    kantenlaenge ^ 3 = 2 := by
  intro r_log drittel_kreis kantenlaenge
  have h_winkel : drittel_kreis / (2 * Real.pi) = 1 / 3 := by
    dsimp [drittel_kreis]
    field_simp
  dsimp [kantenlaenge, r_log]
  rw [h_winkel, pow_three]
  rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  convert Real.rpow_one (2 : ℝ) using 2
  ring

-- 11. Vollständige Quadratur über Spirale + Höhensatz des Euklid
theorem archimedische_spirale_hoehensatz_quadratur (a : ℝ) (ha : 0 < a) :
    let r_spirale : ℝ → ℝ := fun φ => a * φ
    let p : ℝ := r_spirale (2 * Real.pi) / 2
    let q : ℝ := a
    let quadrat_seite : ℝ := Real.sqrt (p * q)
    quadrat_seite = a * Real.sqrt Real.pi ∧ quadrat_seite ^ 2 = Real.pi * a ^ 2 := by
  intro r_spirale p q quadrat_seite
  have hp : p = Real.pi * a := by
    dsimp [p, r_spirale]
    ring
  have hpq : p * q = a ^ 2 * Real.pi := by
    rw [hp]
    dsimp [q]
    ring
  constructor
  · dsimp [quadrat_seite]
    rw [hpq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (le_of_lt ha)]
  · dsimp [quadrat_seite]
    rw [Real.sq_sqrt]
    · rw [hpq]
      ring
    · rw [hpq]
      exact mul_nonneg (sq_nonneg a) (le_of_lt Real.pi_pos)

-- Bestätigung aller 11 Sätze
#check circle_area_symbolic_d10
#check circle_area_zero_relative_error
#check sin_power_series_exact
#check circle_area_percentage_via_sin_series
#check kettenbruch_schranke_korrektur
#check sprung_garantie_kettenbruch
#check sicherheitskorridor_761_stellen
#check sicherheitskorridor_10000_stellen
#check archimedische_spirale_quadratur
#check logarithmische_spirale_wuerfelverdopplung
#check archimedische_spirale_hoehensatz_quadratur

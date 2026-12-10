import Teorema1529FamiliaParametrica7de9T4
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Logro Matemático #11 — Teorema #1529 de MILO (`familia_parametrica_7de9_T4_magica_distinta_primitiva_8_150`) — Módulo Verificado

Contiene el Teorema #1529 puro junto con cuatro motores estructurales y el Teorema Maestro
en el régimen con signo (`±z²`, `+5 / -2`) de la Sección 8.150:

1. Motor 1 (`forma_normal_desplazamientos_y_signos_1529`): representación exacta de `matrizT4 a b`
   en forma normal `(E, U, V)` con `E = 4 a² b²`, `U = 4 b² (a² - b²)`, `V = -a⁴ - 4 a² b²`,
   suma total `36 a² b²` y negatividad estricta de `c02, c21` (evidenciando el régimen con signo).
2. Motor 2 (`identidad_eliminacion_y_puente_eliptico_1529`): eliminaciones `8 c² + d² = 17 a²`,
   `2 d² - c² = 17 b²` y puente polinómico exacto desde `E_{MILO}: s² = z² + w², r² = z² + 17 w²`.
3. Motor 3 (`necesidad_hipotesis_1529`): contraejemplos formales de necesidad para `a ≠ b`
   (`(a, b, c, d) = (1, 1, 1, 3)` viola `NueveDistintas`) y para `gcd(a, b) = 1` (factor `3⁴ = 81`).
4. Motor 4 (`testigo_canonico_97_7_conteo_exacto_7de9_1529`): testigo canónico `(a, b, c, d) = (97, 7, 137, 99)`
   con conteo EXACTO `7/9` (`¬ EsCuadradoConSigno c10 ∧ ¬ EsCuadradoConSigno c12` por acotación entre
   cuadrados consecutivos `9505² < |c10| < 9506²` y `9698² < |c12| < 9699²`).
-/

namespace MILO_Seccion_8_150

private lemma no_cuadrado_con_signo_entre_1529 {x r : ℤ}
    (hr : 0 ≤ r) (h1 : r ^ 2 < |x|) (h2 : |x| < (r + 1) ^ 2) :
    ¬ EsCuadradoConSigno x := by
  rintro ⟨k, hk | hk⟩
  · have habs : |x| = k ^ 2 := by rw [hk, abs_of_nonneg (sq_nonneg k)]
    rw [habs] at h1 h2
    have hlt1 : r < |k| := by nlinarith [sq_abs k, abs_nonneg k]
    have hlt2 : |k| < r + 1 := by nlinarith [sq_abs k, abs_nonneg k]
    omega
  · have habs : |x| = k ^ 2 := by rw [hk, abs_neg, abs_of_nonneg (sq_nonneg k)]
    rw [habs] at h1 h2
    have hlt1 : r < |k| := by nlinarith [sq_abs k, abs_nonneg k]
    have hlt2 : |k| < r + 1 := by nlinarith [sq_abs k, abs_nonneg k]
    omega

/-- Motor 1: Forma normal `(E, U, V)`, suma total `9 E = 36 a² b²` y negatividad de `c02, c21`. -/
theorem forma_normal_desplazamientos_y_signos_1529 (a b : ℤ) :
    let M := matrizT4 a b
    let E := 4 * a ^ 2 * b ^ 2
    let U := 4 * b ^ 2 * (a ^ 2 - b ^ 2)
    let V := -a ^ 4 - 4 * a ^ 2 * b ^ 2
    (M.c00 = E + U ∧ M.c01 = E - U - V ∧ M.c02 = E + V ∧
     M.c10 = E - U + V ∧ M.c11 = E ∧ M.c12 = E + U - V ∧
     M.c20 = E - V ∧ M.c21 = E + U + V ∧ M.c22 = E - U) ∧
    (M.c00 + M.c01 + M.c02 + M.c10 + M.c11 + M.c12 + M.c20 + M.c21 + M.c22 = 9 * E) ∧
    (0 < a → M.c02 < 0) ∧
    (a ^ 2 ≠ 2 * b ^ 2 → M.c21 < 0) := by
  dsimp only [matrizT4]
  refine ⟨⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩,
    by ring, ?_, ?_⟩
  · intro ha; have : 0 < a ^ 4 := by positivity
    linarith
  · intro hne
    have hdiff : a ^ 2 - 2 * b ^ 2 ≠ 0 := sub_ne_zero.mpr hne
    have hsq : 0 < (a ^ 2 - 2 * b ^ 2) ^ 2 := sq_pos_of_ne_zero hdiff
    linarith

/-- Motor 2: Identidades de eliminación `8 c² + d² = 17 a²`, `2 d² - c² = 17 b²` y puente
    polinómico exacto desde la curva elíptica `E_{MILO}: s² = z² + w², r² = z² + 17 w²`. -/
theorem identidad_eliminacion_y_puente_eliptico_1529 :
    (∀ a b c d : ℤ, 2 * a ^ 2 - b ^ 2 = c ^ 2 → a ^ 2 + 8 * b ^ 2 = d ^ 2 →
      8 * c ^ 2 + d ^ 2 = 17 * a ^ 2 ∧ 2 * d ^ 2 - c ^ 2 = 17 * b ^ 2) ∧
    (∀ r s z w : ℤ, 0 < r → 0 < s → 0 < z → 0 < w →
      s ^ 2 = z ^ 2 + w ^ 2 → r ^ 2 = z ^ 2 + 17 * w ^ 2 →
      ∃ A B C D : ℤ, 0 < A ∧ 2 * A ^ 2 - B ^ 2 = C ^ 2 ∧ A ^ 2 + 8 * B ^ 2 = D ^ 2) := by
  constructor
  · intro a b c d hc hd
    exact ⟨by linear_combination -8 * hc - hd, by linear_combination -2 * hd + hc⟩
  · intro r s z w hr hs hz hw hs2 hr2
    let A : ℤ := 48 * r * s * w ^ 3 * z + 153 * w ^ 6 + 307 * w ^ 4 * z ^ 2 + 27 * w ^ 2 * z ^ 4 + z ^ 6
    let B : ℤ := -6 * r * s * w ^ 3 * z - 6 * r * s * w * z ^ 3 + 153 * w ^ 6 + w ^ 4 * z ^ 2 - 25 * w ^ 2 * z ^ 4 - z ^ 6
    let C : ℤ := 102 * r * s * w ^ 3 * z + 6 * r * s * w * z ^ 3 + 153 * w ^ 6 + 289 * w ^ 4 * z ^ 2 + 7 * w ^ 2 * z ^ 4 - z ^ 6
    let D : ℤ := 16 * r * s * w * z ^ 3 + 459 * w ^ 6 + 153 * w ^ 4 * z ^ 2 + 81 * w ^ 2 * z ^ 4 + 3 * z ^ 6
    have hrs_sq : (r * s) ^ 2 = (z ^ 2 + 17 * w ^ 2) * (z ^ 2 + w ^ 2) := by
      calc (r * s) ^ 2 = r ^ 2 * s ^ 2 := by ring
        _ = (z ^ 2 + 17 * w ^ 2) * (z ^ 2 + w ^ 2) := by rw [hr2, hs2]
    refine ⟨A, B, C, D, by dsimp [A]; positivity, ?_, ?_⟩
    · dsimp [A, B, C]; linear_combination -72 * w ^ 2 * z ^ 2 * (9 * w ^ 2 + z ^ 2) ^ 2 * hrs_sq
    · dsimp [A, B, D]; linear_combination 32 * w ^ 2 * z ^ 2 * (9 * w ^ 2 + z ^ 2) ^ 2 * hrs_sq

/-- Motor 3: Necesidad formal de `a ≠ b` (en `(1, 1)` colapsan `c00 = c11 = c22 = 4`)
    y de `gcd(a, b) = 1` (el factor `3` induce `81 ∣ M_{ij}` en las 9 entradas). -/
theorem necesidad_hipotesis_1529 :
    (2 * (1 : ℤ) ^ 2 - 1 ^ 2 = 1 ^ 2 ∧ (1 : ℤ) ^ 2 + 8 * 1 ^ 2 = 3 ^ 2 ∧
      ¬ NueveDistintas (matrizT4 1 1)) ∧
    (∀ a0 b0 : ℤ, ¬ EsPrimitiva (matrizT4 (3 * a0) (3 * b0))) := by
  constructor
  · refine ⟨by norm_num, by norm_num, ?_⟩
    intro hdist
    have h := hdist.2.2.2.1
    dsimp [matrizT4] at h
    norm_num at h
  · intro a0 b0 hprim
    have hdiv81 : ∀ x : ℤ, (81 : ℤ) ∣ x → 81 ∣ x.natAbs := by
      intro x ⟨k, hk⟩
      refine ⟨k.natAbs, ?_⟩
      have := congrArg Int.natAbs hk
      simpa [Int.natAbs_mul] using this
    have h81eq1 : (81 : ℕ) = 1 := hprim 81
      (hdiv81 _ ⟨4 * b0 ^ 2 * (2 * a0 ^ 2 - b0 ^ 2), by dsimp [matrizT4]; ring⟩)
      (hdiv81 _ ⟨(a0 ^ 2 + 2 * b0 ^ 2) ^ 2, by dsimp [matrizT4]; ring⟩)
      (hdiv81 _ ⟨-(a0 ^ 4), by dsimp [matrizT4]; ring⟩)
      (hdiv81 _ ⟨-(a0 ^ 4 + 4 * a0 ^ 2 * b0 ^ 2 - 4 * b0 ^ 4), by dsimp [matrizT4]; ring⟩)
      (hdiv81 _ ⟨4 * a0 ^ 2 * b0 ^ 2, by dsimp [matrizT4]; ring⟩)
      (hdiv81 _ ⟨a0 ^ 4 + 12 * a0 ^ 2 * b0 ^ 2 - 4 * b0 ^ 4, by dsimp [matrizT4]; ring⟩)
      (hdiv81 _ ⟨a0 ^ 2 * (a0 ^ 2 + 8 * b0 ^ 2), by dsimp [matrizT4]; ring⟩)
      (hdiv81 _ ⟨-((a0 ^ 2 - 2 * b0 ^ 2) ^ 2), by dsimp [matrizT4]; ring⟩)
      (hdiv81 _ ⟨4 * b0 ^ 4, by dsimp [matrizT4]; ring⟩)
    omega

/-- Motor 4: Testigo canónico `(a, b, c, d) = (97, 7, 137, 99)` con conteo EXACTO `7/9` con signo
    (`+5 / -2`), centro `1358² = 1.844.164` y exclusión de `c10, c12` de `±z²`. -/
theorem testigo_canonico_97_7_conteo_exacto_7de9_1529 :
    let M := matrizT4 97 7
    EsMagica M ∧ TieneSieteCuadradosT4 M ∧ NueveNoNulas M ∧ NueveDistintas M ∧ EsPrimitiva M ∧
    M.c11 = 1358 ^ 2 ∧
    ¬ EsCuadradoConSigno M.c10 ∧ ¬ EsCuadradoConSigno M.c12 := by
  have hbase := familia_parametrica_7de9_T4_magica_distinta_primitiva_8_150
    (a := 97) (b := 7) (c := 137) (d := 99)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, ?_, ?_, ?_⟩
  · rfl
  · apply no_cuadrado_con_signo_entre_1529 (r := 9505) (by norm_num)
    · dsimp [matrizT4]; norm_num
    · dsimp [matrizT4]; norm_num
  · apply no_cuadrado_con_signo_entre_1529 (r := 9698) (by norm_num)
    · dsimp [matrizT4]; norm_num
    · dsimp [matrizT4]; norm_num

/-- Teorema Maestro del Logro #11 (Teorema #1529): unifica la familia paramétrica `T4` con signo,
    su forma normal, la eliminación `8 c² + d² = 17 a²` y el testigo canónico exacto `(97, 7)`. -/
theorem teorema_1529_maestro_familia_7de9_T4
    {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hcop : Nat.Coprime a.natAbs b.natAbs)
    (hc : 2 * a ^ 2 - b ^ 2 = c ^ 2) (hd : a ^ 2 + 8 * b ^ 2 = d ^ 2) :
    let M := matrizT4 a b
    EsMagica M ∧ TieneSieteCuadradosT4 M ∧ NueveNoNulas M ∧ NueveDistintas M ∧ EsPrimitiva M ∧
    8 * c ^ 2 + d ^ 2 = 17 * a ^ 2 ∧
    M.c02 < 0 ∧
    (¬ EsCuadradoConSigno (matrizT4 97 7).c10 ∧ ¬ EsCuadradoConSigno (matrizT4 97 7).c12) := by
  have h1529 := familia_parametrica_7de9_T4_magica_distinta_primitiva_8_150 ha hb hab hcop hc hd
  have hm1 := forma_normal_desplazamientos_y_signos_1529 a b
  have hm2 := identidad_eliminacion_y_puente_eliptico_1529.1 a b c d hc hd
  have hm4 := testigo_canonico_97_7_conteo_exacto_7de9_1529
  exact ⟨h1529.1, h1529.2.1, h1529.2.2.1, h1529.2.2.2.1, h1529.2.2.2.2.1,
    hm2.1, hm1.2.2.1 ha, ⟨hm4.2.2.2.2.2.2.1, hm4.2.2.2.2.2.2.2⟩⟩

#print axioms familia_parametrica_7de9_T4_magica_distinta_primitiva_8_150
#print axioms forma_normal_desplazamientos_y_signos_1529
#print axioms identidad_eliminacion_y_puente_eliptico_1529
#print axioms necesidad_hipotesis_1529
#print axioms testigo_canonico_97_7_conteo_exacto_7de9_1529
#print axioms teorema_1529_maestro_familia_7de9_T4

end MILO_Seccion_8_150

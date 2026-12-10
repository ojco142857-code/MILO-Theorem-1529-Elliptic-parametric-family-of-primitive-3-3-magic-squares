import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Teorema #1529 del Índice Maestro de MILO — Extracto puro (`familia_parametrica_7de9_T4_magica_distinta_primitiva_8_150`)

Fuente exacta en el proyecto MILO:
`FORMAL_N3/FamiliaInfinita7de9_ConSigno_y_K3_8_150.lean`, líneas 44–414 (Sección 8.150).

Dominio declarado explícitamente: extensión con signo `±z²` en `ℤ` (`+5` cuadrados positivos,
`-2` cuadrados negativos, centro cuadrado positivo `+(2ab)²`, geometría `T4 = 3 T2 + 1 T0`,
lados opuestos `c10, c12` libres). No produce soluciones en el dominio estrictamente positivo `+z² > 0`.
-/

namespace MILO_Seccion_8_150

structure Matriz3x3 where
  c00 : ℤ
  c01 : ℤ
  c02 : ℤ
  c10 : ℤ
  c11 : ℤ
  c12 : ℤ
  c20 : ℤ
  c21 : ℤ
  c22 : ℤ

def EsMagica (M : Matriz3x3) : Prop :=
  M.c00 + M.c01 + M.c02 = 3 * M.c11 ∧
  M.c10 + M.c11 + M.c12 = 3 * M.c11 ∧
  M.c20 + M.c21 + M.c22 = 3 * M.c11 ∧
  M.c00 + M.c10 + M.c20 = 3 * M.c11 ∧
  M.c01 + M.c11 + M.c21 = 3 * M.c11 ∧
  M.c02 + M.c12 + M.c22 = 3 * M.c11 ∧
  M.c00 + M.c11 + M.c22 = 3 * M.c11 ∧
  M.c02 + M.c11 + M.c20 = 3 * M.c11

def NueveNoNulas (M : Matriz3x3) : Prop :=
  M.c00 ≠ 0 ∧ M.c01 ≠ 0 ∧ M.c02 ≠ 0 ∧
  M.c10 ≠ 0 ∧ M.c11 ≠ 0 ∧ M.c12 ≠ 0 ∧
  M.c20 ≠ 0 ∧ M.c21 ≠ 0 ∧ M.c22 ≠ 0

def NueveDistintas (M : Matriz3x3) : Prop :=
  M.c00 ≠ M.c01 ∧ M.c00 ≠ M.c02 ∧ M.c00 ≠ M.c10 ∧ M.c00 ≠ M.c11 ∧
  M.c00 ≠ M.c12 ∧ M.c00 ≠ M.c20 ∧ M.c00 ≠ M.c21 ∧ M.c00 ≠ M.c22 ∧
  M.c01 ≠ M.c02 ∧ M.c01 ≠ M.c10 ∧ M.c01 ≠ M.c11 ∧ M.c01 ≠ M.c12 ∧
  M.c01 ≠ M.c20 ∧ M.c01 ≠ M.c21 ∧ M.c01 ≠ M.c22 ∧
  M.c02 ≠ M.c10 ∧ M.c02 ≠ M.c11 ∧ M.c02 ≠ M.c12 ∧ M.c02 ≠ M.c20 ∧
  M.c02 ≠ M.c21 ∧ M.c02 ≠ M.c22 ∧
  M.c10 ≠ M.c11 ∧ M.c10 ≠ M.c12 ∧ M.c10 ≠ M.c20 ∧ M.c10 ≠ M.c21 ∧ M.c10 ≠ M.c22 ∧
  M.c11 ≠ M.c12 ∧ M.c11 ≠ M.c20 ∧ M.c11 ≠ M.c21 ∧ M.c11 ≠ M.c22 ∧
  M.c12 ≠ M.c20 ∧ M.c12 ≠ M.c21 ∧ M.c12 ≠ M.c22 ∧
  M.c20 ≠ M.c21 ∧ M.c20 ≠ M.c22 ∧
  M.c21 ≠ M.c22

def EsPrimitiva (M : Matriz3x3) : Prop :=
  ∀ d : ℕ,
    d ∣ M.c00.natAbs → d ∣ M.c01.natAbs → d ∣ M.c02.natAbs →
    d ∣ M.c10.natAbs → d ∣ M.c11.natAbs → d ∣ M.c12.natAbs →
    d ∣ M.c20.natAbs → d ∣ M.c21.natAbs → d ∣ M.c22.natAbs →
    d = 1

def EsCuadradoPos (x : ℤ) : Prop := ∃ r : ℤ, r ≠ 0 ∧ x = r ^ 2
def EsCuadradoNeg (x : ℤ) : Prop := ∃ r : ℤ, r ≠ 0 ∧ x = -(r ^ 2)
def EsCuadradoConSigno (x : ℤ) : Prop := ∃ r : ℤ, x = r ^ 2 ∨ x = -(r ^ 2)

def matrizT4 (a b : ℤ) : Matriz3x3 where
  c00 := 4 * b ^ 2 * (2 * a ^ 2 - b ^ 2)
  c01 := (a ^ 2 + 2 * b ^ 2) ^ 2
  c02 := -(a ^ 4)
  c10 := -(a ^ 4 + 4 * a ^ 2 * b ^ 2 - 4 * b ^ 4)
  c11 := 4 * a ^ 2 * b ^ 2
  c12 := a ^ 4 + 12 * a ^ 2 * b ^ 2 - 4 * b ^ 4
  c20 := a ^ 2 * (a ^ 2 + 8 * b ^ 2)
  c21 := -((a ^ 2 - 2 * b ^ 2) ^ 2)
  c22 := 4 * b ^ 4

def TieneSieteCuadradosT4 (M : Matriz3x3) : Prop :=
  EsCuadradoPos M.c00 ∧ EsCuadradoPos M.c01 ∧ EsCuadradoNeg M.c02 ∧
  EsCuadradoPos M.c11 ∧
  EsCuadradoPos M.c20 ∧ EsCuadradoNeg M.c21 ∧ EsCuadradoPos M.c22

private lemma paridad_ab_de_2a2_sub_b2_eq_c2 {a b c : ℤ}
    (hcop : Nat.Coprime a.natAbs b.natAbs) (hc : 2 * a ^ 2 - b ^ 2 = c ^ 2) :
    a % 2 = 1 ∧ b % 2 = 1 := by
  have hb_odd : b % 2 = 1 := by
    by_contra hbe
    have hb0 : b % 2 = 0 := by omega
    have h2b : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero hb0
    rcases h2b with ⟨b', rfl⟩
    have hc2_even : c ^ 2 % 2 = 0 := by
      have : c ^ 2 = 2 * (a ^ 2 - 2 * b' ^ 2) := by linarith
      omega
    have hc0 : c % 2 = 0 := by
      have hmod : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases hmod with h | h
      · exact h
      · have : c ^ 2 % 2 = 1 := by
          have : c = 2 * (c / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        omega
    rcases Int.dvd_of_emod_eq_zero hc0 with ⟨c', rfl⟩
    have ha2_even : a ^ 2 % 2 = 0 := by
      have : 2 * a ^ 2 = 4 * (b' ^ 2 + c' ^ 2) := by linarith
      omega
    have ha0 : a % 2 = 0 := by
      have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hmod with h | h
      · exact h
      · have : a ^ 2 % 2 = 1 := by
          have : a = 2 * (a / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        omega
    have h2a_nat : 2 ∣ a.natAbs := by omega
    have h2b_nat : 2 ∣ (2 * b').natAbs := by omega
    have h2dvd1 : 2 ∣ Nat.gcd a.natAbs (2 * b').natAbs := Nat.dvd_gcd h2a_nat h2b_nat
    rw [hcop.gcd_eq_one] at h2dvd1
    omega
  have ha_odd : a % 2 = 1 := by
    have hb_sq_mod8 : b ^ 2 % 8 = 1 := by
      have : b = 2 * (b / 2) + 1 := by omega
      have hk : (b / 2) % 2 = 0 ∨ (b / 2) % 2 = 1 := by omega
      rcases hk with h | h <;> {
        have hq : b = 4 * ((b / 2) / 2) + 1 ∨ b = 4 * ((b / 2) / 2) + 3 := by omega
        rcases hq with hq | hq <;> rw [hq] <;> ring_nf <;> omega
      }
    have hc_odd : c % 2 = 1 := by
      have hc2_odd : c ^ 2 % 2 = 1 := by
        have : c ^ 2 = 2 * a ^ 2 - b ^ 2 := by linarith
        omega
      have hmod : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases hmod with h | h
      · exfalso
        rcases Int.dvd_of_emod_eq_zero h with ⟨c', rfl⟩
        have : (2 * c') ^ 2 % 2 = 0 := by ring_nf; omega
        omega
      · exact h
    have hc_sq_mod8 : c ^ 2 % 8 = 1 := by
      have hq : c = 4 * (c / 4) + 1 ∨ c = 4 * (c / 4) + 3 := by omega
      rcases hq with hq | hq <;> rw [hq] <;> ring_nf <;> omega
    have ha2_mod4 : a ^ 2 % 4 = 1 := by
      have hsum : 2 * a ^ 2 = b ^ 2 + c ^ 2 := by linarith
      omega
    have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hmod with h | h
    · exfalso
      rcases Int.dvd_of_emod_eq_zero h with ⟨a', rfl⟩
      have : (2 * a') ^ 2 % 4 = 0 := by ring_nf; omega
      omega
    · exact h
  exact ⟨ha_odd, hb_odd⟩

private lemma mod8_odd_sq {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have hq : x = 4 * (x / 4) + 1 ∨ x = 4 * (x / 4) + 3 := by omega
  rcases hq with hq | hq <;> rw [hq] <;> ring_nf <;> omega

/-- Teorema #1529 del Índice Maestro de MILO (`familia_parametrica_7de9_T4_magica_distinta_primitiva_8_150`). -/
theorem familia_parametrica_7de9_T4_magica_distinta_primitiva_8_150
    {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hcop : Nat.Coprime a.natAbs b.natAbs)
    (hc : 2 * a ^ 2 - b ^ 2 = c ^ 2) (hd : a ^ 2 + 8 * b ^ 2 = d ^ 2) :
    let M := matrizT4 a b
    EsMagica M ∧
    TieneSieteCuadradosT4 M ∧
    NueveNoNulas M ∧
    NueveDistintas M ∧
    EsPrimitiva M ∧
    (¬ ∃ r : ℤ, M.c10 = r ^ 2) ∧
    (¬ ∃ r : ℤ, M.c12 = -(r ^ 2)) := by
  intro M
  have ⟨ha_odd, hb_odd⟩ := paridad_ab_de_2a2_sub_b2_eq_c2 hcop hc
  have ha2_m8 : a ^ 2 % 8 = 1 := mod8_odd_sq ha_odd
  have hb2_m8 : b ^ 2 % 8 = 1 := mod8_odd_sq hb_odd
  have ha4_m8 : a ^ 4 % 8 = 1 := by
    have : a ^ 4 = (a ^ 2) ^ 2 := by ring
    rw [this]; exact mod8_odd_sq (by omega)
  have hb4_m8 : b ^ 4 % 8 = 1 := by
    have : b ^ 4 = (b ^ 2) ^ 2 := by ring
    rw [this]; exact mod8_odd_sq (by omega)
  have hab2_m8 : (a ^ 2 * b ^ 2) % 8 = 1 := by
    have : a ^ 2 * b ^ 2 = (a * b) ^ 2 := by ring
    rw [this]
    have hab_odd : (a * b) % 2 = 1 := by
      have h1 : a = 2 * (a / 2) + 1 := by omega
      have h2 : b = 2 * (b / 2) + 1 := by omega
      rw [h1, h2]; ring_nf; omega
    exact mod8_odd_sq hab_odd
  have hMag : EsMagica M := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [M, matrizT4] <;> ring
  have hc_ne : c ≠ 0 := by intro h0; rw [h0] at hc; omega
  have hd_ne : d ≠ 0 := by nlinarith
  have hSiete : TieneSieteCuadradosT4 M := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨2 * b * c, mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hb)) hc_ne, by
        dsimp [M, matrizT4]; linear_combination 4 * b ^ 2 * hc⟩
    · exact ⟨a ^ 2 + 2 * b ^ 2, by nlinarith, by dsimp [M, matrizT4]⟩
    · exact ⟨a ^ 2, by nlinarith, by dsimp [M, matrizT4]; ring⟩
    · exact ⟨2 * a * b, by nlinarith, by dsimp [M, matrizT4]; ring⟩
    · exact ⟨a * d, mul_ne_zero (ne_of_gt ha) hd_ne, by
        dsimp [M, matrizT4]; linear_combination a ^ 2 * hd⟩
    · exact ⟨a ^ 2 - 2 * b ^ 2, by omega, by dsimp [M, matrizT4]⟩
    · exact ⟨2 * b ^ 2, by nlinarith, by dsimp [M, matrizT4]; ring⟩
  have hc10_m8 : M.c10 % 8 = 7 := by
    have : M.c10 = -(a ^ 4 + 4 * (a ^ 2 * b ^ 2) - 4 * b ^ 4) := by dsimp [M, matrizT4]; ring
    rw [this]; omega
  have hc12_m8 : M.c12 % 8 = 1 := by
    have : M.c12 = a ^ 4 + 12 * (a ^ 2 * b ^ 2) - 4 * b ^ 4 := by dsimp [M, matrizT4]; ring
    rw [this]; omega
  have hNoNulas : NueveNoNulas M := by
    dsimp [NueveNoNulas, M, matrizT4]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : 4 * b ^ 2 * (2 * a ^ 2 - b ^ 2) = (2 * b * c) ^ 2 := by
        linear_combination 4 * b ^ 2 * hc
      rw [this]; exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hb)) hc_ne)
    · positivity
    · have : 0 < a ^ 4 := by positivity
      linarith
    · intro h0; dsimp [M, matrizT4] at hc10_m8; omega
    · positivity
    · intro h0; dsimp [M, matrizT4] at hc12_m8; omega
    · positivity
    · have hne : a ^ 2 - 2 * b ^ 2 ≠ 0 := by omega
      have hsq : 0 < (a ^ 2 - 2 * b ^ 2) ^ 2 := sq_pos_of_ne_zero hne
      linarith
    · positivity
  have hP1 : 4 * b ^ 2 * (a - b) * (a + b) ≠ 0 := by
    have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
    have h2 : a + b ≠ 0 := by linarith
    have h3 : 4 * b ^ 2 ≠ 0 := by nlinarith
    exact mul_ne_zero (mul_ne_zero h3 h1) h2
  have hP2 : a ^ 2 * (a ^ 2 + 4 * b ^ 2) > 0 := by positivity
  have hP3 : (a ^ 2 - 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 2 * a * b + 2 * b ^ 2) > 0 := by
    have h1 : a ^ 2 - 2 * a * b + 2 * b ^ 2 = (a - b) ^ 2 + b ^ 2 := by ring
    have h2 : a ^ 2 + 2 * a * b + 2 * b ^ 2 = (a + b) ^ 2 + b ^ 2 := by ring
    rw [h1, h2]; nlinarith
  have hP4 : a ^ 4 + 2 * a ^ 2 * b ^ 2 + 2 * b ^ 4 > 0 := by positivity
  have hP5 : a ^ 4 - 4 * a ^ 2 * b ^ 2 + 8 * b ^ 4 > 0 := by
    have : a ^ 4 - 4 * a ^ 2 * b ^ 2 + 8 * b ^ 4 = (a ^ 2 - 2 * b ^ 2) ^ 2 + 4 * b ^ 4 := by ring
    rw [this]; nlinarith
  have hO1 : a ^ 4 + 8 * a ^ 2 * b ^ 2 - 4 * b ^ 4 ≠ 0 := by
    have : a ^ 4 + 8 * a ^ 2 * b ^ 2 - 4 * b ^ 4 = a ^ 4 + 8 * (a ^ 2 * b ^ 2) - 4 * b ^ 4 := by ring
    rw [this]; omega
  have hO2 : a ^ 4 + 12 * a ^ 2 * b ^ 2 - 8 * b ^ 4 ≠ 0 := by
    have : a ^ 4 + 12 * a ^ 2 * b ^ 2 - 8 * b ^ 4 = a ^ 4 + 12 * (a ^ 2 * b ^ 2) - 8 * b ^ 4 := by ring
    rw [this]; omega
  have hO3 : a ^ 4 + 6 * a ^ 2 * b ^ 2 - 2 * b ^ 4 ≠ 0 := by
    have : a ^ 4 + 6 * a ^ 2 * b ^ 2 - 2 * b ^ 4 = a ^ 4 + 6 * (a ^ 2 * b ^ 2) - 2 * b ^ 4 := by ring
    rw [this]; omega
  have hDist : NueveDistintas M := by
    dsimp [NueveDistintas, M, matrizT4]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_,
            ?_, ?_, ?_,
            ?_, ?_,
            ?_⟩
    · intro h; apply ne_of_gt hP5; linarith
    · intro h; apply hO1; linarith
    · intro h; apply hO2; linarith
    · intro h; apply hP1; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply ne_of_gt hP3; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply hP1; linarith
    · intro h; apply ne_of_gt hP4; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply ne_of_gt hP3; linarith
    · intro h; apply hP1; linarith
    · intro h; apply hP1; linarith
    · intro h; apply ne_of_gt hP3; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply hP1; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply hO3; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply hP1; linarith
    · intro h; apply ne_of_gt hP3; linarith
    · intro h; apply hO1; linarith
    · intro h; apply hO1; linarith
    · intro h; apply hO3; linarith
    · intro h; apply hP1; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply hO1; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply ne_of_gt hP3; linarith
    · intro h; apply hP1; linarith
    · intro h; apply hP1; linarith
    · intro h; apply ne_of_gt hP2; linarith
    · intro h; apply hO2; linarith
    · intro h; apply ne_of_gt hP4; linarith
    · intro h; apply hO1; linarith
    · intro h; apply ne_of_gt hP5; linarith
  have hPrim : EsPrimitiva M := by
    intro g _ _ hg02 _ _ _ _ _ hg22
    have h02 : M.c02.natAbs = a.natAbs ^ 4 := by
      dsimp [M, matrizT4]; rw [Int.natAbs_neg, Int.natAbs_pow]
    have h22 : M.c22.natAbs = 4 * b.natAbs ^ 4 := by
      dsimp [M, matrizT4]; rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    rw [h02] at hg02; rw [h22] at hg22
    have ha_cop2 : Nat.Coprime a.natAbs 2 := by
      rw [Nat.coprime_comm]
      exact (Nat.prime_two.coprime_iff_not_dvd).2 (by omega)
    have ha_cop4 : Nat.Coprime a.natAbs 4 := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this]; exact ha_cop2.pow_right 2
    have ha_cop_4b4 : Nat.Coprime (a.natAbs ^ 4) (4 * b.natAbs ^ 4) :=
      (ha_cop4.mul_right (hcop.pow_right 4)).pow_left 4
    have hgdvd1 : g ∣ 1 := by
      rw [← ha_cop_4b4.gcd_eq_one]; exact Nat.dvd_gcd hg02 hg22
    exact Nat.dvd_one.mp hgdvd1
  have hc10_not_pos : ¬ ∃ r : ℤ, M.c10 = r ^ 2 := by
    rintro ⟨r, hr⟩
    have hr_m8 : r ^ 2 % 8 = 0 ∨ r ^ 2 % 8 = 1 ∨ r ^ 2 % 8 = 4 := by
      have hq : r % 8 = 0 ∨ r % 8 = 1 ∨ r % 8 = 2 ∨ r % 8 = 3 ∨
                r % 8 = 4 ∨ r % 8 = 5 ∨ r % 8 = 6 ∨ r % 8 = 7 := by omega
      rcases hq with h | h | h | h | h | h | h | h <;>
        { have : r = 8 * (r / 8) + r % 8 := by omega
          rw [this, h]; ring_nf; omega }
    omega
  have hc12_not_neg : ¬ ∃ r : ℤ, M.c12 = -(r ^ 2) := by
    rintro ⟨r, hr⟩
    have hr_m8 : (-(r ^ 2)) % 8 = 0 ∨ (-(r ^ 2)) % 8 = 7 ∨ (-(r ^ 2)) % 8 = 4 := by
      have hq : r % 8 = 0 ∨ r % 8 = 1 ∨ r % 8 = 2 ∨ r % 8 = 3 ∨
                r % 8 = 4 ∨ r % 8 = 5 ∨ r % 8 = 6 ∨ r % 8 = 7 := by omega
      rcases hq with h | h | h | h | h | h | h | h <;>
        { have : r = 8 * (r / 8) + r % 8 := by omega
          rw [this, h]; ring_nf; omega }
    omega
  exact ⟨hMag, hSiete, hNoNulas, hDist, hPrim, hc10_not_pos, hc12_not_neg⟩

#print axioms familia_parametrica_7de9_T4_magica_distinta_primitiva_8_150

end MILO_Seccion_8_150

import Target
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

abbrev UnitQuadric := {p : Fin 3 → ℝ // ∑ i, (p i)^2 = 1}

def projectiveCoordinates (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![p 0 ^ 2 - p 1 ^ 2, 2 * p 0 * p 1, p 0 * p 2, p 1 * p 2]

theorem continuousProjectiveCoordinates : Continuous projectiveCoordinates := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [projectiveCoordinates] <;> fun_prop

theorem projectiveCoordinatesNeg (p : Fin 3 → ℝ) :
    projectiveCoordinates (-p) = projectiveCoordinates p := by
  funext i
  fin_cases i <;> simp [projectiveCoordinates, Pi.neg_apply]

private theorem thirdCoordinateEq (p q : UnitQuadric)
    (h0 : p.val 0 = q.val 0) (h1 : p.val 1 = q.val 1)
    (h : projectiveCoordinates p.val = projectiveCoordinates q.val) :
    p.val = q.val ∨ p.val = -q.val := by
  have h2 := congrFun h (2 : Fin 4)
  have h3 := congrFun h (3 : Fin 4)
  simp [projectiveCoordinates, ← h0, ← h1] at h2 h3
  have hs : p.val 2 ^ 2 = q.val 2 ^ 2 := by
    have hp := p.property
    have hq := q.property
    simp only [Fin.sum_univ_three, ← h0, ← h1] at hp hq
    linarith
  by_cases hp0 : p.val 0 = 0
  · by_cases hp1 : p.val 1 = 0
    · have hz : (p.val 2 - q.val 2) * (p.val 2 + q.val 2) = 0 := by
        nlinarith only [hs]
      rcases mul_eq_zero.mp hz with hz | hz
      · left
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact sub_eq_zero.mp hz
      · right
        funext i
        fin_cases i
        · simp [Pi.neg_apply, ← h0, hp0]
        · simp [Pi.neg_apply, ← h1, hp1]
        · simp only [Pi.neg_apply]
          exact eq_neg_of_add_eq_zero_left hz
    · left
      have he := h3.resolve_right hp1
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact he
  · left
    have he := h2.resolve_right hp0
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact he

theorem projectiveCoordinatesFibres (p q : UnitQuadric) :
    projectiveCoordinates p.val = projectiveCoordinates q.val ↔ p.val = q.val ∨ p.val = -q.val := by
  constructor
  · intro h
    let a : ℂ := ⟨p.val 0, p.val 1⟩
    let b : ℂ := ⟨q.val 0, q.val 1⟩
    have hsq : a * a = b * b := by
      apply Complex.ext
      · simpa [projectiveCoordinates, a, b, Complex.mul_re, pow_two] using congrFun h (0 : Fin 4)
      · have h' := congrFun h (1 : Fin 4)
        simp [projectiveCoordinates] at h'
        simp [a, b, Complex.mul_im]
        nlinarith only [h']
    have hab : a = b ∨ a = -b := by
      have hz : (a - b) * (a + b) = 0 := by linear_combination hsq
      exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
    rcases hab with hab | hab
    · exact thirdCoordinateEq p q (congrArg Complex.re hab) (congrArg Complex.im hab) h
    · let qneg : UnitQuadric := ⟨-q.val, by simpa [Pi.neg_apply] using q.property⟩
      have he := thirdCoordinateEq p qneg (congrArg Complex.re hab) (congrArg Complex.im hab)
        (h.trans (projectiveCoordinatesNeg q.val).symm)
      simpa [qneg, or_comm] using he
  · rintro (h | h)
    · rw [h]
    · rw [h, projectiveCoordinatesNeg]

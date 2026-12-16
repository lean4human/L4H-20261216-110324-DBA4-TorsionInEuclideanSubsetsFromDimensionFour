import AntipodalQuotient
import Mathlib.Topology.Homeomorph.Lemmas

open Topology

private def projectivePlaneCoordinates : ProjectivePlane → Fin 4 → ℝ :=
  Quotient.lift (fun p : UnitQuadric => projectiveCoordinates p.val) fun p q h => by
    change p ∈ MulAction.orbit AntipodalSign q at h
    obtain ⟨g, hg⟩ := h
    change g • q = p at hg
    rw [← hg]
    by_cases he : g = 1
    · simp [he]
    · simp only [antipodalSignSmul, he, ite_false]
      exact projectiveCoordinatesNeg q.val

private theorem continuousProjectivePlaneCoordinates : Continuous projectivePlaneCoordinates := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact continuousProjectiveCoordinates.comp continuous_subtype_val

private theorem projectivePlaneCoordinatesInjective : Function.Injective projectivePlaneCoordinates := by
  intro x y
  induction x using Quotient.inductionOn with
  | h p =>
    induction y using Quotient.inductionOn with
    | h q =>
      intro he
      change projectiveCoordinates p.val = projectiveCoordinates q.val at he
      rcases (projectiveCoordinatesFibres p q).mp he with he | he
      · exact congrArg projectiveQuotient (Subtype.ext he)
      · apply Quotient.sound
        change p ∈ MulAction.orbit AntipodalSign q
        refine ⟨Multiplicative.ofAdd (1 : Fin 2), ?_⟩
        change (Multiplicative.ofAdd (1 : Fin 2)) • q = p
        simp only [antipodalSignSmul, (by decide : Multiplicative.ofAdd (1 : Fin 2) ≠ 1), ite_false]
        exact Subtype.ext he.symm

private def padCoordinates {d : ℕ} (p : Fin 4 → ℝ) : Fin d → ℝ :=
  fun i => if h : i.val < 4 then p ⟨i.val, h⟩ else 0

private theorem continuousPadCoordinates {d : ℕ} : Continuous (@padCoordinates d) := by
  apply continuous_pi
  intro i
  by_cases hi : i.val < 4
  · simpa [padCoordinates, hi] using
      (continuous_apply (A := fun _ : Fin 4 => ℝ) ⟨i.val, hi⟩)
  · simpa [padCoordinates, hi] using
      (continuous_const : Continuous (fun _ : Fin 4 → ℝ => (0 : ℝ)))

private theorem padCoordinatesInjective {d : ℕ} (hd : 4 ≤ d) : Function.Injective (@padCoordinates d) := by
  intro x y h
  funext i
  simpa [padCoordinates, i.isLt] using congrFun h (i.castLE hd)

def projectiveInDimension (d : ℕ) (p : ProjectivePlane) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (padCoordinates (projectivePlaneCoordinates p))

noncomputable def projectiveHomeomorph (d : ℕ) (hd : 4 ≤ d) :
    ProjectivePlane ≃ₜ Set.range (projectiveInDimension d) := by
  have hc : Continuous (projectiveInDimension d) :=
    Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
      (continuousPadCoordinates.comp continuousProjectivePlaneCoordinates)
  have hi : Function.Injective (projectiveInDimension d) :=
    (WithLp.equiv 2 _).symm.injective.comp
      ((padCoordinatesInjective hd).comp projectivePlaneCoordinatesInjective)
  exact (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph

import AntipodalQuotient
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Sqrt
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Set unitInterval

private def disk : Set (ℝ × ℝ) := { p | p.1 ^ 2 + p.2 ^ 2 ≤ 1 }

abbrev ProjectiveDisk := disk

private theorem diskConvex : Convex ℝ disk := by
  intro p hp q hq a b ha hb hab
  change (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 ≤ 1
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
  change q.1 ^ 2 + q.2 ^ 2 ≤ 1 at hq
  have hin := add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
  have hn := mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (p.1 - q.1)) (sq_nonneg (p.2 - q.2)))
  have hid :
      a * (p.1 ^ 2 + p.2 ^ 2) + b * (q.1 ^ 2 + q.2 ^ 2) -
          a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) =
        (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 := by
    linear_combination -(a * (p.1 ^ 2 + p.2 ^ 2) + b * (q.1 ^ 2 + q.2 ^ 2)) * hab
  rw [← hid]
  linarith

instance : ContractibleSpace ProjectiveDisk :=
  diskConvex.contractibleSpace ⟨(0, 0), by norm_num [disk]⟩

def diskEast : ProjectiveDisk := ⟨(1, 0), by norm_num [disk]⟩

def diskWest : ProjectiveDisk := ⟨(-1, 0), by norm_num [disk]⟩

noncomputable def hemisphere : C(ProjectiveDisk, UnitQuadric) where
  toFun p := ⟨![p.val.1, p.val.2, Real.sqrt (1 - p.val.1 ^ 2 - p.val.2 ^ 2)], by
    have hp : p.val.1 ^ 2 + p.val.2 ^ 2 ≤ 1 := p.property
    simp [Fin.sum_univ_three, Real.sq_sqrt (by linarith : 0 ≤ 1 - p.val.1 ^ 2 - p.val.2 ^ 2)]
    ⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

private def xCoord (t : I) : ℝ := 1 - 2 * t.val

private theorem xCoordSq (t : I) : xCoord t ^ 2 ≤ 1 := by
  have h0 := t.property.1
  have h1 := t.property.2
  have hprod := mul_nonneg (show 0 ≤ t.val from h0) (show 0 ≤ 1 - t.val by linarith)
  unfold xCoord
  nlinarith

private noncomputable def yCoord (t : I) : ℝ := Real.sqrt (1 - xCoord t ^ 2)

private theorem equatorCoordinates (t : I) : xCoord t ^ 2 + yCoord t ^ 2 = 1 := by
  rw [yCoord, Real.sq_sqrt (sub_nonneg.mpr (xCoordSq t))]
  ring

noncomputable def upperDiskPath : Path diskEast diskWest where
  toFun t := ⟨(xCoord t, yCoord t), (equatorCoordinates t).le⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [yCoord, xCoord]
    fun_prop
  source' := by ext <;> norm_num [xCoord, yCoord, diskEast]
  target' := by ext <;> norm_num [xCoord, yCoord, diskWest]

noncomputable def lowerDiskPath : Path diskWest diskEast where
  toFun t := ⟨(-xCoord t, -yCoord t), by simpa [ProjectiveDisk, disk] using (equatorCoordinates t).le⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [yCoord, xCoord]
    fun_prop
  source' := by ext <;> norm_num [xCoord, yCoord, diskWest]
  target' := by ext <;> norm_num [xCoord, yCoord, diskEast]

theorem oppositeHemispherePaths (t : I) : hemisphere (lowerDiskPath t) = antipodal (hemisphere (upperDiskPath t)) := by
  apply Subtype.ext
  funext i
  have hz : 1 - xCoord t ^ 2 - yCoord t ^ 2 = 0 := by linarith [equatorCoordinates t]
  fin_cases i <;> simp [hemisphere, lowerDiskPath, upperDiskPath, antipodal, hz]

theorem oppositeHemisphereBase : hemisphere diskWest = antipodal (hemisphere diskEast) := by
  simpa using oppositeHemispherePaths 0

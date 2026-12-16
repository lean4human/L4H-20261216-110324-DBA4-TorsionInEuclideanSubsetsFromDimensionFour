import ProjectiveCoordinates
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Data.ZMod.Basic

open Set Topology

abbrev AntipodalSign := Multiplicative (Fin 2)

def antipodal (p : UnitQuadric) : UnitQuadric :=
  ⟨-p.val, by simpa [Pi.neg_apply] using p.property⟩

@[simp] theorem antipodalAntipodal (p : UnitQuadric) : antipodal (antipodal p) = p := by
  apply Subtype.ext
  exact neg_neg p.val

theorem antipodalNe (p : UnitQuadric) : antipodal p ≠ p := by
  intro h
  have he : ∀ i, p.val i = 0 := by
    intro i
    have hi := congrArg (fun v : UnitQuadric => v.val i) h
    change -(p.val i) = p.val i at hi
    linarith
  have hp := p.property
  simp [he] at hp

instance : MulAction AntipodalSign UnitQuadric where
  smul g p := if g = 1 then p else antipodal p
  one_smul p := by
    change (if (1 : AntipodalSign) = 1 then p else antipodal p) = p
    rw [ite_eq_left (show (1 : AntipodalSign) = 1 from rfl)]
  mul_smul g h p := by
    change (if g * h = 1 then p else antipodal p) =
      (if g = 1 then (if h = 1 then p else antipodal p)
       else antipodal (if h = 1 then p else antipodal p))
    have hzero : Multiplicative.ofAdd (0 : Fin 2) = (1 : AntipodalSign) := rfl
    have hne : Multiplicative.ofAdd (1 : Fin 2) ≠ (1 : AntipodalSign) := by decide
    have hsq : Multiplicative.ofAdd (1 : Fin 2) * Multiplicative.ofAdd 1 =
        (1 : AntipodalSign) := by decide
    fin_cases g <;> fin_cases h <;> simp [hzero, hne, hsq]

theorem antipodalSignSmul (g : AntipodalSign) (p : UnitQuadric) :
    g • p = if g = 1 then p else antipodal p := rfl

instance : IsCancelSMul AntipodalSign UnitQuadric := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro g p h
  by_contra hne
  have he : antipodal p = p := by simpa [antipodalSignSmul, hne] using h
  exact antipodalNe p he

instance : ContinuousConstSMul AntipodalSign UnitQuadric where
  continuous_const_smul g := by
    by_cases hg : g = 1
    · subst g
      simpa only [one_smul] using (show Continuous (fun x : UnitQuadric => x) from continuous_id)
    · simp only [antipodalSignSmul, hg, ite_false]
      exact continuous_subtype_val.neg.subtype_mk _

private theorem unitQuadricIsCompact : IsCompact {p : Fin 3 → ℝ | ∑ i, (p i)^2 = 1} := by
  apply (isCompact_Icc (a := fun _ : Fin 3 => (-1 : ℝ)) (b := fun _ => (1 : ℝ))).of_isClosed_subset
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
  · intro p hp
    change ∑ i, p i ^ 2 = 1 at hp
    have hb (i : Fin 3) : p i ^ 2 ≤ 1 := hp ▸
      Finset.single_le_sum (f := fun j => p j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    constructor
    · intro i
      have h := hb i
      nlinarith [sq_nonneg (p i + 1)]
    · intro i
      have h := hb i
      nlinarith [sq_nonneg (p i - 1)]

instance : CompactSpace UnitQuadric := isCompact_iff_compactSpace.mp unitQuadricIsCompact

abbrev ProjectivePlane := Quotient (MulAction.orbitRel AntipodalSign UnitQuadric)

def projectiveQuotient : UnitQuadric → ProjectivePlane := Quotient.mk''

theorem projectiveQuotientCover : IsQuotientCoveringMap projectiveQuotient AntipodalSign :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

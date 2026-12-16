import DiskPaths

open CategoryTheory MulOpposite unitInterval

private def flipSign : AntipodalSign := Multiplicative.ofAdd 1

private theorem flipSignNe : flipSign ≠ 1 := by decide

private theorem flipSignApply (p : UnitQuadric) : flipSign • p = antipodal p := by
  simp [antipodalSignSmul, flipSignNe]

private theorem projectiveQuotientAntipodal (p : UnitQuadric) :
    projectiveQuotient (antipodal p) = projectiveQuotient p := by
  apply Quotient.sound
  change antipodal p ∈ MulAction.orbit AntipodalSign p
  exact ⟨flipSign, flipSignApply p⟩

private noncomputable def diskToProjective : C(ProjectiveDisk, ProjectivePlane) :=
  (⟨projectiveQuotient, projectiveQuotientCover.continuous⟩ : C(UnitQuadric, ProjectivePlane)).comp hemisphere

noncomputable def projectiveBase : ProjectivePlane := diskToProjective diskEast

private theorem westEqEast : diskToProjective diskWest = projectiveBase := by
  change projectiveQuotient (hemisphere diskWest) = projectiveQuotient (hemisphere diskEast)
  rw [oppositeHemisphereBase, projectiveQuotientAntipodal]

private noncomputable def projectiveLoop : Path projectiveBase projectiveBase :=
  (upperDiskPath.map diskToProjective.continuous).cast rfl westEqEast.symm

private theorem lowerMapsToProjectiveLoop :
    (lowerDiskPath.map diskToProjective.continuous).cast westEqEast.symm rfl = projectiveLoop := by
  apply Path.ext
  funext t
  change projectiveQuotient (hemisphere (lowerDiskPath t)) =
    projectiveQuotient (hemisphere (upperDiskPath t))
  rw [oppositeHemispherePaths, projectiveQuotientAntipodal]

private theorem twiceProjectiveLoop :
    (upperDiskPath.trans lowerDiskPath).map diskToProjective.continuous =
      projectiveLoop.trans projectiveLoop := by
  nth_rw 2 [← lowerMapsToProjectiveLoop]
  change (upperDiskPath.trans lowerDiskPath).map diskToProjective.continuous =
    ((upperDiskPath.map diskToProjective.continuous).cast rfl westEqEast.symm).trans
      ((lowerDiskPath.map diskToProjective.continuous).cast westEqEast.symm rfl)
  rw [← Path.cast_trans, Path.cast_rfl_rfl, Path.map_trans]

theorem projectivePlaneHasTorsion :
    ∃ g : FundamentalGroup ProjectivePlane projectiveBase, g ≠ 1 ∧ g ^ 2 = 1 := by
  let g : FundamentalGroup ProjectivePlane projectiveBase :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk projectiveLoop)
  refine ⟨g, ?_, ?_⟩
  · let p : projectiveQuotient ⁻¹' {projectiveBase} := ⟨hemisphere diskEast, rfl⟩
    let lifted : C(I, UnitQuadric) := hemisphere.comp upperDiskPath.toContinuousMap
    have hg : projectiveQuotientCover.fundamentalGroupToMulOpposite p g = op flipSign := by
      apply projectiveQuotientCover.fundamentalGroupToMulOpposite_apply_mk_eq (Γ := lifted)
      · rfl
      · change hemisphere (upperDiskPath 0) = hemisphere diskEast
        rw [Path.source]
      · change hemisphere (upperDiskPath 1) = flipSign • hemisphere diskEast
        rw [Path.target, flipSignApply, oppositeHemisphereBase]
    intro he
    rw [he, map_one] at hg
    have hs : op flipSign = op (1 : AntipodalSign) := hg.symm
    exact flipSignNe (MulOpposite.op_injective hs)
  · have hh := (SimplyConnectedSpace.paths_homotopic
      (upperDiskPath.trans lowerDiskPath) (Path.refl diskEast)).map diskToProjective
    rw [twiceProjectiveLoop] at hh
    have hp : Path.Homotopic.Quotient.mk (projectiveLoop.trans projectiveLoop) =
        Path.Homotopic.Quotient.mk ((Path.refl diskEast).map diskToProjective.continuous) :=
      Quotient.sound hh
    rw [pow_two, FundamentalGroup.mul_def, FundamentalGroup.one_def]
    change FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk projectiveLoop).trans
        (Path.Homotopic.Quotient.mk projectiveLoop)) = _
    rw [← Path.Homotopic.Quotient.mk_trans, hp]
    rfl

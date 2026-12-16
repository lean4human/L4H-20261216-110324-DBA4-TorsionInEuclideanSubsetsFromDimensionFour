import Target
import ProjectiveEmbedding
import ProjectiveLoop

open CategoryTheory

private theorem fundamentalGroupRetraction
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X, Y)) (r : C(Y, X)) (h : ∀ x, r (i x) = x)
    (x : X) (g : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq r (h x) (FundamentalGroup.map i x g) = g := by
  rw [FundamentalGroup.mapOfEq_apply]
  change CategoryTheory.End.of
    (((g.toPath.map i).map r).cast (h x).symm (h x).symm) = g
  rw [← Path.Homotopic.Quotient.map_comp]
  obtain ⟨p, hp⟩ := Quotient.exists_rep g.toPath
  have hpath : ((g.toPath.map (r.comp i)).cast (h x).symm (h x).symm) = g.toPath := by
    rw [← hp]
    change Path.Homotopic.Quotient.mk
      ((p.map (r.comp i).continuous).cast (h x).symm (h x).symm) = Path.Homotopic.Quotient.mk p
    congr 1
    apply Path.ext
    funext t
    exact h (p t)
  rw [hpath]

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  obtain ⟨g, hne, hsq⟩ := projectivePlaneHasTorsion
  let e := projectiveHomeomorph d hd
  let i : C(ProjectivePlane, Set.range (projectiveInDimension d)) := ⟨e, e.continuous⟩
  let r : C(Set.range (projectiveInDimension d), ProjectivePlane) := ⟨e.symm, e.symm.continuous⟩
  let f := FundamentalGroup.map i projectiveBase
  refine ⟨Set.range (projectiveInDimension d), e projectiveBase, f g, 2, by decide, ?_, ?_⟩
  · intro h
    apply hne
    rw [← fundamentalGroupRetraction i r
      e.symm_apply_apply projectiveBase g]
    change FundamentalGroup.mapOfEq r
      (e.symm_apply_apply projectiveBase) (f g) = 1
    rw [h, map_one]
  · rw [← map_pow, hsq, map_one]

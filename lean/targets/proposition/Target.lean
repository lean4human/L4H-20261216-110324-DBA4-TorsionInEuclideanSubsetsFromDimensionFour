import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.InnerProductSpace.PiL2

def torsion37151 (d : ℕ) : Prop :=
  ∃ (S : Set (EuclideanSpace ℝ (Fin d))) (x : S) (g : FundamentalGroup S x)
    (n : ℕ), 0 < n ∧ g ≠ 1 ∧ g ^ n = 1

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 4 ≤ d → torsion37151 d
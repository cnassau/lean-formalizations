module

import LeanFormalizations.CategoryTheory.SimplicialProbeNerve
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-! These tests detect variance and collapse to a constant diagram: the two
faces of the top simplex of the actual standard interval are distinct after
applying the represented nerve. -/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial
open LeanFormalizations.CategoryTheory.SimplicialProbeNerve

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev N := (representedNerve (Type 0)).obj I
private def edge : N _⦋1⦌ := SSet.stdSimplex.objMk .id

example : N.δ 0 edge ≠ N.δ 1 edge := by
  change N.map (SimplexCategory.δ 0).op edge ≠ N.map (SimplexCategory.δ 1).op edge
  rw [representedNerve_obj_map, representedNerve_obj_map]
  intro h
  have h' := congrArg (fun v : I _⦋0⦌ => v (0 : Fin 1)) h
  change (1 : Fin 2) = 0 at h'
  exact (by decide : (1 : Fin 2) ≠ 0) h'

example : N.σ (0 : Fin 1) ≫ N.δ (Fin.castSucc (0 : Fin 1)) = 𝟙 (N _⦋0⦌) :=
  N.δ_comp_σ_self (i := (0 : Fin 1))

example : representedNerve (Type 0) ≅ 𝟭 SSet.{0} :=
  representedNerveIso (Type 0)

end

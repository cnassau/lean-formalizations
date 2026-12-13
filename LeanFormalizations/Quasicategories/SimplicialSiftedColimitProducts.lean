module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Finite products of sifted simplicial colimits

Simplicial colimits are degreewise colimits of types, so the usual simplicial
colimit functor on a sifted indexing category preserves finite products.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe u

namespace LeanFormalizations.Quasicategories

variable {J : Type u} [SmallCategory J]

/-- The usual colimit functor of sifted diagrams of simplicial sets preserves
finite products. -/
instance siftedSimplicialColimPreservesFiniteProducts [IsSifted J] :
    PreservesFiniteProducts (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}) where
  preserves n := by
    let flip := Functor.flipping (C := J) (D := SimplexCategoryᵒᵖ) (E := Type u)
    let degreewiseColim := (Functor.whiskeringRight SimplexCategoryᵒᵖ (J ⥤ Type u) (Type u)).obj
      (colim : (J ⥤ Type u) ⥤ Type u)
    let pointwiseColim := colimIsoFlipCompWhiskerColim (J := J) (K := SimplexCategoryᵒᵖ)
      (C := Type u)
    have : PreservesLimitsOfShape (Discrete (Fin n))
        (flipFunctor J SimplexCategoryᵒᵖ (Type u) ⋙ degreewiseColim) := by
      change PreservesLimitsOfShape (Discrete (Fin n)) (flip.functor ⋙ degreewiseColim)
      infer_instance
    exact preservesLimitsOfShape_of_natIso pointwiseColim.symm

/-- At each stage, the canonical binary comparison is the product of the
original two colimit legs. -/
@[reassoc]
theorem siftedSimplicialColim_prodComparison_ι [IsSifted J] (F G : J ⥤ SSet.{u}) (j : J) :
    colimit.ι (F ⊗ G) j ≫
      (prodComparisonIso (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u}) F G).hom =
    colimit.ι F j ⊗ₘ colimit.ι G j := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_fst,
      colim_map, ι_colimMap]
    exact (tensorHom_fst (colimit.ι F j) (colimit.ι G j)).symm
  · simp only [Category.assoc, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_snd,
      colim_map, ι_colimMap]
    exact (tensorHom_snd (colimit.ι F j) (colimit.ι G j)).symm

/-- The canonical unit comparison restricts to the identity at every stage of
the constant unit diagram. -/
@[reassoc]
theorem siftedSimplicialColim_terminalComparison_ι [IsSifted J] (j : J) :
    colimit.ι (𝟙_ (J ⥤ SSet.{u})) j ≫
      (preservesTerminalIso (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u})).hom =
    𝟙 (𝟙_ SSet.{u}) :=
  toUnit_unique _ _

end LeanFormalizations.Quasicategories

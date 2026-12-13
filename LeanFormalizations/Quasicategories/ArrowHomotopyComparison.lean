module

public import LeanFormalizations.Quasicategories.CylinderMappingFiber
public import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# The arrow homotopy-category comparison

Riehl–Verity, [*Elements of ∞-Category Theory*, Lemma 3.1.1(i)](https://math.jhu.edu/~eriehl/elements.pdf#page=79).
Evaluation of the interval gives a functor from the homotopy category of the
simplicial internal Hom to the arrow category of the homotopy category. For a
quasicategory, single-edge representatives give surjectivity on objects.

The proof uses Mathlib's
[product square in the homotopy category](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HoFunctorMonoidal.lean#L118-L124)
by Joël Riou (copyright (c) 2025 Joël Riou), and the
[edge constructors and induction for homotopy categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L569-L591)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro
and Emily Riehl).
Evaluation uses the
[simplicial Yoneda comparison](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L303-L345)
by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright (c) 2021 Kim Morrison),
the [simplicial vertex equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L79-L94)
by Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou), and the
[closed monoidal adjunction with the tensor unit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L452-L477)
by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou (copyright (c) 2020 Kim Morrison).
The [arrow object constructor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L61-L86)
and the [commutative square constructor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L163-L170)
are by Markus Himmel (copyright (c) 2020 Markus Himmel). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.ArrowHomotopyComparison

noncomputable section

open SSet.HomotopyCategory (homMk)

/-- The edge represented by the identity of the standard interval. -/
def intervalEdge : (Δ[1] : SSet.{u}).Edge
    (SSet.stdSimplex.obj₀Equiv.symm 0) (SSet.stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const]
      rw [← Category.id_comp (SSet.const _), SSet.yonedaEquiv_comp]
      simp)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const]
      rw [← Category.id_comp (SSet.const _), SSet.yonedaEquiv_comp]
      simp)

/-- Evaluate a vertex of the internal Hom on the interval edge. -/
def evaluatedEdge {Q : SSet.{u}} (v : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌) :
    Q.Edge ((arrowEndpoint Q 0).app _ v) ((arrowEndpoint Q 1).app _ v) :=
  (Edge.ofTruncated (intervalEdge.toTruncated.tensor (Edge.id v).toTruncated)).map
    ((ihom.ev (Δ[1] : SSet.{u})).app Q)

/-- The underlying simplex is obtained by applying actual internal-Hom evaluation. -/
theorem evaluatedEdge_edge {Q : SSet.{u}} (v : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌) :
    (evaluatedEdge v).edge =
      ((ihom.ev (Δ[1] : SSet.{u})).app Q).app _ (intervalEdge.edge, (Edge.id v).edge) :=
  rfl

/-- The evaluated simplex corresponds to the uncurried map from the interval. -/
theorem evaluatedEdge_edge_uncurry {Q : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌) :
    (evaluatedEdge v).edge =
      SSet.yonedaEquiv (uncurry' ((SSet.unitHomEquiv _).symm v)) := by
  rw [evaluatedEdge_edge, uncurry', uncurry_eq, ← Category.assoc, SSet.yonedaEquiv_comp]
  change ((ihom.ev (Δ[1] : SSet.{u})).app Q).app _ (intervalEdge.edge, (Edge.id v).edge) =
    ((ihom.ev (Δ[1] : SSet.{u})).app Q).app _
      (intervalEdge.edge, ((SSet.unitHomEquiv _).symm v).app _ PUnit.unit)
  congr 2
  change (((ihom (Δ[1] : SSet.{u})).obj Q).map (SimplexCategory.σ (0 : Fin 1)).op) v =
    (((ihom (Δ[1] : SSet.{u})).obj Q).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) v
  rw [SimplexCategory.eq_const_to_zero (SimplexCategory.σ (0 : Fin 1))]

private theorem square {Q : SSet.{u}} {v w : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌}
    (e : ((ihom (Δ[1] : SSet.{u})).obj Q).Edge v w) :
    homMk (e.map (arrowEndpoint Q 0)) ≫ homMk (evaluatedEdge w) =
      homMk (evaluatedEdge v) ≫ homMk (e.map (arrowEndpoint Q 1)) := by
  let E := mapHomotopyCategory ((ihom.ev (Δ[1] : SSet.{u})).app Q)
  -- The four sides are the two endpoint maps and the evaluated interval edges.
  have h := congrArg E.map
    (Truncated.HomotopyCategory.BinaryProduct.square intervalEdge.toTruncated e.toTruncated).symm
  change E.map (homMk _ ≫ homMk _) = E.map (homMk _ ≫ homMk _) at h
  rw [E.map_comp, E.map_comp] at h
  exact h

/-- The classes of the evaluated interval edges are natural in the two endpoint functors. -/
theorem evaluatedEdge_naturality {Q : SSet.{u}}
    {v w : ((ihom (Δ[1] : SSet.{u})).obj Q).HomotopyCategory} (f : v ⟶ w) :
    (mapHomotopyCategory (arrowEndpoint Q 0)).map f ≫
        homMk (evaluatedEdge (HomotopyCategory.objEquiv w)) =
      homMk (evaluatedEdge (HomotopyCategory.objEquiv v)) ≫
        (mapHomotopyCategory (arrowEndpoint Q 1)).map f := by
  induction f using HomotopyCategory.hom_rec with
  | homMk e => exact square e
  | comp f g hf hg =>
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    calc
      _ = _ := Category.assoc ..
      _ = _ := congrArg (_ ≫ ·) hg
      _ = _ := (Category.assoc ..).symm
      _ = _ := congrArg (· ≫ _) hf
      _ = _ := Category.assoc ..

/-- The canonical comparison from the homotopy category of the simplicial arrow object. -/
def comparison (Q : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj Q).HomotopyCategory ⥤ Arrow Q.HomotopyCategory where
  obj v := Arrow.mk (homMk (evaluatedEdge (HomotopyCategory.objEquiv v)))
  map f := Arrow.homMk ((mapHomotopyCategory (arrowEndpoint Q 0)).map f)
    ((mapHomotopyCategory (arrowEndpoint Q 1)).map f) (evaluatedEdge_naturality f)
  map_id v := Arrow.hom_ext _ _
    ((mapHomotopyCategory (arrowEndpoint Q 0)).map_id v)
    ((mapHomotopyCategory (arrowEndpoint Q 1)).map_id v)
  map_comp f g := Arrow.hom_ext _ _
    ((mapHomotopyCategory (arrowEndpoint Q 0)).map_comp f g)
    ((mapHomotopyCategory (arrowEndpoint Q 1)).map_comp f g)

/-- On a vertex, the comparison takes the homotopy class of the evaluated edge. -/
theorem comparison_obj_mk {Q : SSet.{u}} (v : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌) :
    (comparison Q).obj (HomotopyCategory.mk v) = Arrow.mk (homMk (evaluatedEdge v)) := rfl

/-- The left side of the comparison is induced by evaluation at endpoint zero. -/
theorem comparison_map_left {Q : SSet.{u}}
    {v w : ((ihom (Δ[1] : SSet.{u})).obj Q).HomotopyCategory} (f : v ⟶ w) :
    ((comparison Q).map f).left = (mapHomotopyCategory (arrowEndpoint Q 0)).map f := rfl

/-- The right side of the comparison is induced by evaluation at endpoint one. -/
theorem comparison_map_right {Q : SSet.{u}}
    {v w : ((ihom (Δ[1] : SSet.{u})).obj Q).HomotopyCategory} (f : v ⟶ w) :
    ((comparison Q).map f).right = (mapHomotopyCategory (arrowEndpoint Q 1)).map f := rfl

private theorem arrow_mk_homMk_eq_of_edge_eq {Q : SSet.{u}} {x y x' y' : Q _⦋0⦌}
    (e : Q.Edge x y) (e' : Q.Edge x' y') (h : e.edge = e'.edge) :
    Arrow.mk (homMk e) = Arrow.mk (homMk e') := by
  have hx : x = x' := e.src_eq.symm.trans ((congrArg (Q.δ 1) h).trans e'.src_eq)
  have hy : y = y' := e.tgt_eq.symm.trans ((congrArg (Q.δ 0) h).trans e'.tgt_eq)
  subst x' y'
  rw [Edge.ext h]

/-- Every arrow in the homotopy category of a quasicategory is the image of a vertex with
its given endpoints. -/
theorem comparison_obj_surjective (Q : SSet.{u}) [Q.Quasicategory] :
    Function.Surjective (comparison Q).obj := by
  intro a
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom a.hom
  let v := SSet.unitHomEquiv _ (curry' (SSet.yonedaEquiv.symm e.edge))
  refine ⟨HomotopyCategory.mk v, ?_⟩
  rw [comparison_obj_mk, ← Arrow.mk_eq a, ← he]
  apply arrow_mk_homMk_eq_of_edge_eq
  rw [evaluatedEdge_edge_uncurry, Equiv.symm_apply_apply, uncurry'_curry', Equiv.apply_symm_apply]

end

end LeanFormalizations.Quasicategories.ArrowHomotopyComparison

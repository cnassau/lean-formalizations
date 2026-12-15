module

public import LeanFormalizations.Quasicategories.KanHomotopyCategory
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers

/-!
# The canonical reverse transport class of a right fibration

For a right fibration over a simplicial set, evaluate the actual section
space of an edge at the terminal and initial vertices. In the homotopy
category of Kan complexes, invert terminal evaluation and then compose
with initial evaluation. Every strict terminal section represents this
same morphism, which is natural for maps over the base.

This is the representative formula in [Cisinski, Higher Categories and Homotopical Algebra,
Remark 4.5.3, (4.5.3.2)](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=190)
for a right-fibrant representative. It does not construct derived functors
on all of RFib or compare the class to the actual edge pullback.
-/

open CategoryTheory Limits HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.KanHomotopyCategory
open SSet

public section

/-- A right fibration's actual vertex fiber is Kan. -/
@[expose]
noncomputable def rightVertexFiber {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (v : (Δ[0] : SSet.{u}) ⟶ Y) : KanHomotopyCategory.{u} := by
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  exact ⟨pullback p v, kanComplex_pullback_of_rightFibrations p hp v⟩

/-- The actual section space of an edge in a right fibration is Kan. -/
@[expose]
noncomputable def rightEdgeSectionObj {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (g : Δ[1] ⟶ Y) : KanHomotopyCategory.{u} := by
  let : (pullback p (stdSimplex.δ (1 : Fin 2) ≫ g)).KanComplex :=
    (rightVertexFiber p hp (stdSimplex.δ 1 ≫ g)).isKan
  let : Fibration (edgeSectionEvaluation p g 1) :=
    fibration_edgeSectionEvaluation_source_of_rightFibrations p hp g
  exact ⟨sectionSpace p g, isFibrant_of_fibration (edgeSectionEvaluation p g 1)⟩

/-- The class of the actual evaluation map at the specified coface. -/
@[expose]
noncomputable def rightEdgeEvaluationClass {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (g : Δ[1] ⟶ Y) (i : Fin 2) :
    rightEdgeSectionObj p hp g ⟶ rightVertexFiber p hp (stdSimplex.δ i ≫ g) :=
  classOf (edgeSectionEvaluation p g i)

/-- Terminal evaluation is invertible in the Kan homotopy category. -/
theorem isIso_rightEdgeEvaluationClass_terminal {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (g : Δ[1] ⟶ Y) :
    IsIso (rightEdgeEvaluationClass p hp g 0) := by
  obtain ⟨s, H, hs, h₀, h₁, -⟩ := exists_coherentSection_of_rlp_monomorphisms
    (rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations p hp g)
  let A := rightEdgeSectionObj p hp g
  let B := rightVertexFiber p hp (stdSimplex.δ (0 : Fin 2) ≫ g)
  refine ⟨⟨classOf (X := B) (Y := A) s, ?_, ?_⟩⟩
  · change classOf (X := A) (Y := A) (edgeSectionEvaluation p g 0 ≫ s) = 𝟙 _
    exact (classOf_eq_iff_homotopy _ _).2 ⟨homotopyOfCoherentCylinder H h₀ h₁⟩
  · change classOf (X := B) (Y := B) (s ≫ edgeSectionEvaluation p g 0) = 𝟙 _
    exact congrArg (fun f : pullback p (stdSimplex.δ (0 : Fin 2) ≫ g) ⟶
      pullback p (stdSimplex.δ (0 : Fin 2) ≫ g) => classOf (X := B) (Y := B) f) hs

/-- The canonical reverse transport class, from the terminal fiber to the initial fiber. -/
noncomputable def reverseEdgeTransport {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (g : Δ[1] ⟶ Y) :
    rightVertexFiber p hp (stdSimplex.δ (0 : Fin 2) ≫ g) ⟶
      rightVertexFiber p hp (stdSimplex.δ (1 : Fin 2) ≫ g) :=
  letI := isIso_rightEdgeEvaluationClass_terminal p hp g
  inv (rightEdgeEvaluationClass p hp g 0) ≫ rightEdgeEvaluationClass p hp g 1

/-- Every strict terminal section represents the canonical reverse transport. -/
theorem reverseEdgeTransport_eq_of_terminalSection {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (g : Δ[1] ⟶ Y)
    (s : pullback p (stdSimplex.δ (0 : Fin 2) ≫ g) ⟶ sectionSpace p g)
    (hs : s ≫ edgeSectionEvaluation p g 0 = 𝟙 _) :
    reverseEdgeTransport p hp g = classOf (s ≫ edgeSectionEvaluation p g 1) := by
  let := isIso_rightEdgeEvaluationClass_terminal p hp g
  have he : inv (rightEdgeEvaluationClass p hp g 0) = classOf s := by
    apply (cancel_mono (rightEdgeEvaluationClass p hp g 0)).1
    rw [IsIso.inv_hom_id]
    let B := rightVertexFiber p hp (stdSimplex.δ (0 : Fin 2) ≫ g)
    change 𝟙 B = classOf (X := B) (Y := B) (s ≫ edgeSectionEvaluation p g 0)
    exact (congrArg (fun f : pullback p (stdSimplex.δ (0 : Fin 2) ≫ g) ⟶
      pullback p (stdSimplex.δ (0 : Fin 2) ≫ g) => classOf (X := B) (Y := B) f) hs).symm
  unfold reverseEdgeTransport
  rw [he]
  rfl

/-- Maps over the same base commute with the canonical reverse transport. -/
theorem reverseEdgeTransport_natural {X Z Y : SSet.{u}}
    (p : X ⟶ Y) (hp : rightFibrations p) (q : Z ⟶ Y) (hq : rightFibrations q)
    (f : X ⟶ Z) (hf : f ≫ q = p) (g : Δ[1] ⟶ Y) :
    reverseEdgeTransport p hp g ≫
       (classOf (vertexFiberMap p q f hf (stdSimplex.δ (1 : Fin 2) ≫ g)) :
        rightVertexFiber p hp (stdSimplex.δ (1 : Fin 2) ≫ g) ⟶
        rightVertexFiber q hq (stdSimplex.δ (1 : Fin 2) ≫ g)) =
     (classOf (vertexFiberMap p q f hf (stdSimplex.δ (0 : Fin 2) ≫ g)) :
        rightVertexFiber p hp (stdSimplex.δ (0 : Fin 2) ≫ g) ⟶
        rightVertexFiber q hq (stdSimplex.δ (0 : Fin 2) ≫ g)) ≫ reverseEdgeTransport q hq g := by
  let m : rightEdgeSectionObj p hp g ⟶ rightEdgeSectionObj q hq g :=
    classOf (sectionSpacePostcompose p q f hf g)
  let b (i : Fin 2) : rightVertexFiber p hp (stdSimplex.δ i ≫ g) ⟶
      rightVertexFiber q hq (stdSimplex.δ i ≫ g) :=
    classOf (vertexFiberMap p q f hf (stdSimplex.δ i ≫ g))
  have square (i : Fin 2) :
      m ≫ rightEdgeEvaluationClass q hq g i = rightEdgeEvaluationClass p hp g i ≫ b i := by
    let A := rightEdgeSectionObj p hp g
    let B := rightVertexFiber q hq (stdSimplex.δ i ≫ g)
    change classOf (X := A) (Y := B)
        (sectionSpacePostcompose p q f hf g ≫ edgeSectionEvaluation q g i) =
      classOf (X := A) (Y := B)
        (edgeSectionEvaluation p g i ≫ vertexFiberMap p q f hf (stdSimplex.δ i ≫ g))
    exact congrArg
      (fun e : sectionSpace p g ⟶ pullback q (stdSimplex.δ i ≫ g) =>
        classOf (X := A) (Y := B) e)
      (sectionSpacePostcompose_edgeSectionEvaluation p q f hf g i)
  let := isIso_rightEdgeEvaluationClass_terminal p hp g
  let := isIso_rightEdgeEvaluationClass_terminal q hq g
  have hInv : inv (rightEdgeEvaluationClass p hp g 0) ≫ m =
      b 0 ≫ inv (rightEdgeEvaluationClass q hq g 0) := by
    apply (cancel_mono (rightEdgeEvaluationClass q hq g 0)).1
    rw [Category.assoc, square, IsIso.inv_hom_id_assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  change (inv (rightEdgeEvaluationClass p hp g 0) ≫ rightEdgeEvaluationClass p hp g 1) ≫ b 1 =
     b 0 ≫ inv (rightEdgeEvaluationClass q hq g 0) ≫ rightEdgeEvaluationClass q hq g 1
  rw [Category.assoc, ← square, ← Category.assoc, hInv, Category.assoc]

end
end LeanFormalizations.Quasicategories.KanHomotopyCategory

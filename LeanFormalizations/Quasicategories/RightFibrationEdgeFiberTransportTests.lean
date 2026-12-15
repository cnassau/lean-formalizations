module

import LeanFormalizations.Quasicategories.RightFibrationEdgeFiberTransport

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RightFibrationEdgeFiberTransportTest
open SSet

private theorem distinct_cofaces :
    (stdSimplex.δ.{0} (1 : Fin 2) : Δ[0] ⟶ Δ[1]) ≠ stdSimplex.δ (0 : Fin 2) := by
  intro heq
  have hinj := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ Δ[1] =>
    stdSimplex.obj₀Equiv (f.app _ (stdSimplex.obj₀Equiv.symm 0))) heq
  exact (by decide : (0 : Fin 2) ≠ 1) hinj

abbrev WalkingArrow := (Δ[1] : SSet.{0})

theorem walkingArrowSourceTargetDistinct
    (b : pullback (𝟙 WalkingArrow) (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 WalkingArrow) ⟶
      pullback (𝟙 WalkingArrow) (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 WalkingArrow)) :
    b ≫ edgeVertexFiberInclusion (𝟙 WalkingArrow) (𝟙 WalkingArrow) 1 ≠
      edgeVertexFiberInclusion (𝟙 WalkingArrow) (𝟙 WalkingArrow) 0 := by
  intro h
  let pt : (Δ[0] : SSet.{0}) ⟶ pullback (𝟙 WalkingArrow) (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 WalkingArrow) :=
    pullback.lift (stdSimplex.δ 0) (𝟙 _) rfl
  have e := congrArg (fun k => pt ≫ k ≫ pullback.snd (𝟙 WalkingArrow) (𝟙 WalkingArrow)) h
  simp only [Category.assoc, edgeVertexFiberInclusion_snd] at e
  have e' : (pt ≫ b ≫ pullback.snd _ _) ≫ stdSimplex.δ 1 =
      (pt ≫ pullback.snd _ _) ≫ stdSimplex.δ 0 := by
    simpa only [Category.assoc] using e
  rw [show pt ≫ b ≫ pullback.snd _ _ = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
    show pt ≫ pullback.snd _ _ = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _,
    Category.id_comp, Category.id_comp] at e'
  exact distinct_cofaces e'

theorem walkingArrowSourceTargetHomotopy :
    ∃ s : pullback (𝟙 WalkingArrow) (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 WalkingArrow) ⟶
      sectionSpace (𝟙 WalkingArrow) (𝟙 WalkingArrow),
      Nonempty (SSet.Homotopy
        ((s ≫ edgeSectionEvaluation (𝟙 WalkingArrow) (𝟙 WalkingArrow) 1) ≫
          edgeVertexFiberInclusion (𝟙 WalkingArrow) (𝟙 WalkingArrow) 1)
        (edgeVertexFiberInclusion (𝟙 WalkingArrow) (𝟙 WalkingArrow) 0)) ∧
      (s ≫ edgeSectionEvaluation (𝟙 WalkingArrow) (𝟙 WalkingArrow) 1) ≫
        edgeVertexFiberInclusion (𝟙 WalkingArrow) (𝟙 WalkingArrow) 1 ≠
          edgeVertexFiberInclusion (𝟙 WalkingArrow) (𝟙 WalkingArrow) 0 := by
  obtain ⟨s, _, h⟩ := exists_rightFibrationEdgeFiberTransportHomotopy (𝟙 WalkingArrow)
    (rightFibrations.of_isIso _) (𝟙 WalkingArrow)
  exact ⟨s, h, walkingArrowSourceTargetDistinct _⟩

#print axioms edgeVertexFiberInclusion
#print axioms edgeVertexFiberInclusion_fst
#print axioms edgeVertexFiberInclusion_snd
#print axioms edgeSectionFamilyIntoPullback
#print axioms edgeSectionFamilyIntoPullback_endpoint
#print axioms edgeSectionFamilyIntoPullbackHomotopy
#print axioms edgeSectionFamilyIntoPullbackHomotopy_projection
#print axioms exists_rightFibrationEdgeFiberTransportHomotopy
#print axioms walkingArrowSourceTargetDistinct
#print axioms walkingArrowSourceTargetHomotopy

end LeanFormalizations.Quasicategories.RightFibrationEdgeFiberTransportTest

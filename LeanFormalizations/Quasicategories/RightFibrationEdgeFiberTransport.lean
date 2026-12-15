module

public import LeanFormalizations.Quasicategories.EdgeTransport
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import LeanFormalizations.Quasicategories.CylinderMappingFiber

/-!
# Edge-fiber transport in the actual pullback of a right fibration

For an edge `g : Δ[1] ⟶ Y`, a section family of `p : X ⟶ Y` has both
endpoint restrictions in the actual edge pullback `X ×_Y Δ[1]`. For a
right fibration, terminal evaluation admits a section. The resulting
terminal-to-initial fiber map, followed by the initial-fiber inclusion, is
ordinarily simplicially homotopic to the terminal-fiber inclusion.

This is the local triangle in [Cisinski, *Higher Categories and
Homotopical Algebra*, Lemma 4.6.9, p. 179](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=195).
We do not identify it with derived base change in `RFib(Y)` or prove
Theorem 4.6.10. Coindex `1` selects the initial vertex; coindex `0`
selects the terminal vertex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories
open SSet

/-- The strict vertex fiber includes into the strict edge pullback. -/
noncomputable def edgeVertexFiberInclusion {X Y : SSet.{u}} (p : X ⟶ Y)
     (g : Δ[1] ⟶ Y) (i : Fin 2) : pullback p (stdSimplex.δ i ≫ g) ⟶ pullback p g :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ stdSimplex.δ i)
    (by rw [Category.assoc, pullback.condition])

@[reassoc (attr := simp)]
theorem edgeVertexFiberInclusion_fst {X Y : SSet.{u}} (p : X ⟶ Y)
    (g : Δ[1] ⟶ Y) (i : Fin 2) :
    edgeVertexFiberInclusion p g i ≫ pullback.fst p g =
      pullback.fst p (stdSimplex.δ i ≫ g) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem edgeVertexFiberInclusion_snd {X Y : SSet.{u}} (p : X ⟶ Y)
    (g : Δ[1] ⟶ Y) (i : Fin 2) :
    edgeVertexFiberInclusion p g i ≫ pullback.snd p g =
      pullback.snd p (stdSimplex.δ i ≫ g) ≫ stdSimplex.δ i :=
  pullback.lift_snd _ _ _

/-- Uncurry the section family and retain the edge coordinate as the second projection. -/
noncomputable def edgeSectionFamilyIntoPullback {X Y K : SSet.{u}} (p : X ⟶ Y)
    (g : Δ[1] ⟶ Y) (h : K ⟶ sectionSpace p g) : Δ[1] ⊗ K ⟶ pullback p g :=
  pullback.lift (sectionSpaceHomEquiv p g K h).val (fst Δ[1] K)
    (sectionSpaceHomEquiv p g K h).property

/-- The endpoint restriction agrees as a map to the pullback, not only after projection to `X`. -/
theorem edgeSectionFamilyIntoPullback_endpoint {X Y K : SSet.{u}} (p : X ⟶ Y)
    (g : Δ[1] ⟶ Y) (i : Fin 2) (h : K ⟶ sectionSpace p g) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
      stdSimplex.δ i ▷ K ≫ edgeSectionFamilyIntoPullback p g h =
    h ≫ edgeSectionEvaluation p g i ≫ edgeVertexFiberInclusion p g i := by
  apply pullback.hom_ext
  · simp only [Category.assoc, edgeSectionFamilyIntoPullback, edgeVertexFiberInclusion,
      pullback.lift_fst]
    exact (edgeSectionEvaluation_fst_eq_family p g i h).symm
  · simp only [Category.assoc, edgeSectionFamilyIntoPullback, edgeVertexFiberInclusion,
      pullback.lift_snd]
    let a : K ⟶ (Δ[0] : SSet.{u}) :=
      h ≫ edgeSectionEvaluation p g i ≫ pullback.snd p (stdSimplex.δ i ≫ g)
    have ha : a = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, ← Category.assoc]
    change _ = a ≫ stdSimplex.δ i
    rw [ha, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      ← Category.assoc, CartesianMonoidalCategory.lift_fst]

private theorem leftCylinderEndpoint_eq_coface (i : Fin 2) (K : SSet.{u}) :
    leftCylinderEndpoint i K =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ stdSimplex.δ i.rev ▷ K := by
  fin_cases i <;> apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const, SSet.comp_const]

/-- A section family gives a simplicial homotopy from the included initial evaluation
to the included terminal evaluation, with the original edge parameter. -/
noncomputable def edgeSectionFamilyIntoPullbackHomotopy {X Y K : SSet.{u}} (p : X ⟶ Y)
    (g : Δ[1] ⟶ Y) (h : K ⟶ sectionSpace p g) :
    SSet.Homotopy (h ≫ edgeSectionEvaluation p g 1 ≫ edgeVertexFiberInclusion p g 1)
      (h ≫ edgeSectionEvaluation p g 0 ≫ edgeVertexFiberInclusion p g 0) where
  h := (β_ K Δ[1]).hom ≫ edgeSectionFamilyIntoPullback p g h
  h₀ := by
    rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint,
      leftCylinderEndpoint_eq_coface, Category.assoc]
    exact edgeSectionFamilyIntoPullback_endpoint p g 1 h
  h₁ := by
    rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint,
      leftCylinderEndpoint_eq_coface, Category.assoc]
    exact edgeSectionFamilyIntoPullback_endpoint p g 0 h
  rel := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim

/-- The family into the edge pullback retains its cylinder parameter. -/
theorem edgeSectionFamilyIntoPullbackHomotopy_projection {X Y K : SSet.{u}} (p : X ⟶ Y)
    (g : Δ[1] ⟶ Y) (h : K ⟶ sectionSpace p g) :
    (edgeSectionFamilyIntoPullbackHomotopy p g h).h ≫ pullback.snd p g = snd K Δ[1] := by
  change ((β_ K Δ[1]).hom ≫ edgeSectionFamilyIntoPullback p g h) ≫ pullback.snd p g = _
  simp [edgeSectionFamilyIntoPullback, Category.assoc]

/-- Choosing a section at the terminal vertex gives the reverse transport,
whose included composite is homotopic to the terminal inclusion. -/
theorem exists_rightFibrationEdgeFiberTransportHomotopy {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : rightFibrations p) (g : Δ[1] ⟶ Y) :
    ∃ s : pullback p (stdSimplex.δ (0 : Fin 2) ≫ g) ⟶ sectionSpace p g,
      s ≫ edgeSectionEvaluation p g 0 = 𝟙 _ ∧
      Nonempty (SSet.Homotopy
        ((s ≫ edgeSectionEvaluation p g 1) ≫ edgeVertexFiberInclusion p g 1)
        (edgeVertexFiberInclusion p g 0)) := by
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms
    (rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations p hp g)
  refine ⟨s, hs, ⟨?_⟩⟩
  have H := edgeSectionFamilyIntoPullbackHomotopy p g s
  rw [← Category.assoc s (edgeSectionEvaluation p g 0), hs, Category.id_comp] at H
  simpa only [Category.assoc] using H

end LeanFormalizations.Quasicategories

module

public import LeanFormalizations.Quasicategories.CoherentInnerHornCobaseChange
public import LeanFormalizations.Quasicategories.FixedObjectSimplicialInitialLabels
public import LeanFormalizations.Quasicategories.SimplicialCategoryOrderedHomRetract
public import LeanFormalizations.Quasicategories.SimplicialCoconeHomTransfiniteAnodyne
public import LeanFormalizations.Quasicategories.WellOrderedCellAttachments

/-!
# Ordered Homs of a realized simultaneous inner-horn attachment

Refine the given simultaneous attachment into its original individual cells.
Bijective initial object maps give common labels at all stages. Ordinary
anodyneness of the realized successor Homs gives ordinary anodyneness on
actual ordered Homs of the supplied simultaneous attachment.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory
open scoped Simplicial

universe u t

namespace LeanFormalizations.Quasicategories.CoherentWeight

open RightMappingComparison FixedObjectSimplicialEnrichment

attribute [local instance] enrichedFunctorCategory

noncomputable section

variable {R : SSet.{u} ⥤ SCat.{u}} [PreservesColimits R]

private theorem anodyneExtensions_realizedPushoutHom_of_innerHornInclusions
    (e : SSet.stdSimplex ⋙ R ≅ ordinals.{u}) {A B X Y : SSet.{u}}
    {ι : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {f : X ⟶ Y}
    (hι : SSet.innerHornInclusions ι) (square : IsPushout ι a b f) (x y : R.obj X) :
    SSet.anodyneExtensions ((R.map f).map x y) := by
  let : PreservesColimitsOfSize.{0, 0} R := preservesSmallestColimits_of_preservesColimits R
  simp only [SSet.innerHornInclusions_eq_iSup, MorphismProperty.iSup_iff] at hι
  obtain ⟨n, ⟨i⟩⟩ := hι
  exact anodyneExtensions_realizedInnerHornCobaseChangeHom e i.1 i.2.1 i.2.2 square x y

/-- A given simultaneous family of generating inner horns induces an ordinary
Kan anodyne map on the literal realized Hom of each ordered pair of old objects. -/
theorem anodyneExtensions_realizedAttachCellsHom (e : SSet.stdSimplex ⋙ R ≅ ordinals.{u})
    (v : R ⋙ objects ≅ vertices) {T : Type t} {A B : T → SSet.{u}}
    {g : ∀ i, A i ⟶ B i} {X Y : SSet.{u}} {f : X ⟶ Y}
    (c : AttachCells.{u} g f) (hgen : ∀ i, SSet.innerHornInclusions (g i)) (x y : R.obj X) :
    SSet.anodyneExtensions ((R.map f).map x y) := by
  let : LinearOrder c.ι := c.cellIndexLinearOrder
  let : WellFoundedLT c.ι := c.cellIndexWellFoundedLT
  let J := WithTop c.ι
  let : OrderBot J := WellFoundedLT.toOrderBot _
  let : SuccOrder J := SuccOrder.ofLinearWellFoundedLT _
  let : PreservesWellOrderContinuousOfShape J R := ⟨fun _ _ ↦ inferInstance⟩
  let D := c.wellOrderedDiagram
  let F := D ⋙ R
  let : F.IsWellOrderContinuous :=
    inferInstanceAs ((c.wellOrderedDiagram ⋙ R).IsWellOrderContinuous)
  let S : Cocone F := R.mapCocone c.wellOrderedCocone
  have hS : IsColimit S := isColimitOfPreserves R c.wellOrderedCocone_isColimit
  have generators : MorphismProperty.ofHoms g ≤ SSet.innerAnodyneExtensions := by
    intro U V q hq
    obtain ⟨i⟩ := hq
    rw [SSet.innerAnodyneExtensions_eq_llp_rlp]
    exact MorphismProperty.le_llp_rlp _ _ (hgen i)
  have partialAnodyne (s : Set c.ι) : SSet.innerAnodyneExtensions (c.partialBase s) :=
    (MorphismProperty.pushouts_le_iff.mpr (MorphismProperty.coproducts_le_iff.mpr generators)) _
      (c.partialAttachCells s).pushouts_coproducts
  let E := c.wellOrderedDiagramBotIso.symm
  have eBase : E.hom = c.partialBase (c.cellsBefore (⊥ : J)) := c.wellOrderedDiagramBotIso_inv
  let hi : IsInitial (⊥ : J) := isInitialBot
  have initialAnodyne (j : J) : SSet.innerAnodyneExtensions (D.map (hi.to j)) := by
    apply (SSet.innerAnodyneExtensions.cancel_left_of_respectsIso E.hom _).mp
    have h := (congrArg (· ≫ D.map (hi.to j)) eBase).trans
      (c.partialBase_transition (c.cellsBefore.monotone (bot_le : (⊥ : J) ≤ j)))
    exact (congrArg (fun k ↦ SSet.innerAnodyneExtensions k) h).mpr
      (partialAnodyne (c.cellsBefore j))
  let lab := initialObjectLabels hi F
    (fun j ↦ bijective_obj_coherentRealization_innerAnodyne v (initialAnodyne j))
  have labelBot (z : F.obj (⊥ : J)) : stageLabels F lab ⊥ z = z := by
    change (F.map (hi.to ⊥)).obj z = z
    have h : hi.to ⊥ = 𝟙 (⊥ : J) := Subsingleton.elim _ _
    rw [h, F.map_id]
    rfl
  let ex : F.obj (⊥ : J) := (R.map E.hom).obj x
  let ey : F.obj (⊥ : J) := (R.map E.hom).obj y
  have successor (j : J) (hj : ¬ IsMax j) :
      SSet.anodyneExtensions (wellOrderSuccessorHomMap F lab j ex ey) := by
    have h : SSet.anodyneExtensions ((F.map (homOfLE (Order.le_succ j))).map
        (stageLabels F lab j ex) (stageLabels F lab j ey)) := by
      cases j using WithTop.recTopCoe with
      | top => exact (hj isMax_top).elim
      | coe i =>
          exact anodyneExtensions_realizedPushoutHom_of_innerHornInclusions e (hgen (c.π i))
            (c.wellOrderedDiagram_isPushout_succ i) _ _
    unfold wellOrderSuccessorHomMap homMap
    exact SSet.anodyneExtensions.comp_mem _ _ h (SSet.anodyneExtensions.of_isIso _)
  have initialHom := anodyneExtensions_initialHomTransfiniteCoconeLeg F lab S hS ex ey successor
  have originalMarks : SSet.anodyneExtensions ((S.ι.app ⊥).map ex ey) := by
    let statement (a b : F.obj (⊥ : J)) := SSet.anodyneExtensions ((S.ι.app ⊥).map a b)
    exact (congrArg₂ statement (labelBot ex) (labelBot ey)).mp initialHom
  let eArrow : Arrow.mk (R.map f) ≅ Arrow.mk (S.ι.app ⊥) :=
    Arrow.isoMk' _ _ (R.mapIso E) (Iso.refl _) (by
      change R.map E.hom ≫ R.map (c.wellOrderedCocone.ι.app ⊥) = R.map f ≫ 𝟙 _
      exact ((R.map_comp _ _).symm.trans (congrArg R.map c.wellOrderedComposition.fac)).trans
        (Category.comp_id _).symm)
  exact orderedHomAnodyne_of_retract (Retract.ofIso eArrow) x y originalMarks

end
end LeanFormalizations.Quasicategories.CoherentWeight

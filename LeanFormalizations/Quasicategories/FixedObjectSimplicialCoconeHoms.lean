module

public import LeanFormalizations.Quasicategories.CoherentInnerHornRealization
public import LeanFormalizations.Quasicategories.FixedObjectSimplicialDiagram

/-!
# Ordered Homs of a labelled simplicial-category colimit

For a small sifted simplicial-category diagram with natural constant labels, each
ordered Hom of a given ambient colimit is a colimit of the actual stage Homs. The
ambient cocone legs give the Hom cocone legs with exactly the two endpoint transports.
This is the colimit comparison needed for the weak-saturation argument in HTT Lemma 2.2.5.2.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace LeanFormalizations.Quasicategories.FixedObjectSimplicialEnrichment

open RightMappingComparison

noncomputable section

attribute [local instance] enrichedFunctorCategory

variable {J C : Type u} [SmallCategory J] [IsSifted J]
  (F : J ⥤ SCat.{u}) (labels : (Functor.const J).obj C ≅ F ⋙ objects)

/-- Regard the original cocone as a cocone on the normalized diagram. -/
abbrev fixedObjectAmbientCocone (S : Cocone F) :
    Cocone (fixedObjectDiagram F labels ⋙ toSmallSimplicialCategories) :=
  (Cocone.precompose (fixedObjectDiagramIso F labels).hom).obj S

/-- The common value of the original cocone legs on each constant label. -/
@[expose]
def labelledCoconeObjects (S : Cocone F) : C → S.pt :=
  ambientCoconeObjects (fixedObjectDiagram F labels) (fixedObjectAmbientCocone F labels S)

/-- Each original cocone leg sends the labelled object to its common image. -/
theorem labelledCoconeObjects_ι_app (S : Cocone F) (j : J) (x : C) :
    (S.ι.app j).obj (stageLabels F labels j x) = labelledCoconeObjects F labels S x :=
  congrFun (ambientCoconeObjects_eq (fixedObjectDiagram F labels)
    (fixedObjectAmbientCocone F labels S) j) x

/-- The ordered Hom cocone of an ambient cocone, at the common images of two labels. -/
@[expose]
def orderedHomCocone (S : Cocone F) (x y : C) :
    Cocone (homDiagram (fixedObjectDiagram F labels) x y) :=
  (homFunctor x y).mapCocone (ambientCoconeOnFixedObjects (fixedObjectDiagram F labels)
    (fixedObjectAmbientCocone F labels S))

/-- The ordered Hom cocone leg is the original enriched leg map, with both its
endpoint images identified with the corresponding common labels. -/
theorem orderedHomCocone_ι_app (S : Cocone F) (j : J) (x y : C) :
    (orderedHomCocone F labels S x y).ι.app j =
      homMap (S.ι.app j) (labelledCoconeObjects_ι_app F labels S j x)
        (labelledCoconeObjects_ι_app F labels S j y) := by
  change Map.map _ x y = _
  rw [ambientCoconeOnFixedObjects_ι_map]
  change (𝟙 _ ≫ (S.ι.app j).map (stageLabels F labels j x) (stageLabels F labels j y)) ≫
      eqToHom _ = _
  rw [Category.id_comp]
  rfl

/-- The ordered Homs of the specified ambient colimit are the corresponding
ordinary simplicial colimits, with the original cocone legs. -/
def orderedHomCoconeIsColimit (S : Cocone F) (hS : IsColimit S) (x y : C) :
    IsColimit (orderedHomCocone F labels S x y) := by
  let G := fixedObjectDiagram F labels
  let T := fixedObjectAmbientCocone F labels S
  let hT : IsColimit T := (IsColimit.precomposeHomEquiv (fixedObjectDiagramIso F labels) S).symm hS
  let hG := siftedColimitIsColimitInSimplicialCategories G
  let e := IsColimit.coconePointUniqueUpToIso hG hT
  let H := orderedHomCocone F labels S x y
  letI : IsIso (colimit.desc (homDiagram G x y) H) := by
    change IsIso (colimit.desc (homDiagram G x y)
      ((homFunctor x y).mapCocone (ambientCoconeOnFixedObjects G T)))
    rw [← siftedColimitIsColimitInSimplicialCategories_desc_homMap G T x y]
    exact CoherentWeight.isIso_homMap_iso e
      (congrFun (siftedColimitIsColimitInSimplicialCategories_desc_obj G T) x)
      (congrFun (siftedColimitIsColimitInSimplicialCategories_desc_obj G T) y)
  exact (colimit.isColimit (homDiagram G x y)).ofIsoColimit
    (Cocone.ext (asIso (colimit.desc (homDiagram G x y) H)) (fun j ↦ colimit.ι_desc H j))

end
end LeanFormalizations.Quasicategories.FixedObjectSimplicialEnrichment

module

public import LeanFormalizations.Quasicategories.FixedObjectSimplicialColimit
public import LeanFormalizations.Quasicategories.RightMappingComparison

/-!
# Fixed-object sifted colimits in small simplicial categories

An ambient cocone on a fixed-object diagram has a common object map because the
sifted index is connected. Reindexing the target enrichment along that map turns
the cocone into a fixed-object cocone. Its colimit therefore also computes the
colimit in the ordinary category of small simplicial categories.

This gives the fixed-object Hom calculation used with the simplicial-category
colimits discussed before HTT Example 1.1.5.9 and in HTT Lemma 2.2.5.2.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace LeanFormalizations.Quasicategories.FixedObjectSimplicialEnrichment

open RightMappingComparison

noncomputable section

attribute [local instance] enrichedFunctorCategory

variable {C : Type u}

/-- Bundle the given set of objects together with its specified enrichment. -/
abbrev asSmallSimplicialCategory (A : FixedObjectSimplicialEnrichment.{u} C) : SCat.{u} :=
  @EnrichedCat.of SSet.{u} _ _ C A

/-- Send an enrichment and a fixed-object map to the corresponding small
simplicial category and enriched functor. -/
abbrev toSmallSimplicialCategories : FixedObjectSimplicialEnrichment.{u} C ⥤ SCat.{u} where
  obj := asSmallSimplicialCategory
  map f := Map.toEnrichedFunctor f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The target enrichment pulled back along an arbitrary object function. -/
@[expose, instance_reducible]
def reindex (D : SCat.{u}) (objects : C → D) : FixedObjectSimplicialEnrichment.{u} C where
  Hom x y := objects x ⟶[SSet.{u}] objects y
  id x := CategoryTheory.eId SSet.{u} (objects x)
  comp x y z := CategoryTheory.eComp SSet.{u} (objects x) (objects y) (objects z)
  id_comp x y := CategoryTheory.e_id_comp SSet.{u} (objects x) (objects y)
  comp_id x y := CategoryTheory.e_comp_id SSet.{u} (objects x) (objects y)
  assoc w x y z := CategoryTheory.e_assoc SSet.{u} (objects w) (objects x) (objects y) (objects z)

private def intoOriginalTarget {A : FixedObjectSimplicialEnrichment.{u} C}
    {D : SCat.{u}} {objects : C → D} (f : A ⟶ reindex D objects) :
    asSmallSimplicialCategory A ⟶ D where
  obj := objects
  map := f.map
  map_id := f.map_id
  map_comp := f.map_comp

private theorem intoOriginalTarget_injective {A : FixedObjectSimplicialEnrichment.{u} C}
    {D : SCat.{u}} {objects : C → D} :
    Function.Injective (intoOriginalTarget (A := A) (objects := objects)) := by
  intro f g e
  cases f
  cases g
  injection e
  congr

private theorem intoOriginalTarget_precomp {A B : FixedObjectSimplicialEnrichment.{u} C}
    {D : SCat.{u}} {objects : C → D} (f : A ⟶ B) (g : B ⟶ reindex D objects) :
    intoOriginalTarget (f ≫ g) = toSmallSimplicialCategories.map f ≫ intoOriginalTarget g := by
  rfl

/-- Restrict an enriched functor to a fixed-object map along its given object function. -/
@[expose]
def ontoReindexing {A : FixedObjectSimplicialEnrichment.{u} C}
    {D : SCat.{u}} (f : asSmallSimplicialCategory A ⟶ D) {objects : C → D}
    (h : f.obj = objects) : A ⟶ reindex D objects := by
  subst objects
  exact { map := f.map, map_id := f.map_id, map_comp := f.map_comp }

private theorem intoOriginalTarget_ontoReindexing {A : FixedObjectSimplicialEnrichment.{u} C}
    {D : SCat.{u}} (f : asSmallSimplicialCategory A ⟶ D) {objects : C → D}
    (h : f.obj = objects) :
    intoOriginalTarget (ontoReindexing f h) = f := by
  subst objects
  cases f
  rfl

/-- The reindexed map is the original Hom map with its given endpoint labels. -/
theorem ontoReindexing_map {A : FixedObjectSimplicialEnrichment.{u} C}
    {D : SCat.{u}} (f : asSmallSimplicialCategory A ⟶ D) {objects : C → D}
    (h : f.obj = objects) (x y : C) :
    Map.map (ontoReindexing f h) x y =
      homMap f (congrFun h x) (congrFun h y) := by
  subst objects
  exact (Category.comp_id _).symm

variable {J : Type u} [SmallCategory J] [IsSifted J]
  (F : J ⥤ FixedObjectSimplicialEnrichment.{u} C)

private def chosenStage : J :=
  Classical.choice inferInstance

/-- The common object map of the ambient cocone, read at any stage. -/
def ambientCoconeObjects (S : Cocone (F ⋙ toSmallSimplicialCategories)) : C → S.pt :=
  (S.ι.app (chosenStage (J := J))).obj

/-- Every original cocone leg sends each object to its common image. -/
theorem ambientCoconeObjects_eq (S : Cocone (F ⋙ toSmallSimplicialCategories)) (j : J) :
    (S.ι.app j).obj = ambientCoconeObjects F S := by
  funext x
  exact constant_of_preserves_morphisms (α := S.pt) (fun k ↦ (S.ι.app k).obj x) (fun j k f ↦ by
    exact (congrArg (fun G : (F ⋙ toSmallSimplicialCategories).obj j ⟶ S.pt ↦ G.obj x)
      (S.w f)).symm) j (chosenStage (J := J))

/-- Pull the ambient cocone's target enrichment back along its original
common object map to obtain a cocone on the fixed objects. -/
abbrev ambientCoconeOnFixedObjects (S : Cocone (F ⋙ toSmallSimplicialCategories)) : Cocone F where
  pt := reindex S.pt (ambientCoconeObjects F S)
  ι :=
    { app j := ontoReindexing (S.ι.app j) (ambientCoconeObjects_eq F S j)
      naturality j k f := by
        have e : F.map f ≫ ontoReindexing (S.ι.app k) (ambientCoconeObjects_eq F S k) =
            ontoReindexing (S.ι.app j) (ambientCoconeObjects_eq F S j) := by
          apply intoOriginalTarget_injective
          rw [intoOriginalTarget_precomp, intoOriginalTarget_ontoReindexing,
            intoOriginalTarget_ontoReindexing]
          exact S.w f
        exact e.trans (Category.comp_id _).symm }

/-- The reindexed ambient cocone leg acts on Homs by the original leg with its
two endpoint images identified with the common ones. -/
theorem ambientCoconeOnFixedObjects_ι_map (S : Cocone (F ⋙ toSmallSimplicialCategories))
    (j : J) (x y : C) :
    Map.map ((ambientCoconeOnFixedObjects F S).ι.app j) x y =
      homMap (S.ι.app j) (congrFun (ambientCoconeObjects_eq F S j) x)
        (congrFun (ambientCoconeObjects_eq F S j) y) :=
  ontoReindexing_map _ _ _ _

/-- The actual fixed-object colimit cocone is colimiting also in the ordinary
category of small simplicial categories. -/
noncomputable def siftedColimitIsColimitInSimplicialCategories :
    IsColimit (toSmallSimplicialCategories.mapCocone (siftedColimitCocone F)) where
  desc S := intoOriginalTarget
    ((siftedColimitIsColimit F).desc (ambientCoconeOnFixedObjects F S))
  fac S j := by
    change toSmallSimplicialCategories.map ((siftedColimitCocone F).ι.app j) ≫ _ = _
    rw [← intoOriginalTarget_precomp, IsColimit.fac]
    exact intoOriginalTarget_ontoReindexing _ _
  uniq S f h := by
    have objectEq : f.obj = ambientCoconeObjects F S :=
      congrArg (fun G : (F ⋙ toSmallSimplicialCategories).obj (chosenStage (J := J)) ⟶ S.pt ↦ G.obj)
        (h (chosenStage (J := J)))
    rw [← intoOriginalTarget_ontoReindexing f objectEq]
    apply congrArg intoOriginalTarget
    refine (siftedColimitIsColimit F).uniq (ambientCoconeOnFixedObjects F S)
      (ontoReindexing f objectEq) ?_
    intro j
    apply intoOriginalTarget_injective
    rw [intoOriginalTarget_precomp, intoOriginalTarget_ontoReindexing]
    exact (h j).trans (intoOriginalTarget_ontoReindexing _ _).symm

/-- The ambient colimit mediator uses the common map on the original objects. -/
theorem siftedColimitIsColimitInSimplicialCategories_desc_obj
    (S : Cocone (F ⋙ toSmallSimplicialCategories)) :
    ((siftedColimitIsColimitInSimplicialCategories F).desc S).obj = ambientCoconeObjects F S := by
  let j := chosenStage (J := J)
  have eq := congrArg (fun G : (F ⋙ toSmallSimplicialCategories).obj j ⟶ S.pt ↦ G.obj)
      ((siftedColimitIsColimitInSimplicialCategories F).fac S j)
  exact eq

/-- On each ordered Hom the ambient colimit mediator is the ordinary
simplicial colimit mediator to the reindexed target. -/
theorem siftedColimitIsColimitInSimplicialCategories_desc_homMap
    (S : Cocone (F ⋙ toSmallSimplicialCategories)) (x y : C) :
    homMap ((siftedColimitIsColimitInSimplicialCategories F).desc S)
        (congrFun (siftedColimitIsColimitInSimplicialCategories_desc_obj F S) x)
        (congrFun (siftedColimitIsColimitInSimplicialCategories_desc_obj F S) y) =
      colimit.desc (homDiagram F x y) ((homFunctor x y).mapCocone (ambientCoconeOnFixedObjects F S)) := by
  exact (Category.comp_id _).trans (siftedColimitIsColimit_desc_map F _ _ _)

end
end LeanFormalizations.Quasicategories.FixedObjectSimplicialEnrichment

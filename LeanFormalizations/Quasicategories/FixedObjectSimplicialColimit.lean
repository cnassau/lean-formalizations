module

public import LeanFormalizations.Quasicategories.SimplicialSiftedColimitProducts
public import Mathlib.CategoryTheory.Enriched.Basic

/-!
# Sifted colimits of simplicial enrichments on fixed objects

For diagrams with a fixed object type, the Hom diagrams first give an
enrichment in the functor category of simplicial sets. Transporting along
the Cartesian monoidal colimit functor computes the colimit on every Hom.
This supplies the fixed-object Hom calculation for the simplicial-category
colimits discussed before HTT Example 1.1.5.9 and used in HTT Lemma 2.2.5.2.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe u v

namespace LeanFormalizations.Quasicategories

/-- Simplicial enrichments of a specified object type. -/
abbrev FixedObjectSimplicialEnrichment (C : Type v) :=
  EnrichedCategory SSet.{u} C

namespace FixedObjectSimplicialEnrichment

variable {C : Type v}

/-- The Hom data of an enriched functor whose object map is the identity. -/
@[ext]
structure Map (A B : FixedObjectSimplicialEnrichment.{u} C) where
  /-- The simplicial map on each ordered pair of objects. -/
  map (x y : C) : A.Hom x y ⟶ B.Hom x y
  /-- Preservation of the original simplicial identity. -/
  map_id (x : C) : A.id x ≫ map x x = B.id x
  /-- Preservation of the original simplicial composition. -/
  map_comp (x y z : C) :
    A.comp x y z ≫ map x z = (map x y ⊗ₘ map y z) ≫ B.comp x y z

attribute [reassoc] Map.map_id Map.map_comp

instance : Category (FixedObjectSimplicialEnrichment.{u} C) where
  Hom := Map
  id A := {
    map := fun x y ↦ 𝟙 (A.Hom x y)
    map_id := fun x ↦ Category.comp_id _
    map_comp := fun x y z ↦ by simp }
  comp f g := {
    map := fun x y ↦ f.map x y ≫ g.map x y
    map_id := fun x ↦ by rw [f.map_id_assoc, g.map_id]
    map_comp := fun x y z ↦ by
      rw [f.map_comp_assoc, g.map_comp, tensorHom_comp_tensorHom_assoc] }
  id_comp f := by
    apply Map.ext
    funext x y
    exact Category.id_comp _
  comp_id f := by
    apply Map.ext
    funext x y
    exact Category.comp_id _
  assoc f g h := by
    apply Map.ext
    funext x y
    exact Category.assoc _ _ _

@[simp]
theorem id_map (A : FixedObjectSimplicialEnrichment.{u} C) (x y : C) :
    Map.map (𝟙 A) x y = 𝟙 (A.Hom x y) := rfl

@[simp]
theorem comp_map {A B D : FixedObjectSimplicialEnrichment.{u} C}
    (f : A ⟶ B) (g : B ⟶ D) (x y : C) :
    Map.map (f ≫ g) x y = Map.map f x y ≫ Map.map g x y := rfl

/-- Regard a fixed-object morphism as the enriched functor with the identity object map. -/
@[expose]
def Map.toEnrichedFunctor {A B : FixedObjectSimplicialEnrichment.{u} C} (f : A ⟶ B) :
    @EnrichedFunctor SSet.{u} _ _ C A C B :=
  @EnrichedFunctor.mk SSet.{u} _ _ C A C B id f.map f.map_id f.map_comp

@[simp]
theorem Map.toEnrichedFunctor_obj {A B : FixedObjectSimplicialEnrichment.{u} C}
    (f : A ⟶ B) (x : C) : @EnrichedFunctor.obj SSet.{u} _ _ C A C B (Map.toEnrichedFunctor f) x = x :=
  rfl

/-- Evaluation on one ordered pair of objects. -/
abbrev homFunctor (x y : C) : FixedObjectSimplicialEnrichment.{u} C ⥤ SSet.{u} where
  obj A := A.Hom x y
  map f := Map.map f x y
  map_id _ := rfl
  map_comp _ _ := rfl

variable {J : Type u} [SmallCategory J] (F : J ⥤ FixedObjectSimplicialEnrichment.{u} C)

/-- The diagram of original simplicial Homs for the indicated pair. -/
abbrev homDiagram (x y : C) : J ⥤ SSet.{u} :=
  F ⋙ homFunctor x y

/-- Regard a fixed-object diagram as an enrichment in diagrams of simplicial sets. -/
@[expose, instance_reducible]
def diagramEnrichment : EnrichedCategory (J ⥤ SSet.{u}) C where
  Hom := homDiagram F
  id x := {
    app j := (F.obj j).id x
    naturality _ _ f := by
      change 𝟙 _ ≫ (F.obj _).id x = (F.obj _).id x ≫ (Map.map (F.map f) x x)
      rw [Category.id_comp, (Map.map_id (F.map f) x)] }
  comp x y z := {
    app j := (F.obj j).comp x y z
    naturality _ _ f := (Map.map_comp (F.map f) x y z).symm }
  id_comp x y := by
    ext j : 2
    exact (F.obj j).id_comp x y
  comp_id x y := by
    ext j : 2
    exact (F.obj j).comp_id x y
  assoc w x y z := by
    ext j : 2
    exact (F.obj j).assoc w x y z

variable [IsSifted J]

private noncomputable abbrev colimitFunctor := (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u})

private noncomputable local instance : (colimitFunctor (J := J)).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts (colimitFunctor (J := J))

/-- The colimit enrichment, with the same objects and the usual simplicial
colimit as each Hom. -/
@[expose, instance_reducible]
noncomputable def siftedColimit : FixedObjectSimplicialEnrichment.{u} C :=
  let L := (colim : (J ⥤ SSet.{u}) ⥤ SSet.{u})
  letI : L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts L
  letI := diagramEnrichment F
  let E : EnrichedCategory SSet.{u} (TransportEnrichment L C) := inferInstance
  { E with Hom := fun x y ↦ colimit (homDiagram F x y) }

/-- The Hom of the colimit is the ordinary simplicial colimit at the chosen pair. -/
theorem siftedColimit_hom (x y : C) :
    (siftedColimit F).Hom x y = colimit (homDiagram F x y) := rfl

private theorem unit_colimit_ι (j : J) :
    colimit.ι (𝟙_ (J ⥤ SSet.{u})) j = Functor.LaxMonoidal.ε (colimitFunctor (J := J)) := by
  rw [Functor.Monoidal.ε_of_cartesianMonoidalCategory]
  apply (cancel_mono (preservesTerminalIso (colimitFunctor (J := J))).hom).mp
  rw [siftedSimplicialColim_terminalComparison_ι, Iso.inv_hom_id]
  rfl

private theorem tensor_colimit_ι (A B : J ⥤ SSet.{u}) (j : J) :
    (colimit.ι A j ⊗ₘ colimit.ι B j) ≫ Functor.LaxMonoidal.μ colimitFunctor A B =
      colimit.ι (A ⊗ B) j := by
  rw [Functor.Monoidal.μ_of_cartesianMonoidalCategory, ← siftedSimplicialColim_prodComparison_ι]
  change (colimit.ι (A ⊗ B) j ≫ (prodComparisonIso colimitFunctor A B).hom) ≫
    (prodComparisonIso colimitFunctor A B).inv = colimit.ι (A ⊗ B) j
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem stage_id (j : J) (x : C) :
    (F.obj j).id x ≫ colimit.ι (homDiagram F x x) j = (siftedColimit F).id x := by
  change _ = Functor.LaxMonoidal.ε (colimitFunctor (J := J)) ≫
    colimitFunctor.map ((diagramEnrichment F).id x)
  rw [← unit_colimit_ι j, colim_map, ι_colimMap]
  rfl

private theorem stage_comp (j : J) (x y z : C) :
    (F.obj j).comp x y z ≫ colimit.ι (homDiagram F x z) j =
      (colimit.ι (homDiagram F x y) j ⊗ₘ colimit.ι (homDiagram F y z) j) ≫
        (siftedColimit F).comp x y z := by
  change _ = _ ≫ (Functor.LaxMonoidal.μ colimitFunctor
    (homDiagram F x y) (homDiagram F y z) ≫
    colimitFunctor.map ((diagramEnrichment F).comp x y z))
  rw [← Category.assoc, tensor_colimit_ι, colim_map]
  exact (ι_colimMap ((diagramEnrichment F).comp x y z) j).symm

/-- The cocone with the original simplicial colimit legs on Homs. -/
@[expose]
noncomputable def siftedColimitCocone : Cocone F where
  pt := siftedColimit F
  ι := {
    app j := {
      map x y := colimit.ι (homDiagram F x y) j
      map_id := by exact stage_id F j
      map_comp := by exact stage_comp F j }
    naturality j k f := by
      apply Map.ext
      funext x y
      exact (colimit.w (homDiagram F x y) f).trans
        (Category.id_comp (colimit.ι (homDiagram F x y) j)).symm }

@[simp]
theorem siftedColimitCocone_ι_map (j : J) (x y : C) :
    Map.map ((siftedColimitCocone F).ι.app j) x y = colimit.ι (homDiagram F x y) j :=
  rfl

private abbrev homCocone (S : Cocone F) (x y : C) : Cocone (homDiagram F x y) :=
  (homFunctor x y).mapCocone S

private noncomputable abbrev siftedColimitDesc (S : Cocone F) : siftedColimit F ⟶ S.pt where
  map x y := colimit.desc _ (homCocone F S x y)
  map_id x := by
    obtain ⟨j⟩ : Nonempty J := inferInstance
    rw [← stage_id F j x, Category.assoc, colimit.ι_desc]
    exact Map.map_id (S.ι.app j) x
  map_comp x y z := by
    let A := homDiagram F x y
    let B := homDiagram F y z
    let comparison := (prodComparisonIso colimitFunctor A B).hom
    apply (cancel_epi comparison).mp
    apply colimit.hom_ext
    intro j
    have testLeg : colimit.ι (A ⊗ B) j ≫ comparison =
        colimit.ι A j ⊗ₘ colimit.ι B j := by
      exact siftedSimplicialColim_prodComparison_ι A B j
    rw [← Category.assoc, testLeg, ← Category.assoc, testLeg]
    let Sxy := homCocone F S x y
    let Syz := homCocone F S y z
    let Sxz := homCocone F S x z
    change (colimit.ι A j ⊗ₘ colimit.ι B j) ≫
        (siftedColimit F).comp x y z ≫ colimit.desc _ Sxz =
      (colimit.ι A j ⊗ₘ colimit.ι B j) ≫
        (colimit.desc _ Sxy ⊗ₘ colimit.desc _ Syz) ≫ S.pt.comp x y z
    rw [← Category.assoc, ← stage_comp F j x y z, Category.assoc, colimit.ι_desc,
      tensorHom_comp_tensorHom_assoc, colimit.ι_desc, colimit.ι_desc]
    exact Map.map_comp (S.ι.app j) x y z

/-- The cocone with its actual simplicial Hom legs is colimiting among
simplicial enrichments of the fixed object type. -/
noncomputable def siftedColimitIsColimit : IsColimit (siftedColimitCocone F) where
  desc := siftedColimitDesc F
  fac S j := by
    apply Map.ext
    funext x y
    exact colimit.ι_desc (homCocone F S x y) j
  uniq S m hm := by
    apply Map.ext
    funext x y
    apply colimit.hom_ext
    intro j
    change colimit.ι (homDiagram F x y) j ≫ m.map x y =
      colimit.ι (homDiagram F x y) j ≫ colimit.desc _ (homCocone F S x y)
    rw [colimit.ι_desc]
    exact congrArg (fun f : F.obj j ⟶ S.pt ↦ Map.map f x y) (hm j)

/-- The mediator of the enriched cocone is the ordinary simplicial colimit
mediator on each Hom. -/
theorem siftedColimitIsColimit_desc_map (S : Cocone F) (x y : C) :
    Map.map ((siftedColimitIsColimit F).desc S) x y =
      colimit.desc (homDiagram F x y) ((homFunctor x y).mapCocone S) := by
  apply colimit.hom_ext
  intro j
  rw [colimit.ι_desc]
  exact congrArg (fun f : F.obj j ⟶ S.pt ↦ Map.map f x y) ((siftedColimitIsColimit F).fac S j)

end FixedObjectSimplicialEnrichment
end LeanFormalizations.Quasicategories

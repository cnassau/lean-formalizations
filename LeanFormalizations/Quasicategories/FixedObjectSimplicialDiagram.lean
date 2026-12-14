module

public import LeanFormalizations.Quasicategories.FixedObjectSimplicialColimitAmbient

/-!
# Diagrams of simplicial categories with constant object labels

A natural identification of the object diagram with a constant type lets us
reindex the enrichment at each stage along its original object labels. The
resulting diagram acts identically on the common type of objects and is
naturally isomorphic to the original diagram in small simplicial categories.

The comparison preserves the original ordered Hom maps used in the
weak-saturation argument in HTT Lemma 2.2.5.2.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace LeanFormalizations.Quasicategories.FixedObjectSimplicialEnrichment

open RightMappingComparison

noncomputable section

attribute [local instance] enrichedFunctorCategory

variable {C : Type u} {D : SCat.{u}}

/-- The enriched functor from the reindexed category acts by the given
object function and the identity on each reindexed Hom. -/
@[expose]
def reindexComparison (objects : C → D) : asSmallSimplicialCategory (reindex D objects) ⟶ D where
  obj := objects
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} (objects x) (objects y) (objects z) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} (objects x) (objects y) (objects z)
    simp

private theorem transport_id {a a' : D} (h : a = a') :
    eId SSet.{u} a ≫ eqToHom (show (a ⟶[SSet.{u}] a) = (a' ⟶[SSet.{u}] a') by rw [h]) =
      eId SSet.{u} a' := by
  subst a'
  exact Category.comp_id _

private theorem transport_comp {a a' b b' c c' : D}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    eComp SSet.{u} a b c ≫
        eqToHom (show (a ⟶[SSet.{u}] c) = (a' ⟶[SSet.{u}] c') by rw [ha, hc]) =
      (eqToHom (show (a ⟶[SSet.{u}] b) = (a' ⟶[SSet.{u}] b') by rw [ha, hb]) ⊗ₘ
        eqToHom (show (b ⟶[SSet.{u}] c) = (b' ⟶[SSet.{u}] c') by rw [hb, hc])) ≫
        eComp SSet.{u} a' b' c' := by
  subst a' b' c'
  simp

/-- Reindexing along an equivalence of object types gives a strict
isomorphism of the original small simplicial categories. -/
@[expose]
def reindexIso (e : C ≃ D) : asSmallSimplicialCategory (reindex D e) ≅ D where
  hom := reindexComparison e
  inv :=
    { obj := e.symm
      map x y := eqToHom (show (x ⟶[SSet.{u}] y) =
        (e (e.symm x) ⟶[SSet.{u}] e (e.symm y)) by rw [e.apply_symm_apply x, e.apply_symm_apply y])
      map_id x := by exact transport_id (e.apply_symm_apply x).symm
      map_comp x y z := by
        exact transport_comp (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm
          (e.apply_symm_apply z).symm }
  hom_inv_id := by
    refine EnrichedFunctor.ext (C := asSmallSimplicialCategory (reindex D e))
      (D := asSmallSimplicialCategory (reindex D e)) SSet.{u} (fun x ↦ e.symm_apply_apply x) ?_
    intro x y
    have h : (e x ⟶[SSet.{u}] e y) = (e (e.symm (e x)) ⟶[SSet.{u}] e (e.symm (e y))) := by
      rw [e.apply_symm_apply (e x), e.apply_symm_apply (e y)]
    change (𝟙 _ ≫ eqToHom h) ≫ eqToHom h.symm = 𝟙 _
    simp
  inv_hom_id := by
    refine EnrichedFunctor.ext (C := D) (D := D) SSet.{u}
      (fun x ↦ e.apply_symm_apply x) ?_
    intro x y
    have h : (x ⟶[SSet.{u}] y) = (e (e.symm x) ⟶[SSet.{u}] e (e.symm y)) := by
      rw [e.apply_symm_apply x, e.apply_symm_apply y]
    change (eqToHom h ≫ 𝟙 _) ≫ eqToHom h.symm = 𝟙 _
    simp

private theorem ontoReindexing_comp {A : FixedObjectSimplicialEnrichment.{u} C}
    (f : asSmallSimplicialCategory A ⟶ D) {objects : C → D} (h : f.obj = objects) :
    toSmallSimplicialCategories.map (ontoReindexing f h) ≫ reindexComparison objects = f := by
  subst objects
  apply EnrichedFunctor.ext _ (fun _ ↦ rfl)
  intro x y
  change (f.map x y ≫ 𝟙 _) ≫ 𝟙 _ = f.map x y
  simp

private theorem map_injective {A B : FixedObjectSimplicialEnrichment.{u} C}
    {f g : A ⟶ B} (h : toSmallSimplicialCategories.map f = toSmallSimplicialCategories.map g) :
    f = g := by
  cases f
  cases g
  injection h
  congr

variable {J : Type u} [SmallCategory J]
  (F : J ⥤ SCat.{u}) (labels : (Functor.const J).obj C ≅ F ⋙ RightMappingComparison.objects)

/-- The original stage labels as an equivalence of object types. -/
abbrev stageLabels (j : J) : C ≃ F.obj j :=
  CategoryTheory.Iso.toEquiv (labels.app j)

/-- The original transition functor takes each stage label to the same label at the new stage. -/
theorem stageLabels_naturality {j k : J} (f : j ⟶ k) :
    (fun x ↦ (F.map f).obj (stageLabels F labels j x)) = stageLabels F labels k := by
  funext x
  exact (congr($(labels.hom.naturality f) x)).symm

/-- The original transition functor between the two reindexed stages. -/
@[expose]
def reindexedTransition {j k : J} (f : j ⟶ k) :
    reindex (F.obj j) (stageLabels F labels j) ⟶ reindex (F.obj k) (stageLabels F labels k) :=
  ontoReindexing (reindexComparison (stageLabels F labels j) ≫ F.map f)
    (by exact stageLabels_naturality F labels f)

private theorem reindexedTransition_comm {j k : J} (f : j ⟶ k) :
    toSmallSimplicialCategories.map (reindexedTransition F labels f) ≫
        reindexComparison (stageLabels F labels k) =
      reindexComparison (stageLabels F labels j) ≫ F.map f :=
  ontoReindexing_comp _ _

/-- The diagram of simplicial enrichments on the fixed type of original
labels. -/
@[expose]
def fixedObjectDiagram : J ⥤ FixedObjectSimplicialEnrichment.{u} C where
  obj j := reindex (F.obj j) (stageLabels F labels j)
  map f := reindexedTransition F labels f
  map_id j := by
    apply map_injective
    apply (cancel_mono (reindexIso (stageLabels F labels j)).hom).mp
    change toSmallSimplicialCategories.map (reindexedTransition F labels (𝟙 j)) ≫
        reindexComparison (stageLabels F labels j) =
      𝟙 _ ≫ reindexComparison (stageLabels F labels j)
    rw [reindexedTransition_comm, F.map_id, Category.comp_id, Category.id_comp]
  map_comp := by
    intro i j k f g
    apply map_injective
    apply (cancel_mono (reindexIso (stageLabels F labels k)).hom).mp
    change toSmallSimplicialCategories.map (reindexedTransition F labels (f ≫ g)) ≫
        reindexComparison (stageLabels F labels k) =
      (toSmallSimplicialCategories.map (reindexedTransition F labels f) ≫
        toSmallSimplicialCategories.map (reindexedTransition F labels g)) ≫
          reindexComparison (stageLabels F labels k)
    calc
      _ = reindexComparison (stageLabels F labels i) ≫ F.map (f ≫ g) :=
        reindexedTransition_comm F labels (f ≫ g)
      _ = reindexComparison (stageLabels F labels i) ≫ (F.map f ≫ F.map g) :=
        congrArg (_ ≫ ·) (F.map_comp f g)
      _ = (reindexComparison (stageLabels F labels i) ≫ F.map f) ≫ F.map g :=
        (Category.assoc _ _ _).symm
      _ = (toSmallSimplicialCategories.map (reindexedTransition F labels f) ≫
          reindexComparison (stageLabels F labels j)) ≫ F.map g :=
        congrArg (· ≫ F.map g) (reindexedTransition_comm F labels f).symm
      _ = toSmallSimplicialCategories.map (reindexedTransition F labels f) ≫
          (reindexComparison (stageLabels F labels j) ≫ F.map g) :=
        Category.assoc _ _ _
      _ = toSmallSimplicialCategories.map (reindexedTransition F labels f) ≫
          (toSmallSimplicialCategories.map (reindexedTransition F labels g) ≫
            reindexComparison (stageLabels F labels k)) :=
        congrArg (_ ≫ ·) (reindexedTransition_comm F labels g).symm
      _ = _ := (Category.assoc _ _ _).symm

/-- The fixed-object image diagram is naturally isomorphic to the original
simplicial-category diagram. -/
@[expose]
def fixedObjectDiagramIso : fixedObjectDiagram F labels ⋙ toSmallSimplicialCategories ≅ F :=
  NatIso.ofComponents (fun j ↦ reindexIso (stageLabels F labels j))
    (by intro j k f; exact reindexedTransition_comm F labels f)

/-- The component at each stage sends a label to its prescribed original object. -/
theorem fixedObjectDiagramIso_hom_app_obj (j : J) (x : C) :
    ((fixedObjectDiagramIso F labels).hom.app j).obj x = stageLabels F labels j x := rfl

/-- The component at each stage is the identity on its corresponding
original ordered Hom. -/
theorem fixedObjectDiagramIso_hom_app_map (j : J) (x y : C) :
    ((fixedObjectDiagramIso F labels).hom.app j).map x y = 𝟙 _ := rfl

/-- The fixed-object transition uses the original transition's Hom action at
the two prescribed labels. -/
theorem fixedObjectDiagram_map_homMap {j k : J} (f : j ⟶ k) (x y : C) :
    Map.map ((fixedObjectDiagram F labels).map f) x y =
      homMap (F.map f) (congrFun (stageLabels_naturality F labels f) x)
        (congrFun (stageLabels_naturality F labels f) y) := by
  rw [show (fixedObjectDiagram F labels).map f = reindexedTransition F labels f from rfl]
  unfold reindexedTransition
  rw [ontoReindexing_map]
  change (𝟙 _ ≫ (F.map f).map (stageLabels F labels j x) (stageLabels F labels j y)) ≫
       eqToHom _ = _
  rw [Category.id_comp]
  rfl

end
end LeanFormalizations.Quasicategories.FixedObjectSimplicialEnrichment

module

public import LeanFormalizations.InfinityCosmos.CosmologicalFunctor
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

/-! Original definitions from Riehl–Verity, Elements, Definitions 1.2.2 and 1.3.8. -/

@[expose] public section

open CategoryTheory Enriched Limits MonoidalCategory SimplicialCategory
open scoped Simplicial

universe u v w

namespace LeanFormalizations
open InfinityCosmos

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]

namespace InfinityCosmos

/-- Equivalence as in Definition 1.2.2, tested by the action of
postcomposition on each simplicial representable. -/
def IsRepresentableEquivalence {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ T : C, SSet.categoricalEquivalences ((eCoyoneda SSet.{v} T).map f)

/-- Every isomorphism induces isomorphisms on all simplicial representables. -/
theorem IsRepresentableEquivalence.of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] :
    IsRepresentableEquivalence f :=
  fun _ ↦ SSet.categoricalEquivalences.of_isIso _

/-- The enriched hom action intertwines postcomposition with the action of
the underlying ordinary functor. -/
theorem eCoyoneda_map_naturality (F : EnrichedFunctor SSet.{v} C D)
    (T : C) {X Y : C} (f : X ⟶ Y) :
    (eCoyoneda SSet.{v} T).map f ≫ F.map T Y =
      F.map T X ≫ (eCoyoneda SSet.{v} (F.obj T)).map ((underlyingFunctor F).map f) := by
  have hv : eHomEquiv SSet.{v} ((underlyingFunctor F).map f) =
      eHomEquiv SSet.{v} f ≫ F.map X Y := by
    change eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm _) = _
    exact Equiv.apply_symm_apply _ _
  change eHomWhiskerLeft SSet.{v} T f ≫ F.map T Y =
    F.map T X ≫ eHomWhiskerLeft SSet.{v} (F.obj T) ((underlyingFunctor F).map f)
  unfold eHomWhiskerLeft
  rw [Category.assoc, Category.assoc, F.map_comp, whiskerLeft_comp_tensorHom_assoc,
    rightUnitor_inv_comp_tensorHom_assoc, ← hv]
  rfl

/-- A local equivalence reflects equivalences detected by all simplicial
representables. Only the representables at image objects are needed. -/
theorem IsRepresentableEquivalence.of_map (F : EnrichedFunctor SSet.{v} C D)
    (hF : ∀ A B, SSet.categoricalEquivalences (F.map A B))
    {X Y : C} (f : X ⟶ Y) (hf : IsRepresentableEquivalence ((underlyingFunctor F).map f)) :
    IsRepresentableEquivalence f := by
  intro T
  apply SSet.categoricalEquivalences.of_postcomp _ _ (hF T Y)
  erw [eCoyoneda_map_naturality F T f]
  exact SSet.categoricalEquivalences.comp_mem _ _ (hF T X) (hf (F.obj T))

end InfinityCosmos

/-- A cosmological biequivalence in the sense of Definition 1.3.8. -/
structure CosmologicalFunctor.IsBiequivalence {K : InfinityCosmos C} {L : InfinityCosmos D}
    (F : CosmologicalFunctor K L) : Prop where
  /-- Every target is equivalent to the image of an object of the source. -/
  essSurj : ∀ Y : D, ∃ X : C, ∃ f : (underlyingFunctor F.enriched).obj X ⟶ Y,
    IsRepresentableEquivalence f
  /-- Every simplicial hom comparison is a categorical equivalence. -/
  localEquivalence : ∀ X Y, SSet.categoricalEquivalences (F.enriched.map X Y)

end LeanFormalizations

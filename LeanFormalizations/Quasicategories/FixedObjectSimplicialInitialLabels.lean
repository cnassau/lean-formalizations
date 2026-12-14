module

public import LeanFormalizations.Quasicategories.CoherentRealizationInnerAnodyne
public import LeanFormalizations.Quasicategories.FixedObjectSimplicialDiagram

/-!
# Constant labels from an initial stage

If the arrows from an initial stage of a simplicial-category diagram are bijective on
objects, those arrows give natural constant labels for the whole diagram. For coherent
realization, inner-anodyne maps supply the bijections and the natural vertex comparison
lets the labels be the vertices of the original initial simplicial set. These labels give
the input to the fixed-object comparison in the weak-saturation argument of HTT Lemma 2.2.5.2.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u w w'

namespace LeanFormalizations.Quasicategories.FixedObjectSimplicialEnrichment

open RightMappingComparison

noncomputable section

attribute [local instance] enrichedFunctorCategory

variable {J : Type w} [Category.{w'} J] {i : J} (hi : IsInitial i)

/-- The actual arrows from the initial stage give natural constant object labels
when their object functions are bijective. -/
@[expose]
def initialObjectLabels (F : J ⥤ SCat.{u})
    (h : ∀ j, Function.Bijective (F.map (hi.to j)).obj) :
    (Functor.const J).obj (F.obj i : Type u) ≅ F ⋙ objects :=
  NatIso.ofComponents (fun j ↦ (Equiv.ofBijective (F.map (hi.to j)).obj (h j)).toIso) (by
    intro j k f
    ext x
    change (F.map (hi.to k)).obj x = (F.map f).obj ((F.map (hi.to j)).obj x)
    have square := F.map_comp (hi.to j) f
    rw [hi.hom_ext (hi.to j ≫ f) (hi.to k)] at square
    exact congrArg (fun g ↦ g.obj x) square)

/-- At each stage the label is the image under the original arrow from the initial stage. -/
theorem initialObjectLabels_hom_app (F : J ⥤ SCat.{u})
    (h : ∀ j, Function.Bijective (F.map (hi.to j)).obj) (j : J) (x : F.obj i) :
    (initialObjectLabels hi F h).hom.app j x = (F.map (hi.to j)).obj x := rfl

variable (X : J ⥤ SSet.{u}) (R : SSet.{u} ⥤ SCat.{u})
  (v : R ⋙ objects ≅ vertices) (h : ∀ j, SSet.innerAnodyneExtensions (X.map (hi.to j)))

/-- The vertices at the initial stage give natural labels for the actual realized diagram
when the arrows out of the initial stage are inner anodyne. -/
@[expose]
def initialRealizationLabels :
    (Functor.const J).obj ((X.obj i) _⦋0⦌) ≅ (X ⋙ R) ⋙ objects :=
  (Functor.const J).mapIso (v.app (X.obj i)).symm ≪≫
    initialObjectLabels hi (X ⋙ R) (fun j ↦
      CoherentWeight.bijective_obj_coherentRealization_innerAnodyne v (h j))

/-- A label at any stage is the realized vertex of the original simplicial image of that label. -/
theorem initialRealizationLabels_hom_app (j : J) (x : (X.obj i) _⦋0⦌) :
    (initialRealizationLabels hi X R v h).hom.app j x =
      vertex R v ((X.map (hi.to j)).app (op ⦋0⦌) x) :=
  vertex_map R v (X.map (hi.to j)) x

end
end LeanFormalizations.Quasicategories.FixedObjectSimplicialEnrichment

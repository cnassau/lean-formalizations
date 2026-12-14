module

public import LeanFormalizations.Quasicategories.FixedObjectSimplicialCoconeHoms
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Sequential stability of ordinary anodyneness on ordered Homs

For a sequence with natural constant object labels, ordinary anodyneness on each
original successor Hom map implies ordinary anodyneness on the first Hom leg of a
given ambient colimit. The target endpoints are the original images under that leg.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace LeanFormalizations.Quasicategories.FixedObjectSimplicialEnrichment

open RightMappingComparison

noncomputable section

attribute [local instance] enrichedFunctorCategory

variable {C : Type u} (F : ℕ ⥤ SCat.{u}) (labels : (Functor.const ℕ).obj C ≅ F ⋙ objects)

/-- An original sequence arrow sends a stage label to the same label at the next stage. -/
theorem sequentialStageLabels_naturality {j k : ℕ} (f : j ⟶ k) (x : C) :
    (F.map f).obj (labels.hom.app j x) = labels.hom.app k x :=
  (labels.hom.naturality_apply f x).symm

/-- The ordinary Hom map of the original successor arrow at two given labels. -/
@[expose]
def sequentialSuccessorHomMap (n : ℕ) (x y : C) :
    (@EnrichedCategory.Hom SSet.{u} _ _ (F.obj n) _ (labels.hom.app n x) (labels.hom.app n y)) ⟶
      (@EnrichedCategory.Hom SSet.{u} _ _ (F.obj (n + 1)) _
        (labels.hom.app (n + 1) x) (labels.hom.app (n + 1) y)) :=
  homMap (F.map (homOfLE (Nat.le_succ n)))
    (sequentialStageLabels_naturality F labels (homOfLE (Nat.le_succ n)) x)
    (sequentialStageLabels_naturality F labels (homOfLE (Nat.le_succ n)) y)

/-- The original first Hom leg of a given ambient colimit exhibits a sequential
composition of ordinary anodyne maps when the given successor Hom maps are ordinary anodyne. -/
def initialHomLegSequentialComposition (S : Cocone F) (hS : IsColimit S) (x y : C)
    (h : ∀ n, SSet.anodyneExtensions (sequentialSuccessorHomMap F labels n x y)) :
    SSet.anodyneExtensions.TransfiniteCompositionOfShape ℕ
      ((S.ι.app 0).map (labels.hom.app 0 x) (labels.hom.app 0 y)) := by
  let e : ℕ ≌ AsSmall.{u} ℕ := AsSmall.equiv
  letI : IsSifted ℕ := IsFiltered.isSifted
  letI : IsSifted (AsSmall.{u} ℕ) := IsSifted.isSifted_of_equiv e.symm
  let G := e.inverse ⋙ F
  let lab : (Functor.const (AsSmall.{u} ℕ)).obj C ≅ G ⋙ objects :=
    Functor.isoWhiskerLeft e.inverse labels ≪≫ (Functor.associator e.inverse F objects).symm
  let T := S.whisker e.inverse
  let H := orderedHomCocone G lab T x y
  let H' := H.whisker e.functor
  let hH := orderedHomCoconeIsColimit G lab T (hS.whiskerEquivalence e.symm) x y
  have hx := labelledCoconeObjects_ι_app G lab T (e.functor.obj 0) x
  have hy := labelledCoconeObjects_ι_app G lab T (e.functor.obj 0) y
  let targetEq : H'.pt =
      ((S.ι.app 0).obj (labels.hom.app 0 x) ⟶[SSet.{u}]
        (S.ι.app 0).obj (labels.hom.app 0 y)) := by
    change (labelledCoconeObjects G lab T x ⟶[SSet.{u}] labelledCoconeObjects G lab T y) = _
    exact (congrArg₂ (fun a b : S.pt ↦ a ⟶[SSet.{u}] b) hx hy).symm
  let i := eqToIso targetEq
  refine {
    F := e.functor ⋙ homDiagram (fixedObjectDiagram G lab) x y
    isoBot := Iso.refl _
    incl := (H'.extend i.hom).ι
    isColimit := (hH.whiskerEquivalence e).ofIsoColimit (Cocone.ext i fun _ ↦ rfl)
    fac := ?_
    map_mem := ?_ }
  · change 𝟙 _ ≫ ((orderedHomCocone G lab T x y).ι.app (e.functor.obj 0) ≫ i.hom) = _
    rw [Category.id_comp, orderedHomCocone_ι_app]
    let f := (S.ι.app 0).map (labels.hom.app 0 x) (labels.hom.app 0 y)
    change (f ≫ eqToHom targetEq.symm) ≫ eqToHom targetEq = f
    simp
  · intro n _
    change SSet.anodyneExtensions (Map.map ((fixedObjectDiagram G lab).map
      (e.functor.map (homOfLE (Nat.le_succ n)))) x y)
    rw [fixedObjectDiagram_map_homMap]
    exact h n

/-- Ordinary anodyneness on the original successor Hom maps gives ordinary
anodyneness on the original first Hom leg of the specified ambient colimit. -/
theorem anodyneExtensions_initialHomCoconeLeg (S : Cocone F) (hS : IsColimit S) (x y : C)
    (h : ∀ n, SSet.anodyneExtensions (sequentialSuccessorHomMap F labels n x y)) :
    SSet.anodyneExtensions ((S.ι.app 0).map (labels.hom.app 0 x) (labels.hom.app 0 y)) := by
  let : SSet.anodyneExtensions.IsStableUnderTransfiniteCompositionOfShape ℕ := by
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    infer_instance
  exact SSet.anodyneExtensions.transfiniteCompositionsOfShape_le ℕ _
    (initialHomLegSequentialComposition F labels S hS x y h).mem

end
end LeanFormalizations.Quasicategories.FixedObjectSimplicialEnrichment

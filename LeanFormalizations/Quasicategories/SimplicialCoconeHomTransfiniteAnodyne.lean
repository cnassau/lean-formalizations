module

public import LeanFormalizations.Quasicategories.FixedObjectSimplicialCoconeHoms
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

/-!
# Transfinite stability of ordinary anodyneness on ordered Homs

For a well-order-continuous simplicial-category diagram with natural constant
object labels, the original ordered Hom diagram is itself well-order-continuous.
Ordinary anodyneness of the original successor Hom maps then gives ordinary
anodyneness of the literal first Hom leg of a specified ambient colimit.
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace LeanFormalizations.Quasicategories.FixedObjectSimplicialEnrichment

open RightMappingComparison

noncomputable section

attribute [local instance] enrichedFunctorCategory

variable {J C : Type u} [LinearOrder J] [OrderBot J]
  (F : J ⥤ SCat.{u}) (labels : (Functor.const J).obj C ≅ F ⋙ objects)

/-- At a genuine limit stage, the original ordered Hom cocone is colimiting,
with the original earlier enriched legs and both original endpoint images. -/
def orderedHomCoconeAtLimitIsColimit [F.IsWellOrderContinuous] (j : J)
    (hj : Order.IsSuccLimit j) (x y : C) :
    IsColimit ((Set.principalSegIio j).cocone (homDiagram (fixedObjectDiagram F labels) x y)) := by
  let : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
  let : IsSifted (Set.Iio j) := IsFiltered.isSifted
  let i := (Set.principalSegIio j).monotone.functor
  let G := i ⋙ F
  let lab : (Functor.const (Set.Iio j)).obj C ≅ G ⋙ objects :=
    Functor.isoWhiskerLeft i labels ≪≫ (Functor.associator i F objects).symm
  let S := (Set.principalSegIio j).cocone F
  let H := orderedHomCocone G lab S x y
  have hlabel (z : C) : labelledCoconeObjects G lab S z = stageLabels F labels j z :=
    (labelledCoconeObjects_ι_app G lab S ⟨⊥, hj.bot_lt⟩ z).symm.trans
      (congrFun (stageLabels_naturality F labels (homOfLE hj.bot_lt.le)) z)
  let targetEq : H.pt = (stageLabels F labels j x ⟶[SSet.{u}] stageLabels F labels j y) :=
    congrArg₂ (fun a b : F.obj j ↦ a ⟶[SSet.{u}] b) (hlabel x) (hlabel y)
  let e := eqToIso targetEq
  apply (orderedHomCoconeIsColimit G lab S (F.isColimitOfIsWellOrderContinuous j hj) x y).ofIsoColimit
  refine Cocone.ext e fun k ↦ ?_
  rw [orderedHomCocone_ι_app]
  change _ ≫ _ = Map.map ((fixedObjectDiagram F labels).map (homOfLE k.property.le)) x y
  rw [fixedObjectDiagram_map_homMap]
  let f := S.ι.app k
  let legEq : (f.obj (stageLabels G lab k x) ⟶[SSet.{u}] f.obj (stageLabels G lab k y)) = H.pt :=
    congrArg₂ (fun a b : F.obj j ↦ a ⟶[SSet.{u}] b)
      (labelledCoconeObjects_ι_app G lab S k x) (labelledCoconeObjects_ι_app G lab S k y)
  let leg := f.map (stageLabels G lab k x) (stageLabels G lab k y)
  change (leg ≫ eqToHom legEq) ≫ eqToHom targetEq = leg ≫ eqToHom (legEq.trans targetEq)
  exact (Category.assoc leg _ _).trans (congrArg (fun g ↦ leg ≫ g) (eqToHom_trans legEq targetEq))

/-- The existing ordered Hom diagram of a labelled well-order-continuous
simplicial-category diagram is well-order-continuous. -/
theorem orderedHomDiagram_isWellOrderContinuous [F.IsWellOrderContinuous] (x y : C) :
    (homDiagram (fixedObjectDiagram F labels) x y).IsWellOrderContinuous where
  nonempty_isColimit j hj := ⟨orderedHomCoconeAtLimitIsColimit F labels j hj x y⟩

variable [SuccOrder J] [WellFoundedLT J]

/-- The map of the original successor functor on an ordered Hom, transported to
the original two labels at the successor stage. -/
@[expose]
def wellOrderSuccessorHomMap (j : J) (x y : C) :
    (stageLabels F labels j x ⟶[SSet.{u}] stageLabels F labels j y) ⟶
      (stageLabels F labels (Order.succ j) x ⟶[SSet.{u}] stageLabels F labels (Order.succ j) y) :=
  homMap (F.map (homOfLE (Order.le_succ j)))
    (congrFun (stageLabels_naturality F labels (homOfLE (Order.le_succ j))) x)
    (congrFun (stageLabels_naturality F labels (homOfLE (Order.le_succ j))) y)

/-- The original first enriched Hom leg exhibits a transfinite composition of
ordinary anodyne maps, with the specified ambient colimit and ordered marks. -/
def initialHomLegTransfiniteComposition [F.IsWellOrderContinuous] (S : Cocone F)
    (hS : IsColimit S) (x y : C)
    (h : ∀ j, ¬ IsMax j → SSet.anodyneExtensions (wellOrderSuccessorHomMap F labels j x y)) :
    SSet.anodyneExtensions.TransfiniteCompositionOfShape J
      ((S.ι.app ⊥).map (stageLabels F labels ⊥ x) (stageLabels F labels ⊥ y)) := by
  let : IsSifted J := IsFiltered.isSifted
  let H := orderedHomCocone F labels S x y
  let targetEq : H.pt =
      ((S.ι.app ⊥).obj (stageLabels F labels ⊥ x) ⟶[SSet.{u}]
        (S.ι.app ⊥).obj (stageLabels F labels ⊥ y)) :=
    (congrArg₂ (fun a b : S.pt ↦ a ⟶[SSet.{u}] b)
      (labelledCoconeObjects_ι_app F labels S ⊥ x)
      (labelledCoconeObjects_ι_app F labels S ⊥ y)).symm
  let e := eqToIso targetEq
  refine
    { F := homDiagram (fixedObjectDiagram F labels) x y
      isoBot := Iso.refl _
      isWellOrderContinuous := orderedHomDiagram_isWellOrderContinuous F labels x y
      incl := (H.extend e.hom).ι
      isColimit := (orderedHomCoconeIsColimit F labels S hS x y).ofIsoColimit
        (Cocone.ext e fun _ ↦ rfl)
      fac := ?_
      map_mem := ?_ }
  · change 𝟙 _ ≫ ((orderedHomCocone F labels S x y).ι.app ⊥ ≫ e.hom) = _
    rw [Category.id_comp, orderedHomCocone_ι_app]
    let f := (S.ι.app ⊥).map (stageLabels F labels ⊥ x) (stageLabels F labels ⊥ y)
    change (f ≫ eqToHom targetEq.symm) ≫ eqToHom targetEq = f
    simp
  · intro j hj
    change SSet.anodyneExtensions (Map.map ((fixedObjectDiagram F labels).map
      (homOfLE (Order.le_succ j))) x y)
    rw [fixedObjectDiagram_map_homMap]
    exact h j hj

/-- Ordinary anodyneness of the original ordered successor Hom maps gives
the same for the literal initial ordered Hom leg of the ambient colimit. -/
theorem anodyneExtensions_initialHomTransfiniteCoconeLeg [F.IsWellOrderContinuous]
    (S : Cocone F) (hS : IsColimit S) (x y : C)
    (h : ∀ j, ¬ IsMax j → SSet.anodyneExtensions (wellOrderSuccessorHomMap F labels j x y)) :
    SSet.anodyneExtensions ((S.ι.app ⊥).map (stageLabels F labels ⊥ x) (stageLabels F labels ⊥ y)) := by
  let : SSet.anodyneExtensions.IsStableUnderTransfiniteCompositionOfShape J := by
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    infer_instance
  exact SSet.anodyneExtensions.transfiniteCompositionsOfShape_le J _
    (initialHomLegTransfiniteComposition F labels S hS x y h).mem

end
end LeanFormalizations.Quasicategories.FixedObjectSimplicialEnrichment

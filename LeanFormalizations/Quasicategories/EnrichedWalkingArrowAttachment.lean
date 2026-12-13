module

public import LeanFormalizations.Quasicategories.CoherentInnerHornRealization
public import LeanFormalizations.Quasicategories.EnrichedHomWordQuotientPushout
public import LeanFormalizations.Quasicategories.EnrichedHomWordTransfiniteFiltration

/-!
# Old Homs in an enriched walking-arrow pushout

The strict word-quotient pushout represents the original marked attaching
span of HTT Proposition A.3.2.4. Any other pushout of the same span has the
same old objects up to bijection. For an ordinary anodyne attaching
inclusion, the actual old leg is ordinary anodyne on each enriched Hom.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

variable {C : SCat.{u}} {x y : C} {T : SSet.{u}} {S : T.Subcomplex}
  (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
  {P : PushoutCocone (walkingSimplicialArrow.map S.ι) (enrichedWordQuotientAttaching h).val}
  (hP : IsColimit P)

/-- The actual word-quotient pushout is canonically isomorphic to any pushout of the same span. -/
noncomputable def enrichedWordQuotientPushoutIso : enrichedWordQuotientCategory h ≅ P.pt :=
  (enrichedWordQuotientAttachingCoconeIsColimit h).coconePointUniqueUpToIso hP

/-- The comparison intertwines the two original new-generator legs. -/
theorem enrichedWordQuotientPushoutIso_inl :
    (enrichedWordQuotientAttachingCocone h).inl ≫ (enrichedWordQuotientPushoutIso h hP).hom = P.inl :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (enrichedWordQuotientAttachingCoconeIsColimit h)
    hP WalkingSpan.left

/-- The comparison intertwines the two original old-category legs. -/
theorem enrichedWordQuotientPushoutIso_inr :
    (enrichedWordQuotientAttachingCocone h).inr ≫ (enrichedWordQuotientPushoutIso h hP).hom = P.inr :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (enrichedWordQuotientAttachingCoconeIsColimit h)
    hP WalkingSpan.right

include hP

/-- The original old leg of any such pushout is a bijection on objects. -/
theorem enrichedWordQuotientPushout_inr_obj_bijective : Function.Bijective P.inr.obj := by
  let e := enrichedWordQuotientPushoutIso h hP
  have oldLeg := enrichedWordQuotientPushoutIso_inr h hP
  have objectMap : P.inr.obj = e.hom.obj := by
    funext a
    exact (congrArg (fun F : C ⟶ P.pt ↦ F.obj a) oldLeg).symm
  rw [objectMap]
  exact (isIso_iff_bijective (objects.map e.hom)).1 inferInstance

/-- The given old leg is ordinary anodyne on the actual Hom of every original pair. -/
theorem anodyneExtensions_enrichedWordQuotientPushout_inr_map
    (hS : SSet.anodyneExtensions S.ι) (a b : C) : SSet.anodyneExtensions (P.inr.map a b) := by
  let e := enrichedWordQuotientPushoutIso h hP
  let old := oldEnrichedHomToWordQuotientCategory h
  have oldLeg : old ≫ e.hom = P.inr := enrichedWordQuotientPushoutIso_inr h hP
  have ha : e.hom.obj (old.obj a) = P.inr.obj a := congrArg (fun F : C ⟶ P.pt ↦ F.obj a) oldLeg
  have hb : e.hom.obj (old.obj b) = P.inr.obj b := congrArg (fun F : C ⟶ P.pt ↦ F.obj b) oldLeg
  let _ := CoherentWeight.isIso_homMap_iso e ha hb
  have compare : homMap old (a := a) (b := b) rfl rfl ≫ homMap e.hom ha hb =
      homMap P.inr (a := a) (b := b) rfl rfl :=
    homMap_comp (F := old) (G := e.hom) (H := P.inr) oldLeg rfl rfl ha hb rfl rfl
  have oldAnodyne : SSet.anodyneExtensions (homMap old (a := a) (b := b) rfl rfl) := by
    rw [homMap, eqToHom_refl, Category.comp_id]
    change SSet.anodyneExtensions ((oldEnrichedHomToWordQuotientCategory h).map a b)
    rw [oldEnrichedHomToWordQuotientCategory_map]
    exact anodyneExtensions_oldHomToSimplicialWordQuotient a b h hS
  have transported := (SSet.anodyneExtensions.cancel_right_of_respectsIso _ (homMap e.hom ha hb)).2 oldAnodyne
  have result : SSet.anodyneExtensions (homMap P.inr (a := a) (b := b) rfl rfl) :=
    compare ▸ transported
  simpa only [homMap, eqToHom_refl, Category.comp_id] using result

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

module

public import LeanFormalizations.Quasicategories.EnrichedHomWordQuotientAssociativity
public import LeanFormalizations.Quasicategories.EnrichedHomWordQuotientUnits

/-!
# The enriched category of Hom word quotients

The word construction in HTT Proposition A.3.2.4 gives a simplicial
category with the original objects. The original simplicial category
includes into it by the literal old Hom maps.
-/

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison
attribute [local instance] enrichedFunctorCategory

variable {C : SCat.{u}} {x y : C} {T : SSet.{u}} {S : T.Subcomplex}
  (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

/-- The actual quotient Homs, identity and composition define an enrichment on the old objects. -/
@[expose] def enrichedWordQuotientCategory : SCat.{u} :=
  @EnrichedCat.of SSet.{u} _ _ C
    { Hom := fun w z ↦ enrichedWordSimplicialQuotient w z h
      id := fun w ↦ enrichedWordSimplicialQuotientId w h
      comp := fun w p z ↦ enrichedWordSimplicialQuotientComp w p z h
      id_comp := fun w z ↦ enrichedWordSimplicialQuotientComp_id_comp w z h
      comp_id := fun w z ↦ enrichedWordSimplicialQuotientComp_comp_id w z h
      assoc := fun w p q z ↦ enrichedWordSimplicialQuotientComp_assoc w p q z h }

/-- The Hom of the bundled category is the original simplicial word quotient. -/
theorem enrichedWordQuotientCategory_hom (w z : enrichedWordQuotientCategory h) :
    (w ⟶[SSet.{u}] z) = enrichedWordSimplicialQuotient (C := C) w z h :=
  rfl

/-- The identity in the bundled category is the old identity class. -/
theorem enrichedWordQuotientCategory_id (w : enrichedWordQuotientCategory h) :
    (eId SSet.{u} w) = enrichedWordSimplicialQuotientId (C := C) w h :=
  rfl

/-- Composition in the bundled category is the original quotient composition. -/
theorem enrichedWordQuotientCategory_comp (w p z : enrichedWordQuotientCategory h) :
    (eComp SSet.{u} w p z) = enrichedWordSimplicialQuotientComp (C := C) w p z h :=
  rfl

/-- The original enriched category includes by its old objects and its old Homs. -/
@[expose] def oldEnrichedHomToWordQuotientCategory : C ⟶ enrichedWordQuotientCategory h where
  obj w := w
  map w z := oldHomToSimplicialWordQuotient w z h
  map_id _ := rfl
  map_comp w p z := (enrichedWordSimplicialQuotientComp_old w p z h).symm

/-- The old inclusion is literally the identity on objects. -/
theorem oldEnrichedHomToWordQuotientCategory_obj (w : C) :
    (oldEnrichedHomToWordQuotientCategory h).obj w = w :=
  rfl

/-- The old inclusion has the original length-zero map on each enriched Hom. -/
theorem oldEnrichedHomToWordQuotientCategory_map (w z : C) :
    (oldEnrichedHomToWordQuotientCategory h).map w z = oldHomToSimplicialWordQuotient w z h :=
  rfl

/-- Each enriched Hom map of the old inclusion is a monomorphism. -/
theorem mono_oldEnrichedHomToWordQuotientCategory_map (w z : C) :
    Mono ((oldEnrichedHomToWordQuotientCategory h).map w z) :=
  mono_oldHomToSimplicialWordQuotient w z h

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

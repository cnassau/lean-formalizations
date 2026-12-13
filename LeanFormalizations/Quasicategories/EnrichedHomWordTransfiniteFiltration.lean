module

public import LeanFormalizations.Quasicategories.EnrichedHomWordStagePushout
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation

/-!
# The exhaustive enriched Hom word filtration

The stages of HTT Proposition A.3.2.4 form a sequential diagram with
colimit the literal simplicial word quotient. Its successor pushouts
therefore imply that the actual old Hom inclusion is ordinary anodyne
when the attaching subcomplex inclusion is ordinary anodyne.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

variable {C : SCat.{u}} {x y : C} (w z : C) {T : SSet.{u}} {S : T.Subcomplex}
variable (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

/-- The actual increasing chain of word-filtration subcomplexes, taken as a
diagram of simplicial sets. -/
@[expose] def enrichedWordFiltrationDiagram : ℕ ⥤ SSet.{u} :=
  (monotone_enrichedWordQuotientStage w z h).functor ⋙ SSet.Subcomplex.toSSetFunctor

/-- The transition map in the actual filtration diagram is the original
successor-stage inclusion. -/
theorem enrichedWordFiltrationDiagram_map_succ (n : ℕ) :
    (enrichedWordFiltrationDiagram w z h).map (homOfLE (Nat.le_succ n)) =
      enrichedWordQuotientStageSucc w z h n := rfl

/-- The actual filtration stages give a cocone with vertex the simplicial
word quotient and legs their original subcomplex inclusions. -/
@[expose] def enrichedWordFiltrationColimitCocone : Cocone (enrichedWordFiltrationDiagram w z h) where
  pt := enrichedWordSimplicialQuotient w z h
  ι.app n := (enrichedWordQuotientStage w z h n).ι
  ι.naturality _ _ _ := rfl

/-- The exhaustive actual word filtration has colimit the simplicial word
quotient, with the original subcomplex inclusions as its legs. -/
noncomputable def enrichedWordFiltrationIsColimit :
    IsColimit (enrichedWordFiltrationColimitCocone w z h) :=
  IsColimit.ofIsoColimit (isColimitOfPreserves SSet.Subcomplex.toSSetFunctor
    (Preorder.colimitCoconeOfIsLUB (monotone_enrichedWordQuotientStage w z h).functor (pt := ⊤)
      (by rw [← iSup_enrichedWordQuotientStage w z h]; exact isLUB_iSup)).isColimit)
    (Cocone.ext (SSet.Subcomplex.topIso _))

/-- For an ordinary anodyne attaching inclusion, the actual word filtration
presents the old Hom inclusion as a sequential composition of ordinary
anodyne maps. -/
noncomputable def enrichedWordFiltrationTransfiniteComposition (hS : SSet.anodyneExtensions S.ι) :
    SSet.anodyneExtensions.TransfiniteCompositionOfShape ℕ (oldHomToSimplicialWordQuotient w z h) where
  F := enrichedWordFiltrationDiagram w z h
  isoBot := (oldHomIsoWordQuotientStageZero w z h).symm
  incl := (enrichedWordFiltrationColimitCocone w z h).ι
  isColimit := enrichedWordFiltrationIsColimit w z h
  fac := oldHomIsoWordQuotientStageZero_hom_ι w z h
  map_mem n _ := anodyneExtensions_enrichedWordQuotientStageSucc w z h hS n

/-- An ordinary anodyne attaching inclusion makes the literal old Hom
inclusion into the entire simplicial word quotient ordinary anodyne. -/
theorem anodyneExtensions_oldHomToSimplicialWordQuotient (hS : SSet.anodyneExtensions S.ι) :
    SSet.anodyneExtensions (oldHomToSimplicialWordQuotient w z h) := by
  let : SSet.anodyneExtensions.IsStableUnderTransfiniteCompositionOfShape ℕ := by
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    infer_instance
  exact SSet.anodyneExtensions.transfiniteCompositionsOfShape_le ℕ _
    (enrichedWordFiltrationTransfiniteComposition w z h hS).mem

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

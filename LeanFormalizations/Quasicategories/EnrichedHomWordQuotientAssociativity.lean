module

public import LeanFormalizations.Quasicategories.EnrichedHomWordQuotientComposition

/-!
# Associativity of the enriched Hom word quotient composition

For the word construction in HTT Proposition A.3.2.4, the two
parenthesizations of three words agree by peeling off the last slot of
the third word. This gives the enriched associativity diagram on the
actual simplicial quotients.
-/

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

variable {C : SCat.{u}} {x y : C} (w p q z : C) {T : SSet.{u}} (d : SimplexCategoryᵒᵖ)

private def concatWordAt (a : EnrichedWordAt x y w p T d) (b : EnrichedWordAt x y p z T d) :
    EnrichedWordAt x y w z T d :=
  ⟨a.1 + b.1, (concatEnrichedWord x y w p T a.1 b.1 z).app d (a.2, b.2)⟩

private def appendWordAt (a : EnrichedWordAt x y w x T d) (t : T.obj d)
    (old : (y ⟶[SSet.{u}] z).obj d) : EnrichedWordAt x y w z T d :=
  ⟨a.1 + 1, (appendSlotIso x y w z T a.1).hom.app d (a.2, t, old)⟩

private theorem concatWordAt_append (a : EnrichedWordAt x y w p T d)
    (b : EnrichedWordAt x y p x T d) (t : T.obj d) (old : (y ⟶[SSet.{u}] z).obj d) :
    concatWordAt w p z d a (appendWordAt p z d b t old) =
      appendWordAt w z d (concatWordAt w p x d a b) t old := by
  exact congrArg (Sigma.mk (a.1 + b.1 + 1))
    (concatEnrichedWord_app_append x y w p z T a.1 b.1 d a.2 b.2 t old)

private theorem concatWordAt_assoc (a : EnrichedWordAt x y w p T d) (b : EnrichedWordAt x y p q T d)
    (n : ℕ) (c : (wordOfLength x y q z T n).obj d) :
    concatWordAt w q z d (concatWordAt w p q d a b) ⟨n, c⟩ =
      concatWordAt w p z d a (concatWordAt p q z d b ⟨n, c⟩) := by
  induction n generalizing z with
  | zero =>
    exact congrArg (Sigma.mk (a.1 + b.1))
      (concatEnrichedWord_postcompose_right_app x y w p q T z a.1 b.1 d a.2 b.2 c).symm
  | succ n ih =>
    let e := appendSlotIso x y q z T n
    let r := e.inv.app d c
    obtain ⟨v, t, old, rfl⟩ : ∃ (v : (wordOfLength x y q x T n).obj d)
        (t : T.obj d) (old : (y ⟶[SSet.{u}] z).obj d), e.hom.app d (v, t, old) = c :=
      ⟨r.1, r.2.1, r.2.2, congrArg (fun F ↦ F.app d c) e.inv_hom_id⟩
    change concatWordAt w q z d (concatWordAt w p q d a b) (appendWordAt q z d ⟨n, v⟩ t old) =
      concatWordAt w p z d a (concatWordAt p q z d b (appendWordAt q z d ⟨n, v⟩ t old))
    simp only [concatWordAt_append]
    exact congrArg (fun v ↦ appendWordAt w z d v t old) (ih x v)

variable {S : T.Subcomplex} (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

private def quotientWordClass (a : EnrichedWordAt x y w z T d) :
    (enrichedWordSimplicialQuotient w z h).obj d :=
  (wordOfLengthToSimplicialQuotient w z h a.1).app d a.2

private theorem quotientComp_wordClass (a : EnrichedWordAt x y w p T d) (b : EnrichedWordAt x y p z T d) :
    (enrichedWordSimplicialQuotientComp w p z h).app d (quotientWordClass w p d h a, quotientWordClass p z d h b) =
      quotientWordClass w z d h (concatWordAt w p z d a b) :=
  congrArg (fun F ↦ F.app d (a.2, b.2)) (enrichedWordSimplicialQuotientComp_words w p z h a.1 b.1)

/-- The actual quotient composition satisfies the enriched associativity
diagram for the Cartesian associator of simplicial sets. -/
theorem enrichedWordSimplicialQuotientComp_assoc :
    (α_ (enrichedWordSimplicialQuotient w p h) (enrichedWordSimplicialQuotient p q h)
        (enrichedWordSimplicialQuotient q z h)).inv ≫
      (enrichedWordSimplicialQuotientComp w p q h ▷ enrichedWordSimplicialQuotient q z h) ≫
        enrichedWordSimplicialQuotientComp w q z h =
    (enrichedWordSimplicialQuotient w p h ◁ enrichedWordSimplicialQuotientComp p q z h) ≫
      enrichedWordSimplicialQuotientComp w p z h := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b, c⟩
  refine Quot.inductionOn a ?_
  intro a
  refine Quot.inductionOn b ?_
  intro b
  refine Quot.inductionOn c ?_
  intro c
  change (enrichedWordSimplicialQuotientComp w q z h).app d
      ((enrichedWordSimplicialQuotientComp w p q h).app d (quotientWordClass w p d h a, quotientWordClass p q d h b),
        quotientWordClass q z d h c) =
    (enrichedWordSimplicialQuotientComp w p z h).app d
      (quotientWordClass w p d h a,
        (enrichedWordSimplicialQuotientComp p q z h).app d (quotientWordClass p q d h b, quotientWordClass q z d h c))
  simp only [quotientComp_wordClass]
  exact congrArg (quotientWordClass w z d h) (concatWordAt_assoc w p q z d a b c.1 c.2)

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

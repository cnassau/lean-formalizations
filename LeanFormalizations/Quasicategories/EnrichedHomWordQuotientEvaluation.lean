module

public import LeanFormalizations.Quasicategories.EnrichedHomWordEvaluationReduction

/-!
# Simplicial descent of enriched Hom word evaluation

Evaluation in an arbitrary target cocone descends to the actual simplicial
word quotient in HTT Proposition A.3.2.4. On original representatives the
descended map gives the original evaluation, including the old maps and
the newly attached generator.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

variable {C D : SCat.{u}} (F : C ⟶ D) {x y : C} {T : SSet.{u}}
  (k : T ⟶ (F.obj x ⟶[SSet.{u}] F.obj y)) {S : T.Subcomplex}
  (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

/-- Evaluation of the original words is a simplicial map from the actual word quotient. -/
@[expose] def evaluateEnrichedWordSimplicialQuotient
    (compatible : S.ι ≫ k = h ≫ F.map x y) (w z : C) :
    enrichedWordSimplicialQuotient w z h ⟶ (F.obj w ⟶[SSet.{u}] F.obj z) where
  app d := TypeCat.ofHom (Quot.lift
    (fun p : EnrichedWordAt x y w z T d ↦ (evaluateEnrichedWord F k w p.1 z).app d p.2)
    (by
      rintro ⟨n, p⟩ q step
      cases n with
      | zero => exact False.elim step
      | succ n =>
        rcases step with ⟨i, member, rfl⟩
        let r : (restrictedWord x y w z S n i : SSet.{u}).obj d := ⟨p, member⟩
        exact congrArg (fun f ↦ f.app d r) (evaluateEnrichedWord_reduction F k h compatible w z n i)))
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro p
    refine Quot.inductionOn p ?_
    rintro ⟨n, p⟩
    exact ConcreteCategory.congr_hom ((evaluateEnrichedWord F k w n z).naturality f) p

variable (compatible : S.ι ≫ k = h ≫ F.map x y)

/-- The quotient map evaluates every original representative by its original evaluation. -/
theorem wordOfLengthToSimplicialQuotient_evaluate (w z : C) (n : ℕ) :
    wordOfLengthToSimplicialQuotient w z h n ≫
      evaluateEnrichedWordSimplicialQuotient F k h compatible w z = evaluateEnrichedWord F k w n z := by
  apply SSet.hom_ext
  intro d
  rfl

/-- Evaluation restricts to the given enriched functor on the original old Hom. -/
theorem oldHomToSimplicialWordQuotient_evaluate (w z : C) :
    oldHomToSimplicialWordQuotient w z h ≫
      evaluateEnrichedWordSimplicialQuotient F k h compatible w z = F.map w z :=
  (wordOfLengthToSimplicialQuotient_evaluate F k h compatible w z 0).trans
    (evaluateEnrichedWord_zero F k w z)

/-- Evaluation sends the actual single-slot generator with both old identities to the given map. -/
theorem enrichedWordQuotientGeneratorMap_evaluate :
    enrichedWordQuotientGeneratorMap h ≫ evaluateEnrichedWordSimplicialQuotient F k h compatible x y = k := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  change (evaluateEnrichedWordSimplicialQuotient F k h compatible x y).app d
    ((enrichedWordQuotientGeneratorMap h).app d t) = k.app d t
  rw [enrichedWordQuotientGeneratorMap_app]
  exact evaluateEnrichedWord_app_generator F k d t

/-- An arbitrary actual target cocone supplies evaluation of the actual quotient between its old images. -/
@[expose] noncomputable def evaluateEnrichedWordCoconeQuotient
    (P : PushoutCocone (walkingSimplicialArrow.map S.ι) (enrichedWordQuotientAttaching h).val)
    (w z : C) : enrichedWordSimplicialQuotient w z h ⟶ (P.inr.obj w ⟶[SSet.{u}] P.inr.obj z) :=
  evaluateEnrichedWordSimplicialQuotient P.inr (enrichedWordCoconeGenerator h P) h
    (enrichedWordCoconeGenerator_attaching h P) w z

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

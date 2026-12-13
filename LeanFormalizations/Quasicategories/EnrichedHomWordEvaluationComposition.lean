module

public import LeanFormalizations.Quasicategories.EnrichedHomWordQuotientEvaluation

/-!
# Composition of enriched Hom word evaluation

In the word construction of HTT Proposition A.3.2.4, evaluation preserves
the original ordered concatenation. Consequently, evaluation also
preserves the actual enriched composition on the simplicial Hom quotients.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

variable {C D : SCat.{u}} (F : C ⟶ D) {x y : C} {T : SSet.{u}}
  (k : T ⟶ (F.obj x ⟶[SSet.{u}] F.obj y))

/-- The original concatenation evaluates to the ordered composite of the two original evaluations. -/
theorem evaluateEnrichedWord_concat (w p z : C) (n m : ℕ) :
    concatEnrichedWord x y w p T n m z ≫ evaluateEnrichedWord F k w (n + m) z =
      (evaluateEnrichedWord F k w n p ⊗ₘ evaluateEnrichedWord F k p m z) ≫
        eComp SSet.{u} (F.obj w) (F.obj p) (F.obj z) := by
  induction m generalizing z with
  | zero => exact evaluateEnrichedWord_postcompose F k w p z n
  | succ m ih =>
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    let append := appendSlotIso x y p z T m
    let factors := append.inv.app d b
    have reconstruct : append.hom.app d (factors.1, factors.2.1, factors.2.2) = b :=
      congrArg (fun f ↦ f.app d b) append.inv_hom_id
    let joinedPrefix := (concatEnrichedWord x y w p T n m x).app d (a, factors.1)
    let tail := (eComp SSet.{u} (F.obj x) (F.obj y) (F.obj z)).app d
      (k.app d factors.2.1, (F.map y z).app d factors.2.2)
    have evalPrefix :
        (evaluateEnrichedWord F k w (n + m) x).app d joinedPrefix =
          (eComp SSet.{u} (F.obj w) (F.obj p) (F.obj x)).app d
            ((evaluateEnrichedWord F k w n p).app d a, (evaluateEnrichedWord F k p m x).app d factors.1) :=
      congrArg (fun f ↦ f.app d (a, factors.1)) (ih x)
    have evalLeft :
        (evaluateEnrichedWord F k w (n + m + 1) z).app d
          ((appendSlotIso x y w z T (n + m)).hom.app d (joinedPrefix, factors.2.1, factors.2.2)) =
          (eComp SSet.{u} (F.obj w) (F.obj x) (F.obj z)).app d
            ((evaluateEnrichedWord F k w (n + m) x).app d joinedPrefix, tail) :=
      congrArg (fun f ↦ f.app d (joinedPrefix, factors.2.1, factors.2.2))
        (evaluateEnrichedWord_append F k w z (n + m))
    have evalRight :
        (evaluateEnrichedWord F k p (m + 1) z).app d
          (append.hom.app d (factors.1, factors.2.1, factors.2.2)) =
          (eComp SSet.{u} (F.obj p) (F.obj x) (F.obj z)).app d
            ((evaluateEnrichedWord F k p m x).app d factors.1, tail) :=
      congrArg (fun f ↦ f.app d (factors.1, factors.2.1, factors.2.2))
        (evaluateEnrichedWord_append F k p z m)
    change (evaluateEnrichedWord F k w (n + (m + 1)) z).app d
        ((concatEnrichedWord x y w p T n (m + 1) z).app d (a, b)) =
      (eComp SSet.{u} (F.obj w) (F.obj p) (F.obj z)).app d
        ((evaluateEnrichedWord F k w n p).app d a, (evaluateEnrichedWord F k p (m + 1) z).app d b)
    rw [← reconstruct]
    change (evaluateEnrichedWord F k w (n + (m + 1)) z).app d
        ((concatEnrichedWord x y w p T n (m + 1) z).app d
          (a, (appendSlotIso x y p z T m).hom.app d (factors.1, factors.2.1, factors.2.2))) = _
    rw [concatEnrichedWord_app_append]
    change (evaluateEnrichedWord F k w (n + m + 1) z).app d
        ((appendSlotIso x y w z T (n + m)).hom.app d (joinedPrefix, factors.2.1, factors.2.2)) = _
    rw [evalLeft, evalPrefix, evalRight]
    exact congrArg (fun f ↦ f.app d
      ((evaluateEnrichedWord F k w n p).app d a, (evaluateEnrichedWord F k p m x).app d factors.1, tail))
      (e_assoc SSet.{u} (F.obj w) (F.obj p) (F.obj x) (F.obj z))

variable {S : T.Subcomplex} (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
  (compatible : S.ι ≫ k = h ≫ F.map x y)

/-- Evaluation preserves actual simplicial quotient composition between arbitrary old objects. -/
theorem evaluateEnrichedWordSimplicialQuotient_comp (w p z : C) :
    enrichedWordSimplicialQuotientComp w p z h ≫ evaluateEnrichedWordSimplicialQuotient F k h compatible w z =
      (evaluateEnrichedWordSimplicialQuotient F k h compatible w p ⊗ₘ
        evaluateEnrichedWordSimplicialQuotient F k h compatible p z) ≫
          eComp SSet.{u} (F.obj w) (F.obj p) (F.obj z) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  refine Quot.inductionOn a ?_
  rintro ⟨n, a⟩
  refine Quot.inductionOn b ?_
  rintro ⟨m, b⟩
  have comp := congrArg (fun f ↦ f.app d (a, b)) (enrichedWordSimplicialQuotientComp_words w p z h n m)
  change (enrichedWordSimplicialQuotientComp w p z h).app d
      ((wordOfLengthToSimplicialQuotient w p h n).app d a, (wordOfLengthToSimplicialQuotient p z h m).app d b) =
    (wordOfLengthToSimplicialQuotient w z h (n + m)).app d ((concatEnrichedWord x y w p T n m z).app d (a, b)) at comp
  have evalClass (u v : C) (j : ℕ) (q : (wordOfLength x y u v T j).obj d) :
      (evaluateEnrichedWordSimplicialQuotient F k h compatible u v).app d
        ((wordOfLengthToSimplicialQuotient u v h j).app d q) = (evaluateEnrichedWord F k u j v).app d q :=
    congrArg (fun f ↦ f.app d q) (wordOfLengthToSimplicialQuotient_evaluate F k h compatible u v j)
  change (evaluateEnrichedWordSimplicialQuotient F k h compatible w z).app d
      ((enrichedWordSimplicialQuotientComp w p z h).app d
        ((wordOfLengthToSimplicialQuotient w p h n).app d a, (wordOfLengthToSimplicialQuotient p z h m).app d b)) =
    (eComp SSet.{u} (F.obj w) (F.obj p) (F.obj z)).app d
      ((evaluateEnrichedWordSimplicialQuotient F k h compatible w p).app d
          ((wordOfLengthToSimplicialQuotient w p h n).app d a),
        (evaluateEnrichedWordSimplicialQuotient F k h compatible p z).app d
          ((wordOfLengthToSimplicialQuotient p z h m).app d b))
  rw [comp, evalClass w z (n + m), evalClass w p n, evalClass p z m]
  exact congrArg (fun f ↦ f.app d (a, b)) (evaluateEnrichedWord_concat F k w p z n m)

/-- The evaluation supplied by the original target cocone preserves the actual quotient composition. -/
theorem evaluateEnrichedWordCoconeQuotient_comp
    (P : PushoutCocone (walkingSimplicialArrow.map S.ι) (enrichedWordQuotientAttaching h).val)
    (w p z : C) :
    enrichedWordSimplicialQuotientComp w p z h ≫ evaluateEnrichedWordCoconeQuotient h P w z =
      (evaluateEnrichedWordCoconeQuotient h P w p ⊗ₘ evaluateEnrichedWordCoconeQuotient h P p z) ≫
        eComp SSet.{u} (P.inr.obj w) (P.inr.obj p) (P.inr.obj z) :=
  evaluateEnrichedWordSimplicialQuotient_comp P.inr (enrichedWordCoconeGenerator h P) h
    (enrichedWordCoconeGenerator_attaching h P) w p z

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

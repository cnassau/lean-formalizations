module

public import LeanFormalizations.Quasicategories.EnrichedHomWordSimplicialQuotient
public import LeanFormalizations.Quasicategories.EnrichedHomWordConcatenationLeftReduction
public import LeanFormalizations.Quasicategories.EnrichedHomWordConcatenationRightReduction

/-!
# Composition on the enriched Hom word quotients

In HTT Proposition A.3.2.4, concatenation respects elementary reductions
on either input and therefore composes the actual simplicial word quotients.
-/

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

variable {C : SCat.{u}} {x y : C} (w p z : C) {T : SSet.{u}} {S : T.Subcomplex}
  (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

private def concatWordClass (d : SimplexCategoryᵒᵖ)
    (a : EnrichedWordAt x y w p T d) (b : EnrichedWordAt x y p z T d) :
    EnrichedWordQuotientAt w z h d :=
  (wordOfLengthToSimplicialQuotient w z h (a.1 + b.1)).app d
    ((concatEnrichedWord x y w p T a.1 b.1 z).app d (a.2, b.2))

private theorem wordOfLengthToSimplicialQuotient_eqToHom {n m : ℕ} (e : n = m) :
    eqToHom (congrArg (wordOfLength x y w z T) e) ≫ wordOfLengthToSimplicialQuotient w z h m =
      wordOfLengthToSimplicialQuotient w z h n := by
  subst m
  exact Category.id_comp _

private theorem concatWordClass_reduction_left (d : SimplexCategoryᵒᵖ)
    {a a' : EnrichedWordAt x y w p T d} (b : EnrichedWordAt x y p z T d)
    (step : wordReduction w p h d a a') :
    concatWordClass w p z h d a b = concatWordClass w p z h d a' b := by
  obtain ⟨n, a⟩ := a
  cases n with
  | zero => exact False.elim step
  | succ n =>
    obtain ⟨i, ha, rfl⟩ := step
    obtain ⟨m, b⟩ := b
    let r : (restrictedWord x y w p S n i : SSet.{u}).obj d := ⟨a, ha⟩
    let q := (concatRestrictedLeftWord x y w p z S n m i).app d (r, b)
    calc
      _ = (wordOfLengthToSimplicialQuotient w z h (n + m + 1)).app d q.val := by
        exact (congrArg (fun F ↦ F.app d ((concatEnrichedWord x y w p T (n + 1) m z).app d (a, b)))
          (wordOfLengthToSimplicialQuotient_eqToHom w z h (Nat.succ_add n m))).symm
      _ = (wordOfLengthToSimplicialQuotient w z h (n + m)).app d
          ((reduceEnrichedWordSlot w z h (n + m) (concatLeftIndex n m i)).app d q) :=
        congrArg (fun F ↦ F.app d q)
          (wordOfLengthToSimplicialQuotient_reduction w z h (n + m) (concatLeftIndex n m i))
      _ = _ := congrArg (fun v ↦ (wordOfLengthToSimplicialQuotient w z h (n + m)).app d v)
        (congrArg (fun F ↦ F.app d (r, b)) (reduceEnrichedWordSlot_concat_left w p z h n m i))

private theorem concatWordClass_reduction_right (d : SimplexCategoryᵒᵖ)
    (a : EnrichedWordAt x y w p T d) {b b' : EnrichedWordAt x y p z T d}
    (step : wordReduction p z h d b b') :
    concatWordClass w p z h d a b = concatWordClass w p z h d a b' := by
  obtain ⟨m, b⟩ := b
  cases m with
  | zero => exact False.elim step
  | succ m =>
    obtain ⟨i, hb, rfl⟩ := step
    obtain ⟨n, a⟩ := a
    let r : (restrictedWord x y p z S m i : SSet.{u}).obj d := ⟨b, hb⟩
    let q := (concatRestrictedRightWord x y w p z S n m i).app d (a, r)
    calc
      _ = (wordOfLengthToSimplicialQuotient w z h (n + m)).app d
          ((reduceEnrichedWordSlot w z h (n + m) (i.natAdd n)).app d q) :=
        congrArg (fun F ↦ F.app d q)
          (wordOfLengthToSimplicialQuotient_reduction w z h (n + m) (i.natAdd n))
      _ = _ := congrArg (fun v ↦ (wordOfLengthToSimplicialQuotient w z h (n + m)).app d v)
        (congrArg (fun F ↦ F.app d (a, r)) (reduceEnrichedWordSlot_concat_right w p z h n m i))

private def concatWordQuotientAt (d : SimplexCategoryᵒᵖ)
    (a : EnrichedWordQuotientAt w p h d) (b : EnrichedWordQuotientAt p z h d) :
    EnrichedWordQuotientAt w z h d :=
  Quot.liftOn₂ a b (concatWordClass w p z h d)
    (fun a _ _ step ↦ concatWordClass_reduction_right w p z h d a step)
    (fun _ _ b step ↦ concatWordClass_reduction_left w p z h d b step)

/-- Composition of two actual simplicial word-quotient Homs by concatenation. -/
def enrichedWordSimplicialQuotientComp :
    enrichedWordSimplicialQuotient w p h ⊗ enrichedWordSimplicialQuotient p z h ⟶
      enrichedWordSimplicialQuotient w z h where
  app d := TypeCat.ofHom (fun q ↦ concatWordQuotientAt w p z h d q.1 q.2)
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    refine Quot.inductionOn a ?_
    rintro ⟨n, a⟩
    refine Quot.inductionOn b ?_
    rintro ⟨m, b⟩
    change (wordOfLengthToSimplicialQuotient w z h (n + m)).app e
        ((concatEnrichedWord x y w p T n m z).app e
          ((wordOfLength x y w p T n).map f a, (wordOfLength x y p z T m).map f b)) =
      (wordOfLengthToSimplicialQuotient w z h (n + m)).app e
        ((wordOfLength x y w z T (n + m)).map f ((concatEnrichedWord x y w p T n m z).app d (a, b)))
    let pair : (wordOfLength x y w p T n ⊗ wordOfLength x y p z T m).obj d := (a, b)
    exact congrArg (fun v ↦ (wordOfLengthToSimplicialQuotient w z h (n + m)).app e v)
      (ConcreteCategory.congr_hom ((concatEnrichedWord x y w p T n m z).naturality f) pair)

/-- The quotient composition sends two original words to the class of their
actual concatenation. -/
theorem enrichedWordSimplicialQuotientComp_words (n m : ℕ) :
    (wordOfLengthToSimplicialQuotient w p h n ⊗ₘ wordOfLengthToSimplicialQuotient p z h m) ≫
        enrichedWordSimplicialQuotientComp w p z h =
      concatEnrichedWord x y w p T n m z ≫ wordOfLengthToSimplicialQuotient w z h (n + m) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  rfl

/-- Composition descends the original enriched composition on two literal old Homs. -/
theorem enrichedWordSimplicialQuotientComp_old :
    (oldHomToSimplicialWordQuotient w p h ⊗ₘ oldHomToSimplicialWordQuotient p z h) ≫
        enrichedWordSimplicialQuotientComp w p z h =
      eComp SSet.{u} w p z ≫ oldHomToSimplicialWordQuotient w z h :=
  enrichedWordSimplicialQuotientComp_words w p z h 0 0

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

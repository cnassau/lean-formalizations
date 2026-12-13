module

public import LeanFormalizations.Quasicategories.EnrichedHomWordQuotientComposition

/-!
# Identities of enriched Hom word quotients

The identity for the word construction in HTT Proposition A.3.2.4 is the
original enriched identity in the length-zero word fiber. It acts as a
unit for the actual simplicial quotient composition.
-/

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

variable {C : SCat.{u}} {x y : C} (w z : C) {T : SSet.{u}}

private theorem concatEnrichedWordAt_app_leftUnit (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (a : (wordOfLength x y w z T n).obj d) :
    (⟨0 + n, (concatEnrichedWord x y w w T 0 n z).app d ((eId SSet.{u} w).app d PUnit.unit, a)⟩ :
      EnrichedWordAt x y w z T d) = ⟨n, a⟩ := by
  induction n generalizing z with
  | zero =>
    exact congrArg (Sigma.mk 0) (congrArg (fun F ↦ F.app d a) (e_id_comp SSet.{u} w z))
  | succ n ih =>
    let e := appendSlotIso x y w z T n
    let r := e.inv.app d a
    obtain ⟨q, t, b, rfl⟩ : ∃ (q : (wordOfLength x y w x T n).obj d)
        (t : T.obj d) (b : (y ⟶[SSet.{u}] z).obj d), e.hom.app d (q, t, b) = a :=
      ⟨r.1, r.2.1, r.2.2, congrArg (fun F ↦ F.app d a) e.inv_hom_id⟩
    let append (v : EnrichedWordAt x y w x T d) : EnrichedWordAt x y w z T d :=
      ⟨v.1 + 1, (appendSlotIso x y w z T v.1).hom.app d (v.2, t, b)⟩
    exact (congrArg (Sigma.mk (0 + n + 1)) (concatEnrichedWord_app_append x y w w z T 0 n d
      ((eId SSet.{u} w).app d PUnit.unit) q t b)).trans (congrArg append (ih x q))

/-- Appending the literal old identity on the right leaves the original raw word unchanged. -/
theorem concatEnrichedWord_app_rightUnit (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (a : (wordOfLength x y w z T n).obj d) :
    (concatEnrichedWord x y w z T n 0 z).app d (a, (eId SSet.{u} z).app d PUnit.unit) = a := by
  cases n with
  | zero =>
    exact congrArg (fun F ↦ F.app d a) (e_comp_id SSet.{u} w z)
  | succ n =>
    obtain ⟨initial, middle, oldTail⟩ := a
    exact congrArg (fun f ↦ (initial, middle, f))
      (congrArg (fun F ↦ F.app d oldTail) (e_comp_id SSet.{u} y z))

variable {S : T.Subcomplex} (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

/-- The quotient identity is the original enriched identity as an old word. -/
@[expose] def enrichedWordSimplicialQuotientId : 𝟙_ SSet.{u} ⟶ enrichedWordSimplicialQuotient w w h :=
  eId SSet.{u} w ≫ oldHomToSimplicialWordQuotient w w h

/-- The actual old identity class acts as a left unit for quotient composition. -/
theorem enrichedWordSimplicialQuotientComp_id_comp :
    (λ_ (enrichedWordSimplicialQuotient w z h)).inv ≫
      (enrichedWordSimplicialQuotientId w h ▷ enrichedWordSimplicialQuotient w z h) ≫
      enrichedWordSimplicialQuotientComp w w z h = 𝟙 (enrichedWordSimplicialQuotient w z h) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  refine Quot.inductionOn a ?_
  rintro ⟨n, a⟩
  let oldId := (eId SSet.{u} w).app d PUnit.unit
  have eq := congrArg (fun F ↦ F.app d (oldId, a)) (enrichedWordSimplicialQuotientComp_words w w z h 0 n)
  exact eq.trans (congrArg
    (fun v : EnrichedWordAt x y w z T d ↦ (wordOfLengthToSimplicialQuotient w z h v.1).app d v.2)
    (concatEnrichedWordAt_app_leftUnit w z n d a))

/-- The actual old identity class acts as a right unit for quotient composition. -/
theorem enrichedWordSimplicialQuotientComp_comp_id :
    (ρ_ (enrichedWordSimplicialQuotient w z h)).inv ≫
      (enrichedWordSimplicialQuotient w z h ◁ enrichedWordSimplicialQuotientId z h) ≫
      enrichedWordSimplicialQuotientComp w z z h = 𝟙 (enrichedWordSimplicialQuotient w z h) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  refine Quot.inductionOn a ?_
  rintro ⟨n, a⟩
  let oldId := (eId SSet.{u} z).app d PUnit.unit
  have eq := congrArg (fun F ↦ F.app d (a, oldId)) (enrichedWordSimplicialQuotientComp_words w z z h n 0)
  exact eq.trans (congrArg (fun v ↦ (wordOfLengthToSimplicialQuotient w z h n).app d v)
    (concatEnrichedWord_app_rightUnit w z n d a))

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

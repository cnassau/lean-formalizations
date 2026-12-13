module

public import LeanFormalizations.Quasicategories.EnrichedHomWordReduction

/-!
# Postcomposition of restricted enriched Hom words

Old postcomposition preserves the restricted slot of a word. Its induced map
commutes with elementary reduction. This is the final-arrow compatibility for
the word construction in the proof of HTT Proposition A.3.2.4.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

variable {C : SCat.{u}} (x y w z z' : C) {T : SSet.{u}}

/-- Old postcomposition on the actual subcomplex restricting a specified slot. -/
@[expose] def postcomposeRestrictedWord (S : T.Subcomplex) (n : ℕ) (i : Fin (n + 1)) :
    (restrictedWord x y w z S n i : SSet.{u}) ⊗ (z ⟶[SSet.{u}] z') ⟶
      (restrictedWord x y w z' S n i : SSet.{u}) :=
  SSet.Subcomplex.lift (((restrictedWord x y w z S n i).ι ▷ _) ≫ postcomposeWord x y w z' z T (n + 1))
    (by
      rintro d _ ⟨⟨q, f⟩, rfl⟩
      change (postcomposeWord x y w z' z T (n + 1) ≫ enrichedWordSlot x y w z' T n i).app d
        (q.val, f) ∈ S.obj d
      rw [postcomposeWord_slot]
      exact q.property)

/-- Composing with the subcomplex inclusion recovers the original word postcomposition. -/
@[reassoc (attr := simp)]
theorem postcomposeRestrictedWord_ι (S : T.Subcomplex) (n : ℕ) (i : Fin (n + 1)) :
    postcomposeRestrictedWord x y w z z' S n i ≫ (restrictedWord x y w z' S n i).ι =
      ((restrictedWord x y w z S n i).ι ▷ _) ≫ postcomposeWord x y w z' z T (n + 1) := rfl

private theorem oldComp_assoc_app {a b c e : C} (d : SimplexCategoryᵒᵖ)
    (f : (a ⟶[SSet.{u}] b).obj d) (g : (b ⟶[SSet.{u}] c).obj d) (h : (c ⟶[SSet.{u}] e).obj d) :
    (eComp SSet.{u} a c e).app d ((eComp SSet.{u} a b c).app d (f, g), h) =
      (eComp SSet.{u} a b e).app d (f, (eComp SSet.{u} b c e).app d (g, h)) :=
  congr($(e_assoc SSet.{u} a b c e).app d ⟨f, g, h⟩)

/-- Two successive postcompositions on an actual word compose their old arrows. -/
theorem postcomposeWord_assoc_app (T : SSet.{u}) (n : ℕ) (a : C) (d : SimplexCategoryᵒᵖ)
    (p : (wordOfLength x y w a T n).obj d) (f : (a ⟶[SSet.{u}] z).obj d)
    (g : (z ⟶[SSet.{u}] z').obj d) :
    (postcomposeWord x y w z' z T n).app d ((postcomposeWord x y w z a T n).app d (p, f), g) =
      (postcomposeWord x y w z' a T n).app d (p, (eComp SSet.{u} a z z').app d (f, g)) := by
  cases n with
  | zero => exact oldComp_assoc_app d p f g
  | succ n =>
    rcases p with ⟨b, m, c⟩
    exact congrArg (fun t ↦ (b, m, t)) (oldComp_assoc_app d c f g)

variable {x y} {S : T.Subcomplex} (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

private theorem reduce_last_postcompose_app (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (p : (wordOfLength x y w x T n).obj d) (a : (x ⟶[SSet.{u}] y).obj d)
    (b : (y ⟶[SSet.{u}] z).obj d) (c : (z ⟶[SSet.{u}] z').obj d) :
    (postcomposeWord x y w z' x T n).app d
        (p, (eComp SSet.{u} x y z').app d (a, (eComp SSet.{u} y z z').app d (b, c))) =
      (postcomposeWord x y w z' z T n).app d
        ((postcomposeWord x y w z x T n).app d (p, (eComp SSet.{u} x y z).app d (a, b)), c) :=
  (congrArg (fun f ↦ (postcomposeWord x y w z' x T n).app d (p, f))
    (oldComp_assoc_app d a b c).symm).trans
      (postcomposeWord_assoc_app x y w z z' T n x d p ((eComp SSet.{u} x y z).app d (a, b)) c).symm

private theorem reduce_last_postcompose (n : ℕ) :
    postcomposeRestrictedWord x y w z z' S n (Fin.last n) ≫ reduceEnrichedWordSlot w z' h n (Fin.last n) =
      (reduceEnrichedWordSlot w z h n (Fin.last n) ▷ (z ⟶[SSet.{u}] z')) ≫ postcomposeWord x y w z' z T n := by
  rw [reduceEnrichedWordSlot_last w z' h, reduceEnrichedWordSlot_last w z h]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  cases n with
  | zero =>
    rintro ⟨⟨⟨a, t, b⟩, ht⟩, c⟩
    let s := (restrictedSlotValue x y w z S 0 (Fin.last 0)).app d ⟨⟨a, t, b⟩, ht⟩
    exact reduce_last_postcompose_app (x := x) (y := y) w z z' 0 d a (h.app d s) b c
  | succ n =>
    rintro ⟨⟨⟨a, ⟨p, u, t⟩, b⟩, ht⟩, c⟩
    let s := (restrictedSlotValue x y w z S (n + 1) (Fin.last (n + 1))).app d ⟨⟨a, ⟨p, u, t⟩, b⟩, ht⟩
    exact reduce_last_postcompose_app (x := x) (y := y) w z z' (n + 1) d (a, p, u) (h.app d s) b c

private theorem reduce_prefix_postcompose (n : ℕ) (i : Fin (n + 1)) :
    postcomposeRestrictedWord x y w z z' S (n + 1) i.castSucc ≫
        reduceEnrichedWordSlot w z' h (n + 1) i.castSucc =
      (reduceEnrichedWordSlot w z h (n + 1) i.castSucc ▷ (z ⟶[SSet.{u}] z')) ≫
        postcomposeWord x y w z' z T (n + 1) := by
  rw [reduceEnrichedWordSlot_castSucc w z' h, reduceEnrichedWordSlot_castSucc w z h]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨⟨a, ⟨p, u, t⟩, b⟩, ht⟩, c⟩
  cases n <;> rfl

/-- Elementary reduction at any restricted slot commutes with old postcomposition.
Both maps act on the actual restricted word and the actual outgoing old Hom. -/
theorem reduceEnrichedWordSlot_postcompose (n : ℕ) (i : Fin (n + 1)) :
    postcomposeRestrictedWord x y w z z' S n i ≫ reduceEnrichedWordSlot w z' h n i =
      (reduceEnrichedWordSlot w z h n i ▷ (z ⟶[SSet.{u}] z')) ≫ postcomposeWord x y w z' z T n := by
  cases n with
  | zero =>
    have hi : i = Fin.last 0 := Fin.eq_zero i
    subst i
    exact reduce_last_postcompose w z z' h 0
  | succ n =>
    obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · exact reduce_prefix_postcompose w z z' h n i
    · exact reduce_last_postcompose w z z' h (n + 1)

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

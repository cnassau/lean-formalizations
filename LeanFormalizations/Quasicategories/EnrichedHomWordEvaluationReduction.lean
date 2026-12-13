module

public import LeanFormalizations.Quasicategories.EnrichedHomWordEvaluation

/-!
# Evaluation of elementary enriched word reductions

Evaluation in a target cocone respects each original restricted-slot
reduction of the finite enriched words in HTT Proposition A.3.2.4.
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

private theorem evaluateEnrichedWord_app_append (w z : C) (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (q : (wordOfLength x y w x T n).obj d) (t : T.obj d) (b : (y ⟶[SSet.{u}] z).obj d) :
    (evaluateEnrichedWord F k w (n + 1) z).app d ((appendSlotIso x y w z T n).hom.app d (q, t, b)) =
      (eComp SSet.{u} (F.obj w) (F.obj x) (F.obj z)).app d
        ((evaluateEnrichedWord F k w n x).app d q,
          (eComp SSet.{u} (F.obj x) (F.obj y) (F.obj z)).app d (k.app d t, (F.map y z).app d b)) :=
  congrArg (fun f ↦ f.app d (q, t, b)) (evaluateEnrichedWord_append F k w z n)

private theorem append_postcompose_app (w p z : C) (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (q : (wordOfLength x y w x T n).obj d) (t : T.obj d)
    (b : (y ⟶[SSet.{u}] p).obj d) (a : (p ⟶[SSet.{u}] z).obj d) :
    (postcomposeWord x y w z p T (n + 1)).app d ((appendSlotIso x y w p T n).hom.app d (q, t, b), a) =
      (appendSlotIso x y w z T n).hom.app d (q, t, (eComp SSet.{u} y p z).app d (b, a)) := by
  cases n with
  | zero => rfl
  | succ n =>
    rcases q with ⟨initial, middle, final⟩
    rfl

private theorem targetComp_assoc_app {a b c e : D} (d : SimplexCategoryᵒᵖ)
    (f : (a ⟶[SSet.{u}] b).obj d) (g : (b ⟶[SSet.{u}] c).obj d) (j : (c ⟶[SSet.{u}] e).obj d) :
    (eComp SSet.{u} a c e).app d ((eComp SSet.{u} a b c).app d (f, g), j) =
      (eComp SSet.{u} a b e).app d (f, (eComp SSet.{u} b c e).app d (g, j)) :=
  congrArg (fun m ↦ m.app d (f, g, j)) (e_assoc SSet.{u} a b c e)

/-- Evaluation takes an original old postcomposition to its target enriched composite. -/
theorem evaluateEnrichedWord_postcompose (w p z : C) (n : ℕ) :
    postcomposeWord x y w z p T n ≫ evaluateEnrichedWord F k w n z =
      (evaluateEnrichedWord F k w n p ⊗ₘ F.map p z) ≫ eComp SSet.{u} (F.obj w) (F.obj p) (F.obj z) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨q, a⟩
  cases n with
  | zero =>
    exact congrArg (fun f ↦ f.app d (q, a)) (F.map_comp w p z)
  | succ n =>
    let e := appendSlotIso x y w p T n
    let factors := e.inv.app d q
    have reconstruction : e.hom.app d (factors.1, factors.2.1, factors.2.2) = q :=
      congrArg (fun f ↦ f.app d q) e.inv_hom_id
    change (evaluateEnrichedWord F k w (n + 1) z).app d
        ((postcomposeWord x y w z p T (n + 1)).app d (q, a)) =
      (eComp SSet.{u} (F.obj w) (F.obj p) (F.obj z)).app d
        ((evaluateEnrichedWord F k w (n + 1) p).app d q, (F.map p z).app d a)
    rw [← reconstruction, append_postcompose_app, evaluateEnrichedWord_app_append,
      evaluateEnrichedWord_app_append]
    have mappedComp := congrArg (fun f ↦ f.app d (factors.2.2, a)) (F.map_comp y p z)
    change (F.map y z).app d ((eComp SSet.{u} y p z).app d (factors.2.2, a)) =
      (eComp SSet.{u} (F.obj y) (F.obj p) (F.obj z)).app d
        ((F.map y p).app d factors.2.2, (F.map p z).app d a) at mappedComp
    rw [mappedComp, ← targetComp_assoc_app d (k.app d factors.2.1),
      ← targetComp_assoc_app d ((evaluateEnrichedWord F k w n x).app d factors.1)]

variable {S : T.Subcomplex} (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
  (compatible : S.ι ≫ k = h ≫ F.map x y)

include compatible in
private theorem evaluateEnrichedWord_reduction_last_app (w z : C) (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (q : (restrictedWord x y w z S n (Fin.last n) : SSet.{u}).obj d) :
    (evaluateEnrichedWord F k w (n + 1) z).app d q.val =
      (evaluateEnrichedWord F k w n z).app d ((reduceEnrichedWordSlot w z h n (Fin.last n)).app d q) := by
  let e := appendSlotIso x y w z T n
  let factors := e.inv.app d q.val
  have reconstruction : e.hom.app d (factors.1, factors.2.1, factors.2.2) = q.val :=
    congrArg (fun f ↦ f.app d q.val) e.inv_hom_id
  have member : factors.2.1 ∈ S.obj d := by
    have slot := congrArg (fun f ↦ f.app d (factors.1, factors.2.1, factors.2.2))
      (appendSlotIso_slot_last x y w z T n)
    change (enrichedWordSlot x y w z T n (Fin.last n)).app d
      (e.hom.app d (factors.1, factors.2.1, factors.2.2)) = factors.2.1 at slot
    have mem := q.property
    change (enrichedWordSlot x y w z T n (Fin.last n)).app d q.val ∈ S.obj d at mem
    rw [← reconstruction, slot] at mem
    exact mem
  let restricted : (S : SSet.{u}).obj d := ⟨factors.2.1, member⟩
  have reduced := reduceEnrichedWordSlot_app_append_last w z h n d factors.1 factors.2.1 factors.2.2
    member q reconstruction.symm
  have postcompose := congrArg (fun f ↦ f.app d
    (factors.1, (eComp SSet.{u} x y z).app d (h.app d restricted, factors.2.2)))
      (evaluateEnrichedWord_postcompose F k w x z n)
  change (evaluateEnrichedWord F k w n z).app d
      ((postcomposeWord x y w z x T n).app d
        (factors.1, (eComp SSet.{u} x y z).app d (h.app d restricted, factors.2.2))) =
    (eComp SSet.{u} (F.obj w) (F.obj x) (F.obj z)).app d
      ((evaluateEnrichedWord F k w n x).app d factors.1,
        (F.map x z).app d ((eComp SSet.{u} x y z).app d (h.app d restricted, factors.2.2))) at postcompose
  have oldComp := congrArg (fun f ↦ f.app d (h.app d restricted, factors.2.2)) (F.map_comp x y z)
  have attaching : k.app d factors.2.1 = (F.map x y).app d (h.app d restricted) :=
    congrArg (fun f ↦ f.app d restricted) compatible
  rw [← reconstruction, evaluateEnrichedWord_app_append, reduced, postcompose, attaching]
  exact congrArg (fun b ↦ (eComp SSet.{u} (F.obj w) (F.obj x) (F.obj z)).app d
    ((evaluateEnrichedWord F k w n x).app d factors.1, b)) oldComp.symm

include compatible in
/-- Evaluation is invariant under the original reduction at any restricted slot. -/
theorem evaluateEnrichedWord_reduction (w z : C) (n : ℕ) (i : Fin (n + 1)) :
    (restrictedWord x y w z S n i).ι ≫ evaluateEnrichedWord F k w (n + 1) z =
      reduceEnrichedWordSlot w z h n i ≫ evaluateEnrichedWord F k w n z := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro q
  change (evaluateEnrichedWord F k w (n + 1) z).app d q.val =
    (evaluateEnrichedWord F k w n z).app d ((reduceEnrichedWordSlot w z h n i).app d q)
  induction n generalizing z with
  | zero =>
    have last : i = Fin.last 0 := Fin.eq_zero i
    subst i
    exact evaluateEnrichedWord_reduction_last_app F k h compatible w z 0 d q
  | succ n ih =>
    obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · let e := appendSlotIso x y w z T (n + 1)
      let factors := e.inv.app d q.val
      have reconstruction : e.hom.app d (factors.1, factors.2.1, factors.2.2) = q.val :=
        congrArg (fun f ↦ f.app d q.val) e.inv_hom_id
      have member : factors.1 ∈ (restrictedWord x y w x S n i).obj d := by
        have slot := congrArg (fun f ↦ f.app d (factors.1, factors.2.1, factors.2.2))
          (appendSlotIso_slot_castSucc x y w z T n i)
        change (enrichedWordSlot x y w z T (n + 1) i.castSucc).app d
          (e.hom.app d (factors.1, factors.2.1, factors.2.2)) =
            (enrichedWordSlot x y w x T n i).app d factors.1 at slot
        have mem := q.property
        change (enrichedWordSlot x y w z T (n + 1) i.castSucc).app d q.val ∈ S.obj d at mem
        rw [← reconstruction, slot] at mem
        exact mem
      let prefixWord : (restrictedWord x y w x S n i : SSet.{u}).obj d := ⟨factors.1, member⟩
      have reduced := reduceEnrichedWordSlot_app_append_castSucc w z h n i d prefixWord
        factors.2.1 factors.2.2 q reconstruction.symm
      rw [← reconstruction, evaluateEnrichedWord_app_append, reduced, evaluateEnrichedWord_app_append]
      exact congrArg (fun a ↦ (eComp SSet.{u} (F.obj w) (F.obj x) (F.obj z)).app d
        (a, (eComp SSet.{u} (F.obj x) (F.obj y) (F.obj z)).app d
          (k.app d factors.2.1, (F.map y z).app d factors.2.2))) (ih x i prefixWord)
    · exact evaluateEnrichedWord_reduction_last_app F k h compatible w z (n + 1) d q

/-- In the actual attaching cocone, the restriction equation supplies reduction invariance. -/
theorem evaluateEnrichedWord_cocone_reduction
    (P : PushoutCocone (walkingSimplicialArrow.map S.ι) (enrichedWordQuotientAttaching h).val)
    (w z : C) (n : ℕ) (i : Fin (n + 1)) :
    (restrictedWord x y w z S n i).ι ≫
        evaluateEnrichedWord P.inr (enrichedWordCoconeGenerator h P) w (n + 1) z =
      reduceEnrichedWordSlot w z h n i ≫
        evaluateEnrichedWord P.inr (enrichedWordCoconeGenerator h P) w n z :=
  evaluateEnrichedWord_reduction P.inr (enrichedWordCoconeGenerator h P) h
    (enrichedWordCoconeGenerator_attaching h P) w z n i

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

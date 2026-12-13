module

public import LeanFormalizations.Quasicategories.EnrichedHomWordEvaluationComposition

/-!
# The enriched pushout of actual Hom word quotients

The enriched Hom word construction in HTT Proposition A.3.2.4 gives the
pushout of the original marked walking-arrow attachment. Evaluation in a
target cocone preserves the original identities and composition.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

variable {C : SCat.{u}} {x y : C} {T : SSet.{u}} {S : T.Subcomplex}
  (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
  (P : PushoutCocone (walkingSimplicialArrow.map S.ι) (enrichedWordQuotientAttaching h).val)

/-- The actual quotient evaluator gives an enriched functor to any target attaching cocone. -/
@[expose] noncomputable def enrichedWordQuotientCoconeDesc :
    enrichedWordQuotientCategory h ⟶ P.pt where
  obj w := P.inr.obj w
  map w z := evaluateEnrichedWordCoconeQuotient h P w z
  map_id w := by
    let a : C := w
    change (eId SSet.{u} a ≫ oldHomToSimplicialWordQuotient a a h) ≫
        evaluateEnrichedWordCoconeQuotient h P a a = eId SSet.{u} (P.inr.obj a)
    rw [Category.assoc]
    have oldMap : oldHomToSimplicialWordQuotient a a h ≫ evaluateEnrichedWordCoconeQuotient h P a a =
        P.inr.map a a :=
      oldHomToSimplicialWordQuotient_evaluate P.inr (enrichedWordCoconeGenerator h P)
        h (enrichedWordCoconeGenerator_attaching h P) a a
    rw [oldMap, P.inr.map_id]
  map_comp w p z := evaluateEnrichedWordCoconeQuotient_comp h P w p z

/-- The comparison functor restricts to the actual old leg of the target cocone. -/
theorem enrichedWordQuotientCoconeDesc_inr :
    (enrichedWordQuotientAttachingCocone h).inr ≫ enrichedWordQuotientCoconeDesc h P = P.inr := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun w z ↦ ?_
  change (oldHomToSimplicialWordQuotient w z h ≫ evaluateEnrichedWordCoconeQuotient h P w z) ≫ 𝟙 _ =
    P.inr.map w z
  rw [Category.comp_id]
  exact oldHomToSimplicialWordQuotient_evaluate P.inr (enrichedWordCoconeGenerator h P)
    h (enrichedWordCoconeGenerator_attaching h P) w z

/-- The comparison functor restricts to the actual marked new-generator leg of the target cocone. -/
theorem enrichedWordQuotientCoconeDesc_inl :
    (enrichedWordQuotientAttachingCocone h).inl ≫ enrichedWordQuotientCoconeDesc h P = P.inl := by
  let gen := enrichedWordQuotientGenerator h
  let desc := enrichedWordQuotientCoconeDesc h P
  let classify := markedFunctorEquiv T (P.inr.obj x) (P.inr.obj y)
  let proposed : MarkedEnrichedFunctor (A := asSCat T) .source .target (P.inr.obj x) (P.inr.obj y) :=
    ⟨gen.val ≫ desc, congrArg desc.obj gen.property.1, congrArg desc.obj gen.property.2⟩
  let given : MarkedEnrichedFunctor (A := asSCat T) .source .target (P.inr.obj x) (P.inr.obj y) :=
    ⟨P.inl, enrichedWordCoconeGenerator_source h P, enrichedWordCoconeGenerator_target h P⟩
  have forward : homMap desc (a := x) (b := y) rfl rfl = evaluateEnrichedWordCoconeQuotient h P x y :=
    Category.comp_id _
  have comp := homMap_comp (F := gen.val) (G := desc) (H := proposed.val) rfl
    gen.property.1 gen.property.2 rfl rfl proposed.property.1 proposed.property.2
  change gen.val ≫ desc = P.inl
  apply congrArg Subtype.val (classify.injective (show classify proposed = classify given from ?_))
  change homMap proposed.val proposed.property.1 proposed.property.2 = enrichedWordCoconeGenerator h P
  exact comp.symm.trans ((congrArg₂ (fun f g ↦ f ≫ g) (enrichedWordQuotientGenerator_homMap h)
    forward).trans (enrichedWordQuotientGeneratorMap_evaluate P.inr (enrichedWordCoconeGenerator h P)
      h (enrichedWordCoconeGenerator_attaching h P)))


private theorem wordClass_append (w z : C) (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (q : (wordOfLength x y w x T n).obj d) (t : T.obj d) (b : (y ⟶[SSet.{u}] z).obj d) :
    (wordOfLengthToSimplicialQuotient w z h (n + 1)).app d
      ((appendSlotIso x y w z T n).hom.app d (q, t, b)) =
      (enrichedWordSimplicialQuotientComp w x z h).app d
        ((wordOfLengthToSimplicialQuotient w x h n).app d q,
          (enrichedWordSimplicialQuotientComp x y z h).app d
            ((enrichedWordQuotientGeneratorMap h).app d t, (oldHomToSimplicialWordQuotient y z h).app d b)) := by
  let idLeft := (eId SSet.{u} x).app d PUnit.unit
  let idRight := (eId SSet.{u} y).app d PUnit.unit
  let gen : (wordOfLength x y x y T 1).obj d := (idLeft, t, idRight)
  let tail : (wordOfLength x y x z T 1).obj d := (appendSlotIso x y x z T 0).hom.app d (idLeft, t, b)
  have tailWord : (concatEnrichedWord x y x y T 1 0 z).app d (gen, b) = tail := by
    change (idLeft, t, (eComp SSet.{u} y y z).app d (idRight, b)) = (idLeft, t, b)
    exact congrArg (fun c ↦ (idLeft, t, c))
      (congrArg (fun f ↦ f.app d b) (e_id_comp SSet.{u} y z))
  have tailClass := congrArg (fun f ↦ f.app d (gen, b)) (enrichedWordSimplicialQuotientComp_words x y z h 1 0)
  change (enrichedWordSimplicialQuotientComp x y z h).app d
      ((enrichedWordQuotientGeneratorMap h).app d t, (oldHomToSimplicialWordQuotient y z h).app d b) =
    (wordOfLengthToSimplicialQuotient x z h 1).app d ((concatEnrichedWord x y x y T 1 0 z).app d (gen, b))
    at tailClass
  rw [tailClass, tailWord]
  have fullClass := congrArg (fun f ↦ f.app d (q, tail)) (enrichedWordSimplicialQuotientComp_words w x z h n 1)
  change (enrichedWordSimplicialQuotientComp w x z h).app d
      ((wordOfLengthToSimplicialQuotient w x h n).app d q, (wordOfLengthToSimplicialQuotient x z h 1).app d tail) =
    (wordOfLengthToSimplicialQuotient w z h (n + 1)).app d ((concatEnrichedWord x y w x T n 1 z).app d (q, tail))
    at fullClass
  rw [fullClass]
  have append : (concatEnrichedWord x y w x T n 1 z).app d (q, tail) =
      (appendSlotIso x y w z T n).hom.app d (q, t, b) :=
    (concatEnrichedWord_app_append x y w x z T n 0 d q idLeft t b).trans
      (congrArg (fun a ↦ (appendSlotIso x y w z T n).hom.app d (a, t, b))
        (concatEnrichedWord_app_rightUnit w x n d q))
  exact congrArg (fun a ↦ (wordOfLengthToSimplicialQuotient w z h (n + 1)).app d a) append.symm

section Uniqueness

variable {D : SCat.{u}} (F : enrichedWordQuotientCategory h ⟶ D)

private abbrev restrictOld : C ⟶ D := oldEnrichedHomToWordQuotientCategory h ≫ F

private abbrev restrictGenerator : T ⟶ ((restrictOld h F).obj x ⟶[SSet.{u}] (restrictOld h F).obj y) :=
  enrichedWordQuotientGeneratorMap h ≫ F.map x y

private theorem quotientMap_evaluateRepresentative (w z : C) (n : ℕ) :
    wordOfLengthToSimplicialQuotient w z h n ≫ F.map w z =
      evaluateEnrichedWord (restrictOld h F) (restrictGenerator h F) w n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro word
    let e := appendSlotIso x y w z T n
    let factors := e.inv.app d word
    have reconstruct : e.hom.app d (factors.1, factors.2.1, factors.2.2) = word :=
      congrArg (fun f ↦ f.app d word) e.inv_hom_id
    change (F.map w z).app d ((wordOfLengthToSimplicialQuotient w z h (n + 1)).app d word) =
      (evaluateEnrichedWord (restrictOld h F) (restrictGenerator h F) w (n + 1) z).app d word
    rw [← reconstruct]
    change (F.map w z).app d ((wordOfLengthToSimplicialQuotient w z h (n + 1)).app d
        ((appendSlotIso x y w z T n).hom.app d (factors.1, factors.2.1, factors.2.2))) = _
    rw [wordClass_append]
    let leftClass := (wordOfLengthToSimplicialQuotient w x h n).app d factors.1
    let slotClass := (enrichedWordQuotientGeneratorMap h).app d factors.2.1
    let oldClass := (oldHomToSimplicialWordQuotient y z h).app d factors.2.2
    let tailClass := (enrichedWordSimplicialQuotientComp x y z h).app d (slotClass, oldClass)
    have mapOuter :
        (F.map w z).app d ((enrichedWordSimplicialQuotientComp w x z h).app d (leftClass, tailClass)) =
          (eComp SSet.{u} (F.obj w) (F.obj x) (F.obj z)).app d
            ((F.map w x).app d leftClass, (F.map x z).app d tailClass) :=
      congrArg (fun f ↦ f.app d (leftClass, tailClass)) (F.map_comp w x z)
    have mapInner :
        (F.map x z).app d tailClass = (eComp SSet.{u} (F.obj x) (F.obj y) (F.obj z)).app d
          ((F.map x y).app d slotClass, (F.map y z).app d oldClass) :=
      congrArg (fun f ↦ f.app d (slotClass, oldClass)) (F.map_comp x y z)
    have mapPrefix : (F.map w x).app d leftClass =
        (evaluateEnrichedWord (restrictOld h F) (restrictGenerator h F) w n x).app d factors.1 :=
      congrArg (fun f ↦ f.app d factors.1) (ih x)
    change (F.map w z).app d ((enrichedWordSimplicialQuotientComp w x z h).app d (leftClass, tailClass)) = _
    rw [mapOuter, mapInner, mapPrefix]
    exact (congrArg (fun f ↦ f.app d (factors.1, factors.2.1, factors.2.2))
      (evaluateEnrichedWord_append (restrictOld h F) (restrictGenerator h F) w z n)).symm

private noncomputable def inducedCocone :
    PushoutCocone (walkingSimplicialArrow.map S.ι) (enrichedWordQuotientAttaching h).val :=
  PushoutCocone.mk ((enrichedWordQuotientAttachingCocone h).inl ≫ F) (restrictOld h F)
    (by
      change walkingSimplicialArrow.map S.ι ≫ ((enrichedWordQuotientGenerator h).val ≫ F) =
        (enrichedWordQuotientAttaching h).val ≫ (oldEnrichedHomToWordQuotientCategory h ≫ F)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ F) (enrichedWordQuotientAttachingSquare h)).trans (Category.assoc _ _ _)))

private theorem inducedCocone_generator :
    enrichedWordCoconeGenerator h (inducedCocone h F) = restrictGenerator h F := by
  let Q := inducedCocone h F
  let gen := enrichedWordQuotientGenerator h
  have comp := homMap_comp (F := gen.val) (G := F) (H := Q.inl) rfl gen.property.1 gen.property.2 rfl rfl
    (enrichedWordCoconeGenerator_source h Q) (enrichedWordCoconeGenerator_target h Q)
  have plain : homMap F (a := x) (b := y) rfl rfl = F.map x y := Category.comp_id _
  exact comp.symm.trans (congrArg₂ (fun f g ↦ f ≫ g) (enrichedWordQuotientGenerator_homMap h) plain)

private theorem desc_inducedCocone :
    enrichedWordQuotientCoconeDesc h (inducedCocone h F) = F := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun w z ↦ ?_
  let Q := inducedCocone h F
  let u : C := w
  let v : C := z
  change evaluateEnrichedWordCoconeQuotient h Q u v ≫ 𝟙 _ = F.map w z
  rw [Category.comp_id]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  refine Quot.inductionOn a ?_
  rintro ⟨n, a⟩
  change (evaluateEnrichedWordCoconeQuotient h Q u v).app d
      ((wordOfLengthToSimplicialQuotient u v h n).app d a) =
    (F.map w z).app d ((wordOfLengthToSimplicialQuotient u v h n).app d a)
  have eval := congrArg (fun f ↦ f.app d a)
    (wordOfLengthToSimplicialQuotient_evaluate Q.inr (enrichedWordCoconeGenerator h Q) h
      (enrichedWordCoconeGenerator_attaching h Q) u v n)
  change _ = (evaluateEnrichedWord (restrictOld h F) (enrichedWordCoconeGenerator h Q) u n v).app d a at eval
  have generator := congrArg (fun k ↦ (evaluateEnrichedWord (restrictOld h F) k u n v).app d a)
    (inducedCocone_generator h F)
  exact eval.trans (generator.trans
    (congrArg (fun f ↦ f.app d a) (quotientMap_evaluateRepresentative h F u v n)).symm)

end Uniqueness

private theorem inducedCocone_eq (F : enrichedWordQuotientCategory h ⟶ P.pt)
    (left : (enrichedWordQuotientAttachingCocone h).inl ≫ F = P.inl)
    (right : (enrichedWordQuotientAttachingCocone h).inr ≫ F = P.inr) :
    inducedCocone h F = P := by
  cases P with
  | mk point legs =>
    apply congrArg (Cocone.mk point)
    apply NatTrans.ext
    funext j
    rcases j with _ | (_ | _)
    · exact (congrArg ((walkingSimplicialArrow.map S.ι) ≫ ·) left).trans
        (PushoutCocone.condition_zero ⟨point, legs⟩).symm
    · exact left
    · exact right

/-- A comparison functor is uniquely determined by its two original attaching-leg equations. -/
theorem enrichedWordQuotientCoconeDesc_unique (F : enrichedWordQuotientCategory h ⟶ P.pt)
    (left : (enrichedWordQuotientAttachingCocone h).inl ≫ F = P.inl)
    (right : (enrichedWordQuotientAttachingCocone h).inr ≫ F = P.inr) :
    F = enrichedWordQuotientCoconeDesc h P := by
  have descEq : HEq (enrichedWordQuotientCoconeDesc h (inducedCocone h F))
      (enrichedWordQuotientCoconeDesc h P) := by rw [inducedCocone_eq h P F left right]
  exact (desc_inducedCocone h F).symm.trans (eq_of_heq descEq)

/-- The original marked attaching cocone of actual word quotient Homs is a strict enriched pushout. -/
noncomputable def enrichedWordQuotientAttachingCoconeIsColimit :
    IsColimit (enrichedWordQuotientAttachingCocone h) :=
  PushoutCocone.IsColimit.mk (enrichedWordQuotientAttachingSquare h)
    (enrichedWordQuotientCoconeDesc h) (enrichedWordQuotientCoconeDesc_inl h)
    (enrichedWordQuotientCoconeDesc_inr h) (enrichedWordQuotientCoconeDesc_unique h)

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

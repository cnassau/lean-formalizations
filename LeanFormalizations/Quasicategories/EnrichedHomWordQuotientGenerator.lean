module

public import LeanFormalizations.Quasicategories.EnrichedHomWordQuotientCategory
public import LeanFormalizations.Quasicategories.SimplicialWalkingArrow

/-!
# The marked generator of the enriched Hom word quotient

In the word construction of HTT Proposition A.3.2.4 a new arrow is the
one-slot word with old identities on both sides. Its restriction to the
attaching subcomplex is the old arrow prescribed by the attaching map.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

variable {C : SCat.{u}} {x y : C} {T : SSet.{u}} {S : T.Subcomplex}
  (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

/-- A new arrow is the literal length-one word flanked by the original identities. -/
@[expose] def enrichedWordQuotientGeneratorMap : T ⟶ enrichedWordSimplicialQuotient x y h :=
  (show T ⟶ wordOfLength x y x y T 1 from
    lift (toUnit T ≫ eId SSet.{u} x) (lift (𝟙 T) (toUnit T ≫ eId SSet.{u} y))) ≫
      wordOfLengthToSimplicialQuotient x y h 1

/-- The original degreewise representative of the new arrow. -/
theorem enrichedWordQuotientGeneratorMap_app (d : SimplexCategoryᵒᵖ) (t : T.obj d) :
    (enrichedWordQuotientGeneratorMap h).app d t =
      (wordOfLengthToSimplicialQuotient x y h 1).app d
        ((eId SSet.{u} x).app d PUnit.unit, t, (eId SSet.{u} y).app d PUnit.unit) :=
  rfl

/-- An attaching simplex represents the literal old arrow chosen by the original map. -/
theorem enrichedWordQuotientGeneratorMap_attaching :
    S.ι ≫ enrichedWordQuotientGeneratorMap h = h ≫ oldHomToSimplicialWordQuotient x y h := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  let left := (eId SSet.{u} x).app d PUnit.unit
  let right := (eId SSet.{u} y).app d PUnit.unit
  let word := (appendSlotIso x y x y T 0).hom.app d (left, t.val, right)
  have member : word ∈ (restrictedWord x y x y S 0 (Fin.last 0)).obj d := by
    change (enrichedWordSlot x y x y T 0 (Fin.last 0)).app d word ∈ S.obj d
    have slot := congrArg (fun f ↦ f.app d (left, t.val, right)) (appendSlotIso_slot_last x y x y T 0)
    exact slot.symm ▸ t.property
  let restricted : (restrictedWord x y x y S 0 (Fin.last 0) : SSet.{u}).obj d := ⟨word, member⟩
  have reduced := reduceEnrichedWordSlot_app_append_last x y h 0 d left t.val right t.property restricted rfl
  have rightUnit : (eComp SSet.{u} x y y).app d (h.app d t, right) = h.app d t :=
    congrArg (fun f ↦ f.app d (h.app d t)) (e_comp_id SSet.{u} x y)
  have leftUnit : (eComp SSet.{u} x x y).app d (left, h.app d t) = h.app d t :=
    congrArg (fun f ↦ f.app d (h.app d t)) (e_id_comp SSet.{u} x y)
  change (reduceEnrichedWordSlot x y h 0 (Fin.last 0)).app d restricted =
    (eComp SSet.{u} x x y).app d (left, (eComp SSet.{u} x y y).app d (h.app d t, right)) at reduced
  rw [rightUnit, leftUnit] at reduced
  have eq := congrArg (fun f ↦ f.app d restricted)
    (wordOfLengthToSimplicialQuotient_reduction x y h 0 (Fin.last 0))
  change (wordOfLengthToSimplicialQuotient x y h 1).app d word =
    (oldHomToSimplicialWordQuotient x y h).app d
      ((reduceEnrichedWordSlot x y h 0 (Fin.last 0)).app d restricted) at eq
  rw [reduced] at eq
  exact eq

/-- The original attaching map gives the marked functor from the walking arrow of the subcomplex. -/
@[expose] noncomputable def enrichedWordQuotientAttaching :
    MarkedEnrichedFunctor (A := asSCat (S : SSet.{u})) .source .target x y :=
  (markedFunctorEquiv (S : SSet.{u}) x y).symm h

/-- The walking arrow of new slots maps into the assembled quotient category. -/
@[expose] noncomputable def enrichedWordQuotientGenerator :
    MarkedEnrichedFunctor (A := asSCat T) (C := enrichedWordQuotientCategory h) .source .target
      ((oldEnrichedHomToWordQuotientCategory h).obj x) ((oldEnrichedHomToWordQuotientCategory h).obj y) :=
  (markedFunctorEquiv T _ _).symm (enrichedWordQuotientGeneratorMap h)

/-- The actual source of the walking arrow maps to the corresponding old source. -/
theorem enrichedWordQuotientGenerator_source :
    (enrichedWordQuotientGenerator h).val.obj .source = (oldEnrichedHomToWordQuotientCategory h).obj x :=
  (enrichedWordQuotientGenerator h).property.1

/-- The actual target of the walking arrow maps to the corresponding old target. -/
theorem enrichedWordQuotientGenerator_target :
    (enrichedWordQuotientGenerator h).val.obj .target = (oldEnrichedHomToWordQuotientCategory h).obj y :=
  (enrichedWordQuotientGenerator h).property.2

/-- With both prescribed images, the forward Hom map is the actual generator map. -/
theorem enrichedWordQuotientGenerator_homMap :
    homMap (enrichedWordQuotientGenerator h).val
      (enrichedWordQuotientGenerator_source h) (enrichedWordQuotientGenerator_target h) =
        enrichedWordQuotientGeneratorMap h :=
  (markedFunctorEquiv T _ _).apply_symm_apply _

/-- The actual marked generator and original attaching functor form the attaching square. -/
theorem enrichedWordQuotientAttachingSquare :
    walkingSimplicialArrow.map S.ι ≫ (enrichedWordQuotientGenerator h).val =
      (enrichedWordQuotientAttaching h).val ≫ oldEnrichedHomToWordQuotientCategory h := by
  let old := oldEnrichedHomToWordQuotientCategory h
  let gen := enrichedWordQuotientGenerator h
  let attach := enrichedWordQuotientAttaching h
  let classify := markedFunctorEquiv (S : SSet.{u}) (old.obj x) (old.obj y)
  let pre : MarkedEnrichedFunctor (A := asSCat (S : SSet.{u})) .source .target (old.obj x) (old.obj y) :=
    ⟨walkingSimplicialArrow.map S.ι ≫ gen.val, gen.property.1, gen.property.2⟩
  let sourceObj : asSCat (S : SSet.{u}) := SimplicialWalkingArrow.source
  let targetObj : asSCat (S : SSet.{u}) := SimplicialWalkingArrow.target
  have postSource : (attach.val ≫ old).obj sourceObj = old.obj x := by
    change old.obj (attach.val.obj sourceObj) = old.obj x
    exact congrArg (fun w : C ↦ old.obj w) attach.property.1
  have postTarget : (attach.val ≫ old).obj targetObj = old.obj y := by
    change old.obj (attach.val.obj targetObj) = old.obj y
    exact congrArg (fun w : C ↦ old.obj w) attach.property.2
  let post : MarkedEnrichedFunctor (A := asSCat (S : SSet.{u})) (C := enrichedWordQuotientCategory h)
      .source .target (old.obj x) (old.obj y) :=
    ⟨attach.val ≫ old, postSource, postTarget⟩
  have preMap : classify pre = S.ι ≫ enrichedWordQuotientGeneratorMap h :=
    (markedFunctorEquiv_precomp S.ι (old.obj x) (old.obj y) gen).trans
      (congrArg (S.ι ≫ ·) ((markedFunctorEquiv T (old.obj x) (old.obj y)).apply_symm_apply _))
  have attachMap : homMap attach.val attach.property.1 attach.property.2 = h :=
    (markedFunctorEquiv (S : SSet.{u}) x y).apply_symm_apply _
  have oldMap : homMap old (a := x) (b := y) rfl rfl = oldHomToSimplicialWordQuotient x y h :=
    Category.comp_id _
  have postMap : classify post = h ≫ oldHomToSimplicialWordQuotient x y h := by
    change homMap post.val post.property.1 post.property.2 = _
    have composition := homMap_comp (F := attach.val) (G := old) (H := post.val) rfl
      attach.property.1 attach.property.2 rfl rfl post.property.1 post.property.2
    exact composition.symm.trans (congrArg₂ (fun f g ↦ f ≫ g) attachMap oldMap)
  exact congrArg Subtype.val
    (classify.injective (preMap.trans ((enrichedWordQuotientGeneratorMap_attaching h).trans postMap.symm)))

/-- The commuting square gives the cocone on the original enriched attaching span. -/
@[expose] noncomputable def enrichedWordQuotientAttachingCocone :
    PushoutCocone (walkingSimplicialArrow.map S.ι) (enrichedWordQuotientAttaching h).val :=
  PushoutCocone.mk (enrichedWordQuotientGenerator h).val
    (oldEnrichedHomToWordQuotientCategory h) (enrichedWordQuotientAttachingSquare h)

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

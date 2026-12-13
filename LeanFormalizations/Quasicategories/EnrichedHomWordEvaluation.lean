module

public import LeanFormalizations.Quasicategories.EnrichedHomWordQuotientGenerator

/-!
# Evaluation of enriched Hom words in a target cocone

An enriched functor on the old category and a map on the new slots
evaluate the original finite words in the proof of HTT Proposition A.3.2.4.
A cocone on the attaching span supplies that map and its attaching equation.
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

/-- Evaluate each original finite word using the old functor and the given map on new slots. -/
@[expose] def evaluateEnrichedWord (w : C) :
    ∀ (n : ℕ) (z : C), wordOfLength x y w z T n ⟶ (F.obj w ⟶[SSet.{u}] F.obj z)
  | 0, z => F.map w z
  | n + 1, z =>
    (appendSlotIso x y w z T n).inv ≫
      (evaluateEnrichedWord w n x ⊗ₘ
        ((k ⊗ₘ F.map y z) ≫ eComp SSet.{u} (F.obj x) (F.obj y) (F.obj z))) ≫
      eComp SSet.{u} (F.obj w) (F.obj x) (F.obj z)

/-- Length-zero evaluation is the original old Hom map. -/
theorem evaluateEnrichedWord_zero (w z : C) : evaluateEnrichedWord F k w 0 z = F.map w z :=
  rfl

/-- An appended word is evaluated by composing its evaluated prefix, last slot and final old arrow. -/
theorem evaluateEnrichedWord_append (w z : C) (n : ℕ) :
    (appendSlotIso x y w z T n).hom ≫ evaluateEnrichedWord F k w (n + 1) z =
      (evaluateEnrichedWord F k w n x ⊗ₘ
        ((k ⊗ₘ F.map y z) ≫ eComp SSet.{u} (F.obj x) (F.obj y) (F.obj z))) ≫
        eComp SSet.{u} (F.obj w) (F.obj x) (F.obj z) := by
  rw [evaluateEnrichedWord, Iso.hom_inv_id_assoc]

/-- The original generator word evaluates to the given new arrow. -/
theorem evaluateEnrichedWord_app_generator (d : SimplexCategoryᵒᵖ) (t : T.obj d) :
    (evaluateEnrichedWord F k x 1 y).app d
        ((eId SSet.{u} x).app d PUnit.unit, t, (eId SSet.{u} y).app d PUnit.unit) =
      k.app d t := by
  have leftMap : (F.map x x).app d ((eId SSet.{u} x).app d PUnit.unit) =
      (eId SSet.{u} (F.obj x)).app d PUnit.unit :=
    congrArg (fun f ↦ f.app d PUnit.unit) (F.map_id x)
  have rightMap : (F.map y y).app d ((eId SSet.{u} y).app d PUnit.unit) =
      (eId SSet.{u} (F.obj y)).app d PUnit.unit :=
    congrArg (fun f ↦ f.app d PUnit.unit) (F.map_id y)
  have leftUnit :
      (eComp SSet.{u} (F.obj x) (F.obj x) (F.obj y)).app d
          ((eId SSet.{u} (F.obj x)).app d PUnit.unit, k.app d t) = k.app d t :=
    congrArg (fun f ↦ f.app d (k.app d t)) (e_id_comp SSet.{u} (F.obj x) (F.obj y))
  have rightUnit :
      (eComp SSet.{u} (F.obj x) (F.obj y) (F.obj y)).app d
          (k.app d t, (eId SSet.{u} (F.obj y)).app d PUnit.unit) = k.app d t :=
    congrArg (fun f ↦ f.app d (k.app d t)) (e_comp_id SSet.{u} (F.obj x) (F.obj y))
  change (eComp SSet.{u} (F.obj x) (F.obj x) (F.obj y)).app d
      ((F.map x x).app d ((eId SSet.{u} x).app d PUnit.unit),
        (eComp SSet.{u} (F.obj x) (F.obj y) (F.obj y)).app d
          (k.app d t, (F.map y y).app d ((eId SSet.{u} y).app d PUnit.unit))) = _
  rw [leftMap, rightMap, rightUnit, leftUnit]

variable {S : T.Subcomplex} (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))
  (P : PushoutCocone (walkingSimplicialArrow.map S.ι) (enrichedWordQuotientAttaching h).val)

/-- The new-slot leg of an arbitrary cocone sends its source to the image of the original mark. -/
theorem enrichedWordCoconeGenerator_source : P.inl.obj .source = P.inr.obj x := by
  have eq := congrArg (fun F' : asSCat (S : SSet.{u}) ⟶ P.pt ↦ F'.obj SimplicialWalkingArrow.source)
    P.condition
  exact eq.trans (congrArg (fun w : C ↦ P.inr.obj w) (enrichedWordQuotientAttaching h).property.1)

/-- The new-slot leg of an arbitrary cocone sends its target to the image of the original mark. -/
theorem enrichedWordCoconeGenerator_target : P.inl.obj .target = P.inr.obj y := by
  have eq := congrArg (fun F' : asSCat (S : SSet.{u}) ⟶ P.pt ↦ F'.obj SimplicialWalkingArrow.target)
    P.condition
  exact eq.trans (congrArg (fun w : C ↦ P.inr.obj w) (enrichedWordQuotientAttaching h).property.2)

/-- Use the actual forward Hom of the cocone leg with its two prescribed images. -/
@[expose] noncomputable def enrichedWordCoconeGenerator : T ⟶ (P.inr.obj x ⟶[SSet.{u}] P.inr.obj y) :=
  homMap P.inl (enrichedWordCoconeGenerator_source h P) (enrichedWordCoconeGenerator_target h P)

/-- Cocone commutativity gives exactly the original attaching equation on the new-slot map. -/
theorem enrichedWordCoconeGenerator_attaching :
    S.ι ≫ enrichedWordCoconeGenerator h P = h ≫ P.inr.map x y := by
  let attach := enrichedWordQuotientAttaching h
  let classify := markedFunctorEquiv (S : SSet.{u}) (P.inr.obj x) (P.inr.obj y)
  let given : MarkedEnrichedFunctor (A := asSCat T) .source .target (P.inr.obj x) (P.inr.obj y) :=
    ⟨P.inl, enrichedWordCoconeGenerator_source h P, enrichedWordCoconeGenerator_target h P⟩
  let pre : MarkedEnrichedFunctor (A := asSCat (S : SSet.{u})) .source .target (P.inr.obj x) (P.inr.obj y) :=
    ⟨walkingSimplicialArrow.map S.ι ≫ given.val, given.property.1, given.property.2⟩
  let post : MarkedEnrichedFunctor (A := asSCat (S : SSet.{u})) .source .target (P.inr.obj x) (P.inr.obj y) :=
    ⟨attach.val ≫ P.inr, congrArg P.inr.obj attach.property.1, congrArg P.inr.obj attach.property.2⟩
  have preMap : classify pre = S.ι ≫ enrichedWordCoconeGenerator h P :=
    markedFunctorEquiv_precomp S.ι (P.inr.obj x) (P.inr.obj y) given
  have attachMap : homMap attach.val attach.property.1 attach.property.2 = h :=
    (markedFunctorEquiv (S : SSet.{u}) x y).apply_symm_apply _
  have oldMap : homMap P.inr (a := x) (b := y) rfl rfl = P.inr.map x y := Category.comp_id _
  have postMap : classify post = h ≫ P.inr.map x y := by
    change homMap post.val post.property.1 post.property.2 = _
    have composition := homMap_comp (F := attach.val) (G := P.inr) (H := post.val) rfl
      attach.property.1 attach.property.2 rfl rfl post.property.1 post.property.2
    exact composition.symm.trans (congrArg₂ (fun f g ↦ f ≫ g) attachMap oldMap)
  have legs : pre = post := Subtype.ext P.condition
  exact preMap.symm.trans ((congrArg classify legs).trans postMap)

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

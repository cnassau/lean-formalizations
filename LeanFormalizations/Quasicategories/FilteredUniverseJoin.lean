module

public import LeanFormalizations.Quasicategories.FilteredUniverse
public import LeanFormalizations.Quasicategories.JoinExtensions
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves

/-!
# The simplicial join under change of universe

The augmented external product commutes with lifting, including at the
empty ordinal. The join comparison follows by preservation of the pointwise
left Kan extension. Its values on the unit give both inclusion formulas.
-/

public section

open CategoryTheory Functor Limits Opposite MonoidalCategory
open scoped Simplicial CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct

universe u v

namespace LeanFormalizations.Quasicategories
noncomputable section

private abbrev uliftJoinProduct (X Y : SSet) := (terminalAugmentation.obj X ⊠ terminalAugmentation.obj Y)
private abbrev uliftJoinAugmented (X Y : SSet) :=
  augmentedJoinBifunctor.obj (terminalAugmentation.obj X, terminalAugmentation.obj Y)

private def augLift (X : SSet.{u}) :
    terminalAugmentation.obj X ⋙ CategoryTheory.uliftFunctor.{v, u} ≅
      terminalAugmentation.obj ((SSet.uliftFunctor.{v, u}).obj X) := by
  fapply NatIso.ofComponents
  · rintro ⟨d⟩
    cases d with
    | of d => exact Iso.refl _
    | star =>
      exact Equiv.toIso
        { toFun := fun _ ↦ PUnit.unit
          invFun := fun _ ↦ ULift.up PUnit.unit
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
  · rintro ⟨d⟩ ⟨e⟩ f
    cases d <;> cases e
    · rfl
    · rfl
    · exact (show PEmpty from f.unop).elim
    · rfl

private def prodLift (X Y : SSet.{u}) :
    uliftJoinProduct X Y ⋙ CategoryTheory.uliftFunctor.{v, u} ≅
      uliftJoinProduct ((SSet.uliftFunctor.{v, u}).obj X) ((SSet.uliftFunctor.{v, u}).obj Y) := by
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ ((augLift.{u, v} X).hom.app d.1 (ULift.up x.down.1),
                         (augLift.{u, v} Y).hom.app d.2 (ULift.up x.down.2))
      invFun := fun x ↦ ULift.up (((augLift.{u, v} X).inv.app d.1 x.1).down,
                                  ((augLift.{u, v} Y).inv.app d.2 x.2).down)
      left_inv := ?_
      right_inv := ?_ }) ?_
  · intro x
    apply ULift.ext
    exact Prod.ext (congrArg ULift.down (Iso.hom_inv_id_apply ((augLift X).app d.1) _))
      (congrArg ULift.down (Iso.hom_inv_id_apply ((augLift Y).app d.2) _))
  · intro x
    exact Prod.ext (Iso.inv_hom_id_apply ((augLift X).app d.1) x.1)
      (Iso.inv_hom_id_apply ((augLift Y).app d.2) x.2)
  · intro d e f
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext
      (ConcreteCategory.congr_hom (CC := fun T : Type (max u v) ↦ T)
        ((augLift.{u, v} X).hom.naturality f.1) (ULift.up x.down.1))
      (ConcreteCategory.congr_hom (CC := fun T : Type (max u v) ↦ T)
        ((augLift.{u, v} Y).hom.naturality f.2) (ULift.up x.down.2))

section

variable {A B : Type} [SmallCategory A] [SmallCategory B] (D : A ⥤ B)
  {F : A ⥤ Type u} {G : A ⥤ Type (max u v)}
  (e : F ⋙ CategoryTheory.uliftFunctor.{v, u} ≅ G)

/-- Universe lifting preserves the pointwise Kan extension of types. -/
private def lanLiftIso :
    D.lan.obj F ⋙ CategoryTheory.uliftFunctor.{v, u} ≅ D.lan.obj G := by
  letI : (D.lan.obj F ⋙ CategoryTheory.uliftFunctor.{v, u}).IsLeftKanExtension
      (whiskerRight (D.lanUnit.app F) CategoryTheory.uliftFunctor.{v, u} ≫
        (Functor.associator _ _ _).hom) :=
    PreservesLeftKanExtension.preserves (D.lan.obj F) (D.lanUnit.app F)
  exact leftKanExtensionUniqueOfIso _
    (whiskerRight (D.lanUnit.app F) CategoryTheory.uliftFunctor.{v, u} ≫
      (Functor.associator _ _ _).hom)
    e (D.lan.obj G) (D.lanUnit.app G)

private theorem lanLiftIso_fac :
    whiskerRight (D.lanUnit.app F) CategoryTheory.uliftFunctor.{v, u} ≫
      (Functor.associator _ _ _).hom ≫ whiskerLeft D (lanLiftIso D e).hom =
      e.hom ≫ D.lanUnit.app G := by
  rw [← Category.assoc]
  simp only [lanLiftIso, leftKanExtensionUniqueOfIso_hom, descOfIsLeftKanExtension_fac]

private theorem lanLiftIso_naturality {F' : A ⥤ Type u} {G' : A ⥤ Type (max u v)}
    (e' : F' ⋙ CategoryTheory.uliftFunctor.{v, u} ≅ G') (f : F ⟶ F') (g : G ⟶ G')
    (h : whiskerRight f CategoryTheory.uliftFunctor.{v, u} ≫ e'.hom = e.hom ≫ g) :
    whiskerRight (D.lan.map f) CategoryTheory.uliftFunctor.{v, u} ≫ (lanLiftIso D e').hom =
      (lanLiftIso D e).hom ≫ D.lan.map g := by
  let V := CategoryTheory.uliftFunctor.{v, u}
  let η (H : A ⥤ Type u) := whiskerRight (D.lanUnit.app H) V ≫
    (Functor.associator _ _ _).hom
  have natural : η F ≫ whiskerLeft D (whiskerRight (D.lan.map f) V) =
      whiskerRight f V ≫ η F' := by
    apply NatTrans.ext
    funext x
    have w : f.app x ≫ (D.lanUnit.app F').app x =
        (D.lanUnit.app F).app x ≫ (D.lan.map f).app (D.obj x) :=
      NatTrans.congr_app (D.lanUnit.naturality f) x
    exact (V.map_comp _ _).symm.trans ((congrArg V.map w.symm).trans (V.map_comp _ _))
  have fac : η F ≫ whiskerLeft D (lanLiftIso D e).hom = e.hom ≫ D.lanUnit.app G :=
    lanLiftIso_fac D e
  have fac' : η F' ≫ whiskerLeft D (lanLiftIso D e').hom = e'.hom ≫ D.lanUnit.app G' :=
    lanLiftIso_fac D e'
  let : (D.lan.obj F ⋙ V).IsLeftKanExtension (η F) :=
    PreservesLeftKanExtension.preserves (D.lan.obj F) (D.lanUnit.app F)
  have nat : g ≫ D.lanUnit.app G' = D.lanUnit.app G ≫ whiskerLeft D (D.lan.map g) :=
    D.lanUnit.naturality g
  apply hom_ext_of_isLeftKanExtension _ (η F)
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, ← Category.assoc, natural, Category.assoc,
    fac', ← Category.assoc, h, Category.assoc, nat, ← Category.assoc, ← fac,
    Category.assoc]

end

private def augJoinLift (X Y : SSet.{u}) :
    uliftJoinAugmented X Y ⋙ CategoryTheory.uliftFunctor.{v, u} ≅
      uliftJoinAugmented ((SSet.uliftFunctor.{v, u}).obj X) ((SSet.uliftFunctor.{v, u}).obj Y) :=
  lanLiftIso augmentedOrdinalSum (prodLift X Y)

/-- Lifting both inputs commutes with the simplicial join of HTT 1.2.8.1. -/
def uliftJoinIso (X Y : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).obj (simplicialJoin X Y) ≅
      simplicialJoin ((SSet.uliftFunctor.{v, u}).obj X) ((SSet.uliftFunctor.{v, u}).obj Y) :=
  isoWhiskerLeft AugmentedSimplexCategory.inclusion.op (augJoinLift X Y)

theorem uliftJoinIso_inl (X Y : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).map (simplicialJoinInl X Y) ≫ (uliftJoinIso.{u, v} X Y).hom =
      simplicialJoinInl ((SSet.uliftFunctor.{v, u}).obj X) ((SSet.uliftFunctor.{v, u}).obj Y) := by
  ext d x
  exact ConcreteCategory.congr_hom (CC := fun T : Type (max u v) ↦ T)
    (NatTrans.congr_app (lanLiftIso_fac augmentedOrdinalSum (prodLift.{u, v} X Y))
      (AugmentedSimplexCategory.inclusion.op.obj d, op WithInitial.star))
    (ULift.up (x.down, PUnit.unit))

theorem uliftJoinIso_inr (X Y : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).map (simplicialJoinInr X Y) ≫ (uliftJoinIso.{u, v} X Y).hom =
      simplicialJoinInr ((SSet.uliftFunctor.{v, u}).obj X) ((SSet.uliftFunctor.{v, u}).obj Y) := by
  ext d y
  exact ConcreteCategory.congr_hom (CC := fun T : Type (max u v) ↦ T)
    (NatTrans.congr_app (lanLiftIso_fac augmentedOrdinalSum (prodLift.{u, v} X Y))
      (op WithInitial.star, AugmentedSimplexCategory.inclusion.op.obj d))
    (ULift.up (PUnit.unit, y.down))

/-- The comparison respects changes of both diagrams, including restriction
along any map of standard simplices in the right input. -/
theorem uliftJoinIso_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    (SSet.uliftFunctor.{v, u}).map (simplicialJoinBifunctor.map (f ×ₘ g)) ≫
      (uliftJoinIso.{u, v} X' Y').hom =
      (uliftJoinIso.{u, v} X Y).hom ≫
        simplicialJoinBifunctor.map ((SSet.uliftFunctor.{v, u}).map f ×ₘ (SSet.uliftFunctor.{v, u}).map g) := by
  let m := (externalProductBifunctor _ _ _).map
    (terminalAugmentation.map f ×ₘ terminalAugmentation.map g)
  let n := (externalProductBifunctor _ _ _).map
    (terminalAugmentation.map ((SSet.uliftFunctor.{v, u}).map f) ×ₘ
      terminalAugmentation.map ((SSet.uliftFunctor.{v, u}).map g))
  have square : whiskerRight m CategoryTheory.uliftFunctor.{v, u} ≫ (prodLift X' Y').hom =
      (prodLift X Y).hom ≫ n := by
    apply NatTrans.ext
    funext ⟨⟨a⟩, ⟨b⟩⟩
    cases a <;> cases b <;> rfl
  apply SSet.hom_ext
  intro d
  exact NatTrans.congr_app
    (lanLiftIso_naturality augmentedOrdinalSum (prodLift X Y) (prodLift X' Y') m n square)
    (AugmentedSimplexCategory.inclusion.op.obj d)

end
end LeanFormalizations.Quasicategories

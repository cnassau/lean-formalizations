module

public import LeanFormalizations.Quasicategories.FilteredUniverseJoin
public import LeanFormalizations.Quasicategories.KappaRightExact
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Universe transfer for filteredness and right fibration tests

A large diagram in the lift of a small target has a small image. Descending
that image proves preservation for all diagram shapes. In contrast a test
fibration over a lifted target may have genuinely large fibers. Here we
compare the lifted tests in both directions and deduce reflection of
HTT 5.3.2.1. Preservation for arbitrary larger tests is separate.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- Lifting a join with a standard simplex, with the latter again standard. -/
def uliftJoinStdIso (X : SSet.{u}) (d : SimplexCategory) :
    (SSet.uliftFunctor.{v, u}).obj (simplicialJoin X (SSet.stdSimplex.obj d)) ≅
      simplicialJoin ((SSet.uliftFunctor.{v, u}).obj X) (SSet.stdSimplex.obj d) :=
  uliftJoinIso _ _ ≪≫ simplicialJoinBifunctor.mapIso
    ((Iso.refl _).prod (uliftStdIso d))

theorem uliftJoinStdIso_inl (X : SSet.{u}) (d : SimplexCategory) :
    (SSet.uliftFunctor.{v, u}).map (simplicialJoinInl X (SSet.stdSimplex.obj d)) ≫
      (uliftJoinStdIso.{u, v} X d).hom =
      simplicialJoinInl ((SSet.uliftFunctor.{v, u}).obj X) (SSet.stdSimplex.obj d) := by
  rw [uliftJoinStdIso, Iso.trans_hom, ← Category.assoc, uliftJoinIso_inl]
  exact (simplicialJoinInl_naturality (𝟙 _) (uliftStdIso d).hom).trans (Category.id_comp _)

theorem uliftJoinStdIso_naturality (K : SSet.{u}) {d e : SimplexCategory} (f : d ⟶ e) :
    (SSet.uliftFunctor.{v, u}).map (simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.map f)) ≫
      (uliftJoinStdIso.{u, v} K e).hom =
    (uliftJoinStdIso.{u, v} K d).hom ≫
      simplicialJoinBifunctor.map (𝟙 ((SSet.uliftFunctor.{v, u}).obj K) ×ₘ SSet.stdSimplex.map f) := by
  simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, uliftJoinIso_naturality, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- A lifted extension on a standard simplex is precisely an extension of the lifted diagram. -/
def uliftJoinExtensionsEquiv {K X : SSet.{u}} (p : K ⟶ X) (d : SimplexCategory) :
    ((SSet.uliftFunctor.{v, u}).obj (joinExtensions p)).obj (op d) ≃
      (joinExtensions ((SSet.uliftFunctor.{v, u}).map p)).obj (op d) := by
  let F := SSet.uliftFunctor.{v, u}
  let ff := fullyFaithfulSSetULift.{u, v}
  let i := uliftJoinStdIso.{u, v} K d
  refine Equiv.ulift.trans ((joinExtensionsSimplexEquiv p d).trans
    ((Equiv.subtypeEquiv (ff.homEquiv.trans (i.homCongr (Iso.refl _))) ?_).trans
      (joinExtensionsSimplexEquiv (F.map p) d).symm))
  intro g
  change simplicialJoinInl K _ ≫ g = p ↔
    simplicialJoinInl (F.obj K) _ ≫ i.inv ≫ F.map g ≫ 𝟙 _ = F.map p
  rw [Category.comp_id, ← uliftJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp]
  exact ⟨congrArg F.map, ff.map_injective⟩

/-- Changing the universe of a diagram commutes with forming its
undercategory (HTT 1.2.9.5). The fixed diagram is on the left of the join. -/
def uliftJoinExtensionsIso {K X : SSet.{u}} (p : K ⟶ X) :
    (SSet.uliftFunctor.{v, u}).obj (joinExtensions p) ≅
      joinExtensions ((SSet.uliftFunctor.{v, u}).map p) := by
  refine NatIso.ofComponents (fun d ↦ (uliftJoinExtensionsEquiv p d.unop).toIso) ?_
  intro d e f
  let F := SSet.uliftFunctor.{v, u}
  let a := uliftJoinStdIso.{u, v} K e.unop
  let b := uliftJoinStdIso.{u, v} K d.unop
  let k := simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.map f.unop)
  let k' := simplicialJoinBifunctor.map (𝟙 (F.obj K) ×ₘ SSet.stdSimplex.map f.unop)
  have h : a.inv ≫ F.map k = k' ≫ b.inv := by
    apply (cancel_mono b.hom).mp
    rw [Category.assoc, uliftJoinStdIso_naturality, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply ConcreteCategory.hom_ext
  intro x
  apply Under.UnderMorphism.ext
  exact congrArg (fun t ↦ t ≫ F.map x.down.right) h

private def descend {X : SSet.{u}} (A : ((SSet.uliftFunctor.{v, u}).obj X).Subcomplex) : X.Subcomplex where
  obj d := {x | ULift.up x ∈ A.obj d}
  map f _ hx := A.map f hx

private def descendIso {X : SSet.{u}} (A : ((SSet.uliftFunctor.{v, u}).obj X).Subcomplex) :
    (SSet.uliftFunctor.{v, u}).obj (descend A : SSet.{u}) ≅ (A : SSet.{max u v}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

/-- The universe of the ambient simplicial set may be raised independently
of the universe of the cardinal, including for diagrams of larger size. -/
theorem isKappaFiltered_ulift_iff (X : SSet.{u}) (κ : Cardinal.{w}) :
    IsKappaFiltered ((SSet.uliftFunctor.{v, u}).obj X) κ ↔ IsKappaFiltered X κ := by
  let F := SSet.uliftFunctor.{v, u}
  let ff := fullyFaithfulSSetULift.{u, v}
  constructor
  · intro h
    refine ⟨(quasicategory_ulift_iff X).mp h.quasicategory, h.isRegular, ?_⟩
    intro K hK f
    obtain ⟨g, hg⟩ := h.extend ((isKappaSmall_ulift_iff K κ).mpr hK) (F.map f)
    refine ⟨ff.preimage ((uliftJoinStdIso K ⦋0⦌).hom ≫ g), ff.map_injective ?_⟩
    rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, uliftJoinStdIso_inl, hg]
  · intro h
    apply (isKappaFiltered_iff_subcomplex _ _).mpr
    refine ⟨(quasicategory_ulift_iff X).mpr h.quasicategory, h.isRegular, ?_⟩
    intro A hA
    let B := descend A
    let e := descendIso A
    have hB : IsKappaSmall B κ :=
      (isKappaSmall_ulift_iff.{u, v, w} B κ).mp (hA.of_mono e.hom)
    obtain ⟨g, hg⟩ := h.extend hB B.ι
    let i := uliftJoinStdIso.{u, v} B ⦋0⦌
    refine ⟨simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{max u v})) ≫
      i.inv ≫ F.map g, ?_⟩
    have hi : simplicialJoinInl (F.obj B) Δ[0] ≫ i.inv = F.map (simplicialJoinInl B Δ[0]) := by
      rw [← uliftJoinStdIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, ← Category.assoc _ i.inv,
      hi, ← Functor.map_comp, hg]
    rfl

/-- The pullback test is equivalent before and after lifting both maps. -/
theorem isKappaFiltered_ulift_pullback_iff {C D E : SSet.{u}} (f : C ⟶ D) (p : E ⟶ D)
    (κ : Cardinal.{w}) :
    IsKappaFiltered (pullback ((SSet.uliftFunctor.{v, u}).map f) ((SSet.uliftFunctor.{v, u}).map p)) κ ↔
      IsKappaFiltered (pullback f p) κ := by
  let F := SSet.uliftFunctor.{v, u}
  let : PreservesLimitsOfShape WalkingCospan F := by
    unfold F SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  exact (isKappaFiltered_iff_of_iso (PreservesPullback.iso F f p) κ).symm.trans
    (isKappaFiltered_ulift_iff _ κ)

/-- Right exactness in the larger universe implies it in the original one. -/
theorem IsKappaRightExact.of_ulift {C D : SSet.{u}} {f : C ⟶ D} {κ : Cardinal.{w}}
    (h : IsKappaRightExact ((SSet.uliftFunctor.{v, u}).map f) κ) : IsKappaRightExact f κ where
  sourceQuasicategory := (quasicategory_ulift_iff C).mp h.sourceQuasicategory
  targetQuasicategory := (quasicategory_ulift_iff D).mp h.targetQuasicategory
  isRegular := h.isRegular
  baseChange p hp hE := (isKappaFiltered_ulift_pullback_iff.{u, v, w} f p κ).mp
    (h.baseChange _ (rightFibrations_ulift hp) ((isKappaFiltered_ulift_iff _ κ).mpr hE))

/-- A right exact functor still passes every test lifted from its universe. -/
theorem IsKappaRightExact.ulift_baseChange {C D E : SSet.{u}} {f : C ⟶ D} {κ : Cardinal.{w}}
    (h : IsKappaRightExact f κ) (p : E ⟶ D) (hp : rightFibrations p) (hE : IsKappaFiltered E κ) :
    IsKappaFiltered (pullback ((SSet.uliftFunctor.{v, u}).map f) ((SSet.uliftFunctor.{v, u}).map p)) κ :=
  (isKappaFiltered_ulift_pullback_iff f p κ).mpr (h.baseChange p hp hE)

/-- The undercategory test of HTT 5.3.1.21 commutes with lifting the
diagram, even when the new test shapes live in a larger universe. -/
theorem isKappaFiltered_joinExtensions_ulift_iff {K X : SSet.{u}} (p : K ⟶ X) (κ : Cardinal.{w}) :
    IsKappaFiltered (joinExtensions ((SSet.uliftFunctor.{v, u}).map p)) κ ↔ IsKappaFiltered (joinExtensions p) κ :=
  (isKappaFiltered_iff_of_iso (uliftJoinExtensionsIso p) κ).symm.trans
    (isKappaFiltered_ulift_iff _ κ)

/-- Changing the universe of the cardinal alone preserves every test. -/
theorem isKappaRightExact_lift_iff {C D : SSet.{u}} (f : C ⟶ D) (κ : Cardinal.{v}) :
    IsKappaRightExact f (Cardinal.lift.{w} κ) ↔ IsKappaRightExact f κ := by
  constructor
  · intro h
    exact ⟨h.sourceQuasicategory, h.targetQuasicategory,
      Cardinal.isRegular_lift_iff.mp h.isRegular, fun p hp hE ↦
        (isKappaFiltered_lift_iff _ κ).mp
          (h.baseChange p hp ((isKappaFiltered_lift_iff _ κ).mpr hE))⟩
  · intro h
    exact ⟨h.sourceQuasicategory, h.targetQuasicategory, h.isRegular.lift, fun p hp hE ↦
      (isKappaFiltered_lift_iff _ κ).mpr
        (h.baseChange p hp ((isKappaFiltered_lift_iff _ κ).mp hE))⟩

-- Three independent universes for the shape, the lifted target and the bound.
example : IsKappaFiltered ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}))
    Cardinal.aleph0.{2} :=
  (isKappaFiltered_ulift_iff _ _).mpr (isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0)

-- A nontrivial right fibration test after lifting the walking arrow.
example : IsKappaFiltered
    (pullback ((SSet.uliftFunctor.{1, 0}).map (𝟙 (Δ[1] : SSet.{0})))
      ((SSet.uliftFunctor.{1, 0}).map (𝟙 (Δ[1] : SSet.{0})))) Cardinal.aleph0.{0} := by
  have h := isKappaFiltered_stdSimplexOne.{0, 0} Cardinal.isRegular_aleph0
  have := h.quasicategory
  exact (isKappaRightExact_of_isIso h.isRegular (𝟙 _)).ulift_baseChange _
    (MorphismProperty.rlp_of_isIso _ _) h

end
end LeanFormalizations.Quasicategories

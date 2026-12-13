module

public import LeanFormalizations.Quasicategories.InnerAnodyneVertices
public import LeanFormalizations.Quasicategories.RightMappingCoherentWeightIso
public import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Coherent realization of inner-anodyne maps

The coherent nerve takes simplicial functors that are Kan fibrations on
mapping simplicial sets to inner fibrations. The coherent adjunction gives
the corresponding lifting property for the realization of an inner-anodyne
map. The realized object function is a bijection under the canonical
identification with vertices. These statements apply to the actual pushout
of any generating inner horn in HTT Lemma 2.2.5.2.
-/

public section

open CategoryTheory Limits Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.CoherentWeight

open RightMappingComparison
attribute [local instance] enrichedFunctorCategory

noncomputable section

/-- The coherent nerve of small simplicial categories, restricted along the ordinal thickening. -/
@[expose] def smallCoherentNerve : SCat.{u} ⥤ SSet.{u} :=
  CategoryTheory.yoneda ⋙
    (Functor.whiskeringLeft SimplexCategoryᵒᵖ SCat.{u}ᵒᵖ (Type u)).obj ordinals.op

/-- The actual coherent nerve map is an inner fibration when the enriched functor induces
ordinary Kan fibrations on all mapping simplicial sets. -/
theorem innerFibration_smallCoherentNerve_map {C D : SCat.{u}} (P : C ⟶ D)
    (hP : ∀ a b, Fibration (P.map a b)) : SSet.InnerFibration (smallCoherentNerve.map P) :=
  @CategoryTheory.SimplicialNerve.innerFibration_map
    (ForgetEnrichment SSet.{u} C) (ForgetEnrichment SSet.{u} D) _ _ _ _ P
    (fun a b ↦ hP (ForgetEnrichment.to SSet a) (ForgetEnrichment.to SSet b))

variable {R : SSet.{u} ⥤ SCat.{u}} {X Y : SSet.{u}} {f : X ⟶ Y}

/-- The coherent realization of an inner-anodyne map lifts against every simplicial functor
that induces ordinary Kan fibrations on all mapping simplicial sets. -/
theorem hasLiftingProperty_coherentRealization_innerAnodyne (adj : R ⊣ smallCoherentNerve.{u})
    (hf : SSet.innerAnodyneExtensions f) {C D : SCat.{u}} (P : C ⟶ D)
    (hP : ∀ a b, Fibration (P.map a b)) : HasLiftingProperty (R.map f) P := by
  let : SSet.InnerFibration (smallCoherentNerve.map P) := innerFibration_smallCoherentNerve_map P hP
  exact (adj.hasLiftingProperty_iff f P).2 (hf _ (SSet.mem_innerFibrations _))

/-- Under the natural identification of realized objects with vertices, the realized object map
of an inner-anodyne extension is a bijection. -/
theorem bijective_obj_coherentRealization_innerAnodyne (v : R ⋙ objects ≅ vertices)
    (hf : SSet.innerAnodyneExtensions f) : Function.Bijective (R.map f).obj := by
  have hX : Function.Bijective (v.hom.app X) := (isIso_iff_bijective _).1 inferInstance
  have hY : Function.Bijective (v.hom.app Y) := (isIso_iff_bijective _).1 inferInstance
  apply (hY.of_comp_iff' (R.map f).obj).1
  have square : v.hom.app Y ∘ (R.map f).obj = f.app (op ⦋0⦌) ∘ v.hom.app X :=
    funext fun a ↦ v.hom.naturality_apply f a
  rw [square]
  exact hf.bijective_app_zero.comp hX

/-- An actual cobase change of a generating inner horn remains an enriched pushout after
coherent realization. Its realized cobase-change map is bijective on objects and lifts against
any simplicial functor that induces ordinary Kan fibrations on all mapping simplicial sets. -/
theorem coherentRealization_innerHornPushout (adj : R ⊣ smallCoherentNerve.{u})
    (v : R ⋙ objects ≅ vertices) {n : ℕ} {i : Fin (n + 3)}
    (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2))
    {a : (Λ[n + 2, i] : SSet.{u}) ⟶ X} {b : (Δ[n + 2] : SSet.{u}) ⟶ Y}
    (square : IsPushout (Λ[n + 2, i].ι) a b f) :
    IsPushout (R.map (Λ[n + 2, i].ι)) (R.map a) (R.map b) (R.map f) ∧
    Function.Bijective (R.map f).obj ∧
    ∀ {C D : SCat.{u}} (P : C ⟶ D), (∀ x y, Fibration (P.map x y)) →
      HasLiftingProperty (R.map f) P := by
  let : PreservesColimits R := adj.leftAdjoint_preservesColimits
  have hf := SSet.innerAnodyneExtensions.of_isPushout square.flip
    (SSet.innerAnodyneExtensions.horn_ι h₀ h₁)
  exact ⟨R.map_isPushout square, bijective_obj_coherentRealization_innerAnodyne v hf,
    fun P hP ↦ hasLiftingProperty_coherentRealization_innerAnodyne adj hf P hP⟩

end
end LeanFormalizations.Quasicategories.CoherentWeight

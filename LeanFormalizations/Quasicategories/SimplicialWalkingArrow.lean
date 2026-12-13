module

public import LeanFormalizations.Quasicategories.MarkedEnrichedFunctor

/-!
# The simplicial category with a prescribed forward Hom

For a simplicial set `K`, the category `[1]_K` in HTT Appendix A.3.2
has two objects, `K` as the forward Hom, the unit as both endomorphism
Homs, and the initial simplicial set as the reverse Hom. Enriched functors
from this category with specified object images are exactly maps from `K`
to the corresponding target Hom. This classification is natural in `K`.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open RightMappingComparison
attribute [local instance] enrichedFunctorCategory

/-- The objects of the simplicial category with forward Hom `K`. -/
inductive SimplicialWalkingArrow (K : SSet.{u}) : Type u where
  | source
  | target

namespace SimplicialWalkingArrow

noncomputable section

private abbrev empty : SSet.{u} := (⊥ : (𝟙_ SSet.{u}).Subcomplex)

private theorem empty_elim {d : SimplexCategoryᵒᵖ} (x : empty.{u}.obj d) : False :=
  x.property

/-- The four Hom simplicial sets of `[1]_K`. -/
@[expose] def hom (K : SSet.{u}) : SimplicialWalkingArrow K → SimplicialWalkingArrow K → SSet.{u}
  | .source, .source => 𝟙_ SSet.{u}
  | .source, .target => K
  | .target, .source => (⊥ : (𝟙_ SSet.{u}).Subcomplex)
  | .target, .target => 𝟙_ SSet.{u}

/-- Composition on the forward Hom removes an identity factor. Reverse Homs are initial. -/
@[expose] def composition {K : SSet.{u}} :
    ∀ a b c : SimplicialWalkingArrow K, (hom K a b ⊗ hom K b c) ⟶ hom K a c
  | .source, .source, .source => fst _ _
  | .source, .source, .target => snd _ _
  | .source, .target, .source => toUnit _
  | .source, .target, .target => fst _ _
  | .target, .source, .source => fst _ _
  | .target, .source, .target => toUnit _
  | .target, .target, .source => snd _ _
  | .target, .target, .target => fst _ _

instance enrichedCategory (K : SSet.{u}) : EnrichedCategory SSet.{u} (SimplicialWalkingArrow K) where
  Hom := hom K
  id
    | .source => 𝟙 _
    | .target => 𝟙 _
  comp := composition
  id_comp := by
    rintro (a | a) (b | b) <;>
      apply NatTrans.ext <;> funext d <;> apply ConcreteCategory.hom_ext <;> intro x
    all_goals rfl
  comp_id := by
    rintro (a | a) (b | b) <;>
      apply NatTrans.ext <;> funext d <;> apply ConcreteCategory.hom_ext <;> intro x
    all_goals rfl
  assoc := by
    rintro (a | a) (b | b) (c | c) (d | d)
    all_goals
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g, h⟩
    all_goals first
      | rfl
      | exact (empty_elim f).elim
      | exact (empty_elim g).elim

/-- The two-object simplicial category `[1]_K`. -/
abbrev asSCat (K : SSet.{u}) : SCat.{u} := EnrichedCat.of SSet.{u} (SimplicialWalkingArrow K)

/-- The enriched functor induced by a map on the prescribed forward Hom. -/
@[expose] def enrichedMap {K L : SSet.{u}} (f : K ⟶ L) : asSCat K ⟶ asSCat L where
  obj
    | .source => .source
    | .target => .target
  map
    | .source, .source => 𝟙 _
    | .source, .target => f
    | .target, .source => 𝟙 _
    | .target, .target => 𝟙 _
  map_id := by
    rintro (a | a) <;> exact Category.comp_id _
  map_comp := by
    rintro (a | a) (b | b) (c | c)
    all_goals
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨p, q⟩
    all_goals rfl

/-- The enriched two-object category, functorial in its prescribed forward Hom. -/
@[expose] def walkingSimplicialArrow : SSet.{u} ⥤ SCat.{u} where
  obj := asSCat
  map := enrichedMap
  map_id K := by
    refine EnrichedFunctor.ext _ (by rintro (a | a) <;> rfl) ?_
    rintro (a | a) (b | b) <;> exact Category.comp_id _
  map_comp f g := by
    refine EnrichedFunctor.ext _ (by rintro (a | a) <;> rfl) ?_
    rintro (a | a) (b | b)
    · rfl
    · exact Category.comp_id (f ≫ g)
    · rfl
    · rfl

/-- The functorial map fixes the first object. -/
@[simp] theorem map_obj_source {K L : SSet.{u}} (f : K ⟶ L) :
    (walkingSimplicialArrow.map f).obj .source = .source := rfl

/-- The functorial map fixes the second object. -/
@[simp] theorem map_obj_target {K L : SSet.{u}} (f : K ⟶ L) :
    (walkingSimplicialArrow.map f).obj .target = .target := rfl

/-- On the actual forward Hom the functorial map is the prescribed map. -/
@[simp] theorem map_forward {K L : SSet.{u}} (f : K ⟶ L) :
    (walkingSimplicialArrow.map f).map .source .target = f := rfl

/-- The first and second objects exhibit the two-object enriched shape of `[1]_K`. -/
theorem markedShape (K : SSet.{u}) : EnrichedMarkedShape (A := asSCat K) .source .target where
  distinct := by intro h; cases h
  cover := by
    rintro (a | a)
    · exact Or.inl rfl
    · exact Or.inr rfl
  endo := by rintro (a | a) d <;> exact inferInstanceAs (Subsingleton PUnit)
  back d := ⟨fun a ↦ empty_elim a⟩

/-- Marked enriched functors out of `[1]_K` are classified by maps from `K` to the marked Hom. -/
@[expose] def markedFunctorEquiv (K : SSet.{u}) {C : SCat.{u}} (x y : C) :
    MarkedEnrichedFunctor (A := asSCat K) .source .target x y ≃ (K ⟶ (x ⟶[SSet.{u}] y)) :=
  (markedShape K).functorEquiv x y

/-- The classification evaluates the original Hom map with both specified endpoints. -/
theorem markedFunctorEquiv_apply (K : SSet.{u}) {C : SCat.{u}} (x y : C)
    (F : MarkedEnrichedFunctor (A := asSCat K) .source .target x y) :
    markedFunctorEquiv K x y F = homMap F.val F.property.1 F.property.2 := rfl

/-- Precomposing a marked enriched functor with `[1]_f` precomposes its forward Hom map by `f`. -/
theorem markedFunctorEquiv_precomp {K L : SSet.{u}} (f : K ⟶ L) {C : SCat.{u}} (x y : C)
    (F : MarkedEnrichedFunctor (A := asSCat L) .source .target x y) :
    markedFunctorEquiv K x y
      ⟨walkingSimplicialArrow.map f ≫ F.val, F.property.1, F.property.2⟩ =
      f ≫ markedFunctorEquiv L x y F := by
  rw [markedFunctorEquiv_apply, markedFunctorEquiv_apply]
  have square := homMap_comp (F := walkingSimplicialArrow.map f) (G := F.val)
    (H := walkingSimplicialArrow.map f ≫ F.val)
    (a := .source) (b := .target) (c := .source) (d := .target) (s := x) (t := y)
    rfl rfl rfl F.property.1 F.property.2 F.property.1 F.property.2
  change (f ≫ 𝟙 L) ≫ homMap F.val F.property.1 F.property.2 =
    homMap (walkingSimplicialArrow.map f ≫ F.val) (a := .source) (b := .target)
      (c := x) (d := y) F.property.1 F.property.2 at square
  rw [Category.comp_id] at square
  exact square.symm

end
end SimplicialWalkingArrow
end LeanFormalizations.Quasicategories

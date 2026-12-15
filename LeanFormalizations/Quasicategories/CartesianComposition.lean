module

public import LeanFormalizations.Quasicategories.CartesianFibrationAmbientChange
public import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.OvercategoryRelativeRightFibration
import LeanFormalizations.Quasicategories.RightFibrationTrivialLiftingCancellation

/-!
# Composition of cartesian edges and fibrations

Opposite preserves composition of simplicial maps and represented
edges. The cocartesian composition laws then give the cartesian
edge and fibration composition laws. For the converse we factor the
relative overcategory comparison as in HTT 2.4.1.3(3), using pullback
pasting and cancellation. See also Dharmavati213's
[Book proof](https://github.com/higher-category-formalization/higher-topos-theory/pull/192)
at `65ab2b3157fe56346b92234dd53476a511c41619`.

[HTT Proposition 2.4.1.3 (3)](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L37-L50)
[HTT Proposition 2.4.2.3](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L322-L330)
-/

open CategoryTheory MorphismProperty
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- Cartesian edges for successive simplicial maps are cartesian for the composite. -/
theorem isCartesianEdge_comp {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (hp : IsCartesianEdge p e)
    (hq : IsCartesianEdge q (e ≫ p)) : IsCartesianEdge (p ≫ q) e := by
  apply (isCartesianEdge_iff_isCocartesianEdge_op (p ≫ q) e).2
  rw [Functor.map_comp]
  apply isCocartesianEdge_comp (SSet.opFunctor.map p) (SSet.opFunctor.map q) (opEdgeMap e)
  · exact (isCartesianEdge_iff_isCocartesianEdge_op p e).1 hp
  · rw [← opEdgeMap_comp]
    exact (isCartesianEdge_iff_isCocartesianEdge_op q (e ≫ p)).1 hq

open CategoryTheory.Limits

/-- For two adjacent restriction squares, the map between the first and
outer comparison targets is a base change of the second comparison. -/
private theorem comparison_baseChange {A B C D E : SSet.{u}}
    (a : A ⟶ B) (b : B ⟶ C) (r : D ⟶ B) (s : E ⟶ C) (f : D ⟶ E)
    (w : r ≫ b = f ≫ s) :
    IsPullback (pullback.snd a r)
      (pullback.map a r (a ≫ b) s (𝟙 A) f b (by simp) w)
      (pullback.lift r f w)
      (pullback.map (a ≫ b) s b s a (𝟙 E) (𝟙 C) (by simp) (by simp)) := by
  apply IsPullback.of_bot (v₂₁ := pullback.fst _ _) (v₂₂ := pullback.fst _ _)
    (h₃₁ := a)
  · simp only [pullback.map, Category.comp_id, pullback.lift_fst]
    exact (IsPullback.of_hasPullback a r).flip
  · apply pullback.hom_ext <;> simp [pullback.map, pullback.condition]
  · apply IsPullback.of_right (h₁₂ := pullback.snd b s) (v₁₃ := s) (h₂₂ := b)
    · simp only [pullback.map, pullback.lift_snd, Category.comp_id]
      exact (IsPullback.of_hasPullback _ _).flip
    · simp [pullback.map]
    · exact (IsPullback.of_hasPullback b s).flip

/-- HTT 2.4.1.3(3), cancellation. Only the first map needs to be an inner
fibration. Its comparison is a right fibration, and the remaining factor
has all-monomorphism lifting by base change from the image edge. -/
theorem isCartesianEdge_of_isCartesianEdge_comp {X Y Z : SSet.{u}} (p : X ⟶ Y)
    [InnerFibration p] (q : Y ⟶ Z) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (hq : IsCartesianEdge q (e ≫ p)) (hpq : IsCartesianEdge (p ≫ q) e) :
    IsCartesianEdge p e := by
  let k := stdSimplex.δ.{u} (0 : Fin 2)
  let a := leftJoinExtensionsPostcomp (k ≫ e) p ≫ (leftJoinExtensionsAssocIso k e p).hom
  let b := leftJoinExtensionsPostcomp (k ≫ e ≫ p) q ≫
    (leftJoinExtensionsAssocIso k (e ≫ p) q).hom
  let r := leftJoinExtensionsRestrict k (e ≫ p)
  let s := leftJoinExtensionsRestrict k ((e ≫ p) ≫ q)
  let f := leftJoinExtensionsPostcomp (e ≫ p) q
  have w : r ≫ b = f ≫ s := leftJoinExtensionsRestrict_postcomp k (e ≫ p) q
  let t := pullback.map a r (a ≫ b) s (𝟙 _) f b (by simp) w
  have ht : (monomorphisms SSet.{u}).rlp t :=
    (monomorphisms SSet.{u}).rlp.of_isPullback (comparison_baseChange a b r s f w) hq
  refine rlp_monomorphisms_of_rightFibrations_of_rlp_comp _ t
    (rightFibrations_leftJoinExtensionsRelativeComparison k e p) ht ?_
  -- Postcomposition and reassociation on these simplicial maps agree definitionally.
  have factor : leftJoinExtensionsRelativeComparison k e p ≫ t =
      leftJoinExtensionsRelativeComparison k e (p ≫ q) := by
    apply pullback.hom_ext
    · rw [Category.assoc _ t _, show t ≫ pullback.fst _ _ = pullback.fst a r by simp [t]]
      exact (leftJoinExtensionsRelativeComparison_fst k e p).trans
        (leftJoinExtensionsRelativeComparison_fst k e (p ≫ q)).symm
    · rw [Category.assoc _ t _, show t ≫ pullback.snd _ _ = pullback.snd a r ≫ f by simp [t],
        ← Category.assoc (leftJoinExtensionsRelativeComparison k e p) _ f,
        leftJoinExtensionsRelativeComparison_snd]
      exact (leftJoinExtensionsRelativeComparison_snd k e (p ≫ q)).symm
  rw [factor]
  exact hpq

/-- HTT 2.4.1.3(3). When the image edge is Cartesian for the second
map, passing to the composite preserves and reflects Cartesian edges. -/
theorem isCartesianEdge_comp_iff {X Y Z : SSet.{u}} (p : X ⟶ Y)
    [InnerFibration p] (q : Y ⟶ Z) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (hq : IsCartesianEdge q (e ≫ p)) :
    IsCartesianEdge (p ≫ q) e ↔ IsCartesianEdge p e :=
  ⟨isCartesianEdge_of_isCartesianEdge_comp p q e hq, fun hp ↦ isCartesianEdge_comp p q e hp hq⟩

/-- Cartesian fibrations compose. -/
theorem cartesianFibrations_comp {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    (hp : cartesianFibrations p) (hq : cartesianFibrations q) : cartesianFibrations (p ≫ q) := by
  apply (cartesianFibrations_iff_op_cocartesianFibrations (p ≫ q)).2
  rw [Functor.map_comp]
  exact cocartesianFibrations_comp (SSet.opFunctor.map p) (SSet.opFunctor.map q)
    ((cartesianFibrations_iff_op_cocartesianFibrations p).1 hp)
    ((cartesianFibrations_iff_op_cocartesianFibrations q).1 hq)

/-- Every simplicial isomorphism is a cartesian fibration. -/
theorem cartesianFibrations_of_isIso {X Y : SSet.{u}} (p : X ⟶ Y) [IsIso p] : cartesianFibrations p :=
  (cartesianFibrations_iff_op_cocartesianFibrations p).2
    (cocartesianFibrations_of_isIso (SSet.opFunctor.map p))

instance : cartesianFibrations.{u}.IsMultiplicative where
  id_mem X := cartesianFibrations_of_isIso (𝟙 X)
  comp_mem p q hp hq := cartesianFibrations_comp p q hp hq

end LeanFormalizations.Quasicategories

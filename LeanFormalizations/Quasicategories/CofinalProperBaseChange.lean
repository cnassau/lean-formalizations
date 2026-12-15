module

public import LeanFormalizations.Quasicategories.Cofinality
public import LeanFormalizations.Quasicategories.CofinalRestriction
public import LeanFormalizations.Quasicategories.LeftFibrationSmooth
public import LeanFormalizations.Quasicategories.SmoothMapsOpposite

/-!
# Base change of left cofinal maps along proper maps

The dual of HTT Remark 4.1.2.10 (April 9 2017, printed p. 232). Call `p` proper
when its opposite is smooth (HTT Definition 4.1.2.9); by
`smoothMaps_op_iff_preserves_leftAnodyne` this means that pulling back along `p`
preserves left-anodyne maps over the base.

A left cofinal map `f : A ⟶ B` factors as a left-anodyne map followed by a left
fibration with the right lifting property against monomorphisms. Along a proper
`p : E ⟶ B` the left-anodyne leg pulls back to a left-anodyne map, and the
trivial leg pulls back to a left fibration with the same lifting property. The
left factor criterion then shows that the pulled-back leg into `E` is left
cofinal. Right fibrations are proper, which is the variance used by the
right-Kan (initiality) criterion of #1599. Stability of left cofinality under
arbitrary pullback is not asserted.
-/

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

@[expose] public section

variable {A B E A' : SSet.{u}}

/-- Dual of HTT Remark 4.1.2.10. Left cofinal maps are stable under pullback
along maps whose opposite is smooth: in a pullback square of `f` along such a
`p`, the leg into `E` is left cofinal. -/
theorem IsLeftCofinal.of_isPullback_proper {f : A ⟶ B} {p : E ⟶ B} {g : A' ⟶ A}
    {f' : A' ⟶ E} (sq : IsPullback g f' f p) (hf : IsLeftCofinal f)
    (hp : smoothMaps (SSet.opFunctor.map p)) : IsLeftCofinal f' := by
  let F := factorizationData leftAnodyneExtensions leftFibrations f
  have hq : (monomorphisms SSet.{u}).rlp F.p := (isLeftCofinal_iff_rlp_leftFactor f F).1 hf
  -- The left-anodyne leg as a map over `B`, and its base change along `p`.
  let φ : Over.mk f ⟶ Over.mk F.p := Over.homMk F.i F.fac
  let j : pullback f p ⟶ pullback F.p p := ((Over.pullback p).map φ).left
  have hj : leftAnodyneExtensions j := (smoothMaps_op_iff_preserves_leftAnodyne p).1 hp φ F.hi
  have hjs : j ≫ pullback.snd F.p p = pullback.snd f p := Over.w ((Over.pullback p).map φ)
  let i' : A' ⟶ pullback F.p p := sq.isoPullback.hom ≫ j
  have hi' : leftAnodyneExtensions i' := by
    unfold leftAnodyneExtensions at hj ⊢
    exact leftFibrations.llp.comp_mem _ _ (leftFibrations.llp.of_isIso _) hj
  let F' : MapFactorizationData leftAnodyneExtensions leftFibrations f' :=
    { Z := pullback F.p p
      i := i'
      p := pullback.snd F.p p
      fac := by
        simp only [i', Category.assoc, hjs, IsPullback.isoPullback_hom_snd]
      hi := hi'
      hp := leftFibrations.of_isPullback (IsPullback.of_hasPullback F.p p) F.hp }
  exact (isLeftCofinal_iff_rlp_leftFactor f' F').2
    ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback F.p p) hq)

/-- The right-fibration instance: left cofinal maps pull back to left cofinal
maps along right fibrations. -/
theorem IsLeftCofinal.of_isPullback_rightFibration {f : A ⟶ B} {p : E ⟶ B} {g : A' ⟶ A}
    {f' : A' ⟶ E} (sq : IsPullback g f' f p) (hf : IsLeftCofinal f) (hp : rightFibrations p) :
    IsLeftCofinal f' :=
  hf.of_isPullback_proper sq
    (smoothMaps_of_leftFibrations ((rightFibrations_iff_op_leftFibrations p).1 hp))

/-- Application to the pulled shape: along the pulled-back leg into a proper `p`,
a cone in a quasicategory is a limit cone exactly when its restriction is. -/
theorem IsLeftCofinal.isLimitCone_iff_of_isPullback_proper {X : SSet.{u}} [X.Quasicategory]
    {f : A ⟶ B} {p : E ⟶ B} {g : A' ⟶ A} {f' : A' ⟶ E} (sq : IsPullback g f' f p)
    (hf : IsLeftCofinal f) (hp : smoothMaps (SSet.opFunctor.map p)) (d : E ⟶ X)
    (c : (leftJoinExtensions d) _⦋0⦌) :
    IsLimitCone d c ↔ IsLimitCone (f' ≫ d) ((leftJoinExtensionsRestrict f' d).app _ c) :=
  (hf.of_isPullback_proper sq hp).isLimitCone_iff d c

/-- The limit criterion along a right fibration. -/
theorem IsLeftCofinal.isLimitCone_iff_of_isPullback_rightFibration {X : SSet.{u}}
    [X.Quasicategory] {f : A ⟶ B} {p : E ⟶ B} {g : A' ⟶ A} {f' : A' ⟶ E}
    (sq : IsPullback g f' f p) (hf : IsLeftCofinal f) (hp : rightFibrations p) (d : E ⟶ X)
    (c : (leftJoinExtensions d) _⦋0⦌) :
    IsLimitCone d c ↔ IsLimitCone (f' ≫ d) ((leftJoinExtensionsRestrict f' d).app _ c) :=
  (hf.of_isPullback_rightFibration sq hp).isLimitCone_iff d c

/-- A left-anodyne map pulled back along a right fibration is left cofinal. -/
example {f : A ⟶ B} {p : E ⟶ B} (hf : leftAnodyneExtensions f) (hp : rightFibrations p) :
    IsLeftCofinal (pullback.snd f p) :=
  (isLeftCofinal_of_leftAnodyne hf).of_isPullback_rightFibration
    (IsPullback.of_hasPullback f p) hp

/-- A non-trivial instance: `δ 1 : Δ[0] ⟶ Δ[1]` is left cofinal (the initial
endpoint) and pulls back along any right fibration over `Δ[1]` to a left cofinal
inclusion of the fiber over `0`. -/
example {p : E ⟶ Δ[1]} (hp : rightFibrations p) :
    IsLeftCofinal (pullback.snd (stdSimplex.δ (1 : Fin 2) : Δ[0] ⟶ Δ[1]) p) :=
  isLeftCofinal_initialEndpoint.of_isPullback_rightFibration
    (IsPullback.of_hasPullback _ p) hp

end

end LeanFormalizations.Quasicategories

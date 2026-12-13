module

public import LeanFormalizations.Quasicategories.CoherentInnerHornAttachment
public import LeanFormalizations.Quasicategories.EnrichedWalkingArrowAttachment

/-!
# Enriched Homs in a realized inner-horn cobase change

The realized generator is an attachment of one walking arrow. Pasting its
marked square with the realization of a given inner-horn pushout puts the
actual old leg in the scope of the strict Hom word construction.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.CoherentWeight

open EnrichedHomWordBoundary RightMappingComparison SimplicialWalkingArrow TauCeti
attribute [local instance] enrichedFunctorCategory

/-- A realized cobase change of a generating inner horn is ordinary anodyne on
    the actual enriched Hom of each ordered pair of old objects. -/
theorem anodyneExtensions_realizedInnerHornCobaseChangeHom
    {R : SSet.{u} ⥤ SCat.{u}} (e : SSet.stdSimplex ⋙ R ≅ ordinals.{u})
    {n : ℕ} (i : Fin (n + 3)) [PreservesColimit (innerHornFaceDiagram.{u} i) R]
    (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2))
    {X P : SSet.{u}} {f : (Λ[n + 2, i] : SSet.{u}) ⟶ X} {g : (Δ[n + 2] : SSet.{u}) ⟶ P}
    {j : X ⟶ P} [PreservesColimit (span (Λ[n + 2, i].ι) f) R]
    (square : IsPushout (Λ[n + 2, i].ι) f g j) (a b : R.obj X) :
    SSet.anodyneExtensions ((R.map j).map a b) := by
  let S : (ordinalExtremeHom.{u} n).Subcomplex := hornHom (⟨i⟩ : ULift.{u} (Fin (n + 3))) ⊥ ⊤
  let F : asSCat (S : SSet.{u}) ⟶ R.obj X := (realizedInnerHornAttachment e i h₀ h₁).val ≫ R.map f
  let x := F.obj .source
  let y := F.obj .target
  let original : MarkedEnrichedFunctor (A := asSCat (S : SSet.{u})) .source .target x y := ⟨F, rfl, rfl⟩
  let classify := markedFunctorEquiv (S : SSet.{u}) x y
  let h := classify original
  have attaching : (enrichedWordQuotientAttaching h).val = F :=
    congrArg Subtype.val (classify.symm_apply_apply original)
  have pasted := (isPushout_realizedInnerHornAttachment e i h₀ h₁).paste_vert (R.map_isPushout square)
  change IsPushout (walkingSimplicialArrow.map S.ι) F
    ((realizedOrdinalAttachment (n := n) e).val ≫ R.map g) (R.map j) at pasted
  rw [← attaching] at pasted
  have hS : SSet.anodyneExtensions S.ι :=
    anodyneExtensions_hornHom_ι
      (bot_lt_iff_ne_bot.2 fun eq ↦ h₀.ne' (congrArg ULift.down eq))
      (lt_top_iff_ne_top.2 fun eq ↦ h₁.ne (congrArg ULift.down eq)) ⊥ ⊤
  exact anodyneExtensions_enrichedWordQuotientPushout_inr_map h pasted.isColimit hS a b

end LeanFormalizations.Quasicategories.CoherentWeight

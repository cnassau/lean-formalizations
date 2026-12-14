module

public import LeanFormalizations.Quasicategories.CoherentSimultaneousInnerHornAttachment
public import LeanFormalizations.Quasicategories.SimplicialCoconeHomSequentialAnodyne

/-!
# Ordinary anodyneness on the coherent realization of inner-anodyne maps

The actual small-object presentation of an inner-anodyne map is a retract of
an outer sequence of simultaneous inner-horn attachments. The actual realized
ordered Hom maps of these attachments give the sequential result. The realized
arrow retract then gives ordinary anodyneness on the originally supplied map.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.CoherentWeight

open RightMappingComparison FixedObjectSimplicialEnrichment

attribute [local instance] enrichedFunctorCategory

noncomputable section

variable {R : SSet.{u} ⥤ SCat.{u}} [PreservesColimits R]

private theorem anodyneExtensions_realizedSequentialInnerHornHoms
    (e : SSet.stdSimplex ⋙ R ≅ ordinals.{u}) (v : R ⋙ objects ≅ vertices)
    {X Y : SSet.{u}} {f : X ⟶ Y}
    (d : (coproducts.{u} SSet.innerHornInclusions.{u}).pushouts.TransfiniteCompositionOfShape ℕ f)
    (x y : R.obj X) : SSet.anodyneExtensions ((R.map f).map x y) := by
  let : PreservesColimitsOfSize.{0, 0} R := preservesSmallestColimits_of_preservesColimits R
  let F := d.F ⋙ R
  let S : Cocone F := R.mapCocone (Cocone.mk Y d.incl)
  have hS : IsColimit S := isColimitOfPreserves R d.isColimit
  have hgen : SSet.innerHornInclusions.{u} ≤ SSet.innerAnodyneExtensions := by
    rw [SSet.innerAnodyneExtensions_eq_llp_rlp]
    exact le_llp_rlp _
  let dInner := d.ofLE (pushouts_le_iff.mpr (coproducts_le_iff.mpr hgen))
  let hi : IsInitial (0 : ℕ) := isInitialBot
  have initialAnodyne (n : ℕ) : SSet.innerAnodyneExtensions (d.F.map (hi.to n)) := by
    -- Match the order data used by `TransfiniteCompositionOfShape.iic`.
    let : OrderBot (Set.Iic n) := Set.Iic.orderBot
    let : SSet.innerAnodyneExtensions.IsStableUnderTransfiniteCompositionOfShape (Set.Iic n) := by
      rw [SSet.innerAnodyneExtensions_eq_llp_rlp]
      infer_instance
    exact SSet.innerAnodyneExtensions.transfiniteCompositionsOfShape_le (Set.Iic n) _
      (dInner.iic n).mem
  let lab := initialObjectLabels hi F
    (fun n ↦ bijective_obj_coherentRealization_innerAnodyne v (initialAnodyne n))
  have labelZero (z : F.obj 0) : lab.hom.app 0 z = z := by
    change (F.map (hi.to 0)).obj z = z
    have h : hi.to 0 = 𝟙 (0 : ℕ) := Subsingleton.elim _ _
    rw [h, F.map_id]
    rfl
  let I := Σ n : ℕ, {i : Fin (n + 3) // 0 < i ∧ i < Fin.last (n + 2)}
  let horn (p : I) : (Λ[p.1 + 2, p.2] : SSet.{u}) ⟶ Δ[p.1 + 2] := Λ[p.1 + 2, p.2].ι
  have horns : SSet.innerHornInclusions.{u} = ofHoms horn := by
    rw [SSet.innerHornInclusions_eq_iSup, iSup_ofHoms]
  let E := d.isoBot.symm
  let ex : F.obj 0 := (R.map E.hom).obj x
  let ey : F.obj 0 := (R.map E.hom).obj y
  have successor (n : ℕ) : SSet.anodyneExtensions (sequentialSuccessorHomMap F lab n ex ey) := by
    have attachment : (coproducts.{u} (ofHoms horn)).pushouts
        (d.F.map (homOfLE (Nat.le_succ n))) := by
      rw [← horns]
      exact d.map_mem n (not_isMax n)
    obtain ⟨c⟩ := (nonempty_attachCells_iff horn _).mpr attachment
    have actual := anodyneExtensions_realizedAttachCellsHom e v c
      (fun i ↦ SSet.horn_ι_mem_innerHornInclusions i.2.2.1 i.2.2.2)
      (lab.hom.app n ex) (lab.hom.app n ey)
    unfold sequentialSuccessorHomMap homMap
    exact SSet.anodyneExtensions.comp_mem _ _ actual (SSet.anodyneExtensions.of_isIso _)
  have initialHom := anodyneExtensions_initialHomCoconeLeg F lab S hS ex ey successor
  have originalMarks : SSet.anodyneExtensions ((S.ι.app 0).map ex ey) := by
    let statement (a b : F.obj 0) := SSet.anodyneExtensions ((S.ι.app 0).map a b)
    exact (congrArg₂ statement (labelZero ex) (labelZero ey)).mp initialHom
  let eArrow : Arrow.mk (R.map f) ≅ Arrow.mk (S.ι.app 0) :=
    Arrow.isoMk' _ _ (R.mapIso E) (Iso.refl _) (by
      change R.map E.hom ≫ R.map (d.incl.app 0) = R.map f ≫ 𝟙 _
      exact ((R.map_comp _ _).symm.trans (congrArg R.map d.fac)).trans (Category.comp_id _).symm)
  exact orderedHomAnodyne_of_retract (Retract.ofIso eArrow) x y originalMarks

/-- The coherent realization of any inner-anodyne map induces an ordinary Kan
anodyne map on the literal enriched Hom of every ordered pair of old objects. -/
theorem anodyneExtensions_realizedInnerAnodyneHom (e : SSet.stdSimplex ⋙ R ≅ ordinals.{u})
    (v : R ⋙ objects ≅ vertices) {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : SSet.innerAnodyneExtensions f) (x y : R.obj X) :
    SSet.anodyneExtensions ((R.map f).map x y) := by
  rw [SSet.innerAnodyneExtensions_eq_retracts_transfiniteCompositionsOfShape] at hf
  obtain ⟨U, V, g, h, ⟨d⟩⟩ := hf
  exact orderedHomAnodyne_of_retract (h.map R) x y
    (anodyneExtensions_realizedSequentialInnerHornHoms e v d _ _)

end
end LeanFormalizations.Quasicategories.CoherentWeight

module

public import LeanFormalizations.Quasicategories.CoherentInnerHornRealization
public import LeanFormalizations.Quasicategories.SimplicialWalkingArrow
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The enriched attaching square of a realized inner horn

In the proof of HTT Lemma 2.2.5.2 the inclusion of an inner horn is realized as
an enriched pushout of the two-object category map on the extreme Hom. The
horn thickening and the ordinal thickening give the two legs by their first
and last objects. An arbitrary cocone specifies the one new Hom map, and
the remaining maps are determined by the restriction to the horn.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.CoherentWeight

open RightMappingComparison SimplicialWalkingArrow TauCeti
attribute [local instance] enrichedFunctorCategory

noncomputable section

/-- The walking arrow of a Hom, with identity forward map and the given endpoint marks. -/
def simplicialHomAttachment {C : SCat.{u}} (x y : C) :
    MarkedEnrichedFunctor (A := asSCat (x ⟶[SSet.{u}] y)) .source .target x y :=
  (markedFunctorEquiv _ x y).symm (𝟙 _)

private theorem homMap_markedCell {C : SCat.{u}} (x y : C) :
    homMap (simplicialHomAttachment x y).val (simplicialHomAttachment x y).property.1 (simplicialHomAttachment x y).property.2 = 𝟙 _ :=
  (markedFunctorEquiv _ x y).apply_symm_apply _

private def markedCellComp {C D : SCat.{u}} {x y : C} (F : C ⟶ D) {s t : D}
    (hx : F.obj x = s) (hy : F.obj y = t) :
    MarkedEnrichedFunctor (A := asSCat (x ⟶[SSet.{u}] y)) .source .target s t :=
  ⟨(simplicialHomAttachment x y).val.comp SSet.{u} F, (congrArg F.obj (simplicialHomAttachment x y).property.1).trans hx,
    (congrArg F.obj (simplicialHomAttachment x y).property.2).trans hy⟩

private theorem classify_markedCell_comp {C D : SCat.{u}} {x y : C} (F : C ⟶ D) {s t : D}
    (hx : F.obj x = s) (hy : F.obj y = t) :
    markedFunctorEquiv (x ⟶[SSet.{u}] y) s t (markedCellComp F hx hy) = homMap F hx hy := by
  rw [markedFunctorEquiv_apply, ← homMap_comp (G := F) (H := (markedCellComp F hx hy).val) rfl
    (simplicialHomAttachment x y).property.1 (simplicialHomAttachment x y).property.2 hx hy, homMap_markedCell]
  exact Category.id_comp _

variable {n : ℕ}

/-- The first-to-last Hom in the horn thickening. -/
abbrev innerHornExtremeHom (i : Fin (n + 3)) : SSet.{u} :=
  (⟨⊥⟩ : innerHornThickening.{u} i) ⟶[SSet.{u}] ⟨⊤⟩

/-- The first-to-last Hom in the ordinal thickening. -/
abbrev ordinalExtremeHom (n : ℕ) : SSet.{u} :=
  (⟨⊥⟩ : ordinals.{u}.obj ⦋n + 2⦌) ⟶[SSet.{u}] ⟨⊤⟩

/-- The attaching map is the original first-to-last Hom map of the horn inclusion. -/
abbrev innerHornExtremeHomInclusion (i : Fin (n + 3)) :
    innerHornExtremeHom.{u} i ⟶ ordinalExtremeHom.{u} n :=
  (innerHornThickeningInclusion.{u} i).map ⟨⊥⟩ ⟨⊤⟩

/-- The first and last objects of the horn specify a cell with identity forward Hom map. -/
def innerHornAttachment (i : Fin (n + 3)) :
    MarkedEnrichedFunctor (A := asSCat (innerHornExtremeHom.{u} i))
      (C := innerHornThickening.{u} i) .source .target ⟨⊥⟩ ⟨⊤⟩ :=
  simplicialHomAttachment (C := innerHornThickening.{u} i) ⟨⊥⟩ ⟨⊤⟩

/-- The first and last objects of the ordinal specify a cell with identity forward Hom map. -/
def ordinalAttachment (n : ℕ) :
    MarkedEnrichedFunctor (A := asSCat (ordinalExtremeHom.{u} n))
      (C := ordinals.{u}.obj ⦋n + 2⦌) .source .target ⟨⊥⟩ ⟨⊤⟩ :=
  simplicialHomAttachment (C := ordinals.{u}.obj ⦋n + 2⦌) ⟨⊥⟩ ⟨⊤⟩

private theorem simplicialHomAttachment_naturality {C D : SCat.{u}} {x y : C} {s t : D}
    (F : C ⟶ D) (hx : F.obj x = s) (hy : F.obj y = t) :
    walkingSimplicialArrow.map (homMap F hx hy) ≫ (simplicialHomAttachment s t).val =
      (simplicialHomAttachment x y).val ≫ F := by
  let k := homMap F hx hy
  let pre : MarkedEnrichedFunctor (A := asSCat (x ⟶[SSet.{u}] y)) .source .target s t :=
    ⟨(walkingSimplicialArrow.map k).comp SSet.{u} (simplicialHomAttachment s t).val,
      (simplicialHomAttachment s t).property.1, (simplicialHomAttachment s t).property.2⟩
  let classify := markedFunctorEquiv (x ⟶[SSet.{u}] y) s t
  have hpre : classify pre = k :=
    (markedFunctorEquiv_precomp k s t (simplicialHomAttachment s t)).trans
      ((congrArg (k ≫ ·) (homMap_markedCell s t)).trans (Category.comp_id _))
  exact congrArg Subtype.val
    (classify.injective (hpre.trans (classify_markedCell_comp F hx hy).symm))

private theorem innerHornAttachment_comm (i : Fin (n + 3)) :
    walkingSimplicialArrow.map (innerHornExtremeHomInclusion.{u} i) ≫ (ordinalAttachment n).val =
      (innerHornAttachment i).val ≫ innerHornThickeningInclusion i := by
  let j := innerHornThickeningInclusion.{u} i
  have h := simplicialHomAttachment_naturality (C := innerHornThickening.{u} i)
    (D := ordinals.{u}.obj ⦋n + 2⦌) (x := ⟨⊥⟩) (y := ⟨⊤⟩) j rfl rfl
  have hj : homMap j (a := ⟨⊥⟩) (b := ⟨⊤⟩) rfl rfl = innerHornExtremeHomInclusion i :=
    Category.comp_id _
  rw [hj] at h
  exact h

private theorem exists_innerHornAttachment_desc (i : Fin (n + 3)) {D : SCat.{u}}
    (F : asSCat (ordinalExtremeHom.{u} n) ⟶ D) (G : innerHornThickening.{u} i ⟶ D)
    (w : walkingSimplicialArrow.map (innerHornExtremeHomInclusion i) ≫ F =
      (innerHornAttachment i).val ≫ G) :
    ∃ H : ordinals.{u}.obj ⦋n + 2⦌ ⟶ D,
      (ordinalAttachment n).val ≫ H = F ∧ innerHornThickeningInclusion i ≫ H = G := by
  let x : innerHornThickening.{u} i := ⟨⊥⟩
  let y : innerHornThickening.{u} i := ⟨⊤⟩
  let K := innerHornExtremeHom.{u} i
  let L := ordinalExtremeHom.{u} n
  let k := innerHornExtremeHomInclusion.{u} i
  have hx : F.obj .source = G.obj x :=
    (congrArg (fun P : asSCat K ⟶ D ↦ P.obj .source) w).trans
      (congrArg G.obj (innerHornAttachment i).property.1)
  have hy : F.obj .target = G.obj y :=
    (congrArg (fun P : asSCat K ⟶ D ↦ P.obj .target) w).trans
      (congrArg G.obj (innerHornAttachment i).property.2)
  let markedF : MarkedEnrichedFunctor (A := asSCat L) .source .target (G.obj x) (G.obj y) :=
    ⟨F, hx, hy⟩
  let classify := markedFunctorEquiv K (G.obj x) (G.obj y)
  let m := markedFunctorEquiv L (G.obj x) (G.obj y) markedF
  have hraw : homMap G (a := x) (b := y) rfl rfl = G.map x y := Category.comp_id _
  have hclassify : classify (markedCellComp G (x := x) (y := y) rfl rfl) = G.map x y :=
    (classify_markedCell_comp G (x := x) (y := y) rfl rfl).trans hraw
  have hm : k ≫ m = G.map x y := by
    let pre : MarkedEnrichedFunctor (A := asSCat K) .source .target (G.obj x) (G.obj y) :=
      ⟨(walkingSimplicialArrow.map k).comp SSet.{u} F, hx, hy⟩
    have hpre : classify pre = k ≫ m := markedFunctorEquiv_precomp k _ _ markedF
    have hw : pre = markedCellComp G (x := x) (y := y) rfl rfl := Subtype.ext w
    exact hpre.symm.trans ((congrArg classify hw).trans hclassify)
  obtain ⟨H, hH, hmH⟩ := HornThickening.exists_extension_of_extremeMap G m hm
  let a : ordinals.{u}.obj ⦋n + 2⦌ := ⟨⊥⟩
  let b : ordinals.{u}.obj ⦋n + 2⦌ := ⟨⊤⟩
  have hxH : H.obj a = G.obj x := congrArg (fun P : innerHornThickening i ⟶ D ↦ P.obj x) hH
  have hyH : H.obj b = G.obj y := congrArg (fun P : innerHornThickening i ⟶ D ↦ P.obj y) hH
  have hmH' : homMap (A := ordinals.{u}.obj ⦋n + 2⦌) (B := D) H hxH hyH = m := hmH
  refine ⟨H, ?_, hH⟩
  exact congrArg Subtype.val ((markedFunctorEquiv L (G.obj x) (G.obj y)).injective
    ((classify_markedCell_comp (C := ordinals.{u}.obj ⦋n + 2⦌) (D := D) H hxH hyH).trans hmH'))

private theorem innerHornAttachment_hom_ext (i : Fin (n + 3)) {D : SCat.{u}}
    {F G : ordinals.{u}.obj ⦋n + 2⦌ ⟶ D}
    (hOrdinal : (ordinalAttachment n).val ≫ F = (ordinalAttachment n).val ≫ G)
    (hHorn : innerHornThickeningInclusion i ≫ F = innerHornThickeningInclusion i ≫ G) : F = G := by
  have objEq (x : ordinals.{u}.obj ⦋n + 2⦌) : F.obj x = G.obj x :=
    congrArg (fun T : innerHornThickening.{u} i ⟶ D ↦ T.obj ⟨x.as⟩) hHorn
  refine EnrichedFunctor.ext _ objEq ?_
  rintro ⟨x⟩ ⟨y⟩
  change homMap F (objEq ⟨x⟩) (objEq ⟨y⟩) = G.map ⟨x⟩ ⟨y⟩
  by_cases h : x = ⊥ ∧ y = ⊤
  · obtain ⟨rfl, rfl⟩ := h
    let a : ordinals.{u}.obj ⦋n + 2⦌ := ⟨⊥⟩
    let b : ordinals.{u}.obj ⦋n + 2⦌ := ⟨⊤⟩
    let classify := markedFunctorEquiv (ordinalExtremeHom.{u} n) (G.obj a) (G.obj b)
    have hraw : homMap G (a := a) (b := b) rfl rfl = G.map a b := Category.comp_id _
    have hclassify : classify (markedCellComp G (x := a) (y := b) rfl rfl) = G.map a b :=
      (classify_markedCell_comp G (x := a) (y := b) rfl rfl).trans hraw
    have hw : markedCellComp F (objEq a) (objEq b) =
        markedCellComp G (x := a) (y := b) rfl rfl := Subtype.ext hOrdinal
    have hF : classify (markedCellComp F (objEq a) (objEq b)) = homMap F (objEq a) (objEq b) :=
      classify_markedCell_comp F (objEq a) (objEq b)
    exact hF.symm.trans ((congrArg classify hw).trans hclassify)
  · let j := innerHornThickeningInclusion.{u} i
    let a : innerHornThickening.{u} i := ⟨x⟩
    let b : innerHornThickening.{u} i := ⟨y⟩
    let : IsIso (j.map a b) := isIso_hornHom_ι _ h
    have he := homMap_comp (F := j) (G := F) (H := j ≫ G) hHorn rfl rfl
      (objEq ⟨x⟩) (objEq ⟨y⟩) rfl rfl (a := a) (b := b)
    change (j.map a b ≫ 𝟙 _) ≫ homMap F (objEq ⟨x⟩) (objEq ⟨y⟩) =
      (j.map a b ≫ G.map ⟨x⟩ ⟨y⟩) ≫ 𝟙 _ at he
    exact (cancel_epi (j.map a b)).1
      ((congrArg (· ≫ homMap F (objEq ⟨x⟩) (objEq ⟨y⟩)) (Category.comp_id _)).symm.trans
        (he.trans (Category.comp_id _)))

/-- The horn thickening inclusion is the pushout of the walking-arrow map on its extreme Hom. -/
theorem isPushout_innerHornThickeningAttachment (i : Fin (n + 3)) :
    IsPushout (walkingSimplicialArrow.map (innerHornExtremeHomInclusion.{u} i))
      (innerHornAttachment i).val (ordinalAttachment n).val (innerHornThickeningInclusion i) := by
  classical
  let w := innerHornAttachment_comm.{u} i
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w
    (fun s ↦ (exists_innerHornAttachment_desc i s.inl s.inr s.condition).choose) ?_ ?_ ?_)
  · intro s
    exact (exists_innerHornAttachment_desc i s.inl s.inr s.condition).choose_spec.1
  · intro s
    exact (exists_innerHornAttachment_desc i s.inl s.inr s.condition).choose_spec.2
  · intro s m hm₁ hm₂
    exact innerHornAttachment_hom_ext i
      (hm₁.trans (exists_innerHornAttachment_desc i s.inl s.inr s.condition).choose_spec.1.symm)
      (hm₂.trans (exists_innerHornAttachment_desc i s.inl s.inr s.condition).choose_spec.2.symm)

variable {R : SSet.{u} ⥤ SCat.{u}} (e : SSet.stdSimplex ⋙ R ≅ ordinals.{u})
  (i : Fin (n + 3)) [PreservesColimit (innerHornFaceDiagram.{u} i) R]
  (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2))

/-- The horn leg with the actual realized first and last objects as explicit marks. -/
def realizedInnerHornAttachment :
    MarkedEnrichedFunctor (A := asSCat (innerHornExtremeHom.{u} i))
      (C := R.obj (Λ[n + 2, i] : SSet.{u})) .source .target
      ((innerHornRealizationIso e i h₀ h₁).inv.obj ⟨⊥⟩)
      ((innerHornRealizationIso e i h₀ h₁).inv.obj ⟨⊤⟩) :=
  markedCellComp (innerHornRealizationIso e i h₀ h₁).inv rfl rfl

/-- The ordinal leg with the actual realized first and last objects as explicit marks. -/
def realizedOrdinalAttachment :
    MarkedEnrichedFunctor (A := asSCat (ordinalExtremeHom.{u} n))
      (C := R.obj (Δ[n + 2] : SSet.{u})) .source .target
      ((e.app ⦋n + 2⦌).inv.obj ⟨⊥⟩) ((e.app ⦋n + 2⦌).inv.obj ⟨⊤⟩) :=
  markedCellComp (e.app ⦋n + 2⦌).inv rfl rfl

/-- The actual realization of the inner horn inclusion is the enriched pushout of the walking-arrow
map induced by its extreme Hom inclusion, in the horn and ordinal thickening coordinates. -/
theorem isPushout_realizedInnerHornAttachment :
    IsPushout (walkingSimplicialArrow.map (innerHornExtremeHomInclusion.{u} i))
      (realizedInnerHornAttachment e i h₀ h₁).val (realizedOrdinalAttachment (n := n) e).val
      (R.map (Λ[n + 2, i].ι)) := by
  refine (isPushout_innerHornThickeningAttachment i).of_iso' (Iso.refl _) (Iso.refl _)
    (innerHornRealizationIso e i h₀ h₁) (e.app ⦋n + 2⦌) ?_ ?_ ?_ ?_
  · simp
  · change 𝟙 _ ≫ (innerHornAttachment i).val =
      ((innerHornAttachment i).val ≫ (innerHornRealizationIso e i h₀ h₁).inv) ≫
        (innerHornRealizationIso e i h₀ h₁).hom
    simp [Category.assoc]
  · change 𝟙 _ ≫ (ordinalAttachment n).val =
      ((ordinalAttachment n).val ≫ (e.app ⦋n + 2⦌).inv) ≫ (e.app ⦋n + 2⦌).hom
    simp [Category.assoc]
  · exact innerHornRealizationIso_comp_inclusion e i h₀ h₁

/-- In the actual realization, the attaching map is literally the Hom map of the realized
inclusion. The two supplied equalities identify the chosen objects with the extreme vertices. -/
theorem isPushout_realizedInnerHornHomAttachment {x y : R.obj (Λ[n + 2, i] : SSet.{u})}
    (hx : (innerHornRealizationIso e i h₀ h₁).hom.obj x = ⟨⊥⟩)
    (hy : (innerHornRealizationIso e i h₀ h₁).hom.obj y = ⟨⊤⟩) :
    let r := R.map (Λ[n + 2, i].ι)
    IsPushout (walkingSimplicialArrow.map (r.map x y)) (simplicialHomAttachment x y).val
      (simplicialHomAttachment (r.obj x) (r.obj y)).val r := by
  intro r
  let a := innerHornRealizationIso e i h₀ h₁
  let b := e.app ⦋n + 2⦌
  let j := innerHornThickeningInclusion.{u} i
  have w : a.hom ≫ j = r ≫ b.hom := innerHornRealizationIso_comp_inclusion e i h₀ h₁
  have hx' : b.hom.obj (r.obj x) = j.obj ⟨⊥⟩ :=
    (congrArg (fun H : R.obj (Λ[n + 2, i] : SSet.{u}) ⟶ ordinals.{u}.obj ⦋n + 2⦌ ↦ H.obj x)
      w.symm).trans (congrArg j.obj hx)
  have hy' : b.hom.obj (r.obj y) = j.obj ⟨⊤⟩ :=
    (congrArg (fun H : R.obj (Λ[n + 2, i] : SSet.{u}) ⟶ ordinals.{u}.obj ⦋n + 2⦌ ↦ H.obj y)
      w.symm).trans (congrArg j.obj hy)
  let left := homMap a.hom hx hy
  let right := homMap b.hom hx' hy'
  have sq : left ≫ innerHornExtremeHomInclusion i = r.map x y ≫ right := by
    have h₁ := homMap_comp w hx hy rfl rfl hx' hy'
    have h₂ := homMap_comp (F := r) (G := b.hom) rfl rfl rfl hx' hy' hx' hy'
    exact (congrArg (left ≫ ·) (Category.comp_id _)).symm.trans
      (h₁.trans (h₂.symm.trans (congrArg (· ≫ right) (Category.comp_id _))))
  refine (isPushout_innerHornThickeningAttachment i).of_iso'
    (walkingSimplicialArrow.mapIso (@asIso _ _ _ _ left (isIso_homMap_iso a hx hy)))
    (walkingSimplicialArrow.mapIso (@asIso _ _ _ _ right (isIso_homMap_iso b hx' hy')))
    a b ?_ ?_ ?_ w
  · change walkingSimplicialArrow.map left ≫ walkingSimplicialArrow.map (innerHornExtremeHomInclusion i) =
      walkingSimplicialArrow.map (r.map x y) ≫ walkingSimplicialArrow.map right
    exact (walkingSimplicialArrow.map_comp left (innerHornExtremeHomInclusion i)).symm.trans
      ((congrArg walkingSimplicialArrow.map sq).trans
        (walkingSimplicialArrow.map_comp (r.map x y) right))
  · exact simplicialHomAttachment_naturality a.hom hx hy
  · exact simplicialHomAttachment_naturality b.hom hx' hy'

end
end LeanFormalizations.Quasicategories.CoherentWeight

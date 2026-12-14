module

public import LeanFormalizations.Quasicategories.RightMappingComparison
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

/-!
# Retracts of ordered Homs in simplicial categories

A retract of simplicial-category arrows gives an actual retract between their
maps on the ordered Homs, using the images of the same two marked objects.
In particular ordinary Kan anodyneness of the larger Hom map descends along
the retract.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace LeanFormalizations.Quasicategories.RightMappingComparison

noncomputable section

attribute [local instance] enrichedFunctorCategory

variable {A B D E : SCat.{u}} {f : A ⟶ B} {g : D ⟶ E}

/-- The arrow retract on the original ordered Hom maps, with the larger source
endpoints the images under the left component of the section. -/
def orderedHomRetract (h : RetractArrow f g) (a b : A) :
    RetractArrow (f.map a b) (g.map (h.i.left.obj a) (h.i.left.obj b)) := by
  have hi (x : A) : h.i.right.obj (f.obj x) = g.obj (h.i.left.obj x) :=
    (congrArg (fun F : A ⟶ E ↦ F.obj x) h.i_w).symm
  have hleft (x : A) : h.r.left.obj (h.i.left.obj x) = x :=
    congrArg (fun F : A ⟶ A ↦ F.obj x) h.retract_left
  have hright (x : B) : h.r.right.obj (h.i.right.obj x) = x :=
    congrArg (fun F : B ⟶ B ↦ F.obj x) h.retract_right
  have hr (x : A) : h.r.right.obj (g.obj (h.i.left.obj x)) = f.obj x :=
    (congrArg h.r.right.obj (hi x).symm).trans (hright (f.obj x))
  refine
    { i := Arrow.homMk' (h.i.left.map a b) (homMap h.i.right (hi a) (hi b)) ?_
      r := Arrow.homMk' (homMap h.r.left (hleft a) (hleft b))
        (homMap h.r.right (hr a) (hr b)) ?_
      retract := ?_ }
  · have lhs := homMap_comp h.i_w (a := a) (b := b) rfl rfl rfl rfl (hi a) (hi b)
    have rhs := homMap_comp (F := f) (G := h.i.right) rfl (a := a) (b := b)
      rfl rfl (hi a) (hi b) (hi a) (hi b)
    simpa only [homMap, eqToHom_refl, Category.comp_id] using lhs.trans rhs.symm
  · have lhs := homMap_comp h.r_w (hleft a) (hleft b) rfl rfl (hr a) (hr b)
    have rhs := homMap_comp (F := g) (G := h.r.right) rfl
      (a := h.i.left.obj a) (b := h.i.left.obj b) rfl rfl (hr a) (hr b) (hr a) (hr b)
    simpa only [homMap, eqToHom_refl, Category.comp_id] using lhs.trans rhs.symm
  · apply Arrow.hom_ext
    · change h.i.left.map a b ≫ homMap h.r.left (hleft a) (hleft b) = 𝟙 _
      have left := homMap_comp h.retract_left (a := a) (b := b)
        rfl rfl (hleft a) (hleft b) rfl rfl
      have untransported : homMap h.i.left (a := a) (b := b) rfl rfl = h.i.left.map a b :=
        Category.comp_id _
      exact ((congrArg (fun k ↦ k ≫ homMap h.r.left (hleft a) (hleft b))
        untransported.symm).trans left).trans (Category.comp_id _)
    · change homMap h.i.right (hi a) (hi b) ≫ homMap h.r.right (hr a) (hr b) = 𝟙 _
      exact (homMap_comp h.retract_right (hi a) (hi b) (hr a) (hr b) rfl rfl).trans
        (Category.comp_id _)

/-- Ordinary Kan anodyneness descends to the actual ordered Hom of the smaller
arrow of a simplicial-category retract. -/
theorem orderedHomAnodyne_of_retract (h : RetractArrow f g) (a b : A)
    (hg : SSet.anodyneExtensions (g.map (h.i.left.obj a) (h.i.left.obj b))) :
    SSet.anodyneExtensions (f.map a b) := by
  let : SSet.anodyneExtensions.IsStableUnderRetracts := by
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    infer_instance
  exact MorphismProperty.of_retract (orderedHomRetract h a b) hg

end

end LeanFormalizations.Quasicategories.RightMappingComparison

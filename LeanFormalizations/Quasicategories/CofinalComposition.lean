module

public import LeanFormalizations.Quasicategories.Cofinality
public import LeanFormalizations.Quasicategories.CofinalRestriction
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import all LeanFormalizations.Quasicategories.Cofinality

/-!
# Composition and one-sided cancellation of cofinal maps

Sections of a fibration `p : E ⟶ C` along `b = a ≫ g` are sections along `a` of
the base change of `p` along `g`, naturally in restriction. A right cofinal map
`f : A ⟶ B` therefore restricts sections of every right fibration along every
base diagram `g : B ⟶ C` by a homotopy equivalence. Factoring restriction along
`f ≫ g` through restriction along `g` gives
`IsRightCofinal (f ≫ g) ↔ IsRightCofinal g` whenever `f` is right cofinal, and
the dual statement for left cofinality. Cancellation of the other factor is not
asserted.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

@[expose] public section

section BaseChange

variable {A B C E : SSet.{u}}

private theorem sectionSpace_hom_ext {X Y K : SSet.{u}} {p : X ⟶ Y} {g : B ⟶ Y}
    {h k : K ⟶ sectionSpace p g}
    (w : (sectionSpaceHomEquiv p g K h).val = (sectionSpaceHomEquiv p g K k).val) : h = k :=
  (sectionSpaceHomEquiv p g K).injective (Subtype.ext w)

private theorem sectionSpaceHomEquiv_symm_val {X Y K : SSet.{u}} (p : X ⟶ Y) (g : B ⟶ Y)
    (s : { f : B ⊗ K ⟶ X // f ≫ p = fst B K ≫ g }) :
    (sectionSpaceHomEquiv p g K ((sectionSpaceHomEquiv p g K).symm s)).val = s.val := by
  rw [Equiv.apply_symm_apply]

private theorem sectionSpaceHomEquiv_eval {X Y K : SSet.{u}} (p : X ⟶ Y) (g : B ⟶ Y)
    (h : K ⟶ sectionSpace p g) :
    (sectionSpaceHomEquiv p g K h).val =
      B ◁ h ≫ (sectionSpaceHomEquiv p g _ (𝟙 (sectionSpace p g))).val := by
  rw [← sectionSpaceHomEquiv_comp_parameter, Category.comp_id]

/-- Sections of `p` along `b = a ≫ g` give sections of the base change of `p`
along `g`, taken along `a`. -/
noncomputable def sectionSpaceBaseChange (p : E ⟶ C) (g : B ⟶ C) (a : A ⟶ B) (b : A ⟶ C)
    (hb : a ≫ g = b) : sectionSpace p b ⟶ sectionSpace (pullback.snd p g) a :=
  (sectionSpaceHomEquiv (pullback.snd p g) a _).symm
    ⟨pullback.lift (sectionSpaceHomEquiv p b _ (𝟙 _)).val (fst A _ ≫ a) (by
      rw [(sectionSpaceHomEquiv p b _ (𝟙 _)).property, Category.assoc, hb]),
      pullback.lift_snd _ _ _⟩

/-- The inverse of `sectionSpaceBaseChange`: compose with the first projection. -/
noncomputable def sectionSpaceBaseChangeInv (p : E ⟶ C) (g : B ⟶ C) (a : A ⟶ B) (b : A ⟶ C)
    (hb : a ≫ g = b) : sectionSpace (pullback.snd p g) a ⟶ sectionSpace p b :=
  (sectionSpaceHomEquiv p b _).symm
    ⟨(sectionSpaceHomEquiv (pullback.snd p g) a _ (𝟙 _)).val ≫ pullback.fst p g, by
      rw [Category.assoc, pullback.condition, ← Category.assoc,
        (sectionSpaceHomEquiv (pullback.snd p g) a _ (𝟙 _)).property, Category.assoc, hb]⟩

private theorem sectionSpaceBaseChange_val {K : SSet.{u}} (p : E ⟶ C) (g : B ⟶ C) (a : A ⟶ B)
    (b : A ⟶ C) (hb : a ≫ g = b) (h : K ⟶ sectionSpace p b) :
    (sectionSpaceHomEquiv (pullback.snd p g) a K (h ≫ sectionSpaceBaseChange p g a b hb)).val =
      pullback.lift (sectionSpaceHomEquiv p b K h).val (fst A K ≫ a) (by
        rw [(sectionSpaceHomEquiv p b K h).property, Category.assoc, hb]) := by
  rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceBaseChange, sectionSpaceHomEquiv_symm_val]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, sectionSpaceHomEquiv_eval p b h]
  · simp

private theorem sectionSpaceBaseChangeInv_val {K : SSet.{u}} (p : E ⟶ C) (g : B ⟶ C)
    (a : A ⟶ B) (b : A ⟶ C) (hb : a ≫ g = b) (h : K ⟶ sectionSpace (pullback.snd p g) a) :
    (sectionSpaceHomEquiv p b K (h ≫ sectionSpaceBaseChangeInv p g a b hb)).val =
      (sectionSpaceHomEquiv (pullback.snd p g) a K h).val ≫ pullback.fst p g := by
  rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceBaseChangeInv,
    sectionSpaceHomEquiv_symm_val, ← Category.assoc, ← sectionSpaceHomEquiv_eval]

private theorem sectionSpaceBaseChange_unit (p : E ⟶ C) (g : B ⟶ C) (a : A ⟶ B) (b : A ⟶ C)
    (hb : a ≫ g = b) :
    (sectionSpaceHomEquiv (pullback.snd p g) a _ (sectionSpaceBaseChange p g a b hb)).val =
      pullback.lift (sectionSpaceHomEquiv p b _ (𝟙 _)).val (fst A _ ≫ a) (by
        rw [(sectionSpaceHomEquiv p b _ (𝟙 _)).property, Category.assoc, hb]) := by
  rw [sectionSpaceBaseChange, sectionSpaceHomEquiv_symm_val]

instance (p : E ⟶ C) (g : B ⟶ C) (a : A ⟶ B) (b : A ⟶ C) (hb : a ≫ g = b) :
    IsIso (sectionSpaceBaseChange p g a b hb) :=
  ⟨⟨sectionSpaceBaseChangeInv p g a b hb, by
    apply sectionSpace_hom_ext
    rw [sectionSpaceBaseChangeInv_val, sectionSpaceBaseChange_unit, pullback.lift_fst],
    by
    apply sectionSpace_hom_ext
    rw [sectionSpaceBaseChange_val]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, ← Category.id_comp (sectionSpaceBaseChangeInv p g a b hb),
        sectionSpaceBaseChangeInv_val]
    · rw [pullback.lift_snd]
      exact ((sectionSpaceHomEquiv (pullback.snd p g) a _ (𝟙 _)).property).symm⟩⟩

/-- Base change commutes with restriction of sections. -/
theorem sectionSpaceRestriction_baseChange (f : A ⟶ B) (p : E ⟶ C) (g : B ⟶ C) :
    sectionSpaceRestriction f p g ≫ sectionSpaceBaseChange p g (f ≫ 𝟙 B) (f ≫ g) (by simp) =
      sectionSpaceBaseChange p g (𝟙 B) g (Category.id_comp g) ≫
        sectionSpaceRestriction f (pullback.snd p g) (𝟙 B) := by
  apply sectionSpace_hom_ext
  rw [sectionSpaceBaseChange_val, sectionSpaceHomEquiv_comp_restriction,
    sectionSpaceBaseChange_unit]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.id_comp
      (sectionSpaceRestriction f p g), sectionSpaceHomEquiv_comp_restriction]
  · simp

end BaseChange

variable {A B C : SSet.{u}}

/-- A right cofinal map restricts sections of every right fibration along every
base diagram by a simplicial homotopy equivalence. -/
theorem IsRightCofinal.hasSimplicialHomotopyInverse_restriction {f : A ⟶ B}
    (hf : IsRightCofinal f) {E : SSet.{u}} {p : E ⟶ C} (hp : rightFibrations p) (g : B ⟶ C) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction f p g) := by
  have hq : rightFibrations (pullback.snd p g) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback p g) hp
  let : KanComplex (sectionSpace p g) := kanComplex_sectionSpace_right hp _
  let : KanComplex (sectionSpace p (f ≫ g)) := kanComplex_sectionSpace_right hp _
  let : KanComplex (sectionSpace (pullback.snd p g) (𝟙 B)) := kanComplex_sectionSpace_right hq _
  let : KanComplex (sectionSpace (pullback.snd p g) (f ≫ 𝟙 B)) :=
    kanComplex_sectionSpace_right hq _
  exact hasSimplicialHomotopyInverse_of_iso_square
    (sectionSpaceRestriction f (pullback.snd p g) (𝟙 B))
    (sectionSpaceRestriction f p g) (inv (sectionSpaceBaseChange p g (𝟙 B) g (Category.id_comp g)))
    (inv (sectionSpaceBaseChange p g (f ≫ 𝟙 B) (f ≫ g) (by simp)))
    (by rw [IsIso.eq_inv_comp, ← Category.assoc, ← sectionSpaceRestriction_baseChange,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id])
    (hf _ hq)

/-- The dual: a left cofinal map restricts sections of every left fibration
along every base diagram by a simplicial homotopy equivalence. -/
theorem IsLeftCofinal.hasSimplicialHomotopyInverse_restriction {f : A ⟶ B}
    (hf : IsLeftCofinal f) {E : SSet.{u}} {p : E ⟶ C} (hp : leftFibrations p) (g : B ⟶ C) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction f p g) := by
  have hq : leftFibrations (pullback.snd p g) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback p g) hp
  let : KanComplex (sectionSpace p g) := kanComplex_sectionSpace_left hp _
  let : KanComplex (sectionSpace p (f ≫ g)) := kanComplex_sectionSpace_left hp _
  let : KanComplex (sectionSpace (pullback.snd p g) (𝟙 B)) := kanComplex_sectionSpace_left hq _
  let : KanComplex (sectionSpace (pullback.snd p g) (f ≫ 𝟙 B)) :=
    kanComplex_sectionSpace_left hq _
  exact hasSimplicialHomotopyInverse_of_iso_square
    (sectionSpaceRestriction f (pullback.snd p g) (𝟙 B))
    (sectionSpaceRestriction f p g) (inv (sectionSpaceBaseChange p g (𝟙 B) g (Category.id_comp g)))
    (inv (sectionSpaceBaseChange p g (f ≫ 𝟙 B) (f ≫ g) (by simp)))
    (by rw [IsIso.eq_inv_comp, ← Category.assoc, ← sectionSpaceRestriction_baseChange,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id])
    (hf _ hq)

/-- Composition and right cancellation: if `f` is right cofinal, then `f ≫ g` is
right cofinal exactly when `g` is. -/
theorem isRightCofinal_comp_iff {f : A ⟶ B} (hf : IsRightCofinal f) (g : B ⟶ C) :
    IsRightCofinal (f ≫ g) ↔ IsRightCofinal g := by
  have h (E : SSet.{u}) (p : E ⟶ C) (hp : rightFibrations p) :
      HasSimplicialHomotopyInverse (sectionSpaceRestriction (f ≫ g) p (𝟙 C)) ↔
        HasSimplicialHomotopyInverse (sectionSpaceRestriction g p (𝟙 C)) := by
    let : KanComplex (sectionSpace p (𝟙 C)) := kanComplex_sectionSpace_right hp _
    let : KanComplex (sectionSpace p (g ≫ 𝟙 C)) := kanComplex_sectionSpace_right hp _
    let : KanComplex (sectionSpace p ((f ≫ g) ≫ 𝟙 C)) := kanComplex_sectionSpace_right hp _
    rw [← restriction_comp]
    exact inverse_comp_iff _ _ (hf.hasSimplicialHomotopyInverse_restriction hp _)
  exact ⟨fun hfg E p hp ↦ (h E p hp).1 (hfg p hp), fun hg E p hp ↦ (h E p hp).2 (hg p hp)⟩

/-- Composition and left cancellation for left cofinality. -/
theorem isLeftCofinal_comp_iff {f : A ⟶ B} (hf : IsLeftCofinal f) (g : B ⟶ C) :
    IsLeftCofinal (f ≫ g) ↔ IsLeftCofinal g := by
  have h (E : SSet.{u}) (p : E ⟶ C) (hp : leftFibrations p) :
      HasSimplicialHomotopyInverse (sectionSpaceRestriction (f ≫ g) p (𝟙 C)) ↔
        HasSimplicialHomotopyInverse (sectionSpaceRestriction g p (𝟙 C)) := by
    let : KanComplex (sectionSpace p (𝟙 C)) := kanComplex_sectionSpace_left hp _
    let : KanComplex (sectionSpace p (g ≫ 𝟙 C)) := kanComplex_sectionSpace_left hp _
    let : KanComplex (sectionSpace p ((f ≫ g) ≫ 𝟙 C)) := kanComplex_sectionSpace_left hp _
    rw [← restriction_comp]
    exact inverse_comp_iff _ _ (hf.hasSimplicialHomotopyInverse_restriction hp _)
  exact ⟨fun hfg E p hp ↦ (h E p hp).1 (hfg p hp), fun hg E p hp ↦ (h E p hp).2 (hg p hp)⟩

/-- Right cofinal maps compose. -/
theorem IsRightCofinal.comp {f : A ⟶ B} {g : B ⟶ C} (hf : IsRightCofinal f)
    (hg : IsRightCofinal g) : IsRightCofinal (f ≫ g) :=
  (isRightCofinal_comp_iff hf g).2 hg

/-- Left cofinal maps compose. -/
theorem IsLeftCofinal.comp {f : A ⟶ B} {g : B ⟶ C} (hf : IsLeftCofinal f)
    (hg : IsLeftCofinal g) : IsLeftCofinal (f ≫ g) :=
  (isLeftCofinal_comp_iff hf g).2 hg

/-- The anodyne-first lemma, recovered without a mono or quasicategory hypothesis
beyond right anodyne. -/
example {i : A ⟶ B} (hi : rightAnodyneExtensions i) (g : B ⟶ C) :
    IsRightCofinal (i ≫ g) ↔ IsRightCofinal g :=
  isRightCofinal_comp_iff (isRightCofinal_of_rightAnodyne hi) g

/-- Application to a composite restriction: along a composite of right cofinal
maps, a cocone in a quasicategory is a colimit cocone exactly when its
restriction is. -/
theorem IsRightCofinal.isColimitCocone_comp_iff {X : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    [X.Quasicategory] (hf : IsRightCofinal f) (hg : IsRightCofinal g) (p : C ⟶ X)
    (c : (joinExtensions p) _⦋0⦌) :
    IsColimitCocone p c ↔
      IsColimitCocone ((f ≫ g) ≫ p) ((joinExtensionsRestrict (f ≫ g) p).app _ c) :=
  (hf.comp hg).isColimitCocone_iff p c

/-- Application to a composite restriction for limit cones. -/
theorem IsLeftCofinal.isLimitCone_comp_iff {X : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    [X.Quasicategory] (hf : IsLeftCofinal f) (hg : IsLeftCofinal g) (p : C ⟶ X)
    (c : (leftJoinExtensions p) _⦋0⦌) :
    IsLimitCone p c ↔
      IsLimitCone ((f ≫ g) ≫ p) ((leftJoinExtensionsRestrict (f ≫ g) p).app _ c) :=
  (hf.comp hg).isLimitCone_iff p c

end

end LeanFormalizations.Quasicategories

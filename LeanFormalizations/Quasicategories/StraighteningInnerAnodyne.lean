module

public import LeanFormalizations.Quasicategories.StraighteningTriangle
public import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
public import LeanFormalizations.Quasicategories.SimplicialJoinUnit
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

/-!
# Right-anodyne maps of relative cones

Apply the join criterion of HTT Lemma 2.1.2.3 to the empty inclusion into a
point. Pasting the resulting joined pushout with the span defining the
relative right cone shows that a right-anodyne map over a fixed base induces
an inner-anodyne map of relative right cones. This applies to the actual
identity point in the slice in the proof of HTT Proposition 2.2.4.1.
-/

public section

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories.Straightening

noncomputable section

variable {S T U : SSet.{u}} {p : T ⟶ S} {q : U ⟶ S}

/-- The source right cone glued to the larger cone base along the smaller base. -/
abbrev rightConeJoinPushout (i : T ⟶ U) : SSet.{u} :=
  pushout (simplicialJoinInl T Δ[0]) i

/-- The comparison to the right cone on the larger base. -/
def rightConeJoinComparison (i : T ⟶ U) :
    rightConeJoinPushout i ⟶ simplicialJoin U (Δ[0] : SSet.{u}) :=
  pushout.desc (simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0])) (simplicialJoinInl U Δ[0])
    (simplicialJoinInl_naturality i (𝟙 Δ[0]))

/-- The right-cone comparison is inner anodyne when the base inclusion is right anodyne. -/
theorem innerAnodyneExtensions_rightConeJoinComparison (i : T ⟶ U)
    (h : rightAnodyneExtensions i) : SSet.innerAnodyneExtensions (rightConeJoinComparison i) := by
  let E := (⊥_ SSet.{u})
  let k : E ⟶ Δ[0] := initial.to _
  let : Mono k := inferInstanceAs (Mono (initial.to (Δ[0] : SSet.{u})))
  let : IsIso (simplicialJoinInl T E) := isIso_simplicialJoinInl_initial T
  let : IsIso (simplicialJoinInl U E) := isIso_simplicialJoinInl_initial U
  let eT := asIso (simplicialJoinInl T E)
  let eU := asIso (simplicialJoinInl U E)
  let F := simplicialJoinBifunctor
  let s := pushout.inl (simplicialJoinInl T (Δ[0] : SSet.{u})) i
  let t := pushout.inr (simplicialJoinInl T (Δ[0] : SSet.{u})) i
  have po : IsPushout (F.map (𝟙 T ×ₘ k)) (F.map (i ×ₘ 𝟙 E)) s (eU.inv ≫ t) := by
    refine (IsPushout.of_hasPushout (simplicialJoinInl T Δ[0]) i).of_iso
      eT (Iso.refl _) eU (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.comp_id]
      change simplicialJoinInl T Δ[0] =
        simplicialJoinInl T E ≫ simplicialJoinBifunctor.map (𝟙 T ×ₘ k)
      simpa only [Category.id_comp] using (simplicialJoinInl_naturality (𝟙 T) k).symm
    · exact simplicialJoinInl_naturality i (𝟙 E) |>.symm
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, s]
    · simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc, t]
  refine innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join i h k po ?_ ?_
  · exact pushout.inl_desc _ _ _
  · rw [Category.assoc, show t ≫ rightConeJoinComparison i = simplicialJoinInl U Δ[0] from
      pushout.inr_desc _ _ _]
    have hU : eU.hom ≫ F.map (𝟙 U ×ₘ k) = simplicialJoinInl U Δ[0] := by
      change simplicialJoinInl U E ≫ simplicialJoinBifunctor.map (𝟙 U ×ₘ k) = _
      simpa only [Category.id_comp] using simplicialJoinInl_naturality (𝟙 U) k
    rw [← hU, eU.inv_hom_id_assoc]

/-- The joined span maps to the relative cone by sending the larger base into S. -/
def rightConeJoinToRelativeCone (i : T ⟶ U) (hi : i ≫ q = p) :
    rightConeJoinPushout i ⟶ relativeRightCone p :=
  pushout.desc (cone p) (q ≫ base p) (by rw [← Category.assoc, hi, pushout.condition])

/-- The map of relative right cones is a cobase change of the join comparison. -/
theorem isPushout_relativeRightConeMap (i : T ⟶ U) (hi : i ≫ q = p) :
    IsPushout (rightConeJoinComparison i) (rightConeJoinToRelativeCone i hi)
      (cone q) (relativeRightConeMap i hi) := by
  let s := pushout.inl (simplicialJoinInl T (Δ[0] : SSet.{u})) i
  let t := pushout.inr (simplicialJoinInl T (Δ[0] : SSet.{u})) i
  have hs : s ≫ rightConeJoinToRelativeCone i hi = cone p := pushout.inl_desc _ _ _
  have ht : t ≫ rightConeJoinToRelativeCone i hi = q ≫ base p := pushout.inr_desc _ _ _
  have hc : t ≫ rightConeJoinComparison i = simplicialJoinInl U Δ[0] := pushout.inr_desc _ _ _
  have left : IsPushout t q (rightConeJoinToRelativeCone i hi) (base p) := by
    have outer : IsPushout (simplicialJoinInl T Δ[0]) (i ≫ q)
        (s ≫ rightConeJoinToRelativeCone i hi) (base p) := by
      rw [hi, hs]
      exact IsPushout.of_hasPushout _ _
    exact outer.of_top ht (IsPushout.of_hasPushout _ _)
  have outer : IsPushout (t ≫ rightConeJoinComparison i) q (cone q)
      (base p ≫ relativeRightConeMap i hi) := by
    rw [hc, base_map]
    exact IsPushout.of_hasPushout _ _
  refine outer.of_left ?_ left
  apply pushout.hom_ext
  · rw [← Category.assoc, ← Category.assoc, hs, cone_map]
    rw [show s ≫ rightConeJoinComparison i =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0]) from pushout.inl_desc _ _ _]
  · rw [← Category.assoc, ← Category.assoc, hc, ht, Category.assoc, base_map,
      pushout.condition]

/-- A right-anodyne map over a fixed base induces an inner-anodyne relative cone map. -/
theorem innerAnodyneExtensions_relativeRightConeMap (i : T ⟶ U) (hi : i ≫ q = p)
    (h : rightAnodyneExtensions i) : SSet.innerAnodyneExtensions (relativeRightConeMap i hi) :=
  SSet.innerAnodyneExtensions.of_isPushout (isPushout_relativeRightConeMap i hi).flip
    (innerAnodyneExtensions_rightConeJoinComparison i h)

/-- The marked relative cone map inducing g in HTT 2.2.4.1 is inner anodyne. -/
theorem innerAnodyneExtensions_identityInclusionRelativeRightConeMap [S.Quasicategory]
    (y : S _⦋0⦌) : SSet.innerAnodyneExtensions
      (relativeRightConeMap (identityInclusion y) (pointOvercategoryIdentity_comp_projection y)) :=
  innerAnodyneExtensions_relativeRightConeMap _ _ (identityInclusion_rightAnodyne y)

/-- The same cone map satisfies the shared simplicial categorical-equivalence test. -/
theorem categoricalEquivalence_identityInclusionRelativeRightConeMap [S.Quasicategory]
    (y : S _⦋0⦌) : SSet.categoricalEquivalences
      (relativeRightConeMap (identityInclusion y) (pointOvercategoryIdentity_comp_projection y)) :=
  (innerAnodyneExtensions_identityInclusionRelativeRightConeMap y).categoricalEquivalence

end
end LeanFormalizations.Quasicategories.Straightening

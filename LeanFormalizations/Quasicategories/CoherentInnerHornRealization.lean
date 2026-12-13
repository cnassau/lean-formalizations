module

public import LeanFormalizations.Quasicategories.RightMappingCoherentWeightIso
public import LeanFormalizations.Quasicategories.SimplicialNerve.HornThickening.Gluing
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Coherent realization of inner horns

The face colimit of an inner horn is carried to the existing horn thickening
by a realization that preserves that colimit and agrees with the ordinal
thickening on standard simplices. The isomorphism identifies the realized
horn inclusion with the inclusion of the horn thickening into the ordinal
thickening, as used in the proof of HTT Lemma 2.2.5.2. The actual realized
inclusion induces ordinary anodyne extensions on every enriched Hom.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.CoherentWeight

open RightMappingComparison TauCeti
attribute [local instance] enrichedFunctorCategory

noncomputable section

variable {n : ℕ}

/-- The existing enriched horn thickening, bundled as a small simplicial category. -/
abbrev innerHornThickening (i : Fin (n + 3)) : SCat.{u} :=
  EnrichedCat.of SSet.{u} (HornThickening (ULift.{u} (Fin (n + 3))) ⟨i⟩)

/-- The enriched face of the horn thickening opposite a vertex other than i. -/
abbrev innerHornThickeningFace (i j : Fin (n + 3)) (hj : j ≠ i) :
    ordinals.{u}.obj ⦋n + 1⦌ ⟶ innerHornThickening i := HornThickening.δ j hj

/-- Inclusion of the horn thickening in the standard ordinal thickening. -/
abbrev innerHornThickeningInclusion (i : Fin (n + 3)) :
    innerHornThickening.{u} i ⟶ ordinals.obj ⦋n + 2⦌ := HornThickening.ι _ _

private theorem mono_innerHornThickeningInclusion (i : Fin (n + 3)) :
    Mono (innerHornThickeningInclusion.{u} i) := by
  constructor
  intro C F G h
  have objectEq (a : C) : F.obj a = G.obj a := by
    exact congrArg (fun H : C ⟶ ordinals.obj ⦋n + 2⦌ ↦
      (⟨(H.obj a).as⟩ : innerHornThickening i)) h
  refine EnrichedFunctor.ext _ objectEq fun a b ↦ ?_
  let : Mono ((HornThickening.ι _ _).map (G.obj a) (G.obj b)) := by
    change Mono (hornHom ⟨i⟩ (G.obj a).as (G.obj b).as).ι
    infer_instance
  apply (cancel_mono ((HornThickening.ι _ _).map (G.obj a) (G.obj b))).1
  have transport {D : SCat.{u}} {P Q : C ⟶ D} (e : P = Q) :
      P.map a b ≫ eqToHom (by rw [e]) = Q.map a b := by
    subst Q
    simp
  have inclusionTransport {x x' y y' : innerHornThickening.{u} i}
      (hx : x = x') (hy : y = y') :
      (HornThickening.ι _ _).map x y ≫ eqToHom (by rw [hx, hy]) =
        eqToHom (by rw [hx, hy]) ≫ (HornThickening.ι _ _).map x' y' := by
    subst x' y'
    simp
  have hm := transport h
  change (F.map a b ≫ _) ≫ eqToHom _ = G.map a b ≫ _ at hm
  exact (Category.assoc _ _ _).trans
    ((congrArg (F.map a b ≫ ·) (inclusionTransport (objectEq a) (objectEq b)).symm).trans
      ((Category.assoc _ _ _).symm.trans hm))

private theorem innerHornThickeningFace_comp_inclusion (i j : Fin (n + 3)) (hj : j ≠ i) :
    innerHornThickeningFace.{u} i j hj ≫ innerHornThickeningInclusion i =
      ordinals.map (SimplexCategory.δ j) := HornThickening.δ_comp_ι j hj

private theorem innerHornThickeningFaces_compatible (i j k : Fin (n + 3))
    (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) :
    ordinals.map (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))) ≫
      innerHornThickeningFace.{u} i j hj =
      ordinals.map (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))) ≫
        innerHornThickeningFace i k hk := by
  let : Mono (innerHornThickeningInclusion.{u} i) := mono_innerHornThickeningInclusion i
  apply (cancel_mono (innerHornThickeningInclusion i)).1
  rw [Category.assoc, Category.assoc, innerHornThickeningFace_comp_inclusion,
    innerHornThickeningFace_comp_inclusion, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg ordinals.map ?_
  simpa only [Fin.castSucc_castPred] using
    (SimplexCategory.δ_comp_δ' (i := j.castPred (Fin.ne_last_of_lt hjk))
      (j := k) (by simpa only [Fin.castSucc_castPred] using hjk)).symm

private abbrev innerHornFaceIndex (i : Fin (n + 3)) :=
  (SSet.horn.multicoequalizerDiagram.{u} i).multispanIndex.toLinearOrder.map
    SSet.Subcomplex.toSSetFunctor

/-- The actual face diagram of the horn used for its simplicial colimit. -/
abbrev innerHornFaceDiagram (i : Fin (n + 3)) :=
  ((SSet.horn.multicoequalizerDiagram.{u} i).multispanIndex.toLinearOrder.map
    SSet.Subcomplex.toSSetFunctor).multispan

private abbrev innerHornFaceCocone (i : Fin (n + 3)) :
    Multicofork (innerHornFaceIndex.{u} i) :=
  (SSet.horn.multicoequalizerDiagram i).multicofork.toLinearOrder.map SSet.Subcomplex.toSSetFunctor

variable {R : SSet.{u} ⥤ SCat.{u}} (e : SSet.stdSimplex ⋙ R ≅ ordinals.{u})
variable (i : Fin (n + 3))

/-- The map from a standard ordinal thickening into the realization of an inner horn. -/
def realizedInnerHornFace (j : Fin (n + 3)) (hj : j ≠ i) :
    ordinals.obj ⦋n + 1⦌ ⟶ R.obj (Λ[n + 2, i] : SSet.{u}) :=
  e.inv.app _ ≫ R.map (SSet.horn.ι i j hj)

private theorem realizedInnerHornFaces_compatible (j k : Fin (n + 3))
    (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) :
    ordinals.map (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))) ≫
      realizedInnerHornFace e i j hj =
      ordinals.map (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))) ≫
        realizedInnerHornFace e i k hk := by
  have h := (SSet.horn.IsCompatible.of_hom (𝟙 (Λ[n + 2, i] : SSet.{u}))).δ_pred_comp
    j k hj hk hjk
  simp only [Category.comp_id] at h
  rw [realizedInnerHornFace, realizedInnerHornFace, ← Category.assoc, ← Category.assoc,
    e.inv.naturality, e.inv.naturality, Functor.comp_map, Functor.comp_map,
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun f ↦ e.inv.app _ ≫ R.map f) h

private def realizedInnerHornIsColimit [PreservesColimit (innerHornFaceDiagram.{u} i) R] :
    IsColimit ((innerHornFaceCocone.{u} i).map R) :=
  Multicofork.isColimitMapOfPreserves (innerHornFaceCocone i) R (SSet.horn.isColimit i)

private theorem realizedInnerHorn_hom_ext [PreservesColimit (innerHornFaceDiagram.{u} i) R]
    {C : SCat.{u}} {f g : R.obj (Λ[n + 2, i] : SSet.{u}) ⟶ C}
    (h : ∀ j hj, realizedInnerHornFace e i j hj ≫ f = realizedInnerHornFace e i j hj ≫ g) :
    f = g := by
  refine Multicofork.IsColimit.hom_ext (realizedInnerHornIsColimit i) (fun ⟨j, hj⟩ ↦ ?_)
  have hh := h j hj
  unfold realizedInnerHornFace at hh
  simp only [Category.assoc, cancel_epi] at hh
  change R.map (SSet.horn.faceι i j hj) ≫ f = R.map (SSet.horn.faceι i j hj) ≫ g
  have hh' := congrArg (R.map (SSet.stdSimplex.faceSingletonComplIso j).inv ≫ ·) hh
  rw [← R.map_comp_assoc, ← R.map_comp_assoc, SSet.horn.faceSingletonComplIso_inv_ι i j hj] at hh'
  exact hh'

private theorem exists_realizedInnerHornDesc [PreservesColimit (innerHornFaceDiagram.{u} i) R]
    {C : SCat.{u}} (σ : ∀ (j : Fin (n + 3)) (_ : j ≠ i), (ordinals.obj ⦋n + 1⦌ ⟶ C))
    (hσ : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      ordinals.map (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))) ≫ σ j hj =
        ordinals.map (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))) ≫ σ k hk) :
    ∃ f : R.obj (Λ[n + 2, i] : SSet.{u}) ⟶ C,
      ∀ j hj, realizedInnerHornFace e i j hj ≫ f = σ j hj := by
  let legs (j : ({i}ᶜ : Set (Fin (n + 3)))) :
      ((innerHornFaceIndex.{u} i).map R).right j ⟶ C :=
    R.map (SSet.stdSimplex.faceSingletonComplIso j.val).inv ≫ e.hom.app _ ≫ σ j.val j.property
  have compatible (b) :
      ((innerHornFaceIndex.{u} i).map R).fst b ≫ legs _ =
        ((innerHornFaceIndex.{u} i).map R).snd b ≫ legs _ := by
    obtain ⟨⟨⟨j, hj⟩, ⟨k, hk⟩⟩, hjk : j < k⟩ := b
    have hjFace : SSet.stdSimplex.face.{u} {j, k}ᶜ ≤ SSet.stdSimplex.face {j}ᶜ := by
      simp [SSet.stdSimplex.face_le_face_iff]
    have hkFace : SSet.stdSimplex.face.{u} {j, k}ᶜ ≤ SSet.stdSimplex.face {k}ᶜ := by
      simp [SSet.stdSimplex.face_le_face_iff]
    change R.map (SSet.Subcomplex.homOfLE hjFace) ≫
        R.map (SSet.stdSimplex.faceSingletonComplIso j).inv ≫ e.hom.app _ ≫ σ j hj =
      R.map (SSet.Subcomplex.homOfLE hkFace) ≫
        R.map (SSet.stdSimplex.faceSingletonComplIso k).inv ≫ e.hom.app _ ≫ σ k hk
    rw [← R.map_comp_assoc, ← R.map_comp_assoc,
      SSet.stdSimplex.homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_pred _ _ hjk,
      SSet.stdSimplex.homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_castPred _ _ hjk]
    have naturality (a : Fin (n + 2)) (k : ordinals.obj ⦋n + 1⦌ ⟶ C) :
        R.map (SSet.stdSimplex.δ a) ≫ e.hom.app ⦋n + 1⦌ ≫ k =
          e.hom.app ⦋n⦌ ≫ ordinals.map (SimplexCategory.δ a) ≫ k :=
      e.hom.naturality_assoc (SimplexCategory.δ a) k
    simp only [Functor.map_comp, Category.assoc, naturality, hσ j k hj hk hjk]
  let hcolim := realizedInnerHornIsColimit (R := R) i
  refine ⟨Multicofork.IsColimit.desc hcolim legs compatible, fun j hj ↦ ?_⟩
  let r := R.map (SSet.stdSimplex.faceSingletonComplIso j).inv
  let a := e.app ⦋n + 1⦌
  let k := R.map (SSet.horn.ι i j hj)
  let d : R.obj (Λ[n + 2, i] : SSet.{u}) ⟶ C := Multicofork.IsColimit.desc hcolim legs compatible
  apply (cancel_epi (r ≫ a.hom)).1
  change (r ≫ a.hom) ≫ (a.inv ≫ k) ≫ d = (r ≫ a.hom) ≫ σ j hj
  have hfac : r ≫ k ≫ d = r ≫ a.hom ≫ σ j hj := by
    dsimp only [r, k]
    rw [← R.map_comp_assoc, SSet.horn.faceSingletonComplIso_inv_ι]
    exact Multicofork.IsColimit.fac hcolim legs compatible ⟨j, hj⟩
  calc
    _ = r ≫ a.hom ≫ a.inv ≫ k ≫ d :=
      (Category.assoc _ _ _).trans (congrArg (fun t ↦ r ≫ a.hom ≫ t) (Category.assoc _ _ _))
    _ = r ≫ k ≫ d := congrArg (r ≫ ·) (a.hom_inv_id_assoc _)
    _ = _ := hfac.trans (Category.assoc _ _ _).symm

private theorem exists_innerHornRealizationIso [PreservesColimit (innerHornFaceDiagram.{u} i) R]
    (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2)) :
    ∃ a : R.obj (Λ[n + 2, i] : SSet.{u}) ≅ innerHornThickening i,
      ∀ j hj, realizedInnerHornFace e i j hj ≫ a.hom = innerHornThickeningFace i j hj := by
  obtain ⟨f, hf⟩ := exists_realizedInnerHornDesc e i (innerHornThickeningFace i)
    (innerHornThickeningFaces_compatible i)
  obtain ⟨g, hg⟩ := HornThickening.exists_desc h₀ h₁ (realizedInnerHornFace e i)
    (realizedInnerHornFaces_compatible e i)
  let inverse : innerHornThickening i ⟶ R.obj (Λ[n + 2, i] : SSet.{u}) := g
  have hg' (j : Fin (n + 3)) (hj : j ≠ i) :
      innerHornThickeningFace i j hj ≫ inverse = realizedInnerHornFace e i j hj := hg j hj
  refine ⟨{ hom := f, inv := inverse, hom_inv_id := ?_, inv_hom_id := ?_ }, hf⟩
  · apply realizedInnerHorn_hom_ext e i
    intro j hj
    rw [← Category.assoc, hf, hg', Category.comp_id]
  · apply HornThickening.enrichedFunctor_ext h₀ h₁
    intro j hj
    change innerHornThickeningFace i j hj ≫ (inverse ≫ f) = innerHornThickeningFace i j hj ≫ 𝟙 _
    rw [← Category.assoc, hg', hf, Category.comp_id]

/-- Coherent realization identifies an inner horn with the existing horn thickening. -/
def innerHornRealizationIso [PreservesColimit (innerHornFaceDiagram.{u} i) R]
    (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2)) :
    R.obj (Λ[n + 2, i] : SSet.{u}) ≅ innerHornThickening i :=
  (exists_innerHornRealizationIso e i h₀ h₁).choose

/-- The comparison carries each realized face to the corresponding thickened face. -/
@[reassoc]
theorem realizedInnerHornFace_comp_innerHornRealizationIso [PreservesColimit (innerHornFaceDiagram.{u} i) R]
    (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2)) (j : Fin (n + 3)) (hj : j ≠ i) :
    realizedInnerHornFace e i j hj ≫ (innerHornRealizationIso e i h₀ h₁).hom =
      innerHornThickeningFace i j hj :=
  (exists_innerHornRealizationIso e i h₀ h₁).choose_spec j hj

/-- The realized inclusion of the inner horn is the inclusion of the corresponding thickening. -/
@[reassoc]
theorem innerHornRealizationIso_comp_inclusion [PreservesColimit (innerHornFaceDiagram.{u} i) R]
    (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2)) :
    (innerHornRealizationIso e i h₀ h₁).hom ≫ innerHornThickeningInclusion i =
      R.map (Λ[n + 2, i].ι) ≫ e.hom.app ⦋n + 2⦌ := by
  apply realizedInnerHorn_hom_ext e i
  intro j hj
  rw [realizedInnerHornFace_comp_innerHornRealizationIso_assoc e i h₀ h₁ j hj,
    innerHornThickeningFace_comp_inclusion, realizedInnerHornFace, Category.assoc,
    ← R.map_comp_assoc, SSet.horn.ι_ι]
  have h := e.hom.naturality (SimplexCategory.δ j)
  change R.map (SSet.stdSimplex.δ j) ≫ e.hom.app ⦋n + 2⦌ =
    e.hom.app ⦋n + 1⦌ ≫ ordinals.map (SimplexCategory.δ j) at h
  rw [h]
  exact ((e.app ⦋n + 1⦌).inv_hom_id_assoc _).symm

/-- An isomorphism of simplicial categories induces an isomorphism on the marked Hom. -/
theorem isIso_homMap_iso {A B : SCat.{u}} (f : A ≅ B) {x y : A} {s t : B}
    (hx : f.hom.obj x = s) (hy : f.hom.obj y = t) : IsIso (homMap f.hom hx hy) := by
  subst s t
  have hx' : f.inv.obj (f.hom.obj x) = x := congrArg (fun F ↦ F.obj x) f.hom_inv_id
  have hy' : f.inv.obj (f.hom.obj y) = y := congrArg (fun F ↦ F.obj y) f.hom_inv_id
  refine ⟨homMap f.inv hx' hy', ?_, ?_⟩
  · rw [homMap_comp f.hom_inv_id rfl rfl hx' hy' rfl rfl]
    exact Category.comp_id _
  · rw [homMap_comp f.inv_hom_id hx' hy' rfl rfl rfl rfl]
    exact Category.comp_id _

include e in
/-- The actual realized inclusion of a generating inner horn induces an ordinary Kan anodyne
extension on the enriched Hom of every ordered pair of its realized objects. -/
theorem anodyneExtensions_realizedInnerHornHom [PreservesColimit (innerHornFaceDiagram.{u} i) R]
    (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2)) (x y : R.obj (Λ[n + 2, i] : SSet.{u})) :
    SSet.anodyneExtensions ((R.map (Λ[n + 2, i].ι)).map x y) := by
  let a := innerHornRealizationIso e i h₀ h₁
  let b := e.app ⦋n + 2⦌
  let j := innerHornThickeningInclusion.{u} i
  let r := R.map (Λ[n + 2, i].ι)
  have square : a.hom ≫ j = r ≫ b.hom := innerHornRealizationIso_comp_inclusion e i h₀ h₁
  have hx : b.hom.obj (r.obj x) = j.obj (a.hom.obj x) :=
    congrArg (fun F ↦ F.obj x) square.symm
  have hy : b.hom.obj (r.obj y) = j.obj (a.hom.obj y) :=
    congrArg (fun F ↦ F.obj y) square.symm
  let left := homMap a.hom (a := x) (b := y) rfl rfl
  let top := homMap j (a := a.hom.obj x) (b := a.hom.obj y) rfl rfl
  let bottom := homMap r (a := x) (b := y) rfl rfl
  let right := homMap b.hom hx hy
  have comm : left ≫ top = bottom ≫ right :=
    (homMap_comp rfl rfl rfl rfl rfl rfl rfl).trans
      (homMap_comp square.symm rfl rfl hx hy rfl rfl).symm
  let : IsIso left := isIso_homMap_iso a rfl rfl
  let : IsIso right := isIso_homMap_iso b hx hy
  have htop : SSet.anodyneExtensions top := by
    dsimp only [top, homMap]
    rw [eqToHom_refl, Category.comp_id]
    exact anodyneExtensions_hornHom_ι (c := (⟨i⟩ : ULift.{u} (Fin (n + 3))))
      (bot_lt_iff_ne_bot.2 fun h ↦ h₀.ne' (congrArg ULift.down h))
      (lt_top_iff_ne_top.2 fun h ↦ h₁.ne (congrArg ULift.down h))
      (a.hom.obj x).as (a.hom.obj y).as
  have hcomp := (SSet.anodyneExtensions.cancel_left_of_respectsIso left top).2 htop
  rw [comm] at hcomp
  have h := (SSet.anodyneExtensions.cancel_right_of_respectsIso bottom right).1 hcomp
  simpa only [bottom, homMap, eqToHom_refl, Category.comp_id] using h

include e in
/-- Ordinary anodyneness with both endpoint identifications of the actual realized Hom made
explicit. -/
theorem anodyneExtensions_realizedInnerHornHomMap [PreservesColimit (innerHornFaceDiagram.{u} i) R]
    (v : R ⋙ objects ≅ vertices) (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2))
    {x y : (Λ[n + 2, i] : SSet.{u}) _⦋0⦌} {s t : (Δ[n + 2] : SSet.{u}) _⦋0⦌}
    (hx : (Λ[n + 2, i].ι).app (op ⦋0⦌) x = s)
    (hy : (Λ[n + 2, i].ι).app (op ⦋0⦌) y = t) :
    SSet.anodyneExtensions (realizedHomMap R v (Λ[n + 2, i].ι) hx hy) := by
  unfold realizedHomMap homMap
  exact (SSet.anodyneExtensions.cancel_right_of_respectsIso _ _).2
    (anodyneExtensions_realizedInnerHornHom e i h₀ h₁ (vertex R v x) (vertex R v y))

end
end LeanFormalizations.Quasicategories.CoherentWeight

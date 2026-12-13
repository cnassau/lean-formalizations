module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.PointwiseFirstOuterHorn
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Pointwise isomorphisms in simplicial internal Homs

Riehl–Verity, [*Elements of ∞-Category Theory*, Corollaries 1.1.22 and D.4.19](https://math.jhu.edu/~eriehl/elements.pdf).
For a simplicial set `P` and a quasicategory `Q`, Mathlib supplies the quasicategory
instance on the simplicial internal Hom. An edge in that internal Hom represents
an isomorphism exactly when each vertex evaluation does. Uncurrying reduces the
left inverse construction to a first outer two-horn extension over `P`.
The resulting left inverse again has invertible evaluations, so it has a left
inverse of its own.

The proof uses the following Mathlib APIs at
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

- The [internal Hom quasicategory instance](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Inner/PushoutProduct.lean#L143-L158)
  is by Jack McKoen and Joël Riou. Copyright (c) 2026 Jack McKoen.
- [Constant maps at vertices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Basic.lean#L50-L62)
  and [simplicial identities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialObject/Basic.lean#L109-L135)
  are by Johan Commelin, Kim Morrison and Adam Topaz. Copyright (c) 2021 Kim Morrison.
- [Cartesian pairing](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L231-L264)
  and its [whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L319-L322)
  and [braiding](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L458-L464)
  equations are by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier.
  Copyright (c) 2019 Kim Morrison, Adam Topaz.
- [Internal Hom evaluation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L76-L93)
  and [currying and uncurrying](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L145-L204)
  are by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou.
  [Naturality of the inverse braiding](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean#L125-L133)
  is by Kim Morrison. Copyright (c) 2020 Kim Morrison.
- The [standard edge](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplexCategory/Basic.lean#L120-L124),
  [cofaces](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplexCategory/Basic.lean#L233-L238),
  [horn inclusions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Horn.lean#L318-L332)
  and [simplicial Yoneda computations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L307-L340)
  are by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou.
  Copyright (c) 2020 Kim Morrison (simplex category) and 2021 Kim Morrison (horns and standard simplices).
- [The first outer two-horn pushout](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean#L51-L63)
  is by Joël Riou and Nick Ward. Copyright (c) 2025 Joël Riou.
  [Descent from a pushout](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L241-L255)
  is by Kim Morrison, Joël Riou and Calle Sönne. Copyright (c) 2022 Kim Morrison.
- [Edge operations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L75-L131),
  [construction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L205-L217)
  and [mapping of composition triangles](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L253-L260)
  and [inverse triangle data](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L301-L347)
  are by Joël Riou and Arnoud van der Leer. Copyright (c) 2025 Joël Riou.
- The [homotopy-category functor induced by a simplicial map](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L534-L541)
  and [edge classes and their operations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L568-L604)
  are by Mario Carneiro, Emily Riehl and Joël Riou. Copyright (c) 2024 Mario Carneiro and Emily Riehl.
- [Isomorphisms and inverse equations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L236-L259),
  [invertibility from a composite with an isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L383-L394)
  and [preservation of isomorphisms by functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L502-L505)
  are by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn.
  Copyright (c) 2017 Kim Morrison.

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.PointwiseIsomorphisms

open SSet.HomotopyCategory (homMk homMk_id homMk_comp_homMk)

/-- Evaluate the internal Hom at a specified vertex of its indexing simplicial set. -/
@[expose]
noncomputable def evaluation (P Q : SSet.{u}) (a : P _⦋0⦌) : (ihom P).obj Q ⟶ Q :=
  lift (SSet.const a) (𝟙 _) ≫ (ihom.ev P).app Q

private theorem restrict_uncurry {A P Q : SSet.{u}} (f : A ⟶ (ihom P).obj Q)
    (a : P _⦋0⦌) :
    PointwiseFirstOuterHorn.atVertex A a ≫ (β_ A P).hom ≫ uncurry f =
      f ≫ evaluation P Q a := by
  simp only [uncurry_eq, evaluation, PointwiseFirstOuterHorn.atVertex, ← Category.assoc,
    lift_braiding_hom, lift_whiskerLeft, comp_lift, SSet.comp_const, Category.id_comp,
    Category.comp_id]

private theorem invStruct_of_isIso_homMk {Q : SSet.{u}} [Q.Quasicategory]
    {v w : Q _⦋0⦌} (e : Q.Edge v w) [IsIso (homMk e)] : Nonempty e.InvStruct := by
  have representative : ∃ g : Q.Edge w v, homMk g = inv (homMk e) :=
    exists_edge_of_homotopyCategory_hom (inv (homMk e))
  obtain ⟨g, hg⟩ := representative
  have left : homMk e ≫ homMk g = homMk (Edge.id v) := by
    rw [hg, IsIso.hom_inv_id, homMk_id]
  have right : homMk g ≫ homMk e = homMk (Edge.id w) := by
    rw [hg, IsIso.inv_hom_id, homMk_id]
  obtain ⟨l⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq left
  obtain ⟨r⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq right
  exact ⟨⟨g, l, r⟩⟩

private theorem exists_horn_extension {P Q : SSet.{u}} [Q.Quasicategory]
    (f : (horn 2 0 : SSet.{u}) ⟶ (ihom P).obj Q)
    {v w : ((ihom P).obj Q) _⦋0⦌} (e : ((ihom P).obj Q).Edge v w)
    (initialEdge : firstOuterHornInitialEdge 0 ≫ f = SSet.yonedaEquiv.symm e.edge)
    (invertible : ∀ a : P _⦋0⦌, IsIso (homMk (e.map (evaluation P Q a)))) :
    ∃ g : (Δ[2] : SSet.{u}) ⟶ (ihom P).obj Q, (horn 2 0).ι ≫ g = f := by
  let H : SSet.{u} := horn 2 0
  let F : H ⊗ P ⟶ Q := (β_ H P).hom ≫ uncurry f
  have hF (a : P _⦋0⦌) : Nonempty (Edge.mk' (SSet.yonedaEquiv
      (firstOuterHornInitialEdge 0 ≫ PointwiseFirstOuterHorn.atVertex H a ≫ F))).InvStruct := by
    have := invertible a
    obtain ⟨i⟩ := invStruct_of_isIso_homMk (e.map (evaluation P Q a))
    refine ⟨i.ofEq ?_⟩
    dsimp only [F]
    rw [Edge.map_edge, Edge.mk'_edge, restrict_uncurry, ← Category.assoc,
      SSet.yonedaEquiv_comp, initialEdge, Equiv.apply_symm_apply]
  obtain ⟨G, hG⟩ := PointwiseFirstOuterHorn.exists_extension F hF
  refine ⟨curry ((β_ (Δ[2] : SSet.{u}) P).inv ≫ G), ?_⟩
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, BraidedCategory.braiding_inv_naturality_right_assoc, hG]
  simp [F]

private theorem firstOuterHornInitialEdge_zero :
    firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁ := by
  apply (cancel_mono (horn 2 0).ι).mp
  rw [firstOuterHornInitialEdge_ι, horn.ι_ι]
  congr 1
  ext i : 3
  fin_cases i <;> rfl

private theorem exists_leftInverseTriangle {P Q : SSet.{u}} [Q.Quasicategory]
    {v w : ((ihom P).obj Q) _⦋0⦌} (e : ((ihom P).obj Q).Edge v w)
    (invertible : ∀ a : P _⦋0⦌, IsIso (homMk (e.map (evaluation P Q a)))) :
    ∃ g : ((ihom P).obj Q).Edge w v, Nonempty (Edge.CompStruct e g (Edge.id v)) := by
  let K := (ihom P).obj Q
  let e₀₁ := SSet.yonedaEquiv.symm e.edge
  let e₀₂ := SSet.yonedaEquiv.symm (Edge.id v).edge
  have sharedSource : stdSimplex.δ (1 : Fin 2) ≫ e₀₁ = stdSimplex.δ (1 : Fin 2) ≫ e₀₂ := by
    simp only [e₀₁, e₀₂, stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq]
  let f := horn₂₀.isPushout.desc e₀₁ e₀₂ sharedSource
  have hf₀₁ : horn₂₀.ι₀₁ ≫ f = e₀₁ := horn₂₀.isPushout.inl_desc _ _ _
  have hf₀₂ : horn₂₀.ι₀₂ ≫ f = e₀₂ := horn₂₀.isPushout.inr_desc _ _ _
  have initialEdge : firstOuterHornInitialEdge 0 ≫ f = e₀₁ := by
    rw [firstOuterHornInitialEdge_zero, hf₀₁]
  obtain ⟨G, hG⟩ := exists_horn_extension f e initialEdge invertible
  let s : K _⦋2⦌ := SSet.yonedaEquiv G
  have h₂ : K.δ 2 s = e.edge := by
    dsimp only [s]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 3) (2 : Fin 3) (by decide),
      Category.assoc, hG]
    exact (SSet.yonedaEquiv.eq_symm_apply).mp hf₀₁
  have h₁ : K.δ 1 s = (Edge.id v).edge := by
    dsimp only [s]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 3) (1 : Fin 3) (by decide),
      Category.assoc, hG]
    exact (SSet.yonedaEquiv.eq_symm_apply).mp hf₀₂
  have hSource : K.δ 1 (K.δ 0 s) = w := by
    have face : K.δ 1 (K.δ 0 s) = K.δ 0 (K.δ 2 s) := by
      exact (ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_δ K (show (0 : Fin 2) ≤ 1 by decide)) s).symm
    rw [face, h₂, e.tgt_eq]
  have hTarget : K.δ 0 (K.δ 0 s) = v := by
    have face : K.δ 0 (K.δ 0 s) = K.δ 0 (K.δ 1 s) := by
      exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ_self (i := (0 : Fin 2)) K) s
    rw [face, h₁, Edge.tgt_eq]
  exact ⟨Edge.mk (K.δ 0 s) hSource hTarget, ⟨Edge.CompStruct.mk s h₂ rfl h₁⟩⟩

/-- An edge in the simplicial internal Hom into a quasicategory represents an isomorphism
exactly when its evaluations at all indexing vertices represent isomorphisms. -/
theorem isIso_homMk_iff {P Q : SSet.{u}} [Q.Quasicategory]
    {v w : ((ihom P).obj Q) _⦋0⦌} (e : ((ihom P).obj Q).Edge v w) :
    IsIso (homMk e) ↔ ∀ a : P _⦋0⦌, IsIso (homMk (e.map (evaluation P Q a))) := by
  constructor
  · intro h a
    change IsIso ((mapHomotopyCategory (evaluation P Q a)).map (homMk e))
    infer_instance
  · intro h
    obtain ⟨g, ⟨l⟩⟩ := exists_leftInverseTriangle e h
    have hg (a : P _⦋0⦌) : IsIso (homMk (g.map (evaluation P Q a))) := by
      have := h a
      apply isIso_of_hom_comp_eq_id (homMk (e.map (evaluation P Q a)))
      simpa only [Edge.map_id, homMk_id] using homMk_comp_homMk (l.map (evaluation P Q a))
    obtain ⟨k, ⟨r⟩⟩ := exists_leftInverseTriangle g hg
    have el : homMk e ≫ homMk g = 𝟙 _ := (homMk_comp_homMk l).trans (homMk_id _)
    have gr : homMk g ≫ homMk k = 𝟙 _ := (homMk_comp_homMk r).trans (homMk_id _)
    have eq : homMk e = homMk k := by
      calc
        homMk e = homMk e ≫ (homMk g ≫ homMk k) := by rw [gr, Category.comp_id]
        _ = homMk k := by rw [← Category.assoc, el, Category.id_comp]
    exact ⟨⟨homMk g, el, eq ▸ gr⟩⟩

/-- The evaluation functors jointly reflect isomorphisms of arbitrary morphisms
in the homotopy category of the simplicial internal Hom. -/
theorem isIso_iff {P Q : SSet.{u}} [Q.Quasicategory]
    {v w : ((ihom P).obj Q).HomotopyCategory} (f : v ⟶ w) :
    IsIso f ↔ ∀ a : P _⦋0⦌, IsIso ((mapHomotopyCategory (evaluation P Q a)).map f) := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  change IsIso (homMk e) ↔ ∀ a : P _⦋0⦌, IsIso (homMk (e.map (evaluation P Q a)))
  exact isIso_homMk_iff e

end LeanFormalizations.Quasicategories.PointwiseIsomorphisms

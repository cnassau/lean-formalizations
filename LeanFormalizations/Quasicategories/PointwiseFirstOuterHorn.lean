module

public import LeanFormalizations.Quasicategories.FirstOuterHornRelativeSkeleton
import all LeanFormalizations.Quasicategories.FirstOuterHornPrismAttachment
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# First outer two-horn extensions from vertexwise invertibility

A map from `Λ[2, 0] ⊗ P` to a quasicategory extends over `Δ[2] ⊗ P`
if its edge from zero to one is invertible at every vertex of `P`.
The relative form assembles the prescribed triangles over the constant simplicial
set on the vertices of `P`. Its inclusion into `P` is a monomorphism
surjective on vertices, so the relative skeletal extension applies using inverse
data on the initial prism corner of each positive-dimensional cell.

This is a geometric step toward the pointwise isomorphism criterion of
Riehl–Verity, [*Elements of ∞-Category Theory*, Corollaries 1.1.22 and D.4.19](https://math.jhu.edu/~eriehl/elements.pdf).

The proof uses the following Mathlib APIs at
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

- [Constant simplex operators](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplexCategory/Basic.lean#L47-L56),
  [horn edges](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Horn.lean#L197-L218),
  and standard simplex [extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L82-L85),
  [Yoneda evaluation on ordinal maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L174-L180),
  [vertices and edges](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L237-L258)
  and [Yoneda evaluation on composites](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L307-L309)
  are by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou.
  Copyright (c) 2020 Kim Morrison (constant operators).
  Copyright (c) 2021 Kim Morrison (horns and standard simplices).
- [Simplicial maps constant at a vertex](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Basic.lean#L38-L67)
  are by Johan Commelin, Kim Morrison and Adam Topaz. Copyright (c) 2021 Kim Morrison.
- [Constant functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/Const.lean#L33-L40)
  are by Kim Morrison and Bhavik Mehta. Copyright (c) 2018 Kim Morrison.
- [Cartesian pairing](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L231-L243)
  is by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier.
  Copyright (c) 2019 Kim Morrison, Adam Topaz.
- [Simplicial tensor coordinates](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L54-L67)
  are by Joël Riou and Jack McKoen. Copyright (c) 2024 Joël Riou.
- [Pointwise monomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/FunctorCategory/EpiMono.lean#L28-L38)
  are by Joël Riou. Copyright (c) 2024 Joël Riou.
  [Monomorphisms of types](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Types/Basic.lean#L312-L329)
  are by Stephen Morgan, Kim Morrison, Johannes Hölzl and Dagur Asgeirsson.
  Copyright (c) 2017 Kim Morrison.
- [Relative skeletal cells](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Skeleton.lean#L205-L247)
  are by Joël Riou. Copyright (c) 2025 Joël Riou.
- [Edge inverse data and transport](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L301-L347)
  are by Joël Riou and Arnoud van der Leer. Copyright (c) 2025 Joël Riou.

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.PointwiseFirstOuterHorn

open SSet

/-- Inclusion into the tensor with a simplicial set at a chosen parameter vertex. -/
@[expose]
def atVertex (A : SSet.{u}) {P : SSet.{u}} (a : P _⦋0⦌) : A ⟶ A ⊗ P :=
  CartesianMonoidalCategory.lift (𝟙 A) (SSet.const a)

private abbrev vertices (P : SSet.{u}) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (P _⦋0⦌)

private def verticesInclusion (P : SSet.{u}) : vertices P ⟶ P where
  app d := ↾fun a ↦ P.map (d.unop.const ⦋0⦌ 0).op a
  naturality _ _ _ := by
    ext a
    change P.map _ a = P.map _ (P.map _ a)
    rw [← P.map_comp_apply]
    rfl

private theorem verticesInclusion_mono (P : SSet.{u}) : Mono (verticesInclusion P) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  refine Function.LeftInverse.injective (g := P.map (SimplexCategory.const ⦋0⦌ d.unop 0).op) ?_
  intro a
  change P.map _ (P.map _ a) = a
  rw [← P.map_comp_apply]
  change P.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a
  rw [SimplexCategory.const_eq_id, op_id, P.map_id]
  rfl

private def assembleFillers {P Q : SSet.{u}} (fillers : (P _⦋0⦌) → ((Δ[2] : SSet.{u}) ⟶ Q)) :
    ((Δ[2] : SSet.{u}) ⊗ vertices P) ⟶ Q where
  app d := ↾fun x ↦ (fillers x.2).app d x.1
  naturality _ _ φ := by
    ext x
    exact NatTrans.naturality_apply (fillers x.2) φ x.1

private theorem prismCorner_fst (n : ℕ) :
    (firstOuterTwoHornPrismHornCorner.{u} n).1 =
      SSet.yonedaEquiv (firstOuterHornInitialEdge 0) := by
  symm
  apply Subtype.ext
  change (horn 2 0).ι.app _ (SSet.yonedaEquiv (firstOuterHornInitialEdge 0)) = _
  rw [← SSet.yonedaEquiv_comp, firstOuterHornInitialEdge_ι, SSet.yonedaEquiv_map]
  simp only [firstOuterTwoHornPrismHornCorner, horn.edge_coe]
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

/-- Prescribed fillers of an outer two-horn on each parameter vertex extend together
over the entire parameter when the initial edge is invertible at each vertex. -/
theorem exists_extension_preserving_vertex_fillers {P Q : SSet.{u}} [Q.Quasicategory]
    (f : ((horn 2 0 : SSet.{u}) ⊗ P) ⟶ Q)
    (invertible : ∀ a : P _⦋0⦌, Nonempty (Edge.mk' (SSet.yonedaEquiv
      (firstOuterHornInitialEdge 0 ≫ atVertex (horn 2 0 : SSet.{u}) a ≫ f))).InvStruct)
    (fillers : (P _⦋0⦌) → ((Δ[2] : SSet.{u}) ⟶ Q))
    (compatible : ∀ a, (horn 2 0).ι ≫ fillers a = atVertex (horn 2 0 : SSet.{u}) a ≫ f) :
    ∃ g : ((Δ[2] : SSet.{u}) ⊗ P) ⟶ Q,
      ((horn 2 0).ι ▷ P) ≫ g = f ∧
        ∀ a : P _⦋0⦌, atVertex (Δ[2] : SSet.{u}) a ≫ g = fillers a := by
  let H := horn.{u} 2 0
  let T := (Δ[2] : SSet.{u})
  let K := vertices P
  let i : K ⟶ P := verticesInclusion P
  let : Mono i := verticesInclusion_mono P
  have h0 : Function.Surjective (i.app (op ⦋0⦌)) := by
    intro a
    refine ⟨a, ?_⟩
    change P.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a
    rw [SimplexCategory.const_eq_id, op_id, P.map_id]
    rfl
  let old : T ⊗ K ⟶ Q := assembleFillers fillers
  have oldAgrees : (H.ι ▷ K) ≫ old = ((H : SSet.{u}) ◁ i) ≫ f := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, a⟩
    exact ConcreteCategory.congr_hom (congr_app (compatible a) d) x
  have corners (n : ℕ) (c : SSet.relativeCellComplexOfMono.Cell i (n + 1)) :
      Nonempty (Edge.mk' ((((H : SSet.{u}) ◁ c.map) ≫ f).app (op ⦋1⦌)
        (firstOuterTwoHornPrismHornCorner.{u} n))).InvStruct := by
    let a := c.map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let κ := firstOuterTwoHornPrismHornCorner.{u} n
    have hk : c.map.app (op ⦋1⦌) κ.2 =
        P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a := by
      rw [← NatTrans.naturality_apply, firstOuterTwoHornPrismHornCorner_snd]
    have hEdge : SSet.yonedaEquiv
        (firstOuterHornInitialEdge 0 ≫ atVertex (H : SSet.{u}) a ≫ f) =
          (((H : SSet.{u}) ◁ c.map) ≫ f).app _ κ := by
      rw [SSet.yonedaEquiv_comp]
      change f.app _ (SSet.yonedaEquiv (firstOuterHornInitialEdge 0),
        P.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) = f.app _ (κ.1, c.map.app _ κ.2)
      rw [hk, prismCorner_fst n]
    obtain ⟨inv⟩ := invertible a
    exact ⟨inv.ofEq hEdge⟩
  obtain ⟨g, hgOld, hg⟩ :=
    exists_firstOuterTwoHorn_extension_of_mono_surjective_vertices i h0 f old oldAgrees corners
  refine ⟨g, hg, fun a ↦ ?_⟩
  let j : T ⟶ T ⊗ K := CartesianMonoidalCategory.lift (𝟙 T) (SSet.const a)
  have hFactor : atVertex T a = j ≫ (T ◁ i) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  rw [hFactor, Category.assoc, hgOld]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- A first outer two-horn over any simplicial parameter extends when its initial edge
is invertible at every parameter vertex. -/
theorem exists_extension {P Q : SSet.{u}} [Q.Quasicategory]
    (f : ((horn 2 0 : SSet.{u}) ⊗ P) ⟶ Q)
    (invertible : ∀ a : P _⦋0⦌, Nonempty (Edge.mk' (SSet.yonedaEquiv
      (firstOuterHornInitialEdge 0 ≫ atVertex (horn 2 0 : SSet.{u}) a ≫ f))).InvStruct) :
    ∃ g : ((Δ[2] : SSet.{u}) ⊗ P) ⟶ Q, ((horn 2 0).ι ▷ P) ≫ g = f := by
  have localFiller (a : P _⦋0⦌) :=
    exists_firstOuterHornExtension_of_invStruct 0 (atVertex (horn 2 0 : SSet.{u}) a ≫ f) (invertible a)
  choose fillers compatible using localFiller
  obtain ⟨g, hg, _⟩ := exists_extension_preserving_vertex_fillers f invertible fillers compatible
  exact ⟨g, hg⟩

end LeanFormalizations.Quasicategories.PointwiseFirstOuterHorn

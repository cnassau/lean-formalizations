module

public import LeanFormalizations.Quasicategories.CylinderMappingFiber
public import LeanFormalizations.Quasicategories.SubcomplexRangePushout
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Gluing the two triangles of the simplicial square

Every simplex of `Δ[1] ⊗ Δ[1]` is a pair of monotone maps into `[1]`.
These maps are pointwise comparable. Their pointwise sum gives a simplex
of the triangle through 10 or through 01 according to the order of the
pair. The triangles intersect along the common diagonal where the maps
are equal. This gives the geometric step in Riehl–Verity,
[*Elements of ∞-Category Theory*, Lemma 3.1.1(ii)](https://math.jhu.edu/~eriehl/elements.pdf#page=79).

The proof uses Mathlib's
[cofaces and codegeneracies](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplexCategory/Basic.lean#L233-L239)
and [standard simplex coordinates](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L64-L131),
by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright (c) 2020
and 2021 Kim Morrison). The
[simplicial tensor and endpoint inclusions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L174-L214)
are by Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou).
The [top subcomplex isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Subcomplex.lean#L114-L124)
is by Joël Riou (copyright (c) 2025 Joël Riou), and the
[pushout transport](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L458-L474)
is by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed
under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.SimplicialSquareGluing

noncomputable section

/-- The standard chain 00–10–11 in the square. -/
def triangle10 : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (stdSimplex.σ 1) (stdSimplex.σ 0)

/-- The standard chain 00–01–11 in the square. -/
def triangle01 : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (stdSimplex.σ 0) (stdSimplex.σ 1)

/-- The diagonal from 00 to 11. -/
def diagonal : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (𝟙 _) (𝟙 _)

/-- The long edge of the triangle through 10 is the diagonal. -/
@[reassoc]
theorem δ₁_triangle10 : stdSimplex.δ 1 ≫ triangle10.{u} = diagonal := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle10, diagonal, Category.assoc, lift_fst, lift_snd] <;> decide

/-- The long edge of the triangle through 01 is the diagonal. -/
@[reassoc]
theorem δ₁_triangle01 : stdSimplex.δ 1 ≫ triangle01.{u} = diagonal := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle01, diagonal, Category.assoc, lift_fst, lift_snd] <;> decide

private def vertexSum (a b : Fin 2) : Fin 3 := ⟨a.val + b.val, by omega⟩

private def coordinates (j : Fin 3) : Fin 2 × Fin 2 :=
  ((SimplexCategory.σ (1 : Fin 2)).toOrderHom j, (SimplexCategory.σ (0 : Fin 2)).toOrderHom j)

private def sumSimplex {n : ℕ} (a b : (Δ[1] : SSet.{u}) _⦋n⦌) :
    (Δ[2] : SSet.{u}) _⦋n⦌ :=
  stdSimplex.objMk
    { toFun := fun i => vertexSum (a i) (b i)
      monotone' := fun _ _ hij => Nat.add_le_add
        (stdSimplex.monotone_apply a hij) (stdSimplex.monotone_apply b hij) }

private theorem triangle10_app_apply {n : ℕ} (z : (Δ[2] : SSet.{u}) _⦋n⦌)
    (i : Fin (n + 1)) :
    ((triangle10.app _ z).1 i, (triangle10.app _ z).2 i) = coordinates (z i) := rfl

private theorem triangle01_app_apply {n : ℕ} (z : (Δ[2] : SSet.{u}) _⦋n⦌)
    (i : Fin (n + 1)) :
    ((triangle01.app _ z).1 i, (triangle01.app _ z).2 i) = (coordinates (z i)).swap := rfl

private theorem vertexSum_coordinates : ∀ j, vertexSum (coordinates j).1 (coordinates j).2 = j := by
  decide

private theorem coordinates_of_vertexSum : ∀ a b, b ≤ a → coordinates (vertexSum a b) = (a, b) := by
  decide

private theorem coordinates_ordered : ∀ j, (coordinates j).2 ≤ (coordinates j).1 := by
  decide

private theorem comparable {n : ℕ} (a b : (Δ[1] : SSet.{u}) _⦋n⦌) :
    (∀ i, a i ≤ b i) ∨ (∀ i, b i ≤ a i) := by
  by_contra! h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  rcases le_total i j with hij | hji
  · have hab : a i ≤ a j := stdSimplex.monotone_apply a hij
    omega
  · have hba : b j ≤ b i := stdSimplex.monotone_apply b hji
    omega

private theorem triangle10_sumSimplex {n : ℕ} (a b : (Δ[1] : SSet.{u}) _⦋n⦌)
    (h : ∀ i, b i ≤ a i) : triangle10.app _ (sumSimplex a b) = (a, b) := by
  have hi (i : Fin (n + 1)) :=
    (triangle10_app_apply (sumSimplex a b) i).trans (coordinates_of_vertexSum _ _ (h i))
  exact Prod.ext (stdSimplex.ext _ _ fun i => congrArg Prod.fst (hi i))
    (stdSimplex.ext _ _ fun i => congrArg Prod.snd (hi i))

private theorem triangle01_sumSimplex {n : ℕ} (a b : (Δ[1] : SSet.{u}) _⦋n⦌)
    (h : ∀ i, a i ≤ b i) : triangle01.app _ (sumSimplex b a) = (a, b) := by
  have hi (i : Fin (n + 1)) := (triangle01_app_apply (sumSimplex b a) i).trans
    (congrArg Prod.swap (coordinates_of_vertexSum _ _ (h i)))
  exact Prod.ext (stdSimplex.ext _ _ fun i => congrArg Prod.fst (hi i))
    (stdSimplex.ext _ _ fun i => congrArg Prod.snd (hi i))

private theorem range_sup : Subcomplex.range triangle10.{u} ⊔ Subcomplex.range triangle01 = ⊤ := by
  ext d x
  obtain ⟨⟨n⟩⟩ := d
  obtain ⟨a, b⟩ := x
  change ((a, b) ∈ Set.range (triangle10.app (op ⦋n⦌)) ∨
    (a, b) ∈ Set.range (triangle01.app (op ⦋n⦌))) ↔ True
  constructor
  · intro _
    trivial
  · intro _
    rcases comparable a b with h | h
    · exact Or.inr ⟨sumSimplex b a, triangle01_sumSimplex _ _ h⟩
    · exact Or.inl ⟨sumSimplex a b, triangle10_sumSimplex _ _ h⟩

private theorem range_inf :
    Subcomplex.range triangle10.{u} ⊓ Subcomplex.range triangle01 = Subcomplex.range diagonal := by
  ext d x
  obtain ⟨⟨n⟩⟩ := d
  change (x ∈ Set.range (triangle10.app (op ⦋n⦌)) ∧
    x ∈ Set.range (triangle01.app (op ⦋n⦌))) ↔ x ∈ Set.range (diagonal.app (op ⦋n⦌))
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have heq : x.1 = x.2 := stdSimplex.ext _ _ fun i =>
      le_antisymm (by rw [← hb]; exact coordinates_ordered (b i))
        (by rw [← ha]; exact coordinates_ordered (a i))
    exact ⟨x.1, Prod.ext rfl heq⟩
  · rintro ⟨z, rfl⟩
    constructor
    · rw [← δ₁_triangle10]
      exact ⟨(stdSimplex.δ 1).app _ z, rfl⟩
    · rw [← δ₁_triangle01]
      exact ⟨(stdSimplex.δ 1).app _ z, rfl⟩

private theorem triangle10_mono : Mono triangle10.{u} := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  obtain ⟨⟨n⟩⟩ := d
  apply (mono_iff_injective _).2
  intro a b h
  apply stdSimplex.ext
  intro i
  have hi := congrArg (fun p : (Δ[1] : SSet.{u}) _⦋n⦌ × (Δ[1] : SSet.{u}) _⦋n⦌ =>
    (p.1 i, p.2 i)) h
  change coordinates (a i) = coordinates (b i) at hi
  simpa only [vertexSum_coordinates] using
    congrArg (fun p : Fin 2 × Fin 2 => vertexSum p.1 p.2) hi

private theorem triangle01_mono : Mono triangle01.{u} := by
  rw [show triangle01.{u} = triangle10 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom from rfl]
  let := triangle10_mono.{u}
  infer_instance

/-- The actual simplicial tensor square is the pushout of its triangles along the diagonal. -/
theorem isPushout : IsPushout (stdSimplex.{u}.δ (1 : Fin 3)) (stdSimplex.δ (1 : Fin 3))
    triangle10 triangle01 := by
  let := triangle10_mono.{u}
  let := triangle01_mono.{u}
  have : Mono diagonal.{u} := by
    apply mono_of_mono_fac (lift_fst (𝟙 (Δ[1] : SSet.{u})) (𝟙 _))
  have : Mono (stdSimplex.δ 1 ≫ triangle10.{u}) := by rw [δ₁_triangle10]; infer_instance
  have w : CommSq (stdSimplex.δ 1) (stdSimplex.δ 1) triangle10.{u} triangle01 :=
    ⟨δ₁_triangle10.trans δ₁_triangle01.symm⟩
  have h := Subcomplex.isPushout_of_range_sup_inf w range_sup (by rw [δ₁_triangle10]; exact range_inf)
  exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Subcomplex.topIso _)
    (by simp) (by simp) (by simp) (by simp)

variable {X : SSet.{u}} (t10 t01 : (Δ[2] : SSet.{u}) ⟶ X)
  (h : stdSimplex.δ 1 ≫ t10 = stdSimplex.δ 1 ≫ t01)

/-- Glue two triangles agreeing on their long edges into the simplicial tensor square. -/
def glue : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X :=
  isPushout.desc t10 t01 h

/-- The glued square restricts to the given triangle along 00–10–11. -/
@[reassoc]
theorem triangle10_glue : triangle10 ≫ glue t10 t01 h = t10 :=
  isPushout.inl_desc _ _ _

/-- The glued square restricts to the given triangle along 00–01–11. -/
@[reassoc]
theorem triangle01_glue : triangle01 ≫ glue t10 t01 h = t01 :=
  isPushout.inr_desc _ _ _

/-- The two triangle restrictions determine the glued square uniquely. -/
theorem glue_unique (f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h10 : triangle10 ≫ f = t10) (h01 : triangle01 ≫ f = t01) :
    f = glue t10 t01 h :=
  isPushout.hom_ext (h10.trans (triangle10_glue t10 t01 h).symm)
    (h01.trans (triangle01_glue t10 t01 h).symm)

/-- The restriction to the diagonal is the common long edge. -/
@[reassoc]
theorem diagonal_glue : diagonal ≫ glue t10 t01 h = stdSimplex.δ 1 ≫ t10 := by
  rw [← δ₁_triangle10, Category.assoc, triangle10_glue]

private theorem δ₂_triangle10 : stdSimplex.δ 2 ≫ triangle10.{u} = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle10, Category.assoc, lift_fst, lift_snd, ι₀_fst, ι₀_snd] <;> decide

private theorem δ₀_triangle01 : stdSimplex.δ 0 ≫ triangle01.{u} = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle01, Category.assoc, lift_fst, lift_snd, ι₁_fst, ι₁_snd] <;> decide

private theorem δ₂_triangle01 : stdSimplex.δ 2 ≫ triangle01.{u} = leftCylinderEndpoint 0 Δ[1] := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle01, leftCylinderEndpoint, Category.assoc, lift_fst, lift_snd] <;> decide

private theorem δ₀_triangle10 : stdSimplex.δ 0 ≫ triangle10.{u} = leftCylinderEndpoint 1 Δ[1] := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [triangle10, leftCylinderEndpoint, Category.assoc, lift_fst, lift_snd] <;> decide

/-- Along 00–10 the glued square restricts to the first edge of the triangle through 10. -/
@[reassoc]
theorem horizontal0_glue : SSet.ι₀ ≫ glue t10 t01 h = stdSimplex.δ 2 ≫ t10 := by
  rw [← δ₂_triangle10, Category.assoc, triangle10_glue]

/-- Along 01–11 the glued square restricts to the last edge of the triangle through 01. -/
@[reassoc]
theorem horizontal1_glue : SSet.ι₁ ≫ glue t10 t01 h = stdSimplex.δ 0 ≫ t01 := by
  rw [← δ₀_triangle01, Category.assoc, triangle01_glue]

/-- Along 00–01 the glued square restricts to the first edge of the triangle through 01. -/
@[reassoc]
theorem vertical0_glue : leftCylinderEndpoint 0 Δ[1] ≫ glue t10 t01 h = stdSimplex.δ 2 ≫ t01 := by
  rw [← δ₂_triangle01, Category.assoc, triangle01_glue]

/-- Along 10–11 the glued square restricts to the last edge of the triangle through 10. -/
@[reassoc]
theorem vertical1_glue : leftCylinderEndpoint 1 Δ[1] ≫ glue t10 t01 h = stdSimplex.δ 0 ≫ t10 := by
  rw [← δ₀_triangle10, Category.assoc, triangle10_glue]

end

end LeanFormalizations.Quasicategories.SimplicialSquareGluing

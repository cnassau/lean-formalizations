module

public import LeanFormalizations.Quasicategories.ArrowHomotopyFull
public import LeanFormalizations.Quasicategories.HomotopyPullbackComparison

import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# The arrow homotopy-category comparison is smothering

An invertible square has invertible components, and the two components of the comparison square
are precisely the evaluations at the vertices of the standard interval. The pointwise
isomorphism criterion therefore gives conservativity. Together with surjectivity on objects
and fullness, this makes the comparison smothering.
[Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 3.1.1(iii) and Definition 3.1.2](https://math.jhu.edu/~eriehl/elements.pdf#page=79).

The proof uses the following Mathlib APIs at
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

- The standard simplex vertex equivalence is by Johan Commelin, Kim Morrison, Adam Topaz and
  Joël Riou (copyright (c) 2021 Kim Morrison).
  [Standard simplex vertices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L236-L241).
- Surjectivity of equivalences is by Leonardo de Moura and Mario Carneiro
  (copyright (c) 2015 Microsoft Corporation), and changing the domain of quantification along
  a surjection is by Johannes Hölzl and Mario Carneiro (copyright (c) 2016 Johannes Hölzl).
  [Surjectivity of equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Defs.lean#L179),
  [quantification along a surjection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Function/Basic.lean#L279-L283).
- Invertibility of the left component and its dual are by Markus Himmel
  (copyright (c) 2020 Markus Himmel).
  [Arrow isomorphism components](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L234-L238).
- The typeclass for reflection of isomorphisms is by Bhavik Mehta
  (copyright (c) 2020 Bhavik Mehta).
  [Reflection of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/ReflectsIso/Basic.lean#L32-L38).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory SSet

universe u

namespace LeanFormalizations.Quasicategories.ArrowHomotopyComparison

/-- The arrow homotopy-category comparison of a quasicategory reflects isomorphisms. -/
theorem comparison_reflectsIsomorphisms (Q : SSet.{u}) [Q.Quasicategory] :
    (comparison Q).ReflectsIsomorphisms where
  reflects f hf := by
    apply (PointwiseIsomorphisms.isIso_iff f).mpr
    refine (stdSimplex.obj₀Equiv.{u} (n := 1)).symm.surjective.forall.mpr ?_
    change ∀ i : Fin 2, IsIso ((mapHomotopyCategory (arrowEndpoint Q i)).map f)
    rw [Fin.forall_fin_two]
    constructor
    · rw [← comparison_map_left]
      exact Arrow.isIso_left ((comparison Q).map f)
    · rw [← comparison_map_right]
      exact Arrow.isIso_right ((comparison Q).map f)

/-- The arrow homotopy-category comparison of a quasicategory is smothering. -/
theorem comparison_isSmothering (Q : SSet.{u}) [Q.Quasicategory] :
    IsSmothering (comparison Q) where
  surjective := comparison_obj_surjective Q
  full := comparison_full Q
  reflectsIsomorphisms := comparison_reflectsIsomorphisms Q

end LeanFormalizations.Quasicategories.ArrowHomotopyComparison

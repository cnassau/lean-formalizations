module

import LeanFormalizations.CategoryTheory.FlatSliceComparison
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! The ordinary comparison for the actual domain adjunction of a slice,
at a nonterminal base (the two-point type). The hom bijection detects the
distinction between points in different fibers. -/

open CategoryTheory CategoryTheory.Limits
open LeanFormalizations.CategoryTheory.FlatSliceComparison

noncomputable section

private def point (b : Bool) : Over Bool := Over.mk (↾fun _ : Unit => b)
private abbrev t := Over.mkIdTerminal (X := Bool)
private abbrev a := Over.forgetAdjStar Bool

example (A : Over Bool) : IsIso ((adjunction t a).counit.app A) := by
  have hF (B : Type) : IsIso (terminalFrobenius t a B) := by
    rw [terminalFrobenius_sliceProjection]
    exact Iso.isIso_hom (Iso.refl _)
  exact counit_isIso_of_terminalFrobenius t a A

example : Over Bool ≌ Over Bool :=
  equivalenceOfTerminalFrobenius t a fun B => by
    rw [terminalFrobenius_sliceProjection]
    exact Iso.isIso_hom (Iso.refl _)

example : IsEmpty (point false ⟶ (inverse (T := Over.mk (𝟙 Bool)) a).obj (point true)) := by
  refine ⟨fun f => ?_⟩
  let g := (sliceProjectionComparisonIso (S := Bool)).inv.app (point false) ≫
    ((adjunction t a).homEquiv (point false) (point true)).symm f
  have h := ConcreteCategory.congr_hom (Over.w g) ()
  change true = false at h
  cases h

end

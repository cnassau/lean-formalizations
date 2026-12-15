module

import LeanFormalizations.CompleteSegalSpaces.BoundedWedge

/-! Regression for the combinatorial part of DTT VI.8, with a concrete growing
tower in Type 0. The aleph tower tests the cardinal calculation, not the
additional universe assumptions of the model-theoretic construction. -/

open CategoryTheory Opposite Cardinal
open scoped Simplicial

namespace LeanFormalizations.CompleteSegalSpaces.BoundedWedge.Tests

noncomputable section

private def stages (n : ℕ) : Cardinal.{0} := aleph n

private lemma growing : StrictMono stages := fun _ _ h => aleph.strictMono (Nat.cast_lt.mpr h)

private lemma infinite_stages (n : ℕ) : ℵ₀ ≤ stages n := aleph0_le_aleph _

example : #((wedge stages) _⦋0⦌) = 1 := by
  let : Unique ((wedge stages) _⦋0⦌) := ⟨⟨none⟩, degree_zero⟩
  exact mk_eq_one _

example (n : ℕ) : ∃ x y : (wedge stages).nonDegenerate (n + 1), x ≠ y := by
  have : Infinite (Copies stages n) := by
    rw [← aleph0_le_mk_iff, Copies, mk_out]
    exact infinite_stages _
  obtain ⟨i, j, h⟩ := exists_pair_ne (Copies stages n)
  exact ⟨⟨_, generator_nonDegenerate (κ := stages) n i⟩,
    ⟨_, generator_nonDegenerate (κ := stages) n j⟩,
    fun e => h (generator_injective (κ := stages) n (congrArg Subtype.val e))⟩

example (n : ℕ) (i : Copies stages n) (f : ⦋n⦌ ⟶ ⦋n + 1⦌) :
    (wedge stages).map f.op (generator (κ := stages) n i) = none := by
  rw [← summand_top, ← NatTrans.naturality_apply]
  change collapse (κ := stages) n i _ = none
  rw [collapse, dite_eq_left]
  exact (SSet.boundary_obj_eq_univ n (n + 1) (Nat.lt_succ_self n)).symm ▸ Set.mem_univ _

example (d : ℕ) : ∀ m ≤ d, #((wedge stages) _⦋m⦌) < stages (d + 1) :=
  truncation_bound growing infinite_stages d

example : ¬ ∃ d, ∀ m, #((wedge stages) _⦋m⦌) ≤ stages d :=
  no_uniform_bound growing

example : ∀ m, #((wedge (fun _ : ℕ => (ℵ₀ : Cardinal.{0}))) _⦋m⦌) ≤ ℵ₀ :=
  degree_le monotone_const (fun _ => le_rfl)

end

end LeanFormalizations.CompleteSegalSpaces.BoundedWedge.Tests

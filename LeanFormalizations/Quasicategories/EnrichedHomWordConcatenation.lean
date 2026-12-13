module

public import LeanFormalizations.Quasicategories.EnrichedHomWordReduction

/-!
# Concatenation of enriched Hom words

The word description in HTT Proposition A.3.2.4 composes by concatenation.
The actual word simplicial sets concatenate through the common old object
with its two adjacent old arrows composed in their original order.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

variable {C : SCat.{u}} (x y w p z : C) (T : SSet.{u})

/-- At each length, project from an actual word to its specified new slot. -/
@[expose] def wordOfLengthSlot : (n : ℕ) → Fin n → (wordOfLength x y w z T n ⟶ T)
  | 0, i => i.elim0
  | n + 1, i => enrichedWordSlot x y w z T n i

/-- Concatenate an actual word from `w` to `p` with one from `p` to `z`.
The recursion on the right prefix ends at the old postcomposition map. -/
@[expose] def concatEnrichedWord (n : ℕ) :
    (m : ℕ) → (z : C) →
      wordOfLength x y w p T n ⊗ wordOfLength x y p z T m ⟶ wordOfLength x y w z T (n + m)
  | 0, z => postcomposeWord x y w z p T n
  | m + 1, z =>
    let L := wordOfLength x y w p T n
    let P := wordOfLength x y p x T m
    let R := T ⊗ (y ⟶[SSet.{u}] z)
    (L ◁ (appendSlotIso x y p z T m).inv) ≫ (α_ L P R).inv ≫
      (concatEnrichedWord n m x ▷ R) ≫ (appendSlotIso x y w z T (n + m)).hom

/-- A right word of length zero acts by the actual old postcomposition. -/
theorem concatEnrichedWord_zero_right (n : ℕ) :
    concatEnrichedWord x y w p T n 0 z = postcomposeWord x y w z p T n := rfl

/-- Concatenation of two old words is the original enriched composition. -/
theorem concatEnrichedWord_zero_zero : concatEnrichedWord x y w p T 0 0 z = eComp SSet.{u} w p z :=
  rfl

/-- Concatenation with a nonempty right word appends its original final new
slot and final old arrow to the concatenation with its actual prefix. -/
theorem concatEnrichedWord_app_append (n m : ℕ) (d : SimplexCategoryᵒᵖ)
    (a : (wordOfLength x y w p T n).obj d) (b : (wordOfLength x y p x T m).obj d)
    (t : T.obj d) (old : (y ⟶[SSet.{u}] z).obj d) :
    (concatEnrichedWord x y w p T n (m + 1) z).app d
        (a, (appendSlotIso x y p z T m).hom.app d (b, t, old)) =
      (appendSlotIso x y w z T (n + m)).hom.app d
        ((concatEnrichedWord x y w p T n m x).app d (a, b), t, old) := by
  let e := appendSlotIso x y p z T m
  have eq : e.inv.app d (e.hom.app d (b, t, old)) = (b, t, old) :=
    congrArg (fun F ↦ F.app d (b, t, old)) e.hom_inv_id
  change (appendSlotIso x y w z T (n + m)).hom.app d
      ((concatEnrichedWord x y w p T n m x).app d
        (a, (e.inv.app d (e.hom.app d (b, t, old))).1), (e.inv.app d (e.hom.app d (b, t, old))).2) = _
  rw [eq]

private theorem appendSlotIso_app_surjective (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (q : (wordOfLength x y w z T (n + 1)).obj d) :
    ∃ (p : (wordOfLength x y w x T n).obj d) (t : T.obj d)
      (c : (y ⟶[SSet.{u}] z).obj d), (appendSlotIso x y w z T n).hom.app d (p, t, c) = q := by
  let e := appendSlotIso x y w z T n
  let r := e.inv.app d q
  exact ⟨r.1, r.2.1, r.2.2, congrArg (fun F ↦ F.app d q) e.inv_hom_id⟩

private theorem wordOfLengthSlot_append_castSucc_app (n : ℕ) (i : Fin n) (d : SimplexCategoryᵒᵖ)
    (q : (wordOfLength x y w x T n).obj d) (t : T.obj d) (c : (y ⟶[SSet.{u}] z).obj d) :
    (wordOfLengthSlot x y w z T (n + 1) i.castSucc).app d ((appendSlotIso x y w z T n).hom.app d (q, t, c)) =
      (wordOfLengthSlot x y w x T n i).app d q := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    exact congrArg (fun F ↦ F.app d (q, t, c)) (appendSlotIso_slot_castSucc x y w z T n i)

private theorem wordOfLengthSlot_append_last_app (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (q : (wordOfLength x y w x T n).obj d) (t : T.obj d) (c : (y ⟶[SSet.{u}] z).obj d) :
    (wordOfLengthSlot x y w z T (n + 1) (Fin.last n)).app d ((appendSlotIso x y w z T n).hom.app d (q, t, c)) = t :=
  congrArg (fun F ↦ F.app d (q, t, c)) (appendSlotIso_slot_last x y w z T n)

private theorem wordOfLengthSlot_concat_left_app (n m : ℕ) (i : Fin n) (d : SimplexCategoryᵒᵖ)
    (a : (wordOfLength x y w p T n).obj d) (b : (wordOfLength x y p z T m).obj d) :
    (wordOfLengthSlot x y w z T (n + m) (i.castAdd m)).app d
        ((concatEnrichedWord x y w p T n m z).app d (a, b)) =
      (wordOfLengthSlot x y w p T n i).app d a := by
  induction m generalizing z with
  | zero =>
    cases n with
    | zero => exact i.elim0
    | succ n => exact congrArg (fun F ↦ F.app d (a, b)) (postcomposeWord_slot x y w z p T n i)
  | succ m ih =>
    obtain ⟨q, t, c, rfl⟩ := appendSlotIso_app_surjective x y p z T m d b
    rw [concatEnrichedWord_app_append]
    have index : i.castAdd (m + 1) = (i.castAdd m).castSucc := Fin.ext rfl
    rw [index]
    exact (wordOfLengthSlot_append_castSucc_app x y w z T (n + m) (i.castAdd m) d
      ((concatEnrichedWord x y w p T n m x).app d (a, q)) t c).trans (ih x q)

private theorem wordOfLengthSlot_concat_right_app (n m : ℕ) (i : Fin m) (d : SimplexCategoryᵒᵖ)
    (a : (wordOfLength x y w p T n).obj d) (b : (wordOfLength x y p z T m).obj d) :
    (wordOfLengthSlot x y w z T (n + m) (i.natAdd n)).app d
        ((concatEnrichedWord x y w p T n m z).app d (a, b)) =
      (wordOfLengthSlot x y p z T m i).app d b := by
  induction m generalizing z with
  | zero => exact i.elim0
  | succ m ih =>
    obtain ⟨q, t, c, rfl⟩ := appendSlotIso_app_surjective x y p z T m d b
    rw [concatEnrichedWord_app_append]
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · have index : j.castSucc.natAdd n = (j.natAdd n).castSucc := Fin.ext rfl
      rw [index]
      exact (wordOfLengthSlot_append_castSucc_app x y w z T (n + m) (j.natAdd n) d
        ((concatEnrichedWord x y w p T n m x).app d (a, q)) t c).trans
        ((ih x j q).trans (wordOfLengthSlot_append_castSucc_app x y p z T m j d q t c).symm)
    · have index : (Fin.last m).natAdd n = Fin.last (n + m) := Fin.ext rfl
      rw [index]
      exact (wordOfLengthSlot_append_last_app x y w z T (n + m) d
        ((concatEnrichedWord x y w p T n m x).app d (a, q)) t c).trans
        (wordOfLengthSlot_append_last_app x y p z T m d q t c).symm

/-- Concatenation retains the actual left new slots at the literal prefix indices. -/
theorem concatEnrichedWord_slot_left (n m : ℕ) (i : Fin n) :
    concatEnrichedWord x y w p T n m z ≫ wordOfLengthSlot x y w z T (n + m) (i.castAdd m) =
      fst _ _ ≫ wordOfLengthSlot x y w p T n i := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  exact wordOfLengthSlot_concat_left_app x y w p z T n m i d a b

/-- Concatenation retains the actual right new slots at the literal suffix indices. -/
theorem concatEnrichedWord_slot_right (n m : ℕ) (i : Fin m) :
    concatEnrichedWord x y w p T n m z ≫ wordOfLengthSlot x y w z T (n + m) (i.natAdd n) =
      snd _ _ ≫ wordOfLengthSlot x y p z T m i := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  exact wordOfLengthSlot_concat_right_app x y w p z T n m i d a b

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

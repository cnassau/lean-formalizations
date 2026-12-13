module

public import LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

/-!
# Elementary reductions of enriched Hom words

In the proof of HTT Proposition A.3.2.4, a slot in the attaching subcomplex
can be replaced by its old arrow. This composes the adjacent old arrows
and produces a word of one shorter length. The other new slots stay in order.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

variable {C : SCat.{u}} (x y w z : C) {T : SSet.{u}}

/-- A word with a specified number of new slots. At length zero its
only arrow is in the original enriched Hom. -/
@[expose] def wordOfLength (T : SSet.{u}) : ℕ → SSet.{u}
  | 0 => w ⟶[SSet.{u}] z
  | n + 1 => enrichedWord x y w z T n

/-- The canonical decomposition of a nonempty word into its prefix ending at `x`,
the last new slot, and the final old arrow from `y` to `z`. -/
@[expose] def appendSlotIso (T : SSet.{u}) : ∀ n,
    wordOfLength x y w x T n ⊗ (T ⊗ (y ⟶[SSet.{u}] z)) ≅ wordOfLength x y w z T (n + 1)
  | 0 => Iso.refl _
  | n + 1 =>
    let W := w ⟶[SSet.{u}] x
    let M := middleWord (y ⟶[SSet.{u}] x) T n
    let B := y ⟶[SSet.{u}] x
    let Z := y ⟶[SSet.{u}] z
    (α_ W (M ⊗ B) (T ⊗ Z)) ≪≫
      whiskerLeftIso W ((α_ (M ⊗ B) T Z).symm ≪≫ whiskerRightIso (α_ M B T) Z)

/-- The prefix remaining after deleting the last new slot and the final old arrow. -/
@[expose] def wordPrefix (T : SSet.{u}) (n : ℕ) :
    enrichedWord x y w z T n ⟶ wordOfLength x y w x T n :=
  (appendSlotIso x y w z T n).inv ≫ fst _ _

private def wordLastSlot (T : SSet.{u}) (n : ℕ) : enrichedWord x y w z T n ⟶ T :=
  (appendSlotIso x y w z T n).inv ≫ snd _ _ ≫ fst _ _

/-- Projection of a positive-length word to its final old arrow. -/
@[expose] def wordLastOldArrow (T : SSet.{u}) (n : ℕ) :
    enrichedWord x y w z T n ⟶ (y ⟶[SSet.{u}] z) :=
  (appendSlotIso x y w z T n).inv ≫ snd _ _ ≫ snd _ _

private theorem wordPrefix_slot (T : SSet.{u}) (n : ℕ) (i : Fin (n + 1)) :
    wordPrefix x y w z T (n + 1) ≫ enrichedWordSlot x y w x T n i =
      enrichedWordSlot x y w z T (n + 1) i.castSucc := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, ⟨p, b, t⟩, c⟩
  change (middleWordSlot _ T n i).app d p = (middleWordSlot _ T (n + 1) i.castSucc).app d (p, b, t)
  rw [middleWordSlot, Fin.lastCases_castSucc]
  rfl

private theorem wordLastSlot_eq (T : SSet.{u}) (n : ℕ) :
    wordLastSlot x y w z T n = enrichedWordSlot x y w z T n (Fin.last n) := by
  cases n with
  | zero =>
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, t, c⟩
    rfl
  | succ n =>
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, ⟨p, b, t⟩, c⟩
    change t = (middleWordSlot _ T (n + 1) (Fin.last (n + 1))).app d (p, b, t)
    rw [middleWordSlot, Fin.lastCases_last]
    rfl

/-- Appending a slot preserves the original projections on the nonempty prefix. -/
theorem appendSlotIso_slot_castSucc (T : SSet.{u}) (n : ℕ) (i : Fin (n + 1)) :
    (appendSlotIso x y w z T (n + 1)).hom ≫ enrichedWordSlot x y w z T (n + 1) i.castSucc =
      fst _ _ ≫ enrichedWordSlot x y w x T n i := by
  rw [← wordPrefix_slot]
  let e := appendSlotIso x y w z T (n + 1)
  let π := fst (wordOfLength x y w x T (n + 1)) (T ⊗ (y ⟶[SSet.{u}] z))
  let slot := enrichedWordSlot x y w x T n i
  exact (Category.assoc e.hom (e.inv ≫ π) slot).symm.trans
    (congrArg (· ≫ slot) (e.hom_inv_id_assoc π))

/-- The last projection of an appended word is its new slot. -/
theorem appendSlotIso_slot_last (T : SSet.{u}) (n : ℕ) :
    (appendSlotIso x y w z T n).hom ≫ enrichedWordSlot x y w z T n (Fin.last n) =
      snd _ _ ≫ fst _ _ := by
  rw [← wordLastSlot_eq]
  simp [wordLastSlot]

/-- Postcompose the last old arrow of a word with an old morphism. At length zero this is
the original enriched composition of the two old morphisms. -/
@[expose] def postcomposeWord (p : C) (T : SSet.{u}) : ∀ n,
    wordOfLength x y w p T n ⊗ (p ⟶[SSet.{u}] z) ⟶ wordOfLength x y w z T n
  | 0 => eComp SSet.{u} w p z
  | n + 1 =>
    let word := fst (enrichedWord x y w p T n) (p ⟶[SSet.{u}] z)
    let old := lift (word ≫ snd _ _ ≫ snd _ _) (snd _ _) ≫ eComp SSet.{u} y p z
    lift (word ≫ fst _ _) (lift (word ≫ snd _ _ ≫ fst _ _) old)

/-- Postcomposition changes the final old arrow and leaves every new slot projection unchanged. -/
theorem postcomposeWord_slot (p : C) (T : SSet.{u}) (n : ℕ) (i : Fin (n + 1)) :
    postcomposeWord x y w z p T (n + 1) ≫ enrichedWordSlot x y w z T n i =
      fst _ _ ≫ enrichedWordSlot x y w p T n i := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨a, m, c⟩, v⟩
  rfl

/-- The precise domain of an elementary reduction, obtained by restricting one actual
new-arrow slot to the attaching subcomplex. -/
@[expose] def restrictedWord (S : T.Subcomplex) (n : ℕ) (i : Fin (n + 1)) :
    (enrichedWord x y w z T n).Subcomplex := S.preimage (enrichedWordSlot x y w z T n i)

/-- The specified restricted slot, with values in the attaching subcomplex itself. -/
@[expose] def restrictedSlotValue (S : T.Subcomplex) (n : ℕ) (i : Fin (n + 1)) :
    (restrictedWord x y w z S n i : SSet.{u}) ⟶ S :=
  SSet.Subcomplex.lift ((restrictedWord x y w z S n i).ι ≫ enrichedWordSlot x y w z T n i)
    (by rintro d _ ⟨q, rfl⟩; exact q.property)

variable {x y} {S : T.Subcomplex} (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

private def reduceLastSlot (n : ℕ) :
    (restrictedWord x y w z S n (Fin.last n) : SSet.{u}) ⟶ wordOfLength x y w z T n :=
  let inc := (restrictedWord x y w z S n (Fin.last n)).ι
  lift (inc ≫ wordPrefix x y w z T n)
    (lift (restrictedSlotValue x y w z S n (Fin.last n) ≫ h)
      (inc ≫ wordLastOldArrow x y w z T n) ≫ eComp SSet.{u} x y z) ≫ postcomposeWord x y w z x T n

/-- Projection to the prefix of a word whose restricted slot lies in that prefix. -/
@[expose] def restrictedPrefix (n : ℕ) (i : Fin (n + 1)) :
    (restrictedWord x y w z S (n + 1) i.castSucc : SSet.{u}) ⟶ restrictedWord x y w x S n i :=
  SSet.Subcomplex.lift ((restrictedWord x y w z S (n + 1) i.castSucc).ι ≫ wordPrefix x y w z T (n + 1))
    (by
      rintro d _ ⟨q, rfl⟩
      change (wordPrefix x y w z T (n + 1) ≫ enrichedWordSlot x y w x T n i).app d q.val ∈ S.obj d
      rw [wordPrefix_slot]
      exact q.property)

private def reducePrefixSlot (n : ℕ) (i : Fin (n + 1))
    (reduce : (restrictedWord x y w x S n i : SSet.{u}) ⟶ wordOfLength x y w x T n) :
    (restrictedWord x y w z S (n + 1) i.castSucc : SSet.{u}) ⟶ wordOfLength x y w z T (n + 1) :=
  let inc := (restrictedWord x y w z S (n + 1) i.castSucc).ι
  lift (restrictedPrefix (x := x) (y := y) w z (S := S) n i ≫ reduce)
    (lift (inc ≫ wordLastSlot x y w z T (n + 1)) (inc ≫ wordLastOldArrow x y w z T (n + 1))) ≫
      (appendSlotIso x y w z T n).hom

private def reduceSlotAux : ∀ (n : ℕ) (z : C) (i : Fin (n + 1)),
    (restrictedWord x y w z S n i : SSet.{u}) ⟶ wordOfLength x y w z T n
  | 0, z, i => Fin.lastCases (reduceLastSlot w z h 0) (fun j ↦ Fin.elim0 j) i
  | n + 1, z, i => Fin.lastCases (reduceLastSlot w z h (n + 1))
      (fun j ↦ reducePrefixSlot (x := x) (y := y) w z n j (reduceSlotAux n x j)) i

/-- Reduce the specified restricted slot using the attaching map. The last slot is reduced
by postcomposing the prefix with the attaching image followed by the old final arrow. A
slot in the prefix is reduced there, and the original last slot and old final arrow are appended. -/
def reduceEnrichedWordSlot (n : ℕ) (i : Fin (n + 1)) :
    (restrictedWord x y w z S n i : SSet.{u}) ⟶ wordOfLength x y w z T n :=
  reduceSlotAux w h n z i

/-- Reducing the last slot composes its attaching image with the old final arrow and
postcomposes the prefix with this composite. -/
theorem reduceEnrichedWordSlot_last (n : ℕ) :
    let inc := (restrictedWord x y w z S n (Fin.last n)).ι
    reduceEnrichedWordSlot w z h n (Fin.last n) =
      lift (inc ≫ wordPrefix x y w z T n)
        (lift (restrictedSlotValue x y w z S n (Fin.last n) ≫ h)
          (inc ≫ wordLastOldArrow x y w z T n) ≫ eComp SSet.{u} x y z) ≫ postcomposeWord x y w z x T n := by
  cases n <;> simp only [reduceEnrichedWordSlot, reduceSlotAux, Fin.lastCases_last, reduceLastSlot]

/-- Reducing an earlier slot reduces the corresponding slot of the restricted prefix,
then appends the original last new slot and the original final old arrow. -/
theorem reduceEnrichedWordSlot_castSucc (n : ℕ) (i : Fin (n + 1)) :
    let inc := (restrictedWord x y w z S (n + 1) i.castSucc).ι
    reduceEnrichedWordSlot w z h (n + 1) i.castSucc =
      lift (restrictedPrefix (x := x) (y := y) w z (S := S) n i ≫ reduceEnrichedWordSlot w x h n i)
        (lift (inc ≫ enrichedWordSlot x y w z T (n + 1) (Fin.last (n + 1)))
          (inc ≫ wordLastOldArrow x y w z T (n + 1))) ≫ (appendSlotIso x y w z T n).hom := by
  simp only [reduceEnrichedWordSlot, reduceSlotAux, Fin.lastCases_castSucc, reducePrefixSlot, wordLastSlot_eq]

private theorem reduceLastSlot_slot (n : ℕ) (j : Fin (n + 1)) :
    reduceLastSlot w z h (n + 1) ≫ enrichedWordSlot x y w z T n j =
      (restrictedWord x y w z S (n + 1) (Fin.last (n + 1))).ι ≫
        enrichedWordSlot x y w z T (n + 1) j.castSucc := by
  let inc := (restrictedWord x y w z S (n + 1) (Fin.last (n + 1))).ι
  let pre := inc ≫ wordPrefix x y w z T (n + 1)
  let old := lift (restrictedSlotValue x y w z S (n + 1) (Fin.last (n + 1)) ≫ h)
    (inc ≫ wordLastOldArrow x y w z T (n + 1)) ≫ eComp SSet.{u} x y z
  let p := lift pre old
  let slot := enrichedWordSlot x y w z T n j
  let prefixSlot := enrichedWordSlot x y w x T n j
  calc
    _ = p ≫ postcomposeWord x y w z x T (n + 1) ≫ slot := Category.assoc _ _ _
    _ = p ≫ fst _ _ ≫ prefixSlot := congrArg (p ≫ ·) (postcomposeWord_slot x y w z x T n j)
    _ = pre ≫ prefixSlot := lift_fst_assoc pre old prefixSlot
    _ = inc ≫ wordPrefix x y w z T (n + 1) ≫ prefixSlot := Category.assoc _ _ _
    _ = _ := congrArg (inc ≫ ·) (wordPrefix_slot x y w z T n j)

private theorem reducePrefixSlot_last (n : ℕ) (i : Fin (n + 1))
    (reduce : (restrictedWord x y w x S n i : SSet.{u}) ⟶ wordOfLength x y w x T n) :
    reducePrefixSlot w z n i reduce ≫ enrichedWordSlot x y w z T n (Fin.last n) =
      (restrictedWord x y w z S (n + 1) i.castSucc).ι ≫
        enrichedWordSlot x y w z T (n + 1) (Fin.last (n + 1)) := by
  let inc := (restrictedWord x y w z S (n + 1) i.castSucc).ι
  let pre := restrictedPrefix w z n i ≫ reduce
  let new := inc ≫ wordLastSlot x y w z T (n + 1)
  let old := inc ≫ wordLastOldArrow x y w z T (n + 1)
  let tail := lift new old
  let p := lift pre tail
  calc
    _ = p ≫ (appendSlotIso x y w z T n).hom ≫ enrichedWordSlot x y w z T n (Fin.last n) :=
      Category.assoc _ _ _
    _ = p ≫ snd _ _ ≫ fst _ _ := congrArg (p ≫ ·) (appendSlotIso_slot_last x y w z T n)
    _ = tail ≫ fst _ _ := lift_snd_assoc pre tail _
    _ = new := lift_fst new old
    _ = _ := congrArg (inc ≫ ·) (wordLastSlot_eq x y w z T (n + 1))

private theorem reducePrefixSlot_castSucc (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1))
    (reduce : (restrictedWord x y w x S (n + 1) i : SSet.{u}) ⟶ wordOfLength x y w x T (n + 1)) :
    reducePrefixSlot w z (n + 1) i reduce ≫ enrichedWordSlot x y w z T (n + 1) j.castSucc =
      restrictedPrefix w z (n + 1) i ≫ reduce ≫ enrichedWordSlot x y w x T n j := by
  let inc := (restrictedWord x y w z S (n + 2) i.castSucc).ι
  let pre := restrictedPrefix w z (n + 1) i ≫ reduce
  let tail := lift (inc ≫ wordLastSlot x y w z T (n + 2)) (inc ≫ wordLastOldArrow x y w z T (n + 2))
  let p := lift pre tail
  let prefixSlot := enrichedWordSlot x y w x T n j
  calc
    _ = p ≫ (appendSlotIso x y w z T (n + 1)).hom ≫ enrichedWordSlot x y w z T (n + 1) j.castSucc :=
      Category.assoc _ _ _
    _ = p ≫ fst _ _ ≫ prefixSlot := congrArg (p ≫ ·) (appendSlotIso_slot_castSucc x y w z T n j)
    _ = pre ≫ prefixSlot := lift_fst_assoc pre tail prefixSlot
    _ = _ := Category.assoc _ _ _

private theorem restrictedPrefix_ι (n : ℕ) (i : Fin (n + 1)) :
    restrictedPrefix (x := x) (y := y) w z (S := S) n i ≫ (restrictedWord x y w x S n i).ι =
      (restrictedWord x y w z S (n + 1) i.castSucc).ι ≫ wordPrefix x y w z T (n + 1) := rfl

/-- Every surviving new slot of the reduced word is the corresponding original slot,
in the order specified by skipping the removed index. -/
theorem reduceEnrichedWordSlot_slot (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    reduceEnrichedWordSlot w z h (n + 1) i ≫ enrichedWordSlot x y w z T n j =
      (restrictedWord x y w z S (n + 1) i).ι ≫ enrichedWordSlot x y w z T (n + 1) (i.succAbove j) := by
  induction n generalizing z with
  | zero =>
    obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · have hj : j = Fin.last 0 := Fin.eq_zero j
      subst j
      rw [reduceEnrichedWordSlot, reduceSlotAux, Fin.lastCases_castSucc,
        Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)]
      exact reducePrefixSlot_last w z 0 i _
    · rw [reduceEnrichedWordSlot, reduceSlotAux, Fin.lastCases_last, Fin.succAbove_last_apply]
      exact reduceLastSlot_slot w z h 0 j
  | succ n ih =>
    obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · rw [reduceEnrichedWordSlot, reduceSlotAux, Fin.lastCases_castSucc]
      obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
      · rw [Fin.castSucc_succAbove_castSucc, reducePrefixSlot_castSucc]
        change restrictedPrefix (x := x) (y := y) w z (S := S) (n + 1) i ≫
            (reduceEnrichedWordSlot w x h (n + 1) i ≫ enrichedWordSlot x y w x T n j) = _
        rw [ih, ← Category.assoc, restrictedPrefix_ι]
        exact (Category.assoc _ _ _).trans
          (congrArg ((restrictedWord x y w z S (n + 2) i.castSucc).ι ≫ ·)
            (wordPrefix_slot x y w z T (n + 1) (i.succAbove j)))
      · rw [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)]
        exact reducePrefixSlot_last w z (n + 1) i _
    · rw [reduceEnrichedWordSlot, reduceSlotAux, Fin.lastCases_last, Fin.succAbove_last_apply]
      exact reduceLastSlot_slot w z h (n + 1) j

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

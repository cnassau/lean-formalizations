module

public import LeanFormalizations.Quasicategories.EnrichedHomWordConcatenation
public import LeanFormalizations.Quasicategories.EnrichedHomWordDoubleReduction
public import LeanFormalizations.Quasicategories.EnrichedHomWordPostcomposition

/-!
# Right reductions of concatenated enriched Hom words

The word composition in HTT Proposition A.3.2.4 respects an elementary
reduction of any restricted new slot in the right word.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

variable {C : SCat.{u}} (x y w p z : C) {T : SSet.{u}}

private theorem postcomposeWord_app_append (T : SSet.{u}) (z' : C) (n : ℕ)
    (d : SimplexCategoryᵒᵖ) (q : (wordOfLength x y w x T n).obj d) (t : T.obj d)
    (b : (y ⟶[SSet.{u}] z).obj d) (f : (z ⟶[SSet.{u}] z').obj d) :
    (postcomposeWord x y w z' z T (n + 1)).app d ((appendSlotIso x y w z T n).hom.app d (q, t, b), f) =
      (appendSlotIso x y w z' T n).hom.app d (q, t, (eComp SSet.{u} y z z').app d (b, f)) := by
  cases n with
  | zero => rfl
  | succ n =>
    rcases q with ⟨a, mid, endArrow⟩
    rfl

private theorem appendWord_app_surjective (T : SSet.{u}) (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (b : (enrichedWord x y w z T n).obj d) :
    ∃ (q : (wordOfLength x y w x T n).obj d) (t : T.obj d) (c : (y ⟶[SSet.{u}] z).obj d),
      (appendSlotIso x y w z T n).hom.app d (q, t, c) = b := by
  let e := appendSlotIso x y w z T n
  let r := e.inv.app d b
  exact ⟨r.1, r.2.1, r.2.2, congrArg (fun F ↦ F.app d b) e.inv_hom_id⟩

/-- Postcomposition on the right acts on the final old arrow of concatenated words. -/
theorem concatEnrichedWord_postcompose_right_app (T : SSet.{u}) (z' : C) (n m : ℕ)
    (d : SimplexCategoryᵒᵖ) (a : (wordOfLength x y w p T n).obj d)
    (b : (wordOfLength x y p z T m).obj d) (f : (z ⟶[SSet.{u}] z').obj d) :
    (concatEnrichedWord x y w p T n m z').app d (a, (postcomposeWord x y p z' z T m).app d (b, f)) =
      (postcomposeWord x y w z' z T (n + m)).app d ((concatEnrichedWord x y w p T n m z).app d (a, b), f) := by
  cases m with
  | zero => exact (postcomposeWord_assoc_app x y w z z' T n p d a b f).symm
  | succ m =>
    obtain ⟨q, t, c, rfl⟩ := appendWord_app_surjective x y p z T m d b
    let left := (concatEnrichedWord x y w p T n (m + 1) z').app d
    let right := (postcomposeWord x y w z' z T (n + (m + 1))).app d
    let newTail := (eComp SSet.{u} y z z').app d (c, f)
    let pre := (concatEnrichedWord x y w p T n m x).app d (a, q)
    calc
      _ = left (a, (appendSlotIso x y p z' T m).hom.app d (q, t, newTail)) :=
        congrArg (fun v ↦ left (a, v)) (postcomposeWord_app_append x y p z T z' m d q t c f)
      _ = (appendSlotIso x y w z' T (n + m)).hom.app d (pre, t, newTail) :=
        concatEnrichedWord_app_append x y w p z' T n m d a q t newTail
      _ = right ((appendSlotIso x y w z T (n + m)).hom.app d (pre, t, c), f) :=
        (postcomposeWord_app_append x y w z T z' (n + m) d pre t c f).symm
      _ = _ := congrArg (fun v ↦ right (v, f))
        (concatEnrichedWord_app_append x y w p z T n m d a q t c).symm

/-- Concatenation carries the actual restricted right slot into the restricted
subcomplex of the concatenated word at its literal suffix index. -/
@[expose] def concatRestrictedRightWord (S : T.Subcomplex) (n m : ℕ) (i : Fin (m + 1)) :
    wordOfLength x y w p T n ⊗ (restrictedWord x y p z S m i : SSet.{u}) ⟶
      (restrictedWord x y w z S (n + m) (i.natAdd n) : SSet.{u}) :=
  SSet.Subcomplex.lift (((wordOfLength x y w p T n) ◁ (restrictedWord x y p z S m i).ι) ≫
      concatEnrichedWord x y w p T n (m + 1) z) (by
    rintro d _ ⟨⟨a, b⟩, rfl⟩
    change (concatEnrichedWord x y w p T n (m + 1) z ≫
      wordOfLengthSlot x y w z T (n + (m + 1)) (i.natAdd n)).app d (a, b.val) ∈ S.obj d
    rw [concatEnrichedWord_slot_right]
    exact b.property)

/-- The restricted concatenation has the original concatenation as its underlying word map. -/
theorem concatRestrictedRightWord_ι (S : T.Subcomplex) (n m : ℕ) (i : Fin (m + 1)) :
    concatRestrictedRightWord x y w p z S n m i ≫ (restrictedWord x y w z S (n + m) (i.natAdd n)).ι =
      ((wordOfLength x y w p T n) ◁ (restrictedWord x y p z S m i).ι) ≫
        concatEnrichedWord x y w p T n (m + 1) z := rfl


private theorem appendWord_slot_last_app (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (q : (wordOfLength x y w x T n).obj d) (t : T.obj d) (c : (y ⟶[SSet.{u}] z).obj d) :
    (enrichedWordSlot x y w z T n (Fin.last n)).app d ((appendSlotIso x y w z T n).hom.app d (q, t, c)) = t :=
  congrArg (fun F ↦ F.app d (q, t, c)) (appendSlotIso_slot_last x y w z T n)

private theorem appendWord_slot_earlier_app (n : ℕ) (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    (q : (enrichedWord x y w x T n).obj d) (t : T.obj d) (c : (y ⟶[SSet.{u}] z).obj d) :
    (enrichedWordSlot x y w z T (n + 1) i.castSucc).app d
        ((appendSlotIso x y w z T (n + 1)).hom.app d (q, t, c)) =
      (enrichedWordSlot x y w x T n i).app d q :=
  congrArg (fun F ↦ F.app d (q, t, c)) (appendSlotIso_slot_castSucc x y w z T n i)

variable {x y} {S : T.Subcomplex} (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

private theorem reduceAt_equalIndex (n : ℕ) (d : SimplexCategoryᵒᵖ) {i j : Fin (n + 1)} (e : i = j)
    (a : (restrictedWord x y w z S n i : SSet.{u}).obj d)
    (b : (restrictedWord x y w z S n j : SSet.{u}).obj d) (hab : a.val = b.val) :
    (reduceEnrichedWordSlot w z h n i).app d a = (reduceEnrichedWordSlot w z h n j).app d b := by
  subst j
  exact congrArg (fun q ↦ (reduceEnrichedWordSlot w z h n i).app d q) (Subtype.ext hab)

private theorem reduceConcatRight_last_app (n m : ℕ) (d : SimplexCategoryᵒᵖ)
    (a : (wordOfLength x y w p T n).obj d)
    (b : (restrictedWord x y p z S m (Fin.last m) : SSet.{u}).obj d) :
    (reduceEnrichedWordSlot w z h (n + m) ((Fin.last m).natAdd n)).app d
        ((concatRestrictedRightWord x y w p z S n m (Fin.last m)).app d (a, b)) =
      (concatEnrichedWord x y w p T n m z).app d (a, (reduceEnrichedWordSlot p z h m (Fin.last m)).app d b) := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨q, t, c, rfl⟩ := appendWord_app_surjective x y p z T m d b
  have slot_eq := appendWord_slot_last_app x y p z m d q t c
  have ht : t ∈ S.obj d := Eq.mp (congrArg (· ∈ S.obj d) slot_eq) hb
  let rb : (restrictedWord x y p z S m (Fin.last m) : SSet.{u}).obj d :=
    ⟨(appendSlotIso x y p z T m).hom.app d (q, t, c), hb⟩
  let old := (eComp SSet.{u} x y z).app d (h.app d ⟨t, ht⟩, c)
  have redRight := reduceEnrichedWordSlot_app_append_last p z h m d q t c ht rb rfl
  let pre := (concatEnrichedWord x y w p T n m x).app d (a, q)
  let joined := (appendSlotIso x y w z T (n + m)).hom.app d (pre, t, c)
  have joinedSlot := appendWord_slot_last_app x y w z (n + m) d pre t c
  let restrictedJoined : (restrictedWord x y w z S (n + m) (Fin.last (n + m)) : SSet.{u}).obj d :=
    ⟨joined, Eq.mpr (congrArg (· ∈ S.obj d) joinedSlot) ht⟩
  have joinedVal :
      ((concatRestrictedRightWord x y w p z S n m (Fin.last m)).app d (a, rb)).val = joined :=
    concatEnrichedWord_app_append x y w p z T n m d a q t c
  calc
    _ = (reduceEnrichedWordSlot w z h (n + m) (Fin.last (n + m))).app d restrictedJoined :=
      reduceAt_equalIndex w z h (n + m) d (Fin.ext rfl) _ _ joinedVal
    _ = (postcomposeWord x y w z x T (n + m)).app d (pre, old) :=
      reduceEnrichedWordSlot_app_append_last w z h (n + m) d pre t c ht restrictedJoined rfl
    _ = (concatEnrichedWord x y w p T n m z).app d (a, (postcomposeWord x y p z x T m).app d (q, old)) :=
      (concatEnrichedWord_postcompose_right_app x y w p x T z n m d a q old).symm
    _ = _ := congrArg (fun v ↦ (concatEnrichedWord x y w p T n m z).app d (a, v)) redRight.symm

private theorem reduceEnrichedWordSlot_concat_right_app (n m : ℕ) (i : Fin (m + 1))
    (d : SimplexCategoryᵒᵖ) (a : (wordOfLength x y w p T n).obj d)
    (b : (restrictedWord x y p z S m i : SSet.{u}).obj d) :
    (reduceEnrichedWordSlot w z h (n + m) (i.natAdd n)).app d
        ((concatRestrictedRightWord x y w p z S n m i).app d (a, b)) =
      (concatEnrichedWord x y w p T n m z).app d (a, (reduceEnrichedWordSlot p z h m i).app d b) := by
  induction m generalizing z with
  | zero =>
    have eq : i = Fin.last 0 := Fin.eq_zero i
    subst i
    exact reduceConcatRight_last_app w p z h n 0 d a b
  | succ m ih =>
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · obtain ⟨b, hb⟩ := b
      obtain ⟨q, t, c, rfl⟩ := appendWord_app_surjective x y p z T (m + 1) d b
      have slot_eq := appendWord_slot_earlier_app x y p z m j d q t c
      let pre : (restrictedWord x y p x S m j : SSet.{u}).obj d := ⟨q, Eq.mp (congrArg (· ∈ S.obj d) slot_eq) hb⟩
      let rb : (restrictedWord x y p z S (m + 1) j.castSucc : SSet.{u}).obj d :=
        ⟨(appendSlotIso x y p z T (m + 1)).hom.app d (q, t, c), hb⟩
      have redRight := reduceEnrichedWordSlot_app_append_castSucc p z h m j d pre t c rb rfl
      let joinedPre := (concatRestrictedRightWord x y w p x S n m j).app d (a, pre)
      let joined := (appendSlotIso x y w z T (n + m + 1)).hom.app d (joinedPre.val, t, c)
      have joinedSlot := appendWord_slot_earlier_app x y w z (n + m) (j.natAdd n) d joinedPre.val t c
      let restrictedJoined : (restrictedWord x y w z S (n + m + 1) (j.natAdd n).castSucc : SSet.{u}).obj d :=
        ⟨joined, Eq.mpr (congrArg (· ∈ S.obj d) joinedSlot) joinedPre.property⟩
      have joinedVal :
          ((concatRestrictedRightWord x y w p z S n (m + 1) j.castSucc).app d (a, rb)).val = joined :=
        concatEnrichedWord_app_append x y w p z T n (m + 1) d a q t c
      calc
        _ = (reduceEnrichedWordSlot w z h (n + m + 1) (j.natAdd n).castSucc).app d restrictedJoined :=
          reduceAt_equalIndex w z h (n + m + 1) d (Fin.ext rfl) _ _ joinedVal
        _ = (appendSlotIso x y w z T (n + m)).hom.app d
              ((reduceEnrichedWordSlot w x h (n + m) (j.natAdd n)).app d joinedPre, t, c) :=
          reduceEnrichedWordSlot_app_append_castSucc w z h (n + m) (j.natAdd n)
            d joinedPre t c restrictedJoined rfl
        _ = (appendSlotIso x y w z T (n + m)).hom.app d
              ((concatEnrichedWord x y w p T n m x).app d (a, (reduceEnrichedWordSlot p x h m j).app d pre), t, c) :=
          congrArg (fun v ↦ (appendSlotIso x y w z T (n + m)).hom.app d (v, t, c)) (ih x j pre)
        _ = (concatEnrichedWord x y w p T n (m + 1) z).app d
              (a, (appendSlotIso x y p z T m).hom.app d ((reduceEnrichedWordSlot p x h m j).app d pre, t, c)) :=
          (concatEnrichedWord_app_append x y w p z T n m d a ((reduceEnrichedWordSlot p x h m j).app d pre) t c).symm
        _ = _ := congrArg (fun v ↦ (concatEnrichedWord x y w p T n (m + 1) z).app d (a, v)) redRight.symm
    · exact reduceConcatRight_last_app w p z h n (m + 1) d a b

/-- Reducing the retained right slot after concatenation agrees with reducing
the actual right word and then concatenating with the same left word. -/
theorem reduceEnrichedWordSlot_concat_right (n m : ℕ) (i : Fin (m + 1)) :
    concatRestrictedRightWord x y w p z S n m i ≫
        reduceEnrichedWordSlot w z h (n + m) (i.natAdd n) =
      (wordOfLength x y w p T n ◁ reduceEnrichedWordSlot p z h m i) ≫
        concatEnrichedWord x y w p T n m z := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  exact reduceEnrichedWordSlot_concat_right_app w p z h n m i d a b

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

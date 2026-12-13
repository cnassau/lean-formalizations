module

public import LeanFormalizations.Quasicategories.EnrichedHomWordConcatenation
public import LeanFormalizations.Quasicategories.EnrichedHomWordDoubleReduction
public import LeanFormalizations.Quasicategories.EnrichedHomWordPostcomposition

/-!
# Left reductions of concatenated enriched Hom words

The word composition in HTT Proposition A.3.2.4 respects an elementary
reduction of any restricted new slot in the left word.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

variable {C : SCat.{u}} (x y w p z : C) {T : SSet.{u}}

/-- The index of a retained left slot, with the positive output length written
as `(n + m) + 1` for the restricted-word API. -/
@[expose] def concatLeftIndex (n m : ℕ) (i : Fin (n + 1)) : Fin (n + m + 1) :=
  (i.castAdd m).cast (Nat.succ_add n m)

private theorem concatLeftIndex_succ (n m : ℕ) (i : Fin (n + 1)) :
    concatLeftIndex n (m + 1) i = (concatLeftIndex n m i).castSucc :=
  Fin.ext rfl

private def wordLengthTransport (T : SSet.{u}) {a b : ℕ} (e : a = b) :
    wordOfLength x y w z T a ⟶ wordOfLength x y w z T b :=
  eqToHom (congrArg (wordOfLength x y w z T) e)

private theorem wordLengthTransport_slot (T : SSet.{u}) {a b : ℕ} (e : a = b) (i : Fin a) :
    wordLengthTransport x y w z T e ≫ wordOfLengthSlot x y w z T b (i.cast e) =
      wordOfLengthSlot x y w z T a i := by
  subst b
  exact Category.id_comp (wordOfLengthSlot x y w z T a i)

private theorem wordLengthTransport_append (T : SSet.{u}) {a b : ℕ} (e : a = b)
    (d : SimplexCategoryᵒᵖ) (q : (wordOfLength x y w x T a).obj d)
    (t : T.obj d) (v : (y ⟶[SSet.{u}] z).obj d) :
    (wordLengthTransport x y w z T (congrArg Nat.succ e)).app d
        ((appendSlotIso x y w z T a).hom.app d (q, t, v)) =
      (appendSlotIso x y w z T b).hom.app d ((wordLengthTransport x y w x T e).app d q, t, v) := by
  subst b
  rfl

/-- The original concatenation with a positive left length, transported to the
positive output word used for the retained restricted slot. -/
@[expose] def concatPositiveLeftWord (T : SSet.{u}) (n m : ℕ) :
    enrichedWord x y w p T n ⊗ wordOfLength x y p z T m ⟶ enrichedWord x y w z T (n + m) :=
  concatEnrichedWord x y w p T (n + 1) m z ≫
    eqToHom (congrArg (wordOfLength x y w z T) (Nat.succ_add n m))

private theorem concatPositiveLeftWord_slot (T : SSet.{u}) (n m : ℕ) (i : Fin (n + 1)) :
    concatPositiveLeftWord x y w p z T n m ≫ enrichedWordSlot x y w z T (n + m) (concatLeftIndex n m i) =
      fst _ _ ≫ enrichedWordSlot x y w p T n i := by
  change
    (concatEnrichedWord x y w p T (n + 1) m z ≫ wordLengthTransport x y w z T (Nat.succ_add n m)) ≫
      wordOfLengthSlot x y w z T (n + m + 1) ((i.castAdd m).cast (Nat.succ_add n m)) =
      fst _ _ ≫ wordOfLengthSlot x y w p T (n + 1) i
  rw [Category.assoc, wordLengthTransport_slot]
  exact concatEnrichedWord_slot_left x y w p z T (n + 1) m i

private theorem concatPositiveLeftWord_app_append (T : SSet.{u}) (n m : ℕ)
    (d : SimplexCategoryᵒᵖ) (a : (enrichedWord x y w p T n).obj d)
    (b : (wordOfLength x y p x T m).obj d) (t : T.obj d) (c : (y ⟶[SSet.{u}] z).obj d) :
    (concatPositiveLeftWord x y w p z T n (m + 1)).app d
        (a, (appendSlotIso x y p z T m).hom.app d (b, t, c)) =
      (appendSlotIso x y w z T (n + m + 1)).hom.app d
        ((concatPositiveLeftWord x y w p x T n m).app d (a, b), t, c) := by
  change (wordLengthTransport x y w z T (Nat.succ_add n (m + 1))).app d
    ((concatEnrichedWord x y w p T (n + 1) (m + 1) z).app d
      (a, (appendSlotIso x y p z T m).hom.app d (b, t, c))) = _
  exact (congrArg (fun q ↦ (wordLengthTransport x y w z T (Nat.succ_add n (m + 1))).app d q)
    (concatEnrichedWord_app_append x y w p z T (n + 1) m d a b t c)).trans
      (wordLengthTransport_append x y w z T (Nat.succ_add n m) d
        ((concatEnrichedWord x y w p T (n + 1) m x).app d (a, b)) t c)

/-- Concatenation carries an actual restricted left slot into the restricted
subcomplex of the concatenated word at its retained index. -/
@[expose] def concatRestrictedLeftWord (S : T.Subcomplex) (n m : ℕ) (i : Fin (n + 1)) :
    (restrictedWord x y w p S n i : SSet.{u}) ⊗ wordOfLength x y p z T m ⟶
      (restrictedWord x y w z S (n + m) (concatLeftIndex n m i) : SSet.{u}) :=
  SSet.Subcomplex.lift (((restrictedWord x y w p S n i).ι ▷ _) ≫ concatPositiveLeftWord x y w p z T n m)
    (by
      rintro d _ ⟨⟨a, b⟩, rfl⟩
      change (concatPositiveLeftWord x y w p z T n m ≫
        enrichedWordSlot x y w z T (n + m) (concatLeftIndex n m i)).app d (a.val, b) ∈ S.obj d
      rw [concatPositiveLeftWord_slot]
      exact a.property)

/-- The restricted concatenation has the original concatenation as its underlying word map. -/
theorem concatRestrictedLeftWord_ι (S : T.Subcomplex) (n m : ℕ) (i : Fin (n + 1)) :
    concatRestrictedLeftWord x y w p z S n m i ≫ (restrictedWord x y w z S (n + m) (concatLeftIndex n m i)).ι =
      ((restrictedWord x y w p S n i).ι ▷ _) ≫ concatPositiveLeftWord x y w p z T n m := rfl


variable {x y} {S : T.Subcomplex} (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

private theorem reduceEnrichedWordSlot_concat_left_app (n m : ℕ) (i : Fin (n + 1))
    (d : SimplexCategoryᵒᵖ) (a : (restrictedWord x y w p S n i : SSet.{u}).obj d)
    (b : (wordOfLength x y p z T m).obj d) :
    (reduceEnrichedWordSlot w z h (n + m) (concatLeftIndex n m i)).app d
        ((concatRestrictedLeftWord x y w p z S n m i).app d (a, b)) =
      (concatEnrichedWord x y w p T n m z).app d ((reduceEnrichedWordSlot w p h n i).app d a, b) := by
  induction m generalizing z with
  | zero =>
    exact congrArg (fun F ↦ F.app d (a, b)) (reduceEnrichedWordSlot_postcompose w p z h n i)
  | succ m ih =>
    let e := appendSlotIso x y p z T m
    let r := e.inv.app d b
    obtain ⟨q, t, c, rfl⟩ : ∃ (q : (wordOfLength x y p x T m).obj d)
        (t : T.obj d) (c : (y ⟶[SSet.{u}] z).obj d), e.hom.app d (q, t, c) = b :=
      ⟨r.1, r.2.1, r.2.2, congrArg (fun F ↦ F.app d b) e.inv_hom_id⟩
    let pre := (concatRestrictedLeftWord x y w p x S n m i).app d (a, q)
    let joined := (concatPositiveLeftWord x y w p z T n (m + 1)).app d (a, e.hom.app d (q, t, c))
    have hj : joined = (appendSlotIso x y w z T (n + m + 1)).hom.app d (pre.val, t, c) :=
      concatPositiveLeftWord_app_append x y w p z T n m d a.val q t c
    have reduceJoin (j : Fin (n + m + 2)) (hj' : j = (concatLeftIndex n m i).castSucc)
        (out : (restrictedWord x y w z S (n + m + 1) j : SSet.{u}).obj d)
        (hval : out.val = joined) :
        (reduceEnrichedWordSlot w z h (n + m + 1) j).app d out =
          (appendSlotIso x y w z T (n + m)).hom.app d
            ((reduceEnrichedWordSlot w x h (n + m) (concatLeftIndex n m i)).app d pre, t, c) := by
      subst j
      exact reduceEnrichedWordSlot_app_append_castSucc w z h (n + m) (concatLeftIndex n m i)
        d pre t c out (hval.trans hj)
    calc
      _ = (appendSlotIso x y w z T (n + m)).hom.app d
          ((reduceEnrichedWordSlot w x h (n + m) (concatLeftIndex n m i)).app d pre, t, c) :=
        reduceJoin (concatLeftIndex n (m + 1) i) (concatLeftIndex_succ n m i) _ rfl
      _ = (appendSlotIso x y w z T (n + m)).hom.app d
          ((concatEnrichedWord x y w p T n m x).app d ((reduceEnrichedWordSlot w p h n i).app d a, q), t, c) :=
        congrArg (fun v ↦ (appendSlotIso x y w z T (n + m)).hom.app d (v, t, c)) (ih x q)
      _ = _ := (concatEnrichedWord_app_append x y w p z T n m d
        ((reduceEnrichedWordSlot w p h n i).app d a) q t c).symm

/-- Reducing the retained left slot after concatenating agrees with reducing the
actual left word and then concatenating the shorter word. -/
theorem reduceEnrichedWordSlot_concat_left (n m : ℕ) (i : Fin (n + 1)) :
    concatRestrictedLeftWord x y w p z S n m i ≫
        reduceEnrichedWordSlot w z h (n + m) (concatLeftIndex n m i) =
      (reduceEnrichedWordSlot w p h n i ▷ wordOfLength x y p z T m) ≫
        concatEnrichedWord x y w p T n m z := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  exact reduceEnrichedWordSlot_concat_left_app w p z h n m i d a b

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

module

public import LeanFormalizations.Quasicategories.EnrichedHomWordPostcomposition

/-!
# Two restricted-slot reductions of an enriched Hom word

The word relation in HTT Proposition A.3.2.4 replaces one new arrow in the
attaching subcomplex at a time. On the actual subcomplex restricting two
distinct slots, the two replacements commute.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

variable {C : SCat.{u}} (x y w z : C) {T : SSet.{u}} (S : T.Subcomplex)

/-- The actual word subcomplex imposing both specified slot conditions. -/
@[expose] def twoRestrictedSlots (n : ℕ) (i j : Fin (n + 2)) :
    (enrichedWord x y w z T (n + 1)).Subcomplex :=
  restrictedWord x y w z S (n + 1) i ⊓ restrictedWord x y w z S (n + 1) j

variable {x y S} (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

/-- Reducing one slot lands in the actual subcomplex restricting the reindexed surviving slot. -/
@[expose] def reduceIntoRestrictedSlot (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1))
    (D : (enrichedWord x y w z T (n + 1)).Subcomplex)
    (hi : D ≤ restrictedWord x y w z S (n + 1) i)
    (hj : D ≤ restrictedWord x y w z S (n + 1) (i.succAbove j)) :
    (D : SSet.{u}) ⟶ (restrictedWord x y w z S n j : SSet.{u}) :=
  SSet.Subcomplex.lift (SSet.Subcomplex.homOfLE hi ≫ reduceEnrichedWordSlot w z h (n + 1) i) (by
    rintro d _ ⟨p, rfl⟩
    let r := (SSet.Subcomplex.homOfLE hi).app d p
    have q : (enrichedWordSlot x y w z T n j).app d ((reduceEnrichedWordSlot w z h (n + 1) i).app d r) =
        (enrichedWordSlot x y w z T (n + 1) (i.succAbove j)).app d p.val :=
      congrArg (fun G ↦ G.app d r) (reduceEnrichedWordSlot_slot w z h n i j)
    have hp : (enrichedWordSlot x y w z T (n + 1) (i.succAbove j)).app d p.val ∈ S.obj d :=
      hj _ p.property
    change (enrichedWordSlot x y w z T n j).app d
      ((reduceEnrichedWordSlot w z h (n + 1) i).app d r) ∈ S.obj d
    exact q.symm ▸ hp)

private abbrev slotMember (n : ℕ) (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    (p : (enrichedWord x y w z T n).obj d) : Prop :=
  p ∈ (restrictedWord x y w z S n i).obj d

private abbrev reduceAt (n : ℕ) (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    (p : (enrichedWord x y w z T n).obj d) (hp : slotMember w z (S := S) n i d p) :
    (wordOfLength x y w z T n).obj d :=
  (reduceEnrichedWordSlot w z h n i).app d ⟨p, hp⟩

private theorem reduced_slotMember (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1))
    (d : SimplexCategoryᵒᵖ) (p : (enrichedWord x y w z T (n + 1)).obj d)
    (hi : slotMember w z (S := S) (n + 1) i d p)
    (hj : slotMember w z (S := S) (n + 1) (i.succAbove j) d p) :
    slotMember w z (S := S) n j d (reduceAt w z h (n + 1) i d p hi) := by
  have q : (enrichedWordSlot x y w z T n j).app d (reduceAt w z h (n + 1) i d p hi) =
      (enrichedWordSlot x y w z T (n + 1) (i.succAbove j)).app d p :=
    congrArg (fun G ↦ G.app d ⟨p, hi⟩) (reduceEnrichedWordSlot_slot w z h n i j)
  change (enrichedWordSlot x y w z T n j).app d (reduceAt w z h (n + 1) i d p hi) ∈ S.obj d
  exact q.symm ▸ hj

private abbrev appendAt (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (p : (wordOfLength x y w x T n).obj d) (t : T.obj d) (b : (y ⟶[SSet.{u}] z).obj d) :
    (enrichedWord x y w z T n).obj d := (appendSlotIso x y w z T n).hom.app d (p, t, b)

private theorem appendAt_surjective (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (q : (enrichedWord x y w z T n).obj d) :
    ∃ (p : (wordOfLength x y w x T n).obj d) (t : T.obj d) (b : (y ⟶[SSet.{u}] z).obj d),
      appendAt w z (x := x) (y := y) n d p t b = q := by
  let e := appendSlotIso x y w z T n
  rcases hp : (e.inv.app d q :
    (wordOfLength x y w x T n).obj d × T.obj d × (y ⟶[SSet.{u}] z).obj d) with ⟨p, t, b⟩
  have hq : e.hom.app d (e.inv.app d q) = q := congrArg (fun G ↦ G.app d q) e.inv_hom_id
  exact ⟨p, t, b, (congrArg (fun v ↦ e.hom.app d v) hp).symm.trans hq⟩

private theorem appendAt_earlier_mem (n : ℕ) (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    (p : (wordOfLength x y w x T (n + 1)).obj d) (t : T.obj d) (b : (y ⟶[SSet.{u}] z).obj d) :
    slotMember w z (S := S) (n + 1) i.castSucc d (appendAt w z (x := x) (y := y) (n + 1) d p t b) ↔
      slotMember w x (S := S) n i d p := by
  have q := congrArg (fun G ↦ G.app d (p, t, b)) (appendSlotIso_slot_castSucc x y w z T n i)
  exact Iff.of_eq (congrArg (· ∈ S.obj d) q)

private theorem appendAt_last_mem (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (p : (wordOfLength x y w x T n).obj d) (t : T.obj d) (b : (y ⟶[SSet.{u}] z).obj d) :
    slotMember w z (S := S) n (Fin.last n) d (appendAt w z (x := x) (y := y) n d p t b) ↔
      t ∈ S.obj d := by
  have q := congrArg (fun G ↦ G.app d (p, t, b)) (appendSlotIso_slot_last x y w z T n)
  exact Iff.of_eq (congrArg (· ∈ S.obj d) q)

private theorem split_appendAt (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (p : (wordOfLength x y w x T n).obj d) (t : T.obj d) (b : (y ⟶[SSet.{u}] z).obj d) :
    (appendSlotIso x y w z T n).inv.app d (appendAt w z (x := x) (y := y) n d p t b) = (p, t, b) :=
  congrArg (fun G ↦ G.app d (p, t, b)) (appendSlotIso x y w z T n).hom_inv_id

private theorem reduceAt_append_earlier (n : ℕ) (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    (p : (wordOfLength x y w x T (n + 1)).obj d) (t : T.obj d) (b : (y ⟶[SSet.{u}] z).obj d)
    (hp : slotMember w x (S := S) n i d p) :
    reduceAt w z h (n + 1) i.castSucc d (appendAt w z (x := x) (y := y) (n + 1) d p t b)
        ((appendAt_earlier_mem w z (S := S) n i d p t b).2 hp) =
      appendAt w z (x := x) (y := y) n d (reduceAt w x h n i d p hp) t b := by
  let raw := appendAt w z (x := x) (y := y) (n + 1) d p t b
  let q : (restrictedWord x y w z S (n + 1) i.castSucc : SSet.{u}).obj d :=
    ⟨raw, (appendAt_earlier_mem w z (S := S) n i d p t b).2 hp⟩
  have split := split_appendAt w z (x := x) (y := y) (n + 1) d p t b
  have hpre : (restrictedPrefix w z (x := x) (y := y) (S := S) n i).app d q = ⟨p, hp⟩ :=
    Subtype.ext (congrArg Prod.fst split)
  have hslot : (enrichedWordSlot x y w z T (n + 1) (Fin.last (n + 1))).app d raw = t :=
    congrArg (fun G ↦ G.app d (p, t, b)) (appendSlotIso_slot_last x y w z T (n + 1))
  have htail : (wordLastOldArrow x y w z T (n + 1)).app d raw = b :=
    congrArg (fun v ↦ v.2.2) split
  change (reduceEnrichedWordSlot w z h (n + 1) i.castSucc).app d q = _
  rw [reduceEnrichedWordSlot_castSucc]
  change appendAt w z (x := x) (y := y) n d
    ((reduceEnrichedWordSlot w x h n i).app d ((restrictedPrefix w z n i).app d q))
    ((enrichedWordSlot x y w z T (n + 1) (Fin.last (n + 1))).app d raw)
    ((wordLastOldArrow x y w z T (n + 1)).app d raw) = _
  rw [hpre, hslot, htail]

/-- Reducing within the prefix of an appended word leaves the appended slot and final
old arrow in place. The inputs are the actual restricted prefix and appended word. -/
theorem reduceEnrichedWordSlot_app_append_castSucc (n : ℕ) (i : Fin (n + 1))
    (d : SimplexCategoryᵒᵖ) (p : (restrictedWord x y w x S n i : SSet.{u}).obj d)
    (t : T.obj d) (b : (y ⟶[SSet.{u}] z).obj d)
    (q : (restrictedWord x y w z S (n + 1) i.castSucc : SSet.{u}).obj d)
    (hq : q.val = (appendSlotIso x y w z T (n + 1)).hom.app d (p.val, t, b)) :
    (reduceEnrichedWordSlot w z h (n + 1) i.castSucc).app d q =
      (appendSlotIso x y w z T n).hom.app d ((reduceEnrichedWordSlot w x h n i).app d p, t, b) := by
  have hm := (appendAt_earlier_mem w z (S := S) n i d p.val t b).2 p.property
  have eq : q = ⟨appendAt w z (x := x) (y := y) (n + 1) d p.val t b, hm⟩ :=
    Subtype.ext hq
  rw [eq]
  exact reduceAt_append_earlier w z h n i d p.val t b p.property

private theorem reduceAt_append_last (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (p : (wordOfLength x y w x T n).obj d) (t : T.obj d) (b : (y ⟶[SSet.{u}] z).obj d) (ht : t ∈ S.obj d) :
    reduceAt w z h n (Fin.last n) d (appendAt w z (x := x) (y := y) n d p t b)
        ((appendAt_last_mem w z (S := S) n d p t b).2 ht) =
      (postcomposeWord x y w z x T n).app d (p, (eComp SSet.{u} x y z).app d (h.app d ⟨t, ht⟩, b)) := by
  let raw := appendAt w z (x := x) (y := y) n d p t b
  let q : (restrictedWord x y w z S n (Fin.last n) : SSet.{u}).obj d :=
    ⟨raw, (appendAt_last_mem w z (S := S) n d p t b).2 ht⟩
  have split := split_appendAt w z (x := x) (y := y) n d p t b
  have hpre : (wordPrefix x y w z T n).app d raw = p := congrArg Prod.fst split
  have hslot : (restrictedSlotValue x y w z S n (Fin.last n)).app d q = ⟨t, ht⟩ :=
    Subtype.ext (congrArg (fun G ↦ G.app d (p, t, b)) (appendSlotIso_slot_last x y w z T n))
  have htail : (wordLastOldArrow x y w z T n).app d raw = b := congrArg (fun v ↦ v.2.2) split
  change (reduceEnrichedWordSlot w z h n (Fin.last n)).app d q = _
  rw [reduceEnrichedWordSlot_last]
  change (postcomposeWord x y w z x T n).app d
    ((wordPrefix x y w z T n).app d raw,
      (eComp SSet.{u} x y z).app d
        (h.app d ((restrictedSlotValue x y w z S n (Fin.last n)).app d q),
          (wordLastOldArrow x y w z T n).app d raw)) = _
  rw [hpre, hslot, htail]

/-- Reducing the last appended slot postcomposes its actual prefix by the attaching
image followed by the original final old arrow. -/
theorem reduceEnrichedWordSlot_app_append_last (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (p : (wordOfLength x y w x T n).obj d) (t : T.obj d) (b : (y ⟶[SSet.{u}] z).obj d)
    (ht : t ∈ S.obj d) (q : (restrictedWord x y w z S n (Fin.last n) : SSet.{u}).obj d)
    (hq : q.val = (appendSlotIso x y w z T n).hom.app d (p, t, b)) :
    (reduceEnrichedWordSlot w z h n (Fin.last n)).app d q =
      (postcomposeWord x y w z x T n).app d (p, (eComp SSet.{u} x y z).app d (h.app d ⟨t, ht⟩, b)) := by
  have hm := (appendAt_last_mem w z (S := S) n d p t b).2 ht
  have eq : q = ⟨appendAt w z (x := x) (y := y) n d p t b, hm⟩ := Subtype.ext hq
  rw [eq]
  exact reduceAt_append_last w z h n d p t b ht

private theorem reduceAt_congr (n : ℕ) (i : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    {p q : (enrichedWord x y w z T n).obj d} (eq : p = q)
    (hp : slotMember w z (S := S) n i d p) (hq : slotMember w z (S := S) n i d q) :
    reduceAt w z h n i d p hp = reduceAt w z h n i d q hq := by
  subst q
  rfl

private abbrev reduceTwiceAt (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) (d : SimplexCategoryᵒᵖ)
    (p : (enrichedWord x y w z T (n + 1)).obj d) (hi : slotMember w z (S := S) (n + 1) i d p)
    (hj : slotMember w z (S := S) (n + 1) (i.succAbove j) d p) :
    (wordOfLength x y w z T n).obj d :=
  reduceAt w z h n j d (reduceAt w z h (n + 1) i d p hi) (reduced_slotMember w z h n i j d p hi hj)

private theorem reduceTwiceAt_append_earlier (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1))
    (d : SimplexCategoryᵒᵖ) (p : (wordOfLength x y w x T (n + 2)).obj d) (t : T.obj d)
    (b : (y ⟶[SSet.{u}] z).obj d)
    (hi : slotMember w x (S := S) (n + 1) i d p)
    (hj : slotMember w x (S := S) (n + 1) (i.succAbove j) d p) :
    reduceTwiceAt w z h (n + 1) i.castSucc j.castSucc d
        (appendAt w z (x := x) (y := y) (n + 2) d p t b)
        ((appendAt_earlier_mem w z (S := S) (n + 1) i d p t b).2 hi)
        (by rw [Fin.castSucc_succAbove_castSucc]; exact (appendAt_earlier_mem w z (S := S) (n + 1)
          (i.succAbove j) d p t b).2 hj) =
      appendAt w z (x := x) (y := y) n d (reduceTwiceAt w x h n i j d p hi hj) t b := by
  let pre := reduceAt w x h (n + 1) i d p hi
  have hp : slotMember w x (S := S) n j d pre := reduced_slotMember w x h n i j d p hi hj
  have eq := reduceAt_append_earlier w z h (n + 1) i d p t b hi
  let q := appendAt w z (x := x) (y := y) (n + 1) d pre t b
  have hq : slotMember w z (S := S) (n + 1) j.castSucc d q :=
    (appendAt_earlier_mem w z (S := S) n j d pre t b).2 hp
  exact (reduceAt_congr w z h (n + 1) j.castSucc d eq _ hq).trans
    (reduceAt_append_earlier w z h n j d pre t b hp)

private theorem reduceTwiceAt_append_last (n : ℕ) (i : Fin (n + 1))
    (d : SimplexCategoryᵒᵖ) (p : (wordOfLength x y w x T (n + 1)).obj d) (t : T.obj d)
    (b : (y ⟶[SSet.{u}] z).obj d) (hi : slotMember w x (S := S) n i d p) (ht : t ∈ S.obj d) :
    reduceTwiceAt w z h n i.castSucc (Fin.last n) d (appendAt w z (x := x) (y := y) (n + 1) d p t b)
        ((appendAt_earlier_mem w z (S := S) n i d p t b).2 hi)
        (by rw [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)]; exact
          (appendAt_last_mem w z (S := S) (n + 1) d p t b).2 ht) =
      reduceTwiceAt w z h n (Fin.last (n + 1)) i d (appendAt w z (x := x) (y := y) (n + 1) d p t b)
        ((appendAt_last_mem w z (S := S) (n + 1) d p t b).2 ht)
        (by rw [Fin.succAbove_last_apply]; exact (appendAt_earlier_mem w z (S := S) n i d p t b).2 hi) := by
  let pre := reduceAt w x h n i d p hi
  let tail := (eComp SSet.{u} x y z).app d (h.app d ⟨t, ht⟩, b)
  let q := appendAt w z (x := x) (y := y) n d pre t b
  have hq : slotMember w z (S := S) n (Fin.last n) d q :=
    (appendAt_last_mem w z (S := S) n d pre t b).2 ht
  let afterLast := (postcomposeRestrictedWord x y w x z S n i).app d (⟨p, hi⟩, tail)
  have hafter : afterLast.val = (postcomposeWord x y w z x T (n + 1)).app d (p, tail) :=
    congrArg (fun G ↦ G.app d (⟨p, hi⟩, tail)) (postcomposeRestrictedWord_ι x y w x z S n i)
  have comm := congrArg (fun G ↦ G.app d (⟨p, hi⟩, tail))
    (reduceEnrichedWordSlot_postcompose w x z h n i)
  exact (reduceAt_congr w z h n (Fin.last n) d (reduceAt_append_earlier w z h n i d p t b hi) _ hq).trans
    ((reduceAt_append_last w z h n d pre t b ht).trans
      (comm.symm.trans (reduceAt_congr w z h n i d
        (hafter.trans (reduceAt_append_last w z h (n + 1) d p t b ht).symm) afterLast.property _)))

private theorem reduceTwiceAt_comm_last (n : ℕ) (i : Fin (n + 1)) (a b : Fin (n + 1))
    (ha : i.castSucc.succAbove a = Fin.last (n + 1)) (hb : (Fin.last (n + 1)).succAbove b = i.castSucc)
    (d : SimplexCategoryᵒᵖ) (q : (enrichedWord x y w z T (n + 1)).obj d)
    (hi : slotMember w z (S := S) (n + 1) i.castSucc d q)
    (hj : slotMember w z (S := S) (n + 1) (Fin.last (n + 1)) d q) :
    reduceTwiceAt w z h n i.castSucc a d q hi (ha.symm ▸ hj) =
      reduceTwiceAt w z h n (Fin.last (n + 1)) b d q hj (hb.symm ▸ hi) := by
  have ea : a = Fin.last n := Fin.succAbove_right_injective
    (ha.trans (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)).symm)
  have eb : b = i := Fin.succAbove_right_injective (hb.trans (Fin.succAbove_last_apply i).symm)
  subst a b
  obtain ⟨p, t, old, rfl⟩ := appendAt_surjective w z (x := x) (y := y) (n + 1) d q
  exact reduceTwiceAt_append_last w z h n i d p t old
    ((appendAt_earlier_mem w z (S := S) n i d p t old).1 hi)
    ((appendAt_last_mem w z (S := S) (n + 1) d p t old).1 hj)

private theorem reduceTwiceAt_comm (n : ℕ) (i j : Fin (n + 2)) (a b : Fin (n + 1))
    (hij : i < j) (ha : i.succAbove a = j) (hb : j.succAbove b = i)
    (d : SimplexCategoryᵒᵖ) (q : (enrichedWord x y w z T (n + 1)).obj d)
    (hi : slotMember w z (S := S) (n + 1) i d q) (hj : slotMember w z (S := S) (n + 1) j d q) :
    reduceTwiceAt w z h n i a d q hi (ha.symm ▸ hj) =
      reduceTwiceAt w z h n j b d q hj (hb.symm ▸ hi) := by
  induction n generalizing z with
  | zero =>
    obtain ⟨i, rfl⟩ := (Fin.eq_castSucc_or_eq_last i).resolve_right (Fin.ne_last_of_lt hij)
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
    · exact (hij.ne (congrArg Fin.castSucc ((Fin.eq_zero i).trans (Fin.eq_zero j).symm))).elim
    · exact reduceTwiceAt_comm_last w z h 0 i a b ha hb d q hi hj
  | succ n ih =>
    obtain ⟨i, rfl⟩ := (Fin.eq_castSucc_or_eq_last i).resolve_right (Fin.ne_last_of_lt hij)
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
    · have haNotLast : a ≠ Fin.last (n + 1) := by
        intro e
        subst a
        exact Fin.castSucc_ne_last j (ha.symm.trans (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)))
      have hbNotLast : b ≠ Fin.last (n + 1) := by
        intro e
        subst b
        exact Fin.castSucc_ne_last i (hb.symm.trans (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last j)))
      obtain ⟨a, rfl⟩ := (Fin.eq_castSucc_or_eq_last a).resolve_right haNotLast
      obtain ⟨b, rfl⟩ := (Fin.eq_castSucc_or_eq_last b).resolve_right hbNotLast
      have haPrefix : i.succAbove a = j :=
        Fin.castSucc_injective _ (Fin.castSucc_succAbove_castSucc.symm.trans ha)
      have hbPrefix : j.succAbove b = i :=
        Fin.castSucc_injective _ (Fin.castSucc_succAbove_castSucc.symm.trans hb)
      obtain ⟨p, t, old, rfl⟩ := appendAt_surjective w z (x := x) (y := y) (n + 2) d q
      have hiPrefix := (appendAt_earlier_mem w z (S := S) (n + 1) i d p t old).1 hi
      have hjPrefix := (appendAt_earlier_mem w z (S := S) (n + 1) j d p t old).1 hj
      exact (reduceTwiceAt_append_earlier w z h n i a d p t old hiPrefix (haPrefix.symm ▸ hjPrefix)).trans
        ((congrArg (fun v ↦ appendAt w z (x := x) (y := y) n d v t old)
          (ih x i j a b (Fin.castSucc_lt_castSucc_iff.1 hij) haPrefix hbPrefix p hiPrefix hjPrefix)).trans
          (reduceTwiceAt_append_earlier w z h n j b d p t old hjPrefix (hbPrefix.symm ▸ hiPrefix)).symm)
    · exact reduceTwiceAt_comm_last w z h (n + 1) i a b ha hb d q hi hj

/-- On the intersection restricting two original slots, reducing the earlier and then the later
slot is the same as reducing the later and then the earlier slot. The two second reductions
are taken on the actual lifted restricted domains at their new indices. -/
theorem reduceEnrichedWordSlot_comm (n : ℕ) {i j : Fin (n + 2)} (hij : i < j) :
    let afterEarlier := j.pred (Fin.ne_of_gt (Fin.lt_of_le_of_lt i.zero_le hij))
    let afterLater := i.castPred (Fin.ne_last_of_lt hij)
    let D := twoRestrictedSlots x y w z S n i j
    reduceIntoRestrictedSlot w z h n i afterEarlier D inf_le_left
        (by rw [Fin.succAbove_pred_of_lt _ _ hij]; exact inf_le_right) ≫
      reduceEnrichedWordSlot w z h n afterEarlier =
    reduceIntoRestrictedSlot w z h n j afterLater D inf_le_right
        (by rw [Fin.succAbove_castPred_of_lt _ _ hij]; exact inf_le_left) ≫
      reduceEnrichedWordSlot w z h n afterLater := by
  intro afterEarlier afterLater D
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨q, hq⟩
  exact reduceTwiceAt_comm w z h n i j afterEarlier afterLater hij
    (Fin.succAbove_pred_of_lt _ _ hij) (Fin.succAbove_castPred_of_lt _ _ hij) d q hq.1 hq.2

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

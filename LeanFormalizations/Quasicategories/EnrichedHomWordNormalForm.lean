module

public import LeanFormalizations.Quasicategories.EnrichedHomWordDoubleReduction
public import Mathlib.Logic.Relation

/-!
# Degreewise normal forms of enriched Hom words

The elementary reductions of HTT Proposition A.3.2.4 remove one new slot of
an actual enriched word. Their degreewise equivalence classes have unique
irreducible representatives, and the original enriched Hom embeds in the
quotient in each degree.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

variable {C : SCat.{u}} (x y w z : C)

/-- The actual enriched Hom words of all lengths in a fixed simplicial degree.
The fiber over zero is the old enriched Hom in that degree. -/
abbrev EnrichedWordAt (T : SSet.{u}) (d : SimplexCategoryᵒᵖ) :=
  Σ n, (wordOfLength x y w z T n).obj d

variable {x y} {T : SSet.{u}} {S : T.Subcomplex}
variable (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) (d : SimplexCategoryᵒᵖ)

/-- One elementary reduction replaces an available new slot by its attaching
image and composes its two old neighbors. -/
@[expose] def wordReduction : EnrichedWordAt x y w z T d → EnrichedWordAt x y w z T d → Prop
  | ⟨0, _⟩, _ => False
  | ⟨n + 1, p⟩, q =>
    ∃ (i : Fin (n + 1)) (hp : p ∈ (restrictedWord x y w z S n i).obj d),
      q = ⟨n, (reduceEnrichedWordSlot w z h n i).app d ⟨p, hp⟩⟩

/-- A word is irreducible when it admits no elementary reduction. -/
def wordIrreducible (p : EnrichedWordAt x y w z T d) : Prop :=
  ¬ ∃ q, wordReduction w z h d p q

/-- Each elementary reduction removes exactly one new slot. -/
theorem wordReduction_length {p q : EnrichedWordAt x y w z T d}
    (e : wordReduction w z h d p q) : q.1 + 1 = p.1 := by
  rcases p with ⟨n, p⟩
  cases n with
  | zero => exact False.elim e
  | succ n =>
    rcases e with ⟨_, _, rfl⟩
    rfl

/-- An arrow in the original enriched Hom is already irreducible. -/
theorem wordIrreducible_zero (p : (wordOfLength x y w z T 0).obj d) :
    wordIrreducible w z h d ⟨0, p⟩ := by
  rintro ⟨_, e⟩
  exact e

/-- A nonempty word is irreducible exactly when none of its actual new slots
takes a value in the attaching subcomplex. -/
theorem wordIrreducible_succ_iff (n : ℕ) (p : (enrichedWord x y w z T n).obj d) :
    wordIrreducible w z h d ⟨n + 1, p⟩ ↔
      ∀ i, (enrichedWordSlot x y w z T n i).app d p ∉ S.obj d := by
  constructor
  · intro hi i hp
    exact hi ⟨_, i, hp, rfl⟩
  · rintro hs ⟨_, i, hp, _⟩
    exact hs i hp

private theorem wordReduction_ordered_diamond (n : ℕ) {i j : Fin (n + 2)} (hij : i < j)
    (p : (enrichedWord x y w z T (n + 1)).obj d)
    (hi : p ∈ (restrictedWord x y w z S (n + 1) i).obj d)
    (hj : p ∈ (restrictedWord x y w z S (n + 1) j).obj d) :
    ∃ r : EnrichedWordAt x y w z T d,
      wordReduction w z h d ⟨n + 1, (reduceEnrichedWordSlot w z h (n + 1) i).app d ⟨p, hi⟩⟩ r ∧
      wordReduction w z h d ⟨n + 1, (reduceEnrichedWordSlot w z h (n + 1) j).app d ⟨p, hj⟩⟩ r := by
  let afterEarlier := j.pred (Fin.ne_of_gt (Fin.lt_of_le_of_lt i.zero_le hij))
  let afterLater := i.castPred (Fin.ne_last_of_lt hij)
  let D := twoRestrictedSlots x y w z S n i j
  let q : (D : SSet.{u}).obj d := ⟨p, hi, hj⟩
  let first := (reduceIntoRestrictedSlot w z h n i afterEarlier D inf_le_left (by
    rw [Fin.succAbove_pred_of_lt _ _ hij]
    exact inf_le_right)).app d q
  let second := (reduceIntoRestrictedSlot w z h n j afterLater D inf_le_right (by
    rw [Fin.succAbove_castPred_of_lt _ _ hij]
    exact inf_le_left)).app d q
  refine ⟨⟨n, (reduceEnrichedWordSlot w z h n afterEarlier).app d first⟩,
    ⟨afterEarlier, first.property, rfl⟩, afterLater, second.property, ?_⟩
  apply congrArg (Sigma.mk n)
  exact congrArg (fun F ↦ F.app d q) (reduceEnrichedWordSlot_comm w z h n hij)

/-- Two elementary reductions of the same word either have the same output
or each reduces in one further step to a common word. -/
theorem wordReduction_diamond {p q r : EnrichedWordAt x y w z T d}
    (e : wordReduction w z h d p q) (f : wordReduction w z h d p r) :
    q = r ∨ ∃ s, wordReduction w z h d q s ∧ wordReduction w z h d r s := by
  rcases p with ⟨n, p⟩
  cases n with
  | zero => exact False.elim e
  | succ n =>
    rcases e with ⟨i, hi, rfl⟩
    rcases f with ⟨j, hj, rfl⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · cases n with
      | zero => exact (hlt.ne ((Fin.eq_zero i).trans (Fin.eq_zero j).symm)).elim
      | succ n => exact Or.inr (wordReduction_ordered_diamond w z h d n hlt p hi hj)
    · exact Or.inl rfl
    · cases n with
      | zero => exact (hgt.ne ((Fin.eq_zero j).trans (Fin.eq_zero i).symm)).elim
      | succ n =>
        obtain ⟨s, hi, hj⟩ := wordReduction_ordered_diamond w z h d n hgt p hj hi
        exact Or.inr ⟨s, hj, hi⟩


open Relation

/-- Every actual word reduces to exactly one irreducible word in its degree. -/
theorem wordReduction_existsUnique_irreducible (p : EnrichedWordAt x y w z T d) :
    ∃! q, ReflTransGen (wordReduction w z h d) p q ∧ wordIrreducible w z h d q := by
  have shorter {a b : EnrichedWordAt x y w z T d} (e : wordReduction w z h d a b) :
      b.1 < a.1 := Nat.lt_of_succ_le (wordReduction_length w z h d e).le
  induction p using (measure fun p : EnrichedWordAt x y w z T d ↦ p.1).wf.induction with
  | h p ih =>
    by_cases hp : ∃ q, wordReduction w z h d p q
    · obtain ⟨a, e⟩ := hp
      obtain ⟨u, hu, uniqueA⟩ := ih a (shorter e)
      refine ⟨u, ⟨hu.1.head e, hu.2⟩, ?_⟩
      intro v hv
      obtain rfl | ⟨b, f, tail⟩ := hv.1.cases_head
      · exact (hv.2 ⟨a, e⟩).elim
      obtain rfl | ⟨c, g, k⟩ := wordReduction_diamond w z h d e f
      · exact uniqueA v ⟨tail, hv.2⟩
      obtain ⟨t, ht, _⟩ := ih c ((shorter g).trans (shorter e))
      obtain ⟨s, _, uniqueB⟩ := ih b (shorter f)
      exact (uniqueB v ⟨tail, hv.2⟩).trans
        ((uniqueB t ⟨ht.1.head k, ht.2⟩).symm.trans (uniqueA t ⟨ht.1.head g, ht.2⟩))
    · refine ⟨p, ⟨.refl, hp⟩, ?_⟩
      intro q hq
      obtain rfl | ⟨r, e, _⟩ := hq.1.cases_head
      · rfl
      · exact (hp ⟨r, e⟩).elim

/-- The unique irreducible form of a word, computed at its fixed simplex degree. -/
noncomputable def wordNormalForm (p : EnrichedWordAt x y w z T d) :
    EnrichedWordAt x y w z T d :=
  (wordReduction_existsUnique_irreducible w z h d p).exists.choose

/-- The normal form is reachable by elementary reduction and is irreducible. -/
theorem wordNormalForm_spec (p : EnrichedWordAt x y w z T d) :
    ReflTransGen (wordReduction w z h d) p (wordNormalForm w z h d p) ∧
      wordIrreducible w z h d (wordNormalForm w z h d p) :=
  (wordReduction_existsUnique_irreducible w z h d p).exists.choose_spec

/-- An irreducible word is its own normal form. -/
theorem wordNormalForm_eq_of_irreducible {p : EnrichedWordAt x y w z T d}
    (hp : wordIrreducible w z h d p) : wordNormalForm w z h d p = p :=
  (wordReduction_existsUnique_irreducible w z h d p).unique
    (wordNormalForm_spec w z h d p) ⟨.refl, hp⟩

/-- An elementary reduction leaves the normal form unchanged. -/
theorem wordNormalForm_eq_of_reduction {p q : EnrichedWordAt x y w z T d}
    (e : wordReduction w z h d p q) : wordNormalForm w z h d p = wordNormalForm w z h d q :=
  let hq := wordNormalForm_spec w z h d q
  (wordReduction_existsUnique_irreducible w z h d p).unique
    (wordNormalForm_spec w z h d p) ⟨hq.1.head e, hq.2⟩

/-- Words are equivalent under the elementary reductions precisely when their
degreewise normal forms coincide. -/
theorem wordReduction_eqvGen_iff_normalForm_eq (p q : EnrichedWordAt x y w z T d) :
    EqvGen (wordReduction w z h d) p q ↔ wordNormalForm w z h d p = wordNormalForm w z h d q := by
  constructor
  · intro e
    induction e with
    | rel _ _ e => exact wordNormalForm_eq_of_reduction w z h d e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro eq
    have left := EqvGen.reflTransGen_le_eqvGen (wordReduction w z h d) p _
      (wordNormalForm_spec w z h d p).1
    have right := EqvGen.reflTransGen_le_eqvGen (wordReduction w z h d) q _
      (wordNormalForm_spec w z h d q).1
    exact .trans _ _ _ left (eq.symm ▸ EqvGen.symm _ _ right)

/-- The quotient by the actual restricted-slot reductions in the chosen degree. -/
abbrev EnrichedWordQuotientAt := Quot (wordReduction w z h d)

/-- The old enriched Hom maps into the degreewise quotient by length-zero words. -/
@[expose] def oldHomIntoWordQuotient (p : (wordOfLength x y w z T 0).obj d) :
    EnrichedWordQuotientAt w z h d :=
  Quot.mk _ ⟨0, p⟩

/-- The actual old enriched Hom embeds in each degree of the word quotient. -/
theorem oldHomIntoWordQuotient_injective :
    Function.Injective (oldHomIntoWordQuotient w z h d) := by
  intro p q eq
  have e := (wordReduction_eqvGen_iff_normalForm_eq w z h d ⟨0, p⟩ ⟨0, q⟩).1
    (Quot.eqvGen_exact eq)
  rw [wordNormalForm_eq_of_irreducible w z h d (wordIrreducible_zero w z h d p),
    wordNormalForm_eq_of_irreducible w z h d (wordIrreducible_zero w z h d q)] at e
  exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

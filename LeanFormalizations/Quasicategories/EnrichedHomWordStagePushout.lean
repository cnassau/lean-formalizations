module

public import LeanFormalizations.Quasicategories.EnrichedHomWordQuotientFiltration
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Successor pushouts in the enriched Hom word filtration

The length filtration of HTT Proposition A.3.2.4 adjoins the next word
simplicial set along the subcomplex where a new slot is available for
reduction. This gives the actual successor pushout and transfers ordinary
anodyneness of the attaching subcomplex inclusion to each successor map.
-/

public section

open CategoryTheory CategoryTheory.Limits Relation
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

variable {C : SCat.{u}} {x y : C} (w z : C) {T : SSet.{u}} {S : T.Subcomplex}
variable (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

/-- A word of length `n + 1` represents a class in stage `n` exactly on its
actual slot boundary. -/
theorem wordSuccClass_mem_stage_iff_boundary (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (p : (enrichedWord x y w z T n).obj d) :
    (wordOfLengthToSimplicialQuotient w z h (n + 1)).app d p ∈
      (enrichedWordQuotientStage w z h n).obj d ↔
      p ∈ (enrichedWordBoundary x y w z S n).obj d := by
  let q : EnrichedWordAt x y w z T d := ⟨n + 1, p⟩
  have stage := wordClass_mem_stage_iff w z h n d q
  change (wordOfLengthToSimplicialQuotient w z h (n + 1)).app d p ∈
    (enrichedWordQuotientStage w z h n).obj d ↔ (wordNormalForm w z h d q).1 ≤ n at stage
  rw [stage, mem_enrichedWordBoundary]
  constructor
  · intro hq
    by_contra hSlots
    have terminal : wordIrreducible w z h d q :=
      (wordIrreducible_succ_iff w z h d n p).2 (fun i hi ↦ hSlots ⟨i, hi⟩)
    rw [wordNormalForm_eq_of_irreducible w z h d terminal] at hq
    exact Nat.not_succ_le_self n hq
  · rintro ⟨i, hi⟩
    let r : EnrichedWordAt x y w z T d :=
      ⟨n, (reduceEnrichedWordSlot w z h n i).app d ⟨p, hi⟩⟩
    have step : wordReduction w z h d q r := ⟨i, hi, rfl⟩
    rw [wordNormalForm_eq_of_reduction w z h d step]
    exact wordReduction_length_le_of_reflTransGen w z h (wordNormalForm_spec w z h d r).1

/-- The actual word boundary is the preimage of the preceding stage along the
canonical map from the full length-`n + 1` word simplicial set. -/
theorem preimage_enrichedWordQuotientStage :
    ∀ n, (enrichedWordQuotientStage w z h n).preimage (wordOfLengthToSimplicialQuotient w z h (n + 1)) =
      enrichedWordBoundary x y w z S n := by
  intro n
  ext d p
  exact wordSuccClass_mem_stage_iff_boundary w z h n d p

/-- The actual inclusion of a stage into its successor. -/
abbrev enrichedWordQuotientStageSucc (n : ℕ) :
    (enrichedWordQuotientStage w z h n : SSet.{u}) ⟶ enrichedWordQuotientStage w z h (n + 1) :=
  SSet.Subcomplex.homOfLE (monotone_enrichedWordQuotientStage w z h (Nat.le_succ n))

/-- The old-stage factorization of the canonical map on the actual length-`n + 1`
word boundary. -/
@[expose] def enrichedWordBoundaryToStage (n : ℕ) :
    (enrichedWordBoundary x y w z S n : SSet.{u}) ⟶ enrichedWordQuotientStage w z h n :=
  (enrichedWordQuotientStage w z h n).lift
    ((enrichedWordBoundary x y w z S n).ι ≫ wordOfLengthToSimplicialQuotient w z h (n + 1))
    (by
      rintro d _ ⟨p, rfl⟩
      exact (wordSuccClass_mem_stage_iff_boundary w z h n d p.val).2 p.property)

/-- The canonical map from the full length-`n + 1` word simplicial set into
stage `n + 1`. -/
@[expose] def enrichedWordToSuccStage (n : ℕ) :
    wordOfLength x y w z T (n + 1) ⟶ enrichedWordQuotientStage w z h (n + 1) :=
  (enrichedWordQuotientStage w z h (n + 1)).lift
    (wordOfLengthToSimplicialQuotient w z h (n + 1)) (by
      rintro d _ ⟨p, rfl⟩
      exact (mem_enrichedWordQuotientStage_iff w z h (n + 1) d _).2
        ⟨n + 1, le_rfl, p, rfl⟩)

private theorem wordStageSucc_comm (n : ℕ) :
    CommSq (enrichedWordBoundaryToStage w z h n) (enrichedWordBoundary x y w z S n).ι
      (enrichedWordQuotientStageSucc w z h n) (enrichedWordToSuccStage w z h n) := by
  constructor
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro p
  rfl

/-- The actual successor-stage square is a pullback: a new word belongs to
the previous stage precisely when that word has an available reduction. -/
theorem isPullback_enrichedWordQuotientStage_succ (n : ℕ) :
    IsPullback (enrichedWordBoundaryToStage w z h n) (enrichedWordBoundary x y w z S n).ι
      (enrichedWordQuotientStageSucc w z h n) (enrichedWordToSuccStage w z h n) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  refine (Types.isPullback_iff _ _ _ _).2
    ⟨congrArg (fun F ↦ F.app d) (wordStageSucc_comm w z h n).w, ?_, ?_⟩
  · intro p q e
    exact Subtype.ext e.2
  · intro q p e
    have eq : q.val = (wordOfLengthToSimplicialQuotient w z h (n + 1)).app d p :=
      congrArg Subtype.val e
    have hp : p ∈ (enrichedWordBoundary x y w z S n).obj d :=
      (wordSuccClass_mem_stage_iff_boundary w z h n d p).1 (eq ▸ q.property)
    exact ⟨⟨p, hp⟩, Subtype.ext eq.symm, rfl⟩

/-- Outside the actual slot boundary, distinct words stay distinct in the
successor stage because both words are already irreducible. -/
theorem injOn_enrichedWordToSuccStage_compl_boundary (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    Set.InjOn ((enrichedWordToSuccStage w z h n).app d) ((enrichedWordBoundary x y w z S n).obj d)ᶜ := by
  intro p hp q hq eq
  have irred {r : (enrichedWord x y w z T n).obj d}
      (hr : r ∉ (enrichedWordBoundary x y w z S n).obj d) :
      wordIrreducible w z h d ⟨n + 1, r⟩ :=
    (wordIrreducible_succ_iff w z h d n r).2 fun i hi ↦
      hr ((mem_enrichedWordBoundary x y w z S n d r).2 ⟨i, hi⟩)
  have e : EqvGen (wordReduction w z h d) ⟨n + 1, p⟩ ⟨n + 1, q⟩ :=
    Quot.eqvGen_exact (congrArg Subtype.val eq)
  have normal := (wordReduction_eqvGen_iff_normalForm_eq w z h d _ _).1 e
  rw [wordNormalForm_eq_of_irreducible w z h d (irred hp),
    wordNormalForm_eq_of_irreducible w z h d (irred hq)] at normal
  exact eq_of_heq (Sigma.mk.inj_iff.mp normal).2

/-- The next stage of the actual word quotient is obtained by adjoining the
length-`n + 1` word simplicial set along its actual slot boundary. -/
theorem isPushout_enrichedWordQuotientStage_succ (n : ℕ) :
    IsPushout (enrichedWordBoundaryToStage w z h n) (enrichedWordBoundary x y w z S n).ι
      (enrichedWordQuotientStageSucc w z h n) (enrichedWordToSuccStage w z h n) := by
  apply IsPushout.of_forall_isPushout_app
  intro d
  let : Mono ((enrichedWordQuotientStageSucc w z h n).app d) :=
    (NatTrans.mono_iff_mono_app _).1 (inferInstanceAs
      (Mono (SSet.Subcomplex.homOfLE (monotone_enrichedWordQuotientStage w z h (Nat.le_succ n))))) d
  refine Types.isPushout_of_isPullback_of_mono' ((isPullback_enrichedWordQuotientStage_succ w z h n).app d)
    ?_ ?_
  · rw [Set.eq_univ_iff_forall]
    intro q
    obtain ⟨k, hk, p, e⟩ := (mem_enrichedWordQuotientStage_iff w z h (n + 1) d q.val).1 q.property
    rcases lt_or_eq_of_le hk with hl | rfl
    · left
      refine ⟨⟨q.val, ?_⟩, rfl⟩
      exact (mem_enrichedWordQuotientStage_iff w z h n d q.val).2
        ⟨k, Nat.le_of_lt_succ hl, p, e⟩
    · right
      exact ⟨p, Subtype.ext e⟩
  · intro p q hp hq eq
    refine injOn_enrichedWordToSuccStage_compl_boundary w z h n d ?_ ?_ eq
    · exact fun he ↦ hp ⟨⟨p, he⟩, rfl⟩
    · exact fun he ↦ hq ⟨⟨q, he⟩, rfl⟩

/-- An ordinary anodyne attaching inclusion gives an ordinary anodyne
successor-stage inclusion by the actual pushout. -/
theorem anodyneExtensions_enrichedWordQuotientStageSucc (hS : SSet.anodyneExtensions S.ι)
    (n : ℕ) : SSet.anodyneExtensions (enrichedWordQuotientStageSucc w z h n) :=
  MorphismProperty.of_isPushout (isPushout_enrichedWordQuotientStage_succ w z h n)
    (anodyneExtensions_enrichedWordBoundary x y w z S hS n)

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

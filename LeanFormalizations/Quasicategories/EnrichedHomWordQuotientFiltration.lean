module

public import LeanFormalizations.Quasicategories.EnrichedHomWordSimplicialQuotient

/-!
# The length filtration of the enriched Hom word quotient

In the filtration in HTT Proposition A.3.2.4, the stage with bound `n` is
the subcomplex of classes represented by words with at most `n` new slots.
The least possible length of a representative is the length of its
degreewise irreducible form.
-/

public section

open CategoryTheory Relation
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

variable {C : SCat.{u}} {x y : C} (w z : C) {T : SSet.{u}} {S : T.Subcomplex}
variable (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

/-- Stage `n` is the union of the actual images of the word fibers of lengths
at most `n` in the simplicial word quotient. -/
def enrichedWordQuotientStage (n : ℕ) : (enrichedWordSimplicialQuotient w z h).Subcomplex :=
  ⨆ k : Fin (n + 1), SSet.Subcomplex.range (wordOfLengthToSimplicialQuotient w z h k.val)

/-- A class belongs to stage `n` if it has a representative of length at most
`n` in its actual simplex degree. -/
theorem mem_enrichedWordQuotientStage_iff (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (q : (enrichedWordSimplicialQuotient w z h).obj d) :
    q ∈ (enrichedWordQuotientStage w z h n).obj d ↔
      ∃ k, k ≤ n ∧ ∃ p : (wordOfLength x y w z T k).obj d,
        (wordOfLengthToSimplicialQuotient w z h k).app d p = q := by
  simp only [enrichedWordQuotientStage, Subfunctor.iSup_obj, Set.mem_iUnion,
    Subfunctor.range_obj, Set.mem_range]
  constructor
  · rintro ⟨k, p, e⟩
    exact ⟨k.val, Nat.le_of_lt_succ k.isLt, p, e⟩
  · rintro ⟨k, hk, p, e⟩
    exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, p, e⟩

/-- The word quotient filtration is increasing as simplicial subcomplexes. -/
theorem monotone_enrichedWordQuotientStage : Monotone (enrichedWordQuotientStage w z h) := by
  intro n m hnm d q hq
  obtain ⟨k, hk, p, e⟩ := (mem_enrichedWordQuotientStage_iff w z h n d q).1 hq
  exact (mem_enrichedWordQuotientStage_iff w z h m d q).2 ⟨k, hk.trans hnm, p, e⟩

/-- Every simplicial word class is in some finite-length stage. -/
theorem iSup_enrichedWordQuotientStage :
    (⨆ n, enrichedWordQuotientStage w z h n) = ⊤ := by
  apply le_antisymm le_top
  intro d q _
  refine Quot.inductionOn q ?_
  rintro ⟨k, p⟩
  let q' : (enrichedWordSimplicialQuotient w z h).obj d := Quot.mk (wordReduction w z h d) ⟨k, p⟩
  change q' ∈ (⨆ n, enrichedWordQuotientStage w z h n).obj d
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  exact ⟨k, (mem_enrichedWordQuotientStage_iff w z h k d _).2 ⟨k, le_rfl, p, rfl⟩⟩

/-- A finite sequence of elementary reductions never increases word length. -/
theorem wordReduction_length_le_of_reflTransGen {d : SimplexCategoryᵒᵖ}
    {p q : EnrichedWordAt x y w z T d} (steps : ReflTransGen (wordReduction w z h d) p q) :
    q.1 ≤ p.1 := by
  induction steps with
  | refl => exact le_rfl
  | tail _ step ih => exact (Nat.le_of_succ_le (wordReduction_length w z h d step).le).trans ih

/-- The least filtration bound containing a class is the length of its unique
irreducible representative. -/
theorem wordClass_mem_stage_iff (n : ℕ) (d : SimplexCategoryᵒᵖ)
    (p : EnrichedWordAt x y w z T d) :
    Quot.mk (wordReduction w z h d) p ∈ (enrichedWordQuotientStage w z h n).obj d ↔
      (wordNormalForm w z h d p).1 ≤ n := by
  let c : (enrichedWordSimplicialQuotient w z h).obj d := Quot.mk (wordReduction w z h d) p
  change c ∈ (enrichedWordQuotientStage w z h n).obj d ↔ _
  rw [mem_enrichedWordQuotientStage_iff]
  constructor
  · rintro ⟨k, hk, q, e⟩
    have e' : EqvGen (wordReduction w z h d) ⟨k, q⟩ p := Quot.eqvGen_exact e
    have same := (wordReduction_eqvGen_iff_normalForm_eq w z h d ⟨k, q⟩ p).1 e'
    rw [← same]
    exact (wordReduction_length_le_of_reflTransGen w z h
      (wordNormalForm_spec w z h d ⟨k, q⟩).1).trans hk
  · intro hp
    let q := wordNormalForm w z h d p
    refine ⟨q.1, hp, q.2, ?_⟩
    exact (Quot.eqvGen_sound (EqvGen.reflTransGen_le_eqvGen
      (wordReduction w z h d) p q (wordNormalForm_spec w z h d p).1)).symm

/-- Stage zero is the actual range subcomplex of the old enriched Hom map. -/
@[simp] theorem enrichedWordQuotientStage_zero :
    enrichedWordQuotientStage w z h 0 =
      SSet.Subcomplex.range (oldHomToSimplicialWordQuotient w z h) := by
  apply le_antisymm
  · refine iSup_le fun i ↦ ?_
    rw [Fin.eq_zero i]
    exact le_rfl
  · exact le_iSup (fun i : Fin 1 ↦ SSet.Subcomplex.range
      (wordOfLengthToSimplicialQuotient w z h i.val)) 0

/-- The original enriched Hom is canonically isomorphic to stage zero by the
range factorization of its monomorphism into the word quotient. -/
noncomputable def oldHomIsoWordQuotientStageZero :
    (w ⟶[SSet.{u}] z) ≅ enrichedWordQuotientStage w z h 0 :=
  letI := mono_oldHomToSimplicialWordQuotient w z h
  asIso (SSet.Subcomplex.toRange (oldHomToSimplicialWordQuotient w z h)) ≪≫
    SSet.Subcomplex.eqToIso (enrichedWordQuotientStage_zero w z h).symm

/-- The stage-zero comparison followed by the actual stage inclusion is the
original old Hom inclusion into the full word quotient. -/
theorem oldHomIsoWordQuotientStageZero_hom_ι :
    (oldHomIsoWordQuotientStageZero w z h).hom ≫ (enrichedWordQuotientStage w z h 0).ι =
      oldHomToSimplicialWordQuotient w z h := by
  simp only [oldHomIsoWordQuotientStageZero, Iso.trans_hom, Category.assoc, asIso_hom,
    SSet.Subcomplex.eqToIso_hom, SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.toRange_ι]

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

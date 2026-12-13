module

public import LeanFormalizations.Quasicategories.EnrichedHomWordNormalForm

/-!
# The simplicial quotient of enriched Hom words

For the word quotient in HTT Proposition A.3.2.4, simplex operators preserve
elementary restricted-slot reductions. The individual degreewise quotients
therefore assemble to an actual simplicial set with a monic old Hom inclusion.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

variable {C : SCat.{u}} (x y w z : C) (T : SSet.{u})

/-- A simplex operator acts on a word by the actual map in its length fiber. -/
@[expose] def enrichedWordAtMap {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e)
    (p : EnrichedWordAt x y w z T d) : EnrichedWordAt x y w z T e :=
  ⟨p.1, (wordOfLength x y w z T p.1).map f p.2⟩

variable {x y T} {S : T.Subcomplex} (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

/-- A simplex operator sends an elementary reduction to an elementary
reduction at the same slot, using the actual restricted word map. -/
theorem wordReduction_map {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e)
    {p q : EnrichedWordAt x y w z T d} (step : wordReduction w z h d p q) :
    wordReduction w z h e (enrichedWordAtMap x y w z T f p)
      (enrichedWordAtMap x y w z T f q) := by
  rcases p with ⟨n, p⟩
  cases n with
  | zero => exact False.elim step
  | succ n =>
    rcases step with ⟨i, hp, rfl⟩
    let r : (restrictedWord x y w z S n i : SSet.{u}).obj d := ⟨p, hp⟩
    let r' := (restrictedWord x y w z S n i : SSet.{u}).map f r
    refine ⟨i, r'.property, ?_⟩
    apply congrArg (Sigma.mk n)
    exact (ConcreteCategory.congr_hom ((reduceEnrichedWordSlot w z h n i).naturality f) r).symm

/-- The simplicial set whose values are the degreewise quotients by the
actual enriched Hom word reductions. -/
@[expose] def enrichedWordSimplicialQuotient : SSet.{u} where
  obj d := EnrichedWordQuotientAt w z h d
  map f := TypeCat.ofHom (Quot.map (enrichedWordAtMap x y w z T f)
    (fun _ _ step ↦ wordReduction_map w z h f step))
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro p
    refine Quot.inductionOn p ?_
    rintro ⟨n, p⟩
    change Quot.mk (wordReduction w z h d) ⟨n, (wordOfLength x y w z T n).map (𝟙 d) p⟩ =
      Quot.mk (wordReduction w z h d) ⟨n, p⟩
    rw [(wordOfLength x y w z T n).map_id]
    rfl
  map_comp {d e k} f g := by
    apply ConcreteCategory.hom_ext
    intro p
    refine Quot.inductionOn p ?_
    rintro ⟨n, p⟩
    change Quot.mk (wordReduction w z h k) ⟨n, (wordOfLength x y w z T n).map (f ≫ g) p⟩ =
      Quot.mk (wordReduction w z h k)
        ⟨n, (wordOfLength x y w z T n).map g ((wordOfLength x y w z T n).map f p)⟩
    rw [(wordOfLength x y w z T n).map_comp]
    rfl

/-- The canonical map from words of a fixed length to the simplicial quotient. -/
@[expose] def wordOfLengthToSimplicialQuotient (n : ℕ) :
    wordOfLength x y w z T n ⟶ enrichedWordSimplicialQuotient w z h where
  app d := TypeCat.ofHom (fun p ↦ Quot.mk (wordReduction w z h d) ⟨n, p⟩)
  naturality _ _ _ := rfl

/-- On an actual word representative the quotient's simplex operator is the
canonical map applied to the restricted word. -/
theorem enrichedWordSimplicialQuotient_map_word {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e)
    (n : ℕ) (p : (wordOfLength x y w z T n).obj d) :
    (enrichedWordSimplicialQuotient w z h).map f
        ((wordOfLengthToSimplicialQuotient w z h n).app d p) =
      (wordOfLengthToSimplicialQuotient w z h n).app e ((wordOfLength x y w z T n).map f p) := rfl

/-- The canonical maps identify each actual restricted word with the image of
its actual elementary reduction. -/
theorem wordOfLengthToSimplicialQuotient_reduction (n : ℕ) (i : Fin (n + 1)) :
    (restrictedWord x y w z S n i).ι ≫ wordOfLengthToSimplicialQuotient w z h (n + 1) =
      reduceEnrichedWordSlot w z h n i ≫ wordOfLengthToSimplicialQuotient w z h n := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro p
  exact Quot.sound (show wordReduction w z h d ⟨n + 1, p.val⟩
    ⟨n, (reduceEnrichedWordSlot w z h n i).app d p⟩ from ⟨i, p.property, rfl⟩)

/-- The old enriched Hom includes in the simplicial quotient by the words of
length zero. -/
abbrev oldHomToSimplicialWordQuotient :
    (w ⟶[SSet.{u}] z) ⟶ enrichedWordSimplicialQuotient w z h :=
  wordOfLengthToSimplicialQuotient w z h 0

/-- The old enriched Hom inclusion is monic, by the injective degreewise
length-zero maps into the actual quotients. -/
theorem mono_oldHomToSimplicialWordQuotient : Mono (oldHomToSimplicialWordQuotient w z h) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  exact (mono_iff_injective _).2 (oldHomIntoWordQuotient_injective w z h d)

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

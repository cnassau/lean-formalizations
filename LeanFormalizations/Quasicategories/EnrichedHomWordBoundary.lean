module

public import LeanFormalizations.Quasicategories.RightMappingComparison
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Boundaries of the Hom words of a simplicial category attachment

The finite words of positive length in the proof of HTT Proposition A.3.2.4
alternate new arrows with old morphisms. The attaching boundary consists of
words with a new slot already in the attaching subcomplex. The recursive
union-product gives the ordinary anodyne boundary inclusion at every length.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

open RightMappingComparison

/-- The middle of a word with `n + 1` new slots of type `T` and `n` intervening old arrows
of type `B`, listed in the order of composition. -/
@[expose] def middleWord (B T : SSet.{u}) : ℕ → SSet.{u}
  | 0 => T
  | n + 1 => middleWord B T n ⊗ (B ⊗ T)

/-- The simplicial projection to the specified new arrow slot of a middle word. -/
@[expose] def middleWordSlot (B T : SSet.{u}) :
    ∀ (n : ℕ) (_ : Fin (n + 1)), middleWord B T n ⟶ T
  | 0, _ => 𝟙 T
  | n + 1, i => Fin.lastCases (snd _ _ ≫ snd _ _) (fun j ↦ fst _ _ ≫ middleWordSlot B T n j) i

/-- The boundary in the middle of the word, with at least one restricted new slot. -/
@[expose] def middleWordBoundary (B : SSet.{u}) {T : SSet.{u}} (S : T.Subcomplex) :
    ∀ n, (middleWord B T n).Subcomplex
  | 0 => S
  | n + 1 => (middleWordBoundary B S n).unionProd ((⊤ : B.Subcomplex).prod S)

/-- A middle word belongs to the actual boundary exactly when one of its new slots
belongs to the attaching subcomplex. -/
theorem mem_middleWordBoundary (B : SSet.{u}) {T : SSet.{u}} (S : T.Subcomplex)
    (d : SimplexCategoryᵒᵖ) : ∀ (n : ℕ) (w : (middleWord B T n).obj d),
    w ∈ (middleWordBoundary B S n).obj d ↔
      ∃ i, (middleWordSlot B T n i).app d w ∈ S.obj d := by
  intro n
  induction n with
  | zero =>
    intro w
    constructor
    · exact fun h ↦ ⟨0, h⟩
    · rintro ⟨_, h⟩
      exact h
  | succ n ih =>
    rintro ⟨w, b, t⟩
    have step := SSet.Subcomplex.mem_unionProd_iff (middleWordBoundary B S n)
      ((⊤ : B.Subcomplex).prod S) ((w, b, t) : (middleWord B T (n + 1)).obj d)
    refine step.trans ?_
    change (b ∈ (Set.univ : Set (B.obj d)) ∧ t ∈ S.obj d) ∨
      w ∈ (middleWordBoundary B S n).obj d ↔ _
    rw [Fin.exists_fin_succ']
    simp only [Set.mem_univ, true_and, middleWordSlot, Fin.lastCases_castSucc, Fin.lastCases_last]
    exact or_comm.trans ((ih w).or Iff.rfl)

/-- Appending one intervening arrow and one new slot gives the pushout-product boundary square. -/
theorem isPushout_middleWordBoundary (B : SSet.{u}) {T : SSet.{u}} (S : T.Subcomplex) (n : ℕ) :
    let A := middleWordBoundary B S n
    let K := (⊤ : B.Subcomplex).prod S
    IsPushout (A.ι ▷ (K : SSet.{u})) ((A : SSet.{u}) ◁ K.ι)
      (SSet.Subcomplex.unionProd.ι₁ A K) (SSet.Subcomplex.unionProd.ι₂ A K) :=
  SSet.Subcomplex.unionProd.isPushout _ _

private theorem anodyneExtensions_top_prod (B : SSet.{u}) {T : SSet.{u}} (S : T.Subcomplex)
    (hS : SSet.anodyneExtensions S.ι) :
    SSet.anodyneExtensions ((⊤ : B.Subcomplex).prod S).ι := by
  have h : (⊥ : B.Subcomplex).unionProd S = (⊤ : B.Subcomplex).prod S := by
    ext d ⟨b, t⟩
    refine (SSet.Subcomplex.mem_unionProd_iff (⊥ : B.Subcomplex) S
      ((b, t) : (B ⊗ T).obj d)).trans ?_
    change t ∈ S.obj d ∨ b ∈ (∅ : Set (B.obj d)) ↔ b ∈ (Set.univ : Set (B.obj d)) ∧ t ∈ S.obj d
    simp
  rw [← h]
  exact SSet.anodyneExtensions_unionProd_ι _ _ hS

private theorem anodyneExtensions_prod_top {X : SSet.{u}} (A : X.Subcomplex) (Y : SSet.{u})
    (hA : SSet.anodyneExtensions A.ι) :
    SSet.anodyneExtensions (A.prod (⊤ : Y.Subcomplex)).ι := by
  have h : A.unionProd (⊥ : Y.Subcomplex) = A.prod (⊤ : Y.Subcomplex) := by
    ext d ⟨x, y⟩
    refine (SSet.Subcomplex.mem_unionProd_iff A (⊥ : Y.Subcomplex)
      ((x, y) : (X ⊗ Y).obj d)).trans ?_
    change y ∈ (∅ : Set (Y.obj d)) ∨ x ∈ A.obj d ↔ x ∈ A.obj d ∧ y ∈ (Set.univ : Set (Y.obj d))
    simp
  rw [← h]
  exact SSet.anodyneExtensions_unionProd_ι' _ _ hA

variable {C : SCat.{u}}

/-- The actual word simplicial set `M^(n+1)(w,z)`, with first old arrow `w ⟶ x`,
last old arrow `y ⟶ z`, and `C(y,x)` between successive new slots. -/
abbrev enrichedWord (x y w z : C) (T : SSet.{u}) (n : ℕ) : SSet.{u} :=
  (w ⟶[SSet.{u}] x) ⊗ (middleWord (y ⟶[SSet.{u}] x) T n ⊗ (y ⟶[SSet.{u}] z))

/-- The projection of an enriched Hom word to the actual new arrow in the specified slot. -/
@[expose]
def enrichedWordSlot (x y w z : C) (T : SSet.{u}) (n : ℕ) (i : Fin (n + 1)) :
    enrichedWord x y w z T n ⟶ T :=
  snd _ _ ≫ fst _ _ ≫ middleWordSlot (y ⟶[SSet.{u}] x) T n i

/-- The subcomplex `N^(n+1)(w,z)` imposing the middle word boundary and leaving the two
outer old arrows arbitrary. -/
def enrichedWordBoundary (x y w z : C) {T : SSet.{u}} (S : T.Subcomplex) (n : ℕ) :
    (enrichedWord x y w z T n).Subcomplex :=
  (⊤ : (w ⟶[SSet.{u}] x).Subcomplex).prod
    ((middleWordBoundary (y ⟶[SSet.{u}] x) S n).prod (⊤ : (y ⟶[SSet.{u}] z).Subcomplex))

/-- The original degreewise boundary condition on an enriched word is membership of at least
one actual new slot in the attaching subcomplex. -/
theorem mem_enrichedWordBoundary (x y w z : C) {T : SSet.{u}} (S : T.Subcomplex)
    (n : ℕ) (d : SimplexCategoryᵒᵖ) (p : (enrichedWord x y w z T n).obj d) :
    p ∈ (enrichedWordBoundary x y w z S n).obj d ↔
      ∃ i, (enrichedWordSlot x y w z T n i).app d p ∈ S.obj d := by
  rcases p with ⟨a, p, b⟩
  change (a ∈ (Set.univ : Set _) ∧ p ∈ (middleWordBoundary _ S n).obj d ∧ b ∈ (Set.univ : Set _)) ↔
    ∃ i, (middleWordSlot _ T n i).app d p ∈ S.obj d
  simpa only [Set.mem_univ, true_and, and_true] using mem_middleWordBoundary _ S d n p

/-- Every positive-length word boundary is ordinary anodyne when the attaching subcomplex
inclusion is ordinary anodyne. The old Hom factors and the two marks are arbitrary. -/
theorem anodyneExtensions_enrichedWordBoundary (x y w z : C) {T : SSet.{u}} (S : T.Subcomplex)
    (hS : SSet.anodyneExtensions S.ι) (n : ℕ) :
    SSet.anodyneExtensions (enrichedWordBoundary x y w z S n).ι := by
  have mid : SSet.anodyneExtensions (middleWordBoundary (y ⟶[SSet.{u}] x) S n).ι := by
    cases n with
    | zero => exact hS
    | succ n =>
      exact SSet.anodyneExtensions_unionProd_ι _ _ (anodyneExtensions_top_prod _ S hS)
  exact anodyneExtensions_top_prod _ _ (anodyneExtensions_prod_top _ _ mid)

/-- The boundary theorem applied to the actual range of a monomorphic anodyne attaching map. -/
theorem anodyneExtensions_enrichedWordBoundary_range (x y w z : C) {S T : SSet.{u}} (f : S ⟶ T)
    [Mono f] (hf : SSet.anodyneExtensions f) (n : ℕ) :
    SSet.anodyneExtensions (enrichedWordBoundary x y w z (SSet.Subcomplex.range f) n).ι :=
  anodyneExtensions_enrichedWordBoundary x y w z _
    ((SSet.anodyneExtensions.cancel_left_of_respectsIso (SSet.Subcomplex.toRange f) _).1 hf) n

end LeanFormalizations.Quasicategories.EnrichedHomWordBoundary

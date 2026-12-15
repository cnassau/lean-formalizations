module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The ordinary flat slice comparison

Phase III, internal language, recognition §2 (reading edition d63a8df;
C1 8c97f8ab716bc372). We specialize Mathlib's adjunction on slices to
the slice over a terminal source. The counit calculation uses only the
terminal component of Frobenius. This does not address higher mapping
spaces or the directed part of R1.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace LeanFormalizations.CategoryTheory.FlatSliceComparison

noncomputable section

variable {C D : Type*} [Category* C] [Category* D]
variable {T : C} {L : C ⥤ D} {U : D ⥤ C}

/-- Send `X` to the terminal map after applying `L`. -/
abbrev comparison (t : IsTerminal T) (L : C ⥤ D) : C ⥤ Over (L.obj T) :=
  (Over.equivalenceOfIsTerminal t).inverse ⋙ Over.post L

/-- Pull the image of a slice object under `U` back along the unit at `T`. -/
abbrev inverse (a : L ⊣ U) [HasPullbacks C] : Over (L.obj T) ⥤ C :=
  (Over.post U ⋙ Over.pullback (a.unit.app T)) ⋙ Over.forget T

/-- The natural hom bijection for these two functors. -/
def adjunction (t : IsTerminal T) (a : L ⊣ U) [HasPullbacks C] :
    comparison t L ⊣ inverse (T := T) a :=
  (Over.equivalenceOfIsTerminal t).symm.toAdjunction.comp (Over.postAdjunctionLeft a)

@[simp]
lemma comparison_obj_hom (t : IsTerminal T) (X : C) :
    ((comparison t L).obj X).hom = L.map (t.from X) := rfl

@[simp]
lemma inverse_obj (a : L ⊣ U) [HasPullbacks C] (A : Over (L.obj T)) :
    (inverse a).obj A = pullback (U.map A.hom) (a.unit.app T) := rfl

/-- The underlying counit is the adjoint transpose of the first pullback
projection. Its status over `LT` comes from the slice adjunction. -/
lemma counit_left [HasPullbacks C] (t : IsTerminal T) (a : L ⊣ U) (A : Over (L.obj T)) :
    ((adjunction t a).counit.app A).left =
      L.map (pullback.fst (U.map A.hom) (a.unit.app T)) ≫ a.counit.app A.left := by
  simp [adjunction, Over.equivalenceOfIsTerminal]

/-- The inverse hom bijection is the transpose of the map to `UA`
obtained by composing with the first pullback projection. -/
lemma homEquiv_symm_left [HasPullbacks C] (t : IsTerminal T) (a : L ⊣ U)
    {X : C} (A : Over (L.obj T)) (f : X ⟶ (inverse a).obj A) :
    (((adjunction t a).homEquiv X A).symm f).left =
      (a.homEquiv X A.left).symm (f ≫ pullback.fst (U.map A.hom) (a.unit.app T)) := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  change L.map f ≫ ((adjunction t a).counit.app A).left =
    L.map (f ≫ pullback.fst (U.map A.hom) (a.unit.app T)) ≫ a.counit.app A.left
  rw [counit_left, L.map_comp, Category.assoc]

/-- At the terminal source, the canonical Frobenius comparison has domain
`L (U B)`, since `T × U B ≅ U B`. -/
def terminalFrobenius [HasBinaryProducts D] (t : IsTerminal T) (a : L ⊣ U) (B : D) :
    L.obj (U.obj B) ⟶ L.obj T ⨯ B :=
  prod.lift (L.map (t.from (U.obj B))) (a.counit.app B)

@[reassoc (attr := simp)]
lemma terminalFrobenius_fst [HasBinaryProducts D]
    (t : IsTerminal T) (a : L ⊣ U) (B : D) :
    terminalFrobenius t a B ≫ prod.fst = L.map (t.from (U.obj B)) := by
  simp [terminalFrobenius]

@[reassoc (attr := simp)]
lemma terminalFrobenius_snd [HasBinaryProducts D]
    (t : IsTerminal T) (a : L ⊣ U) (B : D) :
    terminalFrobenius t a B ≫ prod.snd = a.counit.app B := by
  simp [terminalFrobenius]

/-- The full Frobenius hypothesis implies precisely the terminal form used here. -/
theorem terminalFrobenius_isIso [HasBinaryProducts C] [HasBinaryProducts D]
    (t : IsTerminal T) (a : L ⊣ U)
    (hF : ∀ (X : C) (B : D), IsIso
      (prod.lift (L.map (prod.fst : X ⨯ U.obj B ⟶ X))
        (L.map prod.snd ≫ a.counit.app B))) (B : D) :
    IsIso (terminalFrobenius t a B) := by
  let j : U.obj B ⟶ T ⨯ U.obj B := prod.lift (t.from _) (𝟙 _)
  let e : U.obj B ≅ T ⨯ U.obj B :=
    { hom := j
      inv := prod.snd
      hom_inv_id := by simp [j]
      inv_hom_id := by
        apply prod.hom_ext
        · exact t.hom_ext _ _
        · simp [j] }
  have := hF T B
  have he : terminalFrobenius t a B =
      L.map e.hom ≫ prod.lift (L.map prod.fst) (L.map prod.snd ≫ a.counit.app B) := by
    apply prod.hom_ext
    · simp [e, j, ← L.map_comp]
    · simp only [terminalFrobenius_snd, Category.assoc, prod.lift_snd]
      rw [← Category.assoc, ← L.map_comp]
      simp [e, j]
  rw [he]
  have : IsIso e.hom := Iso.isIso_hom e
  have : IsIso (L.map e.hom) := Functor.map_isIso L e.hom
  infer_instance

section Recognition

variable [HasBinaryProducts D]
variable (t : IsTerminal T) (a : L ⊣ U) (A : Over (L.obj T))

@[reassoc]
private lemma map_unit_frobenius :
    L.map (a.unit.app T) ≫ terminalFrobenius t a (L.obj T) =
      prod.lift (𝟙 _) (𝟙 _) := by
  apply prod.hom_ext
  · have ht : a.unit.app T ≫ t.from (U.obj (L.obj T)) = 𝟙 T := t.hom_ext _ _
    simp [← L.map_comp, ht]
  · simp

@[reassoc]
private lemma frobenius_natural :
    L.map (U.map A.hom) ≫ terminalFrobenius t a (L.obj T) =
      terminalFrobenius t a A.left ≫ prod.map (𝟙 _) A.hom := by
  apply prod.hom_ext
  · have ht : U.map A.hom ≫ t.from (U.obj (L.obj T)) =
        t.from (U.obj A.left) := t.hom_ext _ _
    simp [← L.map_comp, ht]
  · simp

variable [HasPullbacks C]

/-- Recognition of the counit needs no conservativity. It suffices that `L`
preserve the unit pullbacks and that the terminal Frobenius comparisons
at both `A.left` and `L.obj T` be invertible. -/
theorem counit_isIso_of_terminalFrobenius
    [PreservesLimit (cospan (U.map A.hom) (a.unit.app T)) L]
    [IsIso (terminalFrobenius t a A.left)] [IsIso (terminalFrobenius t a (L.obj T))] :
    IsIso ((adjunction t a).counit.app A) := by
  let f := U.map A.hom
  let u := a.unit.app T
  let p := L.map (pullback.fst f u)
  let q := L.map (pullback.snd f u)
  let b := terminalFrobenius t a A.left
  have hp : IsPullback p q (L.map f) (L.map u) :=
    L.map_isPullback (IsPullback.of_hasPullback f u)
  have : IsIso b := inferInstanceAs (IsIso (terminalFrobenius t a A.left))
  let i : A.left ⟶ L.obj (U.obj A.left) := prod.lift A.hom (𝟙 _) ≫ inv b
  have hi : i ≫ L.map f = A.hom ≫ L.map u := by
    rw [← cancel_mono (terminalFrobenius t a (L.obj T))]
    simp only [Category.assoc]
    rw [frobenius_natural, map_unit_frobenius]
    change (prod.lift A.hom (𝟙 _) ≫ inv b) ≫ b ≫ prod.map (𝟙 _) A.hom = _
    apply prod.hom_ext <;> simp
  have hi_prod : i ≫ b = prod.lift A.hom (𝟙 _) := by simp [i]
  have hi_snd : i ≫ a.counit.app A.left = 𝟙 _ := by
    rw [← terminalFrobenius_snd t a A.left]
    change (prod.lift A.hom (𝟙 _) ≫ inv b) ≫ b ≫ prod.snd = _
    simp
  have hq : p ≫ a.counit.app A.left ≫ A.hom = q := by
    have h := congrArg (fun k => k ≫ (terminalFrobenius t a (L.obj T) ≫ prod.snd)) hp.w
    dsimp only [f, u] at h
    have hu : L.map (a.unit.app T) ≫ terminalFrobenius t a (L.obj T) ≫ prod.snd =
        𝟙 (L.obj T) := by
      rw [← Category.assoc, map_unit_frobenius t a]
      exact prod.lift_snd _ _
    calc
      _ = q ≫ 𝟙 (L.obj T) := by
        simpa only [Category.assoc, frobenius_natural_assoc, hu, prod.map_snd,
          terminalFrobenius_snd_assoc] using h
      _ = q := Category.comp_id q
  have hp_first : p ≫ L.map (t.from (U.obj A.left)) = q := by
    have h := t.hom_ext (pullback.fst f u ≫ t.from (U.obj A.left)) (pullback.snd f u)
    change L.map (pullback.fst f u) ≫ L.map (t.from (U.obj A.left)) =
      L.map (pullback.snd f u)
    rw [← L.map_comp, h]
  let e : L.obj (pullback f u) ≅ A.left :=
    { hom := p ≫ a.counit.app A.left
      inv := hp.lift i A.hom hi
      hom_inv_id := by
        apply hp.hom_ext
        · simp only [Category.assoc, IsPullback.lift_fst, Category.id_comp]
          rw [← cancel_mono b]
          simp only [Category.assoc, hi_prod]
          apply prod.hom_ext
          · simp only [Category.assoc, prod.lift_fst, b, terminalFrobenius_fst,
              hq, hp_first]
          · simp [b]
        · simpa [Category.assoc, IsPullback.lift_snd] using hq
      inv_hom_id := by
        simpa [Category.assoc, IsPullback.lift_fst] using hi_snd }
  have hleft : IsIso ((adjunction t a).counit.app A).left := by
    rw [counit_left]
    exact Iso.isIso_hom e
  have : IsIso ((Over.forget (L.obj T)).map ((adjunction t a).counit.app A)) := hleft
  exact isIso_of_reflects_iso _ (Over.forget (L.obj T))

/-- A conservative, pullback-preserving left adjoint with Frobenius at the
terminal object exhibits its source as the slice over `L T`. -/
def equivalenceOfTerminalFrobenius [PreservesLimitsOfShape WalkingCospan L]
    [L.ReflectsIsomorphisms]
    (hF : ∀ B : D, IsIso (terminalFrobenius t a B)) : C ≌ Over (L.obj T) := by
  let e := adjunction t a
  letI hCounit (A : Over (L.obj T)) : IsIso (e.counit.app A) := by
    have := hF A.left
    have := hF (L.obj T)
    exact counit_isIso_of_terminalFrobenius t a A
  letI hUnit (X : C) : IsIso (e.unit.app X) := by
    have h := e.left_triangle_components X
    have hm : (comparison t L).map (e.unit.app X) =
        inv (e.counit.app ((comparison t L).obj X)) := by
      rw [← cancel_mono (e.counit.app ((comparison t L).obj X)), IsIso.inv_hom_id]
      exact h
    have : IsIso ((comparison t L).map (e.unit.app X)) := hm.symm ▸ inferInstance
    have : IsIso (L.map (e.unit.app X)) :=
      Functor.map_isIso (Over.forget (L.obj T)) ((comparison t L).map (e.unit.app X))
    exact isIso_of_reflects_iso _ L
  exact e.toEquivalence

end Recognition

/-- The slice-projection example: comparing the domain of an arrow over
`S` to the domain of the identity arrow returns the original slice object. -/
def sliceProjectionComparisonIso {S : D} :
    comparison (Over.mkIdTerminal (X := S)) (Over.forget S) ≅ 𝟭 (Over S) :=
  NatIso.ofComponents (fun A => Over.isoMk (Iso.refl _) (by
    have h : (Over.mkIdTerminal (X := S)).from A = Over.homMk A.hom (by simp) :=
      (Over.mkIdTerminal (X := S)).hom_ext _ _
    change 𝟙 A.left ≫ A.hom = ((Over.mkIdTerminal (X := S)).from A).left
    simp [h])) (by
      intro X Y f
      ext
      change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
      simp)

/-- For the slice domain adjunction, the terminal Frobenius comparison is
the identity on `S × B` (with the chosen Mathlib products). -/
theorem terminalFrobenius_sliceProjection [HasBinaryProducts D] (S B : D) :
    terminalFrobenius (Over.mkIdTerminal (X := S)) (Over.forgetAdjStar S) B = 𝟙 _ := by
  apply prod.hom_ext
  · have ht : (Over.mkIdTerminal (X := S)).from ((Over.star S).obj B) =
        Over.homMk ((Over.star S).obj B).hom (Category.comp_id _) :=
      (Over.mkIdTerminal (X := S)).hom_ext _ _
    rw [terminalFrobenius_fst, ht]
    exact (Over.star_obj_hom S B).trans
      (Category.id_comp (prod.fst : S ⨯ B ⟶ S)).symm
  · rw [terminalFrobenius_snd, Over.forgetAdjStar_counit_app]
    exact (Category.id_comp _).symm

end

end LeanFormalizations.CategoryTheory.FlatSliceComparison

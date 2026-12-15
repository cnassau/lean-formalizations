module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# The ordinary simplicial probe nerve

Directed type theory, Phase III, recognition §2, directed part
(reading edition d63a8df, C1 8c97f8ab716bc372). The right adjoints
to a cosimplicial family of left adjoints assemble by mates. We check
this nerve on the actual free represented probes of simplicial objects.
No density resolution, geometric model or higher coherence is asserted.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace LeanFormalizations.CategoryTheory.SimplicialProbeNerve

noncomputable section

section Nerve

variable {C D : Type*} [Category* C] [Category* D]
variable (L : CosimplicialObject (C ⥤ D)) (R : SimplexCategory → D ⥤ C)
variable (a : ∀ n, L.obj n ⊣ R n)

/-- Right adjoint coordinates and contravariant operators obtained by taking
mates of the cosimplicial operators. All simplicial identities hold strictly. -/
def rightMates : SimplicialObject (D ⥤ C) where
  obj n := R n.unop
  map {m n} f := conjugateEquiv (a m.unop) (a n.unop) (L.map f.unop)
  map_id n := by
    change conjugateEquiv (a n.unop) (a n.unop) (L.map (𝟙 n.unop)) = _
    rw [L.map_id, conjugateEquiv_id]
  map_comp {m n k} f g := by
    change conjugateEquiv (a m.unop) (a k.unop) (L.map (g.unop ≫ f.unop)) = _
    rw [L.map_comp, ← conjugateEquiv_comp (a m.unop) (a n.unop) (a k.unop)]

/-- Reconstruct the simplicial coordinates of each directed object. -/
def nerve : D ⥤ SimplicialObject C := (rightMates L R a).flip

@[simp]
lemma nerve_obj_obj (Y : D) (n : SimplexCategory) :
    ((nerve L R a).obj Y).obj (op n) = (R n).obj Y := rfl

lemma nerve_obj_map (Y : D) {m n : SimplexCategory} (f : m ⟶ n) :
    ((nerve L R a).obj Y).map f.op =
      (conjugateEquiv (a n) (a m) (L.map f)).app Y := rfl

@[simp]
lemma nerve_map_app {Y Z : D} (h : Y ⟶ Z) (n : SimplexCategory) :
    ((nerve L R a).map h).app (op n) = (R n).map h := rfl

/-- Under the coordinate adjunction the simplicial operator is the transpose
of the cosimplicial operator followed by the counit. -/
lemma nerve_coordinate (Y : D) {m n : SimplexCategory} (f : m ⟶ n) :
    ((nerve L R a).obj Y).map f.op =
      (a m).homEquiv ((R n).obj Y) Y
        ((L.map f).app ((R n).obj Y) ≫ (a n).counit.app Y) := by
  apply ((a m).homEquiv ((R n).obj Y) Y).symm.injective
  change ((a m).homEquiv ((R n).obj Y) Y).symm
      ((conjugateEquiv (a n) (a m) (L.map f)).app Y) = _
  rw [Equiv.symm_apply_apply]
  rw [Adjunction.homEquiv_counit]
  exact conjugateEquiv_counit (a n) (a m) (L.map f) Y

end Nerve

section FreeProbes

variable (C : Type*) [Category* C]
variable [∀ m n : SimplexCategoryᵒᵖ, HasCoproductsOfShape (m ⟶ n) C]

/-- The free diagram at a simplex, left adjoint to evaluation there. Its
cosimplicial operators are the left mates of simplicial restriction. -/
def freeProbes : CosimplicialObject (C ⥤ SimplicialObject C) where
  obj n := evaluationLeftAdjoint C (op n)
  map {m n} f :=
    (conjugateEquiv (evaluationAdjunctionRight C (op n))
      (evaluationAdjunctionRight C (op m))).symm
      ((evaluation SimplexCategoryᵒᵖ C).map f.op)
  map_id n := by
    change (conjugateEquiv (evaluationAdjunctionRight C (op n))
      (evaluationAdjunctionRight C (op n))).symm
      ((evaluation SimplexCategoryᵒᵖ C).map (𝟙 (op n))) = _
    rw [(evaluation SimplexCategoryᵒᵖ C).map_id, conjugateEquiv_symm_id]
  map_comp {m n k} f g := by
    change (conjugateEquiv (evaluationAdjunctionRight C (op k))
      (evaluationAdjunctionRight C (op m))).symm
      ((evaluation SimplexCategoryᵒᵖ C).map (g.op ≫ f.op)) = _
    rw [(evaluation SimplexCategoryᵒᵖ C).map_comp, conjugateEquiv_symm_comp (evaluationAdjunctionRight C (op k))
      (evaluationAdjunctionRight C (op n)) (evaluationAdjunctionRight C (op m))]

/-- Evaluate the represented probe at another simplex. The labels are simplex
maps into `n`, not maps out of `n`. -/
lemma freeProbes_obj_obj (n m : SimplexCategory) (X : C) :
    (((freeProbes C).obj n).obj X).obj (op m) = ∐ fun _ : op n ⟶ op m => X := rfl


/-- Reindex the evaluated probe by maps in the simplex category itself. -/
def freeProbeCoproductIso (n m : SimplexCategory) (X : C)
    [HasCoproductsOfShape (m ⟶ n) C] :
    (((freeProbes C).obj n).obj X).obj (op m) ≅ ∐ fun _ : m ⟶ n => X :=
  Sigma.reindex (opEquiv (op n) (op m)) (fun _ => X)

/-- The action of the free probe on a leg `h` in the diagram direction. -/
lemma freeProbe_ι_map (n : SimplexCategory) (X : C)
    {j k : SimplexCategoryᵒᵖ} (h : j ⟶ k) (g : op n ⟶ j) :
    Sigma.ι (fun _ : op n ⟶ j => X) g ≫ (((freeProbes C).obj n).obj X).map h =
      Sigma.ι (fun _ : op n ⟶ k => X) (g ≫ h) := by
  change _ ≫ Sigma.desc _ = _
  exact colimit.ι_desc _ _

/-- On the free summands, the left mate of restriction along `f` acts by
precomposition with `f.op`, i.e. postcomposition with `f` after `unop`. -/
lemma freeProbes_map_ι {m n : SimplexCategory} (f : m ⟶ n) (X : C)
    (j : SimplexCategoryᵒᵖ) (g : op m ⟶ j) :
    Sigma.ι (fun _ : op m ⟶ j => X) g ≫ (((freeProbes C).map f).app X).app j =
      Sigma.ι (fun _ : op n ⟶ j => X) (f.op ≫ g) := by
  let β := ((freeProbes C).map f).app X
  have e : Sigma.ι (fun _ : op m ⟶ op m => X) (𝟙 _) ≫ β.app (op m) =
      Sigma.ι (fun _ : op n ⟶ op m => X) f.op := by
    have he := unit_conjugateEquiv_symm (evaluationAdjunctionRight C (op n))
      (evaluationAdjunctionRight C (op m)) ((evaluation SimplexCategoryᵒᵖ C).map f.op) X
    have hu : Sigma.ι (fun _ : op n ⟶ op n => X) (𝟙 _) ≫
        (((freeProbes C).obj n).obj X).map f.op =
          Sigma.ι (fun _ : op n ⟶ op m => X) f.op := by
      rw [freeProbe_ι_map, Category.id_comp]
    rw [← hu]
    simp only [evaluationAdjunctionRight_unit_app, evaluation_map_app,
      evaluation_obj_map] at he
    exact he.symm
  have hh := freeProbe_ι_map C m X g (𝟙 (op m))
  rw [Category.id_comp] at hh
  let ι := Sigma.ι (fun _ : op m ⟶ op m => X) (𝟙 (op m))
  exact (congrArg (fun h => h ≫ β.app j) hh.symm).trans
    ((Category.assoc ι _ _).trans
      ((congrArg (fun h => ι ≫ h) (β.naturality g)).trans
        ((Category.assoc ι _ _).symm.trans
          ((congrArg (fun h => h ≫ (((freeProbes C).obj n).obj X).map g) e).trans
            (freeProbe_ι_map C n X g f.op)))))

/-- The actual evaluation adjunction for the free simplex probe. -/
abbrev freeProbeAdjunction (n : SimplexCategory) :
    (freeProbes C).obj n ⊣ (evaluation SimplexCategoryᵒᵖ C).obj (op n) :=
  evaluationAdjunctionRight C (op n)

/-- Reconstruct a simplicial object using its represented probes. -/
abbrev representedNerve : SimplicialObject C ⥤ SimplicialObject C :=
  nerve (freeProbes C) (fun n => (evaluation SimplexCategoryᵒᵖ C).obj (op n))
    (freeProbeAdjunction C)

lemma representedNerve_obj_map (X : SimplicialObject C) {m n : SimplexCategory} (f : m ⟶ n) :
    ((representedNerve C).obj X).map f.op = X.map f.op := by
  change (conjugateEquiv (evaluationAdjunctionRight C (op n))
      (evaluationAdjunctionRight C (op m))
      ((conjugateEquiv (evaluationAdjunctionRight C (op n))
        (evaluationAdjunctionRight C (op m))).symm
        ((evaluation SimplexCategoryᵒᵖ C).map f.op))).app X = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Recovery is natural both in simplex operators and maps of simplicial objects. -/
def representedNerveIso : representedNerve C ≅ 𝟭 (SimplicialObject C) :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro n m f
    change ((representedNerve C).obj X).map f ≫ 𝟙 _ = 𝟙 _ ≫ X.map f
    rw [Category.comp_id, Category.id_comp]
    exact representedNerve_obj_map C X f.unop)) (by
      intro X Y h
      ext n
      change h.app n ≫ 𝟙 _ = 𝟙 _ ≫ h.app n
      simp)

end FreeProbes

end

end LeanFormalizations.CategoryTheory.SimplicialProbeNerve

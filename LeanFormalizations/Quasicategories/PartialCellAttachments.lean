module

public import Mathlib.AlgebraicTopology.RelativeCellComplex.AttachCells

/-!
# Partial attachments of a given family of cells

Restrict a specified simultaneous attachment to a subset of its original cells.
Every subset inclusion has a canonical transition. Adding one new cell gives a
pushout of its original generating map along its original attaching map.
-/

public section

open CategoryTheory Limits

universe w t v u

namespace HomotopicalAlgebra.AttachCells

noncomputable section

variable {C : Type u} [Category.{v} C] {α : Type t} {A B : α → C}
  {g : ∀ a, A a ⟶ B a} {X Y : C} {f : X ⟶ Y} (c : AttachCells.{w} g f)

/-- The attaching map into the original base for an individual original cell. -/
def attachingMap (i : c.ι) : A (c.π i) ⟶ X := c.cofan₁.inj i ≫ c.g₁

/-- A single leg of the original simultaneous attachment square. -/
@[reassoc]
theorem attachingMap_comp (i : c.ι) : c.attachingMap i ≫ f = g (c.π i) ≫ c.cell i := by
  simp only [attachingMap, cell, Category.assoc, c.isPushout.w, c.hm_assoc]

/-- Descend a compatible map on the base and actual maps on all original cells. -/
def desc {Z : C} (base : X ⟶ Z) (cells : ∀ i, B (c.π i) ⟶ Z)
    (h : ∀ i, c.attachingMap i ≫ base = g (c.π i) ≫ cells i) : Y ⟶ Z := by
  let mapCells := Cofan.IsColimit.desc c.isColimit₂ cells
  refine c.isPushout.desc base mapCells ?_
  apply Cofan.IsColimit.hom_ext c.isColimit₁
  intro i
  simpa only [attachingMap, mapCells, Category.assoc, c.hm_assoc, Cofan.IsColimit.fac] using h i

@[reassoc (attr := simp)]
theorem comp_desc {Z : C} (base : X ⟶ Z) (cells : ∀ i, B (c.π i) ⟶ Z)
    (h : ∀ i, c.attachingMap i ≫ base = g (c.π i) ≫ cells i) :
    f ≫ c.desc base cells h = base := c.isPushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem cell_comp_desc {Z : C} (base : X ⟶ Z) (cells : ∀ i, B (c.π i) ⟶ Z)
    (h : ∀ i, c.attachingMap i ≫ base = g (c.π i) ≫ cells i) (i : c.ι) :
    c.cell i ≫ c.desc base cells h = cells i := by
  simp only [cell, desc, Category.assoc, c.isPushout.inr_desc, Cofan.IsColimit.fac]

variable [HasCoproducts.{w} C] [HasPushouts C]

/-- The original attaching maps of the selected cell sources, assembled by coproduct. -/
def subsetAttachingMap (s : Set c.ι) : (∐ fun i : s ↦ A (c.π i)) ⟶ X :=
  Limits.Sigma.desc fun i : s ↦ c.attachingMap i

/-- The coproduct of the original generating maps of the selected cells. -/
def subsetGeneratingMap (s : Set c.ι) :
    (∐ fun i : s ↦ A (c.π i)) ⟶ (∐ fun i : s ↦ B (c.π i)) :=
  Limits.Sigma.map (fun i : s ↦ g (c.π i))

/-- The pushout attaching exactly the specified subset of original cells. -/
abbrev partialAttachment (s : Set c.ι) : C :=
  pushout (c.subsetAttachingMap s) (c.subsetGeneratingMap s)

/-- The leg from the original base into the partial attachment. -/
abbrev partialBase (s : Set c.ι) : X ⟶ c.partialAttachment s :=
  pushout.inl (c.subsetAttachingMap s) (c.subsetGeneratingMap s)

/-- The partial pushout is a specified attachment of the selected original cells. -/
abbrev partialAttachCells (s : Set c.ι) : AttachCells.{w} g (c.partialBase s) where
  ι := s
  π i := c.π i
  cofan₁ := Cofan.mk _ (Limits.Sigma.ι (fun i : s ↦ A (c.π i)))
  cofan₂ := Cofan.mk _ (Limits.Sigma.ι (fun i : s ↦ B (c.π i)))
  isColimit₁ := coproductIsCoproduct _
  isColimit₂ := coproductIsCoproduct _
  m := c.subsetGeneratingMap s
  hm i := by
    change _ ≫ Limits.Sigma.map (fun k : s ↦ g (c.π k)) = _
    exact Limits.Sigma.ι_map (fun k : s ↦ g (c.π k)) i
  g₁ := c.subsetAttachingMap s
  g₂ := pushout.inr (c.subsetAttachingMap s) (c.subsetGeneratingMap s)
  isPushout := IsPushout.of_hasPushout (c.subsetAttachingMap s) (c.subsetGeneratingMap s)

/-- The leg from a selected original cell target into the partial attachment. -/
abbrev partialCell (s : Set c.ι) (i : s) : B (c.π i) ⟶ c.partialAttachment s :=
  (c.partialAttachCells s).cell i

@[simp]
theorem partialAttachCells_attachingMap (s : Set c.ι) (i : s) :
    (c.partialAttachCells s).attachingMap i = c.attachingMap i := by
  change _ ≫ Limits.Sigma.desc (fun k : s ↦ c.attachingMap k) = _
  exact Limits.Sigma.ι_comp_desc (fun k : s ↦ c.attachingMap k) i

@[reassoc]
theorem partialBase_comm (s : Set c.ι) (i : s) :
    c.attachingMap i ≫ c.partialBase s = g (c.π i) ≫ c.partialCell s i := by
  rw [← c.partialAttachCells_attachingMap s i]
  exact (c.partialAttachCells s).attachingMap_comp i

/-- Include one partial attachment in another using their original base and
all shared original cells. -/
def partialTransition {s t : Set c.ι} (h : s ⊆ t) :
    c.partialAttachment s ⟶ c.partialAttachment t :=
  (c.partialAttachCells s).desc (c.partialBase t) (fun i : s ↦ c.partialCell t ⟨i, h i.property⟩) (by
    intro i
    rw [partialAttachCells_attachingMap]
    exact c.partialBase_comm t ⟨i, h i.property⟩)

@[reassoc (attr := simp)]
theorem partialBase_transition {s t : Set c.ι} (h : s ⊆ t) :
    c.partialBase s ≫ c.partialTransition h = c.partialBase t := by
  simp [partialTransition]

@[reassoc (attr := simp)]
theorem partialCell_transition {s t : Set c.ι} (h : s ⊆ t) (i : s) :
    c.partialCell s i ≫ c.partialTransition h = c.partialCell t ⟨i, h i.property⟩ := by
  simp [partialTransition]

/-- The partial attachments and their inclusion maps form a diagram on subsets
of the original family of cells. -/
@[expose]
def partialAttachmentDiagram : Set c.ι ⥤ C where
  obj := c.partialAttachment
  map h := c.partialTransition (leOfHom h)
  map_id s := by
    refine (c.partialAttachCells s).hom_ext (by simp) fun i ↦ ?_
    change c.partialCell s i ≫ c.partialTransition (leOfHom (𝟙 s)) = c.partialCell s i ≫ 𝟙 _
    simp
  map_comp {s t u} h k := by
    refine (c.partialAttachCells s).hom_ext (by simp) fun i ↦ ?_
    change c.partialCell s i ≫ c.partialTransition (leOfHom (h ≫ k)) =
      c.partialCell s i ≫ c.partialTransition (leOfHom h) ≫ c.partialTransition (leOfHom k)
    simp

/-- The empty partial attachment compares to the original base. -/
@[expose]
def partialAttachmentEmptyIso : c.partialAttachment ∅ ≅ X where
  hom := (c.partialAttachCells ∅).desc (𝟙 X) (fun i ↦ (Set.notMem_empty _ i.property).elim)
    (fun i ↦ (Set.notMem_empty _ i.property).elim)
  inv := c.partialBase ∅
  hom_inv_id := (c.partialAttachCells ∅).hom_ext (by simp) (fun i ↦ (Set.notMem_empty _ i.property).elim)
  inv_hom_id := (c.partialAttachCells ∅).comp_desc (𝟙 X) _ _

@[reassoc (attr := simp)]
theorem partialBase_comp_emptyIso : c.partialBase ∅ ≫ c.partialAttachmentEmptyIso.hom = 𝟙 X :=
  (c.partialAttachCells ∅).comp_desc (𝟙 X) _ (fun i ↦ (Set.notMem_empty _ i.property).elim)

/-- The stage of all original cells compares with the given simultaneous attachment. -/
def partialAttachmentUnivIso : c.partialAttachment Set.univ ≅ Y where
  hom := (c.partialAttachCells Set.univ).desc f (fun i : (Set.univ : Set c.ι) ↦ c.cell i) (by
    intro i
    rw [partialAttachCells_attachingMap]
    exact c.attachingMap_comp i)
  inv := c.desc (c.partialBase Set.univ) (fun i ↦ c.partialCell Set.univ ⟨i, Set.mem_univ _⟩)
    (fun i ↦ c.partialBase_comm Set.univ ⟨i, Set.mem_univ _⟩)
  hom_inv_id := by
    refine (c.partialAttachCells Set.univ).hom_ext (by simp) fun i ↦ ?_
    change c.partialCell Set.univ i ≫ _ = c.partialCell Set.univ i ≫ 𝟙 _
    simp
  inv_hom_id := c.hom_ext (by simp) (by intro i; simp)

@[reassoc (attr := simp)]
theorem partialBase_comp_univIso : c.partialBase Set.univ ≫ c.partialAttachmentUnivIso.hom = f := by
  simp [partialAttachmentUnivIso]

@[reassoc (attr := simp)]
theorem partialCell_comp_univIso (i : c.ι) :
    c.partialCell Set.univ ⟨i, Set.mem_univ _⟩ ≫ c.partialAttachmentUnivIso.hom = c.cell i := by
  simp [partialAttachmentUnivIso]

/-- Adding one new original cell is the pushout of that cell's original generating map.
Its attaching map is the original map into the base followed by the earlier partial leg. -/
theorem partialTransition_isPushout_insert (s : Set c.ι) (a : c.ι) (ha : a ∉ s) :
    IsPushout (g (c.π a)) (c.attachingMap a ≫ c.partialBase s)
      (c.partialCell (insert a s) ⟨a, Set.mem_insert a s⟩)
      (c.partialTransition (Set.subset_insert a s)) := by
  classical
  let t := insert a s
  let incl : s ⊆ t := Set.subset_insert a s
  let newCell : t := ⟨a, Set.mem_insert a s⟩
  refine IsPushout.mk' ?_ ?_ ?_
  · simpa only [Category.assoc, partialBase_transition] using (c.partialBase_comm t newCell).symm
  · intro T p q hcell htrans
    refine (c.partialAttachCells t).hom_ext ?_ fun j ↦ ?_
    · simpa only [← Category.assoc, partialBase_transition] using
        congrArg (fun k ↦ c.partialBase s ≫ k) htrans
    · change c.partialCell t j ≫ p = c.partialCell t j ≫ q
      rcases Set.mem_insert_iff.mp j.property with hj | hj
      · have e : j = newCell := Subtype.ext hj
        subst j
        exact hcell
      · simpa only [← Category.assoc, partialCell_transition] using
          congrArg (fun k ↦ c.partialCell s ⟨j, hj⟩ ≫ k) htrans
  · intro T added old h
    let legs (i : t) : B (c.π i) ⟶ T :=
      if e : (i : c.ι) = a then eqToHom (congrArg (fun j ↦ B (c.π j)) e) ≫ added
      else c.partialCell s ⟨i, (Set.mem_insert_iff.mp i.property).resolve_left e⟩ ≫ old
    have atNew : legs newCell = added := by
      simp [legs, newCell]
    have atOld (i : s) : legs ⟨i, incl i.property⟩ = c.partialCell s i ≫ old := by
      have ne : (i : c.ι) ≠ a := fun e ↦ ha (e ▸ i.property)
      simp [legs, ne]
    let desc := (c.partialAttachCells t).desc (c.partialBase s ≫ old) legs (by
      intro j
      rw [partialAttachCells_attachingMap]
      rcases Set.mem_insert_iff.mp j.property with hj | hj
      · have e : j = newCell := Subtype.ext hj
        rw [e, atNew]
        exact (Category.assoc _ _ _).symm.trans h.symm
      · rw [show legs j = c.partialCell s ⟨j, hj⟩ ≫ old from atOld ⟨j, hj⟩]
        exact ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ old) (c.partialBase_comm s ⟨j, hj⟩))).trans (Category.assoc _ _ _))
    refine ⟨desc, ?_, ?_⟩
    · exact ((c.partialAttachCells t).cell_comp_desc _ _ _ newCell).trans atNew
    · refine (c.partialAttachCells s).hom_ext (by simp [desc]) fun i ↦ ?_
      change c.partialCell s i ≫ c.partialTransition incl ≫ desc = c.partialCell s i ≫ old
      rw [partialCell_transition_assoc]
      exact ((c.partialAttachCells t).cell_comp_desc _ _ _ ⟨i, incl i.property⟩).trans (atOld i)

end
end HomotopicalAlgebra.AttachCells

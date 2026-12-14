module

public import LeanFormalizations.Quasicategories.PartialCellAttachments
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.TransfiniteCompositionOfShape
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Well-ordered refinement of a given cell attachment

Well-order the original cells, adjoin a last stage, and attach all cells strictly
before each stage. The inclusion maps give a well-order-continuous diagram whose
successors attach one original cell and whose colimit is the given attachment.
-/

public section

open CategoryTheory Limits

universe w t v u

namespace HomotopicalAlgebra.AttachCells

noncomputable section

variable {C : Type u} [Category.{v} C] {α : Type t} {A B : α → C}
  {g : ∀ a, A a ⟶ B a} {X Y : C} {f : X ⟶ Y} (c : AttachCells.{w} g f)

/-- A well-order on the original cell indices of any specified attachment. -/
@[expose, instance_reducible]
def cellIndexLinearOrder : LinearOrder c.ι := by
  classical
  exact linearOrderOfSTO WellOrderingRel

theorem cellIndexWellFoundedLT : @WellFoundedLT c.ι c.cellIndexLinearOrder.toLT :=
  ⟨WellOrderingRel.isWellOrder.wf.apply⟩

variable [LinearOrder c.ι]

/-- The subset of original cells present strictly before a stage. -/
@[expose]
def cellsBefore : WithTop c.ι →o Set c.ι where
  toFun j := {i | (i : WithTop c.ι) < j}
  monotone' _ _ hj _ hi := hi.trans_le hj

@[simp]
theorem cellsBefore_top : c.cellsBefore (⊤ : WithTop c.ι) = Set.univ := by
  ext i
  exact iff_of_true (WithTop.coe_lt_top i) (Set.mem_univ i)

@[simp]
theorem cellsBefore_bot [OrderBot (WithTop c.ι)] : c.cellsBefore (⊥ : WithTop c.ι) = ∅ := by
  ext i
  change (i : WithTop c.ι) < ⊥ ↔ i ∈ ∅
  exact iff_of_false (not_lt_of_ge bot_le) (Set.notMem_empty i)

theorem coe_mem_cellsBefore_succ [SuccOrder (WithTop c.ι)] (a : c.ι) :
    a ∈ c.cellsBefore (Order.succ (a : WithTop c.ι)) :=
  Order.lt_succ_of_not_isMax (not_isMax_of_lt (WithTop.coe_lt_top a))

theorem cellsBefore_succ [SuccOrder (WithTop c.ι)] (a : c.ι) :
    c.cellsBefore (Order.succ (a : WithTop c.ι)) =
      insert a (c.cellsBefore (a : WithTop c.ι)) := by
  ext i
  change (i : WithTop c.ι) < Order.succ (a : WithTop c.ι) ↔ i ∈ insert a _
  rw [Order.lt_succ_iff_of_not_isMax (not_isMax_of_lt (WithTop.coe_lt_top a)), Set.mem_insert_iff]
  exact WithTop.coe_le_coe.trans (le_iff_eq_or_lt.trans (or_congr Iff.rfl WithTop.coe_lt_coe.symm))

variable [HasCoproducts.{w} C] [HasPushouts C]

/-- The actual partial attachments of the original initial segments. -/
@[expose]
def wellOrderedDiagram : WithTop c.ι ⥤ C :=
  c.cellsBefore.monotone.functor ⋙ c.partialAttachmentDiagram

theorem wellOrderedDiagram_map {j k : WithTop c.ι} (h : j ≤ k) :
    c.wellOrderedDiagram.map (homOfLE h) = c.partialTransition (c.cellsBefore.monotone h) := rfl

/-- The actual earlier partial stages have the specified limit stage as their
colimit, with the original inclusion maps. -/
def wellOrderedDiagram_isColimit (j : WithTop c.ι) (hj : Order.IsSuccLimit j) :
    IsColimit ((Set.principalSegIio j).cocone c.wellOrderedDiagram) := by
  classical
  let s := c.cellsBefore j
  let stage (k : Set.Iio j) := c.cellsBefore k.1
  let D := (Set.principalSegIio j).monotone.functor ⋙ c.wellOrderedDiagram
  let start : Set.Iio j := ⟨hj.nonempty_Iio.choose, hj.nonempty_Iio.choose_spec⟩
  have earlier (i : s) : ∃ k : Set.Iio j, (i : c.ι) ∈ stage k := by
    obtain ⟨k, hik, hkj⟩ := hj.lt_iff_nonempty_Ioo.mp i.property
    exact ⟨⟨k, hkj⟩, hik⟩
  let atStage (i : s) : Set.Iio j := (earlier i).choose
  have atStage_mem (i : s) : (i : c.ι) ∈ stage (atStage i) := (earlier i).choose_spec
  let base (q : Cocone D) := c.partialBase (stage start) ≫ q.ι.app start
  let cell (q : Cocone D) (i : s) :=
    c.partialCell (stage (atStage i)) ⟨i, atStage_mem i⟩ ≫ q.ι.app (atStage i)
  have base_le (q : Cocone D) {k l : Set.Iio j} (h : k ≤ l) :
      c.partialBase (stage k) ≫ q.ι.app k = c.partialBase (stage l) ≫ q.ι.app l := by
    have hn := q.w (homOfLE h)
    change c.partialTransition (c.cellsBefore.monotone (show k.1 ≤ l.1 from h)) ≫
      q.ι.app l = q.ι.app k at hn
    exact (congrArg (c.partialBase (stage k) ≫ ·) hn.symm).trans
      (c.partialBase_transition_assoc (c.cellsBefore.monotone (show k.1 ≤ l.1 from h)) _)
  have cell_le (q : Cocone D) {k l : Set.Iio j} (h : k ≤ l)
      {i : c.ι} (hi : i ∈ stage k) :
      c.partialCell (stage k) ⟨i, hi⟩ ≫ q.ι.app k =
        c.partialCell (stage l) ⟨i, c.cellsBefore.monotone h hi⟩ ≫ q.ι.app l := by
    have hn := q.w (homOfLE h)
    change c.partialTransition (c.cellsBefore.monotone (show k.1 ≤ l.1 from h)) ≫
      q.ι.app l = q.ι.app k at hn
    exact (congrArg (c.partialCell (stage k) ⟨i, hi⟩ ≫ ·) hn.symm).trans
      (c.partialCell_transition_assoc (c.cellsBefore.monotone (show k.1 ≤ l.1 from h)) _ _)
  have base_eq (q : Cocone D) (k : Set.Iio j) :
      base q = c.partialBase (stage k) ≫ q.ι.app k :=
    (base_le q (le_max_left start k)).trans (base_le q (le_max_right start k)).symm
  have cell_eq (q : Cocone D) (i : s) (k : Set.Iio j) (hi : (i : c.ι) ∈ stage k) :
      cell q i = c.partialCell (stage k) ⟨i, hi⟩ ≫ q.ι.app k :=
    (cell_le q (le_max_left (atStage i) k) (atStage_mem i)).trans
      (cell_le q (le_max_right (atStage i) k) hi).symm
  let desc (q : Cocone D) := (c.partialAttachCells s).desc (base q) (cell q) (by
    intro i
    rw [partialAttachCells_attachingMap, base_eq q (atStage i)]
    exact c.partialBase_comm_assoc (stage (atStage i))
      ⟨i, atStage_mem i⟩ (q.ι.app (atStage i)))
  refine { desc := desc, fac := ?_, uniq := ?_ }
  · intro q k
    change c.partialTransition (c.cellsBefore.monotone k.property.le) ≫ desc q = q.ι.app k
    refine (c.partialAttachCells (stage k)).hom_ext ?_ fun i ↦ ?_
    · rw [partialBase_transition_assoc]
      exact ((c.partialAttachCells s).comp_desc _ _ _).trans (base_eq q k)
    · change c.partialCell (stage k) i ≫ c.partialTransition _ ≫ desc q = _
      rw [partialCell_transition_assoc]
      exact ((c.partialAttachCells s).cell_comp_desc _ _ _ _).trans (cell_eq q _ k i.property)
  · intro q m hm
    change c.partialAttachment s ⟶ q.pt at m
    have onLeg (k : Set.Iio j) :
        c.partialTransition (c.cellsBefore.monotone k.property.le) ≫ m = q.ι.app k := hm k
    refine (c.partialAttachCells s).hom_ext ?_ fun i ↦ ?_
    · change c.partialBase s ≫ m = c.partialBase s ≫ desc q
      rw [(c.partialAttachCells s).comp_desc]
      exact (c.partialBase_transition_assoc (c.cellsBefore.monotone start.property.le) m).symm.trans
        (congrArg (c.partialBase (stage start) ≫ ·) (onLeg start))
    · change c.partialCell s i ≫ m = c.partialCell s i ≫ desc q
      rw [(c.partialAttachCells s).cell_comp_desc]
      exact (c.partialCell_transition_assoc (c.cellsBefore.monotone (atStage i).property.le)
        ⟨i, atStage_mem i⟩ m).symm.trans
          (congrArg (c.partialCell (stage (atStage i)) ⟨i, atStage_mem i⟩ ≫ ·)
            (onLeg (atStage i)))

instance wellOrderedDiagram_isWellOrderContinuous : c.wellOrderedDiagram.IsWellOrderContinuous where
  nonempty_isColimit j hj := ⟨c.wellOrderedDiagram_isColimit j hj⟩

/-- The actual successor square at an original cell has its original generating
map and the original attaching map followed by the earlier partial base leg. -/
theorem wellOrderedDiagram_isPushout_succ [SuccOrder (WithTop c.ι)] (a : c.ι) :
    IsPushout (g (c.π a)) (c.attachingMap a ≫ c.partialBase (c.cellsBefore (a : WithTop c.ι)))
      (c.partialCell (c.cellsBefore (Order.succ (a : WithTop c.ι)))
        ⟨a, c.coe_mem_cellsBefore_succ a⟩)
      (c.wellOrderedDiagram.map (homOfLE (Order.le_succ (a : WithTop c.ι)))) := by
  have insertion {s t : Set c.ι} (ha : a ∉ s) (ht : t = insert a s) (h : s ⊆ t)
      (hat : a ∈ t) :
      IsPushout (g (c.π a)) (c.attachingMap a ≫ c.partialBase s)
        (c.partialCell t ⟨a, hat⟩) (c.partialTransition h) := by
    subst t
    exact c.partialTransition_isPushout_insert s a ha
  rw [wellOrderedDiagram_map]
  exact insertion (lt_irrefl (a : WithTop c.ι)) (c.cellsBefore_succ a) _ _

/-- The terminal stage compares to the originally specified attachment. -/
def wellOrderedDiagramTopIso : c.wellOrderedDiagram.obj ⊤ ≅ Y :=
  c.partialAttachmentDiagram.mapIso (eqToIso c.cellsBefore_top) ≪≫ c.partialAttachmentUnivIso

@[reassoc (attr := simp)]
theorem partialBase_comp_wellOrderedDiagramTopIso :
    c.partialBase (c.cellsBefore (⊤ : WithTop c.ι)) ≫ c.wellOrderedDiagramTopIso.hom = f := by
  unfold wellOrderedDiagramTopIso
  apply (c.partialBase_transition_assoc _ _).trans
  exact c.partialBase_comp_univIso

@[reassoc (attr := simp)]
theorem partialCell_comp_wellOrderedDiagramTopIso (a : c.ι) :
    c.partialCell (c.cellsBefore (⊤ : WithTop c.ι)) ⟨a, WithTop.coe_lt_top a⟩ ≫
      c.wellOrderedDiagramTopIso.hom = c.cell a := by
  unfold wellOrderedDiagramTopIso
  apply (c.partialCell_transition_assoc _ _ _).trans
  exact c.partialCell_comp_univIso a

/-- The initial stage compares to the original base. -/
def wellOrderedDiagramBotIso [OrderBot (WithTop c.ι)] : c.wellOrderedDiagram.obj ⊥ ≅ X :=
  c.partialAttachmentDiagram.mapIso (eqToIso c.cellsBefore_bot) ≪≫ c.partialAttachmentEmptyIso

@[simp]
theorem wellOrderedDiagramBotIso_inv [OrderBot (WithTop c.ι)] :
    c.wellOrderedDiagramBotIso.inv = c.partialBase (c.cellsBefore (⊥ : WithTop c.ι)) :=
  c.partialBase_transition _

/-- The cocone to the original supplied target through the terminal stage. -/
@[expose]
def wellOrderedCocone : Cocone c.wellOrderedDiagram where
  pt := Y
  ι := (coconeOfDiagramTerminal isTerminalTop c.wellOrderedDiagram).ι ≫
    (Functor.const _).map c.wellOrderedDiagramTopIso.hom

theorem wellOrderedCocone_ι_app (j : WithTop c.ι) :
    c.wellOrderedCocone.ι.app j = c.wellOrderedDiagram.map (homOfLE (le_top : j ≤ ⊤)) ≫
      c.wellOrderedDiagramTopIso.hom := rfl

/-- The actual cocone to the supplied target is colimiting. -/
def wellOrderedCocone_isColimit : IsColimit c.wellOrderedCocone :=
  IsColimit.ofIsoColimit (colimitOfDiagramTerminal isTerminalTop c.wellOrderedDiagram)
    (Cocone.ext c.wellOrderedDiagramTopIso)

/-- Refining the given simultaneous attachment realizes its actual morphism
as a transfinite composition of the well-ordered diagram of partial attachments. -/
@[expose]
def wellOrderedComposition [WellFoundedLT c.ι] [OrderBot (WithTop c.ι)]
    [SuccOrder (WithTop c.ι)] :
    TransfiniteCompositionOfShape (WithTop c.ι) f where
  F := c.wellOrderedDiagram
  isoBot := c.wellOrderedDiagramBotIso
  incl := c.wellOrderedCocone.ι
  isColimit := c.wellOrderedCocone_isColimit
  fac := by
    rw [wellOrderedDiagramBotIso_inv, wellOrderedCocone_ι_app, wellOrderedDiagram_map]
    exact (c.partialBase_transition_assoc (c.cellsBefore.monotone bot_le) _).trans
      c.partialBase_comp_wellOrderedDiagramTopIso

end
end HomotopicalAlgebra.AttachCells

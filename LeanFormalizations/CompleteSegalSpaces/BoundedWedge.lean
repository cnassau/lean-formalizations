module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# A degreewise bounded wedge without a common stage bound

Directed type theory, Phase III, internal language, elementary §4
(reading edition d63a8df; C1 8c97f8ab716bc372), combinatorial input to B4 only.
We use a single ambient universe, with summand dimensions indexed by `n + 1`.
An interior simplex keeps its summand tag; all boundary simplices in every
summand have the same image. The extension property below verifies this is
the pointed wedge, not a disjoint family of spheres. No realization,
mapping-space calculation or model equivalence is used or asserted.
-/

@[expose] public section

open CategoryTheory Opposite Cardinal
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces.BoundedWedge

noncomputable section

variable (κ : ℕ → Cardinal.{u})

/-- The multiplicity of the sphere of dimension `n + 1`. -/
abbrev Copies (n : ℕ) : Type u := (κ (n + 1)).out

/-- Simplices of the representable not in its boundary. -/
abbrev Interior (n : ℕ) (a : SimplexCategoryᵒᵖ) : Type u :=
  {x : (Δ[n + 1] : SSet.{u}).obj a // x ∉ (∂Δ[n + 1]).obj a}

/-- The normal forms of the degreewise quotient, including the common basepoint. -/
abbrev Level (a : SimplexCategoryᵒᵖ) : Type u :=
  Option (Σ n : ℕ, Copies κ n × Interior.{u} n a)

variable {κ} {a b : SimplexCategoryᵒᵖ}

/-- Collapse the whole boundary of each summand. -/
def collapse (n : ℕ) (i : Copies κ n) (x : (Δ[n + 1] : SSet.{u}).obj a) : Level κ a := by
  classical
  exact if h : x ∈ (∂Δ[n + 1]).obj a then none else some ⟨n, i, x, h⟩

/-- Restriction sends the basepoint to itself and collapses new boundary faces. -/
def restrict (f : a ⟶ b) : Level κ a → Level κ b
  | none => none
  | some ⟨n, i, x⟩ => collapse (κ := κ) n i ((Δ[n + 1]).map f x.val)

lemma restrict_collapse (f : a ⟶ b) (n : ℕ) (i : Copies κ n)
    (x : (Δ[n + 1] : SSet.{u}).obj a) :
    restrict f (collapse (κ := κ) n i x) = collapse (κ := κ) n i ((Δ[n + 1]).map f x) := by
  by_cases h : x ∈ (∂Δ[n + 1]).obj a
  · have h' : (Δ[n + 1]).map f x ∈ (∂Δ[n + 1]).obj b := (∂Δ[n + 1]).map f h
    rw [collapse, dite_eq_left h, collapse, dite_eq_left h']
    rfl
  · rw [collapse, dite_eq_right h]
    rfl

/-- The pointed simplicial wedge of `κ (n + 1)` copies of each positive-dimensional
standard simplex modulo its boundary. The vertex `none` is its basepoint. -/
def wedge (κ : ℕ → Cardinal.{u}) : SSet.{u} where
  obj := Level κ
  map f := ↾(restrict f)
  map_id a := by
    apply ConcreteCategory.hom_ext
    rintro (_ | ⟨n, i, x, h⟩)
    · rfl
    · change collapse (κ := κ) n i ((Δ[n + 1]).map (𝟙 a) x) = some ⟨n, i, x, h⟩
      rw [(Δ[n + 1] : SSet.{u}).map_id]
      change collapse (κ := κ) n i x = _
      rw [collapse, dite_eq_right h]
  map_comp {a b c} f g := by
    apply ConcreteCategory.hom_ext
    rintro (_ | ⟨n, i, x, h⟩)
    · rfl
    · change collapse (κ := κ) n i ((Δ[n + 1]).map (f ≫ g) x) =
        restrict g (collapse (κ := κ) n i ((Δ[n + 1]).map f x))
      rw [restrict_collapse, Functor.map_comp]
      rfl

/-- The quotient map from one representable into the wedge. -/
def summand (n : ℕ) (i : Copies κ n) : Δ[n + 1] ⟶ wedge κ where
  app _ := ↾(collapse (κ := κ) n i)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (restrict_collapse (κ := κ) f n i x).symm

lemma boundary_summand (n : ℕ) (i : Copies κ n) :
    (∂Δ[n + 1]).ι ≫ summand (κ := κ) n i = SSet.const (Y := wedge κ) none := by
  apply SSet.hom_ext
  intro a
  apply ConcreteCategory.hom_ext
  rintro ⟨x, hx⟩
  change collapse (κ := κ) n i x = none
  rw [collapse, dite_eq_left hx]

section Extension

variable {Y : SSet.{u}} (y : Y _⦋0⦌) (φ : ∀ n, Copies κ n → (Δ[n + 1] ⟶ Y))

/-- The uncurried action on normal forms of a family of pointed maps. -/
def extendAt (a : SimplexCategoryᵒᵖ) : Level κ a → Y.obj a
  | none => (SSet.const (X := wedge κ) y).app a none
  | some ⟨n, i, x⟩ => (φ n i).app a x.val

variable (hφ : ∀ n i, (∂Δ[n + 1]).ι ≫ φ n i = SSet.const y)

include hφ in
lemma extendAt_collapse (n : ℕ) (i : Copies κ n) (x : (Δ[n + 1] : SSet.{u}).obj a) :
    extendAt (κ := κ) y φ a (collapse (κ := κ) n i x) = (φ n i).app a x := by
  unfold collapse
  split
  · rename_i hx
    exact (congrArg (fun p => p.app a ⟨x, hx⟩) (hφ n i)).symm
  · rfl

/-- Maps on each representable agreeing with the same constant map along the
boundaries extend to a simplicial map out of the wedge. -/
def extend (hφ : ∀ n i, (∂Δ[n + 1]).ι ≫ φ n i = SSet.const y) : wedge κ ⟶ Y where
  app a := ↾(extendAt (κ := κ) y φ a)
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    rintro (_ | ⟨n, i, z⟩)
    · exact ConcreteCategory.congr_hom ((SSet.const (X := wedge κ) y).naturality f)
        (none : Level κ a)
    · change extendAt (κ := κ) y φ b (collapse (κ := κ) n i ((Δ[n + 1]).map f z.val)) =
        Y.map f ((φ n i).app a z.val)
      rw [extendAt_collapse (κ := κ) y φ hφ]
      exact NatTrans.naturality_apply (φ n i) f z.val

include hφ in
/-- Universal property of the simultaneous pointed boundary quotient.
A family out of the representables collapsing each boundary to `y` descends
uniquely to a map of pointed simplicial sets. -/
theorem existsUnique_extension :
    ∃! g : wedge κ ⟶ Y, (∀ a, g.app a none = (SSet.const (X := wedge κ) y).app a none) ∧
      ∀ n i, summand (κ := κ) n i ≫ g = φ n i := by
  refine ⟨extend (κ := κ) y φ hφ, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro n i
    apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro x
    exact extendAt_collapse (κ := κ) y φ hφ n i x
  · rintro g ⟨hg, h⟩
    apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    rintro (_ | ⟨n, i, x, hx⟩)
    · exact hg a
    · have he := congrArg (fun p => p.app a x) (h n i)
      change g.app a (collapse (κ := κ) n i x) = (φ n i).app a x at he
      rw [collapse, dite_eq_right hx] at he
      exact he

end Extension

/-- No nonbasepoint simplex of a summand can occur below its dimension. -/
lemma dimension_le {m n : ℕ} (x : Interior.{u} n (op ⦋m⦌)) : n + 1 ≤ m := by
  by_contra! h
  obtain ⟨x, hx⟩ := x
  apply hx
  rw [SSet.boundary_obj_eq_univ m (n + 1) h]
  exact Set.mem_univ _

lemma degree_zero (x : (wedge κ) _⦋0⦌) : x = none := by
  rcases x with _ | ⟨n, _, y⟩
  · rfl
  · exact (Nat.not_succ_le_zero n (dimension_le y)).elim

/-- The top simplex of one summand, not its basepoint. -/
def generator (n : ℕ) (i : Copies κ n) : (wedge κ) _⦋n + 1⦌ :=
  some ⟨n, i, SSet.stdSimplex.objMk .id, SSet.stdSimplex.notMem_boundary (n + 1)⟩

lemma summand_top (n : ℕ) (i : Copies κ n) :
    (summand (κ := κ) n i).app (op ⦋n + 1⦌) (SSet.stdSimplex.objMk .id) =
      generator (κ := κ) n i := by
  change collapse (κ := κ) n i (SSet.stdSimplex.objMk (m := op ⦋n + 1⦌) .id) = _
  rw [collapse, dite_eq_right (SSet.stdSimplex.notMem_boundary (n + 1))]
  rfl

lemma generator_injective (n : ℕ) : Function.Injective (generator (κ := κ) n) := by
  intro i j h
  have e := Option.some.inj h
  exact congrArg Prod.fst (eq_of_heq (Sigma.mk.inj e).2)

lemma generator_nonDegenerate (n : ℕ) (i : Copies κ n) :
    generator (κ := κ) n i ∈ (wedge κ).nonDegenerate (n + 1) := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate]
  rintro ⟨m, hm, f, y, h⟩
  rcases y with _ | ⟨k, j, z⟩
  · contradiction
  · change collapse (κ := κ) k j ((Δ[k + 1]).map f.op z.val) = generator (κ := κ) n i at h
    unfold collapse generator at h
    split at h
    · contradiction
    · have hk : k = n := congrArg Sigma.fst (Option.some.inj h)
      exact hm.not_ge (hk ▸ dimension_le z)

lemma generator_bound (n : ℕ) :
    κ (n + 1) ≤ #((wedge κ) _⦋n + 1⦌) := by
  simpa only [Copies, mk_out] using mk_le_of_injective (generator_injective (κ := κ) n)

/-- The sum may range over all natural numbers: later terms are empty. -/
lemma summand_bound (hκ : Monotone κ) (hinf : ∀ n, ℵ₀ ≤ κ n) (m n : ℕ) :
    #(Copies κ n × Interior.{u} n (op ⦋m⦌)) ≤ κ m := by
  by_cases h : n + 1 ≤ m
  · have hf : #(Interior.{u} n (op ⦋m⦌)) < ℵ₀ := mk_lt_aleph0
    rw [mk_prod, lift_id, lift_id, Copies, mk_out]
    exact (mul_le_max_of_aleph0_le_left (hinf _)).trans
      (max_le (hκ h) (hf.le.trans (hinf m)))
  · have : IsEmpty (Interior.{u} n (op ⦋m⦌)) := ⟨fun x => h (dimension_le x)⟩
    rw [mk_eq_zero]
    exact zero_le

/-- A sharp levelwise upper bound, also for towers that have plateaus. -/
theorem degree_le (hκ : Monotone κ) (hinf : ∀ n, ℵ₀ ≤ κ n) (m : ℕ) :
    #((wedge κ) _⦋m⦌) ≤ κ m := by
  change #(Option (Σ n : ℕ, Copies κ n × Interior.{u} n (op ⦋m⦌))) ≤ κ m
  rw [mk_option, mk_sigma]
  calc
    _ ≤ (Cardinal.sum fun _ : ℕ => κ m) + 1 :=
      add_le_add (sum_le_sum _ _ (summand_bound hκ hinf m)) le_rfl
    _ = κ m := by
      rw [sum_const, mk_nat, lift_aleph0, lift_uzero, aleph0_mul_eq (hinf m),
        add_eq_left (hinf m) (one_le_aleph0.trans (hinf m))]

/-- In positive dimension the top generators attain the upper bound exactly. -/
theorem degree_succ (hκ : Monotone κ) (hinf : ∀ n, ℵ₀ ≤ κ n) (n : ℕ) :
    #((wedge κ) _⦋n + 1⦌) = κ (n + 1) :=
  (degree_le hκ hinf _).antisymm (generator_bound n)

/-- One strict bound suffices for every degree of a finite truncation. -/
theorem truncation_bound (hκ : StrictMono κ) (hinf : ∀ n, ℵ₀ ≤ κ n) (d : ℕ) :
    ∀ m ≤ d, #((wedge κ) _⦋m⦌) < κ (d + 1) :=
  fun m hm => (degree_le hκ.monotone hinf m).trans_lt (hκ (Nat.lt_succ_of_le hm))

/-- This version allows repeated stages, provided positive degrees jointly
escape every stage. The constant-tower regression explains the growth condition. -/
theorem no_uniform_bound_of_growth (hg : ∀ d, ∃ n : ℕ, κ d < κ (n + 1)) :
    ¬ ∃ d, ∀ m, #((wedge κ) _⦋m⦌) ≤ κ d := by
  rintro ⟨d, hd⟩
  obtain ⟨n, hn⟩ := hg d
  exact hn.not_ge ((generator_bound n).trans (hd (n + 1)))

/-- The obstruction concerns the whole diagram. Mere monotonicity is insufficient. -/
theorem no_uniform_bound (hκ : StrictMono κ) :
    ¬ ∃ d, ∀ m, #((wedge κ) _⦋m⦌) ≤ κ d := by
  exact no_uniform_bound_of_growth fun d => ⟨d, hκ (Nat.lt_succ_self d)⟩

end

end LeanFormalizations.CompleteSegalSpaces.BoundedWedge

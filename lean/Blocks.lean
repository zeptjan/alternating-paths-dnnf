import Std
/- Semantics of the two choices at each slot. Different slots use disjoint
   tokens. Within a slot/branch, one token is present for each blocking mask. -/
namespace Blocks
variable {I G : Type} (group : I → G)
abbrev Mask (g : G) := {i : I // group i = g} → Bool
abbrev Choice := (g : G) → Mask group g
def readBit (f : Choice group) (i : I) : Bool := f (group i) ⟨i,rfl⟩

-- The left lane contains the token for its own mask if the right branch
-- tests that mask. Free says no such token is shared.
def Free (f : Choice group) (i : I) (blocked : Bool) : Prop :=
  ¬ ∃ z : Mask group (group i), z = f (group i) ∧ z ⟨i,rfl⟩ = blocked

theorem free_iff (f : Choice group) (i : I) (v : Bool) :
    Free group f i v ↔ readBit group f i ≠ v := by
  simp [Free, readBit]

def Covers (E : I → I → Prop) (x : I → Bool) :=
  ∀ i j, E i j → x i = true ∨ x j = true

def Slots (E : I → I → Prop) (x : I → Bool) (f : Choice group) :=
  (∀ i, x i = true ∨ Free group f i true) ∧
  (∀ i j, E i j → Free group f i false ∨ Free group f j false)

theorem slot_law (E : I → I → Prop) (x : I → Bool) (f : Choice group) :
    Slots group E x f ↔
      (∀ i, readBit group f i = true → x i = true) ∧ Covers E (readBit group f) := by
  simp only [Slots, free_iff, Covers]
  constructor
  · rintro ⟨h,k⟩
    constructor
    · intro i hi
      exact (h i).resolve_right (fun n => n hi)
    · intro i j e
      have a := k i j e
      cases hi : readBit group f i <;> cases hj : readBit group f j <;> simp_all
  · rintro ⟨h,k⟩
    constructor
    · intro i
      by_cases u : readBit group f i = true
      · exact .inl (h i u)
      · exact .inr u
    · intro i j e
      rcases k i j e with u|u
      · exact .inl (by simp [u])
      · exact .inr (by simp [u])

theorem realises (E : I → I → Prop) (x : I → Bool) :
    (∃ f, Slots group E x f) ↔ Covers E x := by
  constructor
  · rintro ⟨f,h⟩ i j e
    obtain ⟨sub,cov⟩ := (slot_law group E x f).mp h
    exact (cov i j e).imp (sub i) (sub j)
  · intro cov
    let f : Choice group := fun _ u => x u.val
    exact ⟨f, (slot_law group E x f).mpr ⟨fun _ h => h, cov⟩⟩

-- A conflict is literally the repeated token between two individually simple lists.
theorem join_fresh {T : Type} (l r : List T) (hl : l.Nodup) (hr : r.Nodup) :
    (l ++ r).Nodup ↔ ∀ x ∈ l, x ∉ r := by
  induction l with
  | nil => simp [hr]
  | cons x xs ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hl
    simp [List.nodup_cons,h1,ih h2]

end Blocks
#print axioms Blocks.free_iff
#print axioms Blocks.slot_law
#print axioms Blocks.realises
#print axioms Blocks.join_fresh

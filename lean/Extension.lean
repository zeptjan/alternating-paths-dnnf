import Std

namespace Referee
variable {V : Type} (E : V → V → Prop) (r : V → Nat)
def First (x : V) : Prop := ∀ y, E x y → r x < r y
def Back (x y : V) : Prop := E x y ∧ r y < r x
def Eligible (x : V) : Prop :=
  ∃ y, Back E r x y ∧ ¬First E r y ∧ ∀ z, Back E r x z → z = y

theorem witness {x y z w : V} (xy : E x y) (yw : E y w)
    (out : ∀ u, E x u → u = y ∨ u = z)
    (h₁ : r w < r y) (h₂ : r y < r x) (h₃ : r x < r z) :
    Eligible E r x := by
  refine ⟨y, ⟨xy, h₂⟩, fun h => (Nat.not_lt_of_ge (Nat.le_of_lt h₁)) (h w yw), ?_⟩
  intro u hu
  rcases out u hu.1 with h | h
  · exact h
  · subst u
    exact False.elim (Nat.lt_asymm h₃ hu.2)

-- Two-colour the backward arcs. No finiteness hypothesis needed below a fixed rank.
theorem colour (n : Nat) : ∃ c : V → Bool, ∀ x y, r x < n →
    Eligible E r x → Back E r x y → c x ≠ c y := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => false, ?_⟩
    intro x y hx
    omega
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    let d := fun x => if r x < n then c x else
      if ∃ u, Back E r x u ∧ c u = false then true else false
    refine ⟨d, ?_⟩
    intro x y hx ht hy
    have ly : r y < n := by have := hy.2; omega
    simp only [d, if_pos ly]
    split
    · exact hc x y (by assumption) ht hy
    · split
      · rename_i he
        obtain ⟨u, hu, hfalse⟩ := he
        obtain ⟨v, _, _, hv⟩ := ht
        have eq : y = u := (hv y hy).trans (hv u hu).symm
        rw [eq, hfalse]
        decide
      · rename_i he
        exact fun h => he ⟨y,hy,h.symm⟩

def UnionSide (c : V → Bool) (b : Bool) (x : V) : Prop :=
  First E r x ∨ (Eligible E r x ∧ c x = b)
def Inside (P : V → Prop) (x y : V) : Prop := P x ∧ P y ∧ E x y

theorem compatible (n : Nat) (bound : ∀ x, r x < n)
    (distinct : ∀ x y, E x y → r x ≠ r y) :
    ∃ c : V → Bool, ∀ b x y, Inside E (UnionSide E r c b) x y → r x < r y := by
  obtain ⟨c,hc⟩ := colour E r n
  refine ⟨c, ?_⟩
  rintro b x y ⟨hx, hy, he⟩
  rcases hx with h | ⟨ht,hb⟩
  · exact h y he
  apply Classical.byContradiction
  intro bad
  have back : Back E r x y := ⟨he, by have := distinct x y he; omega⟩
  rcases hy with h | ⟨_,hby⟩
  · obtain ⟨z,_,hz,unique⟩ := ht
    exact hz ((unique y back) ▸ h)
  · exact hc x y (bound x) ht back (hb.trans hby.symm)

theorem noCycle {P : V → Prop} (up : ∀ x y, Inside E P x y → r x < r y)
    (x : V) : ¬ Relation.TransGen (Inside E P) x x := by
  have h : ∀ a b, Relation.TransGen (Inside E P) a b → r a < r b := by
    intro a b path
    induction path with
    | single edge => exact up _ _ edge
    | tail _ edge ih => exact Nat.lt_trans ih (up _ _ edge)
  exact fun path => Nat.lt_irrefl _ (h x x path)

def AtMostTwo (P : V → Prop) : Prop :=
  ∀ a b c, P a → P b → P c → a ≠ b → c = a ∨ c = b
theorem saturated {x a b : V} (ab : a ≠ b)
    (out : AtMostTwo (E x)) (inn : AtMostTwo (fun y => E y x))
    (xa : E x a) (xb : E x b) (ax : E a x) (bx : E b x)
    (z : V) (edge : E x z ∨ E z x) : z = a ∨ z = b := by
  rcases edge with h | h
  · exact out a b z xa xb h ab
  · exact inn a b z ax bx h ab

-- Arithmetic of the sharper induction, with graph counts as hypotheses.
theorem twoDrop (i b t : Nat) (a : 1 ≤ i) (d : 4 ≤ 2*i+b)
    (p : 2*t ≤ b) : 4+t ≤ 2*(i+b) ∧
    (4+t = 2*(i+b) → b = 0 ∧ i = 2) := by omega

theorem threeDrop (i b t : Nat) (a : i ≤ 5) (d : 12 ≤ 2*i+b)
    (p : 2*t ≤ b) : 13+t ≤ 2*(i+b) ∧
    (13+t = 2*(i+b) → i = 5 ∧ b = 2 ∧ t = 1) := by omega

theorem chord (d : Nat) : 42*(d+1) ≤ 84 + 7*d*(d+1) := by
  by_cases h : d ≤ 2
  · have c : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases c with c|c|c <;> subst d <;> decide
  · have p := Nat.mul_le_mul_left (d-2) (show 3 ≤ d by omega)
    rw [Nat.sub_mul, Nat.sub_mul] at p
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_add d, Nat.mul_one]
    omega

theorem dense (n m a : Nat) (hn : 0 < n) (deg : 5*n ≤ 2*m)
    (avg : 42*n ≤ 84*a+7*m) : 9*n < 14*a+2*m := by omega

theorem inductionStep (n m a q v s t : Nat)
    (ih : 9*n ≤ 14*a+2*m+t) (drop : 9*v+t ≤ 14+2*s+q) :
    9*(n+v) ≤ 14*(a+1)+2*(m+s)+q := by omega

theorem sharp (n m a q d l : Nat) (p : 9*n ≤ 14*a+2*m+q)
    (slack : d+n = 3*a) (cap : m+l = 2*n) :
    n+6*l ≤ 14*d+3*q := by omega

#print axioms witness
#print axioms colour
#print axioms compatible
#print axioms noCycle
#print axioms saturated
#print axioms twoDrop
#print axioms threeDrop
#print axioms chord
#print axioms dense
#print axioms inductionStep
#print axioms sharp
end Referee


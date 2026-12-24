import Forward
namespace Sharp
variable {V : Type} {A U H R : List V} {e : V → V → Nat} {q a : Nat}

theorem cliqueOne (all : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → e x y = 1) : Upper e U 1 := by
  intro S o
  cases S with
  | nil => simp
  | cons x S =>
    cases S with
    | nil => simp
    | cons y L =>
      have ⟨ne,z⟩ := (List.pairwise_cons.mp o.2).1 y (by simp)
      have := all y (o.1 (by simp)) x (o.1 (by simp)) (Ne.symm ne)
      omega

theorem digonOne (s : Simple e) (l : U.length = 2) (m : M e U = 2) : Upper e U 1 := by
  match U with
  | [x,y] =>
    simp [M,arcs,tot,s.diag] at m
    have := s.unit x y
    have := s.unit y x
    apply cliqueOne
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl|rfl) b (rfl|rfl) h <;> first | contradiction | omega
  | [] | [_] | _::_::_::_ => simp at l

theorem triOne (s : Simple e) (t : Tri e U) : Upper e U 1 := by
  obtain ⟨l,m⟩ := t
  match U with
  | [x,y,z] =>
    simp [M,arcs,tot,s.diag] at m
    have := s.unit x y
    have := s.unit x z
    have := s.unit y x
    have := s.unit y z
    have := s.unit z x
    have := s.unit z y
    apply cliqueOne
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl|rfl|rfl) b (rfl|rfl|rfl) h <;> first | contradiction | omega
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at l

theorem tileUpper (s : Simple e) (t : Tiles e A) :
    ∃ b, Upper e A b ∧ 14*b + 2*M e A = 9*A.length := by
  induction t with
  | empty => exact ⟨0,finiteUpper [],rfl⟩
  | digon p l m z _ ih =>
    obtain ⟨b,ub,h⟩ := ih
    refine ⟨_,combine p (digonOne s l m) ub,?_⟩
    rw [len p,split e p,l,m,z]; omega
  | @pair G U T H p u v j z _ ih =>
    obtain ⟨b,ub,h⟩ := ih
    have pp : G.Perm ((U++T)++H) := by simpa using p
    have d : (U++T).Perm (U++T) := List.Perm.refl _
    refine ⟨_,combine pp (combine d (triOne s u) (triOne s v)) ub,?_⟩
    rw [len pp,split e pp,z,split e d,u.2,v.2,j,List.length_append,u.1,v.1]; omega

theorem tileConverse (s : Simple e) (r : Trim e A q R) (h : Tiles e R) :
    ∃ b, Upper e A b ∧ 14*b + 2*M e A + q = 9*A.length := by
  induction r with
  | stop => simpa using tileUpper s h
  | peel p tri c _ ih =>
    obtain ⟨b,ub,eq⟩ := ih h
    refine ⟨_,combine p (triOne s tri) ub,?_⟩
    rw [len p,split e p,tri.1,tri.2,c]; omega

-- No density cap. q is the count removed by any exhaustive peeling.
theorem full (s : Simple e) (n : A.Nodup) (r : Trim e A q R) (aMax : Maximum e A a) :
    9*A.length ≤ 14*a + 2*M e A + q ∧
    (9*A.length = 14*a + 2*M e A + q ↔ Tiles e R) := by
  obtain ⟨l,eq⟩ := structural s n r aMax.1
  refine ⟨l,eq,?_⟩
  intro t
  obtain ⟨b,ub,h⟩ := tileConverse s r t
  obtain ⟨S,o,z⟩ := aMax.2
  have := ub S o
  omega

-- Natural numbers, with both subtractions explicitly protected.
theorem capped (s : Simple e) (n : A.Nodup) (r : Trim e A q R) (aMax : Maximum e A a)
    (cap : M e A ≤ 2*A.length) :
    let k := A.length - a
    let L := 2*A.length - M e A
    let D := 2*A.length - 3*k
    3*k ≤ 2*A.length ∧ R.length+6*L ≤ 14*D ∧
    (R.length+6*L = 14*D ↔ Tiles e R) := by
  obtain ⟨l,h⟩ := full s n r aMax
  have w := (trimFacts r n aMax.1).2.2.1
  obtain ⟨S,o,z⟩ := aMax.2
  have := finiteUpper A S o
  dsimp only
  rw [← h]
  omega

#print axioms full
#print axioms capped
#print axioms maximumExists
#print axioms trim_exists
end Sharp

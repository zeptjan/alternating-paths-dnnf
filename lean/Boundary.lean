import Extremal
namespace Sharp
variable {V : Type} {e : V → V → Nat}
-- The unused-arc budget follows from the same degree deletion, without averaging.
theorem budget {A : List V} {a : Nat} (n : A.Nodup) (up : Upper e A a) :
    4*A.length ≤ 6*a + M e A := by
  by_cases z : A = []
  · rw [z]; simp
  obtain ⟨U,H,p,r,f,v,w⟩ := choice n z e
  obtain ⟨b,l,ub⟩ := lowerOne r n f up
  have sh : H.length < A.length := by
    obtain ⟨x,m,_⟩ := f
    have := List.length_pos_of_mem m
    rw [len r]; omega
  have h := budget (nd r n).2.1 ub
  have d : 4*U.length ≤ 6 + M e U + cut e U H := by
    by_cases t : 8 ≤ p
    · have := Nat.mul_le_mul_right U.length t; omega
    · have q : U.length=0 ∨ U.length=1 ∨ U.length=2 ∨ U.length=3 ∨ U.length=4 := by omega
      rcases q with q|q|q|q|q <;> rw [q] at v w ⊢ <;> omega
  rw [len r,split e r]; omega
termination_by A.length

theorem boundary {A : List V} (s : Simple e) (n : A.Nodup)
    (cap : M e A ≤ 2*A.length) :
    ∃ a q R, Maximum e A a ∧ Trim e A q R ∧
      let D := 3*a-A.length
      let L := 2*A.length-M e A
      A.length ≤ 3*a ∧ L ≤ 2*D ∧ R.length+6*L ≤ 14*D ∧
      (R.length+6*L = 14*D ↔ Tiles e R) := by
  obtain ⟨a,ma⟩ := maximumExists e A
  obtain ⟨q,R,t⟩ := trim_exists e A
  have w := budget n ma.1
  have m := (trimFacts t n ma.1).2.2.1
  obtain ⟨b,h⟩ := full s n t ma
  refine ⟨a,q,R,ma,t,?_⟩
  dsimp only
  rw [← h]; omega
#print axioms boundary
#print axioms tilesClean
end Sharp

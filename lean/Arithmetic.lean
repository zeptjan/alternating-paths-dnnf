import Std
namespace VBounds

-- Exact integer inequality used to price all lane sizes, including unequal ones.
theorem exponential (j : Nat) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ]; omega

theorem tangent (h t : Nat) :
    (t+1)*(h*2^h) ≤ t*2^t + h*(h*2^h) := by
  by_cases b : t < h
  · have := Nat.mul_le_mul_right (h*2^h) (show t+1 ≤ h by omega)
    omega
  · let j := t-h
    have e : t = j+h := by dsimp [j]; omega
    have q : (j+1)*(h*2^h) ≤ t*2^t := by
      calc
        _ ≤ 2^j * (h*2^h) := Nat.mul_le_mul_right _ (exponential j)
        _ = h*2^(j+h) := by rw [Nat.pow_add]; ac_rfl
        _ ≤ t*2^t := by rw [← e]; exact Nat.mul_le_mul_right _ (by omega)
    have d : t+1 = j+1+h := by omega
    rw [d, Nat.add_mul]
    omega

def cost (xs : List Nat) : Nat := (xs.map (fun t => t*2^t)).sum

theorem listBound (xs : List Nat) (h : Nat) :
    (xs.sum+xs.length)*(h*2^h) ≤ cost xs + xs.length*(h*(h*2^h)) := by
  induction xs with
  | nil => simp [cost]
  | cons t xs ih =>
    have e : cost (t::xs) = t*2^t + cost xs := by simp [cost]
    rw [e,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [show t+xs.sum+(xs.length+1) = t+1+(xs.sum+xs.length) by omega,Nat.add_mul]
    have := tangent h t
    omega

theorem price (xs : List Nat) (h : Nat) (wide : xs.length*h ≤ xs.sum) :
    xs.length*(h*2^h) ≤ cost xs := by
  have t := Nat.mul_le_mul_right (h*2^h) (Nat.add_le_add_right wide xs.length)
  rw [Nat.add_mul, Nat.mul_assoc xs.length h] at t
  have := listBound xs h
  omega

theorem capacity (xs : List Nat) (H N : Nat)
    (budget : cost xs ≤ N)
    (next : N < xs.length*((H+1)*2^(H+1))) : xs.sum < xs.length*(H+1) := by
  by_cases q : xs.length*(H+1) ≤ xs.sum
  case neg => omega
  have := price xs (H+1) q
  omega

theorem fits (h k N : Nat) (budget : k*((h+7)*2^(h+7)) ≤ N) :
    k*(84*h*2^h) ≤ N := by
  apply Nat.le_trans _ budget
  apply Nat.mul_le_mul_left
  rw [Nat.pow_add, show 2^7 = 128 by decide]
  rw [show (h+7)*(2^h*128) = ((h+7)*128)*2^h by ac_rfl]
  exact Nat.mul_le_mul_right _ (by omega)

-- Aggregate premises come from the random-order and degree arguments in the note.
theorem exceptions (outBad inBad bonus d : Nat)
    (outgoing : 4*outBad + 3*bonus ≤ 48*d)
    (incoming : inBad ≤ 12*d) : outBad + inBad + bonus ≤ 28*d := by omega

theorem stability (r deleted k n triangles d : Nat)
    (budget : deleted ≤ 28*d)
    (partition : n = 3*triangles + r + deleted)
    (slack : 2*n = 3*k + d)
    (acyclic : 5*triangles + 2*r + 5*k ≤ 5*n) :
    r + deleted ≤ 173*d := by omega

theorem remainingArcs (m n t r d : Nat)
    (edges : m < 2*n) (part : n = 3*t+r) (small : r ≤ 173*d) :
    m < 6*t + 346*d := by omega

-- Realise the exact feedback contribution using triples, pairs and isolated vertices.
theorem padding (n k : Nat) (feasible : 3*k ≤ 2*n) :
    ∃ a b c : Nat, 3*a+2*b+c=n ∧ 2*a+b=k ∧ b ≤ 1 ∧ 6*a+2*b ≤ 2*n := by
  refine ⟨k/2,k%2,n-(3*(k/2)+2*(k%2)),?_⟩
  omega

theorem split (n k R j : Nat) (big : 2 ≤ R)
    (dense : n ≤ R*k) (budget : (2*R-3)*j + 3*k ≤ 2*n) :
    j ≤ k ∧ R*j ≤ n ∧ 3*(k-j) ≤ 2*(n-R*j) := by
  have e : (2*R-3)*j + 3*j = 2*(R*j) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 3 ≤ 2*R),Nat.mul_assoc]
  have f : (2*R-3)*k + 3*k = 2*(R*k) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 3 ≤ 2*R),Nat.mul_assoc]
  have jk : j ≤ k := by
    by_cases g : k < j
    case neg => omega
    have := Nat.mul_lt_mul_of_pos_left g (by omega : 0 < 2*R-3)
    omega
  omega

#print axioms exponential
#print axioms tangent
#print axioms listBound
#print axioms price
#print axioms capacity
#print axioms fits
#print axioms exceptions
#print axioms stability
#print axioms remainingArcs
#print axioms padding
#print axioms split
end VBounds

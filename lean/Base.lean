import Std
namespace Sharp
variable {V : Type} (e : V → V → Nat)
-- Binary adjacency, zero diagonal. Vertex set specified separately.
structure Simple : Prop where
  diag : ∀ x, e x x = 0
  unit : ∀ x y, e x y ≤ 1

def tot (f : V → Nat) : List V → Nat
  | [] => 0
  | x::xs => f x + tot f xs
variable {f g : V → Nat} {A B C U H R : List V} {e}
theorem ta (f : V → Nat) (A B : List V) :
    tot f (A++B) = tot f A + tot f B := by
  induction A <;> simp [tot, *, Nat.add_assoc]
theorem tp (f : V → Nat) (h : A.Perm B) : tot f A = tot f B := by
  induction h with
  | nil => rfl
  | cons x p ih => rw [tot,tot,ih]
  | swap => simp only [tot]; omega
  | trans _ _ h k => exact h.trans k
theorem plus (f g : V → Nat) (A : List V) :
    tot (fun x => f x + g x) A = tot f A + tot g A := by
  induction A <;> simp [tot, *] <;> omega
theorem tc (h : ∀ x ∈ A, f x = g x) : tot f A = tot g A := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    rw [tot, tot,h x (by simp), ih (fun y hy => h y (by simp [hy]))]
theorem low (f : V → Nat) (A : List V) (p : Nat) (h : ∀ x ∈ A, p ≤ f x) :
    p*A.length ≤ tot f A := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    have := ih (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    rw [List.length_cons,Nat.mul_succ,tot]; omega
theorem small (f : V → Nat) (A : List V) (h : ∀ x, f x ≤ 1) : tot f A ≤ A.length := by
  induction A with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => have := h x; rw [List.length_cons,tot]; omega
theorem tle {x : V} (m : x ∈ A) (f : V → Nat) : f x ≤ tot f A := by
  induction A with
  | nil => simp at m
  | cons y ys ih =>
    rw [tot]; rcases List.mem_cons.mp m with rfl|h
    · omega
    · have := ih h; omega

variable (e)
def arcs (A B : List V) := tot (fun x => tot (e x) B) A
def M (A : List V) := arcs e A A
def cut (A B : List V) := arcs e A B + arcs e B A
def deg (A : List V) (x : V) := tot (e x) A + tot (fun y => e y x) A
theorem aa (A B C : List V) : arcs e (A++B) C = arcs e A C + arcs e B C := ta _ _ _
theorem ab (A B C : List V) : arcs e A (B++C) = arcs e A B + arcs e A C := by
  simp only [arcs,ta,plus]
theorem ap (h : A.Perm B) (C : List V) : arcs e A C = arcs e B C := tp _ h
theorem aq (h : A.Perm B) (C : List V) : arcs e C A = arcs e C B :=
  tc (fun _ _ => tp _ h)
theorem cp (h : A.Perm B) (C : List V) : cut e C A = cut e C B := by
  rw [cut,cut,ap e h,aq e h]
theorem ca (C A B : List V) : cut e C (A++B) = cut e C A + cut e C B := by
  simp only [cut,aa,ab]; omega
theorem cb (C A B : List V) : cut e (C++A) B = cut e C B + cut e A B := by
  simp only [cut,aa,ab]; omega
theorem symm (A B : List V) : cut e A B = cut e B A := Nat.add_comm _ _
theorem split (h : A.Perm (U++H)) :
    M e A = M e U + M e H + cut e U H := by
  unfold M; rw [ap e h,aq e h,aa,ab,ab,cut]; omega
theorem degsum (h : A.Perm (U++H)) : tot (deg e A) U = 2*M e U + cut e U H := by
  have flip (L : List V) : tot (fun x => tot (fun y => e y x) A) L = arcs e A L := by
    induction L with
    | nil =>
      have := ab e A [] []
      simp only [List.nil_append] at this
      rw [tot]; omega
    | cons x xs ih =>
      rw [tot, ih, show x::xs = [x]++xs from rfl, ab]
      simp [arcs,tot]
  unfold deg
  rw [plus,flip]
  change arcs e U A + arcs e A U = _
  rw [ap e h,aq e h,aa,ab,cut,M]; omega
theorem cross {x y : V} (hx : x ∈ A) (hy : y ∈ B) : e x y ≤ cut e A B := by
  have h := tle hx (fun z => tot (e z) B)
  change tot (e x) B ≤ arcs e A B at h
  exact Nat.le_trans (tle hy _) (Nat.le_trans h (Nat.le_add_right _ _))

def Tri (U : List V) := U.length = 3 ∧ M e U = 6
def Clean (A : List V) := ∀ T H, A.Perm (T++H) → Tri e T → 1 ≤ cut e T H
-- Repeatedly peel isolated triangles. The remainder has none.
inductive Trim : List V → Nat → List V → Prop
  | stop {A} : Clean e A → Trim A 0 A
  | peel {A T H q R} : A.Perm (T++H) → Tri e T → cut e T H = 0 →
      Trim H q R → Trim A (q+1) R
-- Components in the non-triangle remainder at equality.
inductive Tiles : List V → Prop
  | empty : Tiles []
  | digon {A U H} : A.Perm (U++H) → U.length = 2 → M e U = 2 →
      cut e U H = 0 → Tiles H → Tiles A
  | pair {A U T H} : A.Perm (U++(T++H)) → Tri e U → Tri e T →
      cut e U T = 1 → cut e (U++T) H = 0 → Tiles H → Tiles A
variable {e}
theorem reorder (p : A.Perm (U++H)) (r : H.Perm (B++C)) :
    A.Perm (B++(U++C)) := by
  refine (p.trans (r.append_left U)).trans ?_
  rw [← List.append_assoc,← List.append_assoc]
  exact List.perm_append_comm.append_right _
theorem nd (p : A.Perm (U++H)) (h : A.Nodup) :
    U.Nodup ∧ H.Nodup ∧ ∀ x ∈ U, ∀ y ∈ H, x ≠ y :=
  List.nodup_append.mp (p.nodup_iff.mp h)
theorem len (p : A.Perm (U++H)) : A.length = U.length + H.length :=
  p.length_eq.trans List.length_append
theorem trim_exists (e : V → V → Nat) (A : List V) : ∃ q R, Trim e A q R := by
  by_cases h : Clean e A
  · exact ⟨0,A,.stop h⟩
  unfold Clean at h
  simp only [Classical.not_forall] at h
  obtain ⟨T,H,p,t,c⟩ := h
  have : H.length < A.length := by rw [len p,t.1]; omega
  obtain ⟨q,R,d⟩ := trim_exists e H
  exact ⟨_,_,.peel p t (by omega) d⟩
termination_by A.length
end Sharp

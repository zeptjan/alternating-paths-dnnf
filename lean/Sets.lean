import Base
namespace Sharp
open Classical
variable {V : Type} {A B C U H R S : List V} {e : V → V → Nat} {q a b : Nat}
-- An induced acyclic set is enumerated without repetition in topological order.
def Order (e : V → V → Nat) (A S : List V) :=
  S ⊆ A ∧ S.Pairwise (fun x y => x ≠ y ∧ e y x = 0)
def Upper (e : V → V → Nat) (A : List V) (a : Nat) :=
  ∀ S, Order e A S → S.length ≤ a
def Maximum (e : V → V → Nat) (A : List V) (a : Nat) :=
  Upper e A a ∧ ∃ S, Order e A S ∧ S.length = a

theorem combine (p : A.Perm (U++H)) (x : Upper e U a) (y : Upper e H b) :
    Upper e A (a+b) := by
  intro S o
  let f := fun z => decide (z ∈ U)
  have l : Order e U (S.filter f) := by
    refine ⟨?_,o.2.filter f⟩
    intro z hz
    exact of_decide_eq_true (List.mem_filter.mp hz).2
  have r : Order e H (S.filter (fun z => !f z)) := by
    refine ⟨?_,o.2.filter _⟩
    intro z hz
    obtain ⟨m,n⟩ := List.mem_filter.mp hz
    simp [f] at n
    exact (List.mem_append.mp (p.subset (o.1 m))).resolve_left n
  rw [← (List.filter_append_perm f S).length_eq,List.length_append]
  exact Nat.add_le_add (x _ l) (y _ r)

theorem finiteUpper (A : List V) : Upper e A A.length := by
  induction A with
  | nil =>
    intro S h
    cases S with
    | nil => exact Nat.le_refl _
    | cons x xs => have := h.1 (List.mem_cons_self (a:=x) (l:=xs)); simp at this
  | cons x xs ih =>
    rw [List.length_cons,Nat.add_comm]
    refine combine (U:=[x]) (H:=xs) (List.Perm.refl _) ?_ ih
    intro S h
    cases S with
    | nil => simp
    | cons a l =>
      cases l with
      | nil => simp
      | cons b l =>
        have := (List.pairwise_cons.mp h.2).1 b (by simp)
        have ha : a ∈ [x] := h.1 (by simp)
        have hb : b ∈ [x] := h.1 (by simp)
        simp at ha hb
        exact False.elim (this.1 (ha.trans hb.symm))

theorem maximumExists (e : V → V → Nat) (A : List V) : ∃ a, Maximum e A a := by
  suffices ∀ n, Upper e A n → ∃ a, Maximum e A a from this _ (finiteUpper A)
  intro n
  induction n with
  | zero => exact fun h => ⟨0,h,[],⟨by simp,by simp⟩,rfl⟩
  | succ n ih =>
    intro h
    by_cases b : Upper e A n
    · exact ih b
    unfold Upper at b
    simp only [Classical.not_forall] at b
    obtain ⟨S,o,lt⟩ := b
    have := h S o
    exact ⟨_,h,S,o,by omega⟩

def Free (e : V → V → Nat) (U H : List V) :=
  ∃ x ∈ U, (∀ y ∈ H, e x y = 0) ∨ (∀ y ∈ H, e y x = 0)

theorem someFree (h : cut e U H < U.length) : Free e U H := by
  apply Classical.byContradiction
  intro bad
  have step : ∀ x ∈ U, 1 ≤ cut e [x] H := by
    intro x hx
    by_cases c : cut e [x] H = 0
    · exfalso
      apply bad
      refine ⟨x,hx,.inl ?_⟩
      intro y hy
      have := cross e (show x ∈ [x] by simp) hy
      omega
    · omega
  have add (L : List V) : tot (fun x => cut e [x] H) L = cut e L H := by
    induction L with
    | nil =>
      have := cb e [] [] H
      simp only [List.nil_append] at this
      rw [tot]; omega
    | cons x xs ih =>
      rw [tot, ih, show x::xs = [x]++xs from rfl,cb]
  have := low _ _ _ step
  rw [add] at this
  omega

theorem lowerOne (p : A.Perm (U++H)) (n : A.Nodup) (f : Free e U H) (h : Upper e A a) :
    ∃ b, a=b+1 ∧ Upper e H b := by
  obtain ⟨x,hx,d⟩ := f
  have ext (S) (o : Order e H S) : S.length+1 ≤ a := by
    have k : [x] ⊆ A := by
      intro z hz
      simp at hz
      subst z
      exact p.symm.subset (List.mem_append_left H hx)
    have l : S ⊆ A := fun _ m => p.symm.subset (List.mem_append_right U (o.1 m))
    have ne := (nd p n).2.2 x hx
    cases d with
    | inl d =>
      have t : Order e A (S++[x]) := by
        refine ⟨List.append_subset.mpr ⟨l,k⟩, List.pairwise_append.mpr ⟨o.2,by simp,?_⟩⟩
        intro y hy z hz
        simp at hz
        subst z
        exact ⟨Ne.symm (ne y (o.1 hy)),d y (o.1 hy)⟩
      simpa using h _ t
    | inr d =>
      have t : Order e A ([x]++S) := by
        refine ⟨List.append_subset.mpr ⟨k,l⟩, List.pairwise_append.mpr ⟨by simp,o.2,?_⟩⟩
        intro z hz y hy
        simp at hz
        subst z
        exact ⟨ne y (o.1 hy),d y (o.1 hy)⟩
      simpa using h _ t
  have := ext [] ⟨by simp,by simp⟩
  refine ⟨a-1,by omega,?_⟩
  intro S o
  have := ext S o
  omega

theorem trimFacts (t : Trim e A q R) (n : A.Nodup) (h : Upper e A a) :
    R.Nodup ∧ Clean e R ∧ A.length = R.length + 3*q ∧ M e A = M e R + 6*q ∧
    ∃ b, a = b+q ∧ Upper e R b := by
  induction t generalizing a with
  | stop clean => exact ⟨n,clean,by simp,by simp,a,by simp,h⟩
  | peel p tri c _ ih =>
    obtain ⟨a',eq,up⟩ := lowerOne p n (someFree (by rw [c,tri.1]; decide)) h
    obtain ⟨nr,cr,l,m,b,bq,ub⟩ := ih (nd p n).2.1 up
    refine ⟨nr,cr,?_,?_,b,by omega,ub⟩
    · rw [len p,tri.1]; omega
    · rw [split e p,tri.2]; omega

theorem loss {j : Nat}
    (c : ∀ T B, H.Perm (T++B) → Tri e T → j ≤ cut e U T + cut e T B)
    (t : Trim e H q R) : j*q ≤ cut e U H := by
  induction t with
  | stop => simp
  | @peel X T Y i Z r tr z _ ih =>
    have u := c T _ r tr
    have v : j*i ≤ cut e U Y := by
      apply ih
      intro D B s d
      have a := c _ _ (reorder r s) d
      rw [ca,symm e D T] at a
      have eq := cp e s T
      rw [ca,z] at eq
      omega
    rw [cp e r,ca,Nat.mul_succ]; omega
theorem losses {j : Nat} (p : A.Perm (U++H))
    (c : ∀ T B, A.Perm (T++B) → Tri e T → j ≤ cut e T B)
    (t : Trim e H q R) : j*q ≤ cut e U H := by
  apply loss _ t
  intro D B s d
  have := c _ _ (reorder p s) d
  rw [ca,symm e D U] at this
  exact this
end Sharp

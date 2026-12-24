import Sets
namespace Sharp
open Classical
variable {V : Type} {A U H : List V} {e : V → V → Nat}

theorem row (f : V → Nat) (u : ∀ y, f y ≤ 1) {x : V}
    (m : x ∈ U) (z : f x = 0) : tot f U + 1 ≤ U.length := by
  induction U with
  | nil => simp at m
  | cons y ys ih =>
    rw [tot,List.length_cons]
    rcases List.mem_cons.mp m with rfl|m
    · have := small f ys u; omega
    · have := u y; have := ih m; omega

theorem boundM (s : Simple e) (U : List V) :
    M e U + U.length ≤ U.length * U.length := by
  suffices ∀ L : List V, L ⊆ U → arcs e L U + L.length ≤ U.length * L.length from
    this U (fun _ h => h)
  intro L
  induction L with
  | nil => simp [arcs,tot]
  | cons x xs ih =>
    intro sub
    have := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
    have := row (e x) (s.unit x) (sub (by simp)) (s.diag x)
    rw [List.length_cons,Nat.mul_succ]
    unfold arcs at *
    rw [tot]; omega

theorem least (f : V → Nat) (ha : A ≠ []) :
    ∃ x ∈ A, ∀ y ∈ A, f x ≤ f y := by
  induction A with
  | nil => contradiction
  | cons x xs ih =>
    by_cases z : xs = []
    · subst xs; exact ⟨x,by simp,by simp⟩
    obtain ⟨y,m,w⟩ := ih z
    by_cases l : f x ≤ f y
    · refine ⟨x,by simp,?_⟩
      intro v h
      rcases List.mem_cons.mp h with rfl|t
      · exact Nat.le_refl _
      · exact Nat.le_trans l (w v t)
    · refine ⟨y,by simp [m],?_⟩
      intro v h
      rcases List.mem_cons.mp h with rfl|t
      · omega
      · exact w v t

theorem mark (f : V → Nat) (x : V) (n : A.Nodup) (m : x ∈ A) :
    ∃ U H, A.Perm (U++H) ∧ x ∈ U ∧ U.length ≤ tot f A+1 ∧ ∀ y ∈ H, f y = 0 := by
  let P := fun y => decide (y=x ∨ 0 < f y)
  refine ⟨A.filter P,A.filter (fun z => !P z),(List.filter_append_perm P A).symm,
    by simp [P,m],?_,?_⟩
  · have aux (L : List V) : L.Nodup →
        (L.filter P).length ≤ tot f L + (if x ∈ L then 1 else 0) := by
      induction L with
      | nil => simp [tot]
      | cons y ys ih =>
        intro d
        obtain ⟨ne,ds⟩ := List.nodup_cons.mp d
        specialize ih ds
        rw [List.filter_cons,tot]
        by_cases h : y = x
        · subst y; simp [ne,P] at ih; simp [P]; omega
        · simp only [List.mem_cons,Ne.symm h,false_or]
          split
          · rename_i a; simp [P,h] at a; rw [List.length_cons]; omega
          · omega
    simpa [m] using aux A n
  · intro y hy
    simp [P] at hy
    omega

theorem choice (n : A.Nodup) (nonempty : A ≠ []) (e : V → V → Nat) :
    ∃ U H p, A.Perm (U++H) ∧ Free e U H ∧
    2*U.length ≤ p+2 ∧ p*U.length ≤ 2*M e U + cut e U H := by
  obtain ⟨x,hx,l⟩ := least (deg e A) nonempty
  let p := deg e A x
  have useU (U H : List V) (r : A.Perm (U++H)) :
      p*U.length ≤ 2*M e U + cut e U H := by
    rw [← degsum e r]
    exact low _ _ _ (fun y hy => l y (r.symm.subset (List.mem_append_left H hy)))
  by_cases c : tot (e x) A ≤ tot (fun y => e y x) A
  · obtain ⟨U,H,r,m,b,z⟩ := mark (e x) x n hx
    exact ⟨U,H,p,r,⟨x,m,.inl z⟩,by unfold p deg; omega,useU U H r⟩
  · obtain ⟨U,H,r,m,b,z⟩ := mark (fun y => e y x) x n hx
    exact ⟨U,H,p,r,⟨x,m,.inr z⟩,by unfold p deg; omega,useU U H r⟩

theorem accounting (v i b p t : Nat) (pos : 0 < v) (sm : 2*v ≤ p+2)
    (d : p*v ≤ 2*i+b) (mx : i+v ≤ v*v)
    (pay : 3*t ≤ b) (tri : v = 3 → i = 6 → 3 ≤ b) :
    9*v+t < 14+2*(i+b) ∨ (v=2 ∧ i=2 ∧ b=0) := by
  by_cases u : 5 ≤ v
  · by_cases high : 9 ≤ p
    · have := Nat.mul_le_mul_right v high; omega
    · have vv : v=5 := by omega
      subst v; simp only [Nat.mul_comm p 5] at d; omega
  · have cases : v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> simp only [Nat.mul_comm p _] at d <;> omega

end Sharp

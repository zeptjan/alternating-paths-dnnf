import Degree
namespace Sharp
variable {V : Type} {A U H R : List V} {e : V → V → Nat} {q a : Nat}

theorem cleanBound {A : List V} {a : Nat} (s : Simple e) (n : A.Nodup) (c : Clean e A) (up : Upper e A a) :
    9*A.length ≤ 14*a + 2*M e A ∧
    (9*A.length = 14*a + 2*M e A → Tiles e A) := by
  by_cases emp : A = []
  · subst A; exact ⟨Nat.zero_le _, fun _ => .empty⟩
  have common : ∀ U H, A.Perm (U++H) → Free e U H →
      ∀ t R, Trim e H t R →
      9*A.length+14+2*(M e U+cut e U H) ≤
        14*a + 2*M e A + 9*U.length+t ∧
      (9*A.length+14+2*(M e U+cut e U H) =
        14*a + 2*M e A + 9*U.length+t → Tiles e R) := by
    intro U H p f t R z
    obtain ⟨b,ab,h⟩ := lowerOne p n f up
    obtain ⟨nr,cr,l,m,d,bd,dr⟩ := trimFacts z (nd p n).2.1 h
    have pr : R.length < A.length := by
      obtain ⟨x,hx,_⟩ := f
      have := List.length_pos_of_mem hx
      rw [len p]; omega
    obtain ⟨ineq,eq⟩ := cleanBound s nr cr dr
    rw [split e p,len p]
    exact ⟨by omega,fun h => eq (by omega)⟩
  by_cases light : ∃ U H, A.Perm (U++H) ∧ Tri e U ∧ cut e U H ≤ 2
  · obtain ⟨U,H,p,t,w⟩ := light
    obtain ⟨q,R,z⟩ := trim_exists e H
    have lo := c U H p t
    have pay := losses (j:=1) p c z
    have f : Free e U H := someFree (by rw [t.1]; omega)
    obtain ⟨bd,eq⟩ := common U H p f q R z
    rw [t.1,t.2] at bd eq
    refine ⟨by omega,?_⟩
    intro sharp
    have tile := eq (by omega)
    have h1 : q=1 := by omega
    have h2 : cut e U H = 1 := by omega
    generalize hr : R = Z at z
    cases z with
    | stop => omega
    | @peel _ T Y j _ r tri ct tail =>
      have hit := c _ _ (reorder p r) tri
      rw [ca,ct,symm e T U] at hit
      rw [cp e r,ca] at h2
      have ty : Tiles e Y := by
        cases tail with
        | stop => subst Z; exact tile
        | peel => omega
      exact .pair (p.trans (r.append_left U)) t tri (by omega) (by rw [cb]; omega) ty
  · have heavy : ∀ T B, A.Perm (T++B) → Tri e T → 3 ≤ cut e T B := by
      intro T B p t
      have : ¬cut e T B ≤ 2 := fun h => light ⟨T,B,p,t,h⟩
      omega
    obtain ⟨U,H,d,p,f,sm,w⟩ := choice n emp e
    obtain ⟨q,R,z⟩ := trim_exists e H
    have pay := losses p heavy z
    obtain ⟨bd,eq⟩ := common U H p f q R z
    have pos : 0 < U.length := by
      obtain ⟨x,m,_⟩ := f; exact List.length_pos_of_mem m
    rcases accounting _ _ _ _ _ pos sm w (boundM s U) pay
      (fun v i => heavy U H p ⟨v,i⟩) with lt|⟨l,m,r⟩
    · exact ⟨by omega,by omega⟩
    · refine ⟨by omega,?_⟩
      intro sharp
      have tile := eq (by omega)
      have h : q=0 := by omega
      cases z with
      | stop => exact .digon p l m r tile
      | peel => omega
termination_by A.length

theorem structural (s : Simple e) (n : A.Nodup) (t : Trim e A q R) (h : Upper e A a) :
    9*A.length ≤ 14*a+2*M e A+q ∧
    (9*A.length = 14*a+2*M e A+q → Tiles e R) := by
  obtain ⟨nr,cr,l,m,b,bq,ub⟩ := trimFacts t n h
  obtain ⟨w,z⟩ := cleanBound s nr cr ub
  exact ⟨by omega,fun _ => z (by omega)⟩
end Sharp

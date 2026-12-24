import Sharp
namespace Sharp
variable {V : Type} {A U H R T B : List V} {e : V → V → Nat}
-- This also shows that peeling cannot overlook a triangle in a listed equality graph.
theorem factor (n : T.Nodup) (sub : T ⊆ U) : ∃ L, U.Perm (T++L) := by
  induction T generalizing U with
  | nil => exact ⟨U,List.Perm.refl _⟩
  | cons x xs ih =>
    obtain ⟨l,r,h⟩ := List.append_of_mem (sub (List.mem_cons_self ..))
    have p : U.Perm (x::(l++r)) := h ▸ List.perm_middle
    obtain ⟨ne,d⟩ := List.nodup_cons.mp n
    obtain ⟨L,w⟩ := ih (U:=l++r) d (by
      intro y m
      rcases List.mem_cons.mp (p.subset (sub (List.mem_cons_of_mem _ m))) with rfl|t
      · contradiction
      · exact t)
    exact ⟨L,p.trans (w.cons x)⟩

theorem here (s : Simple e) (tri : Tri e T) {x y : V} (hx : x ∈ T) (hy : y ∈ T)
    (ne : x ≠ y) : e x y = 1 := by
  by_cases z : e x y = 0
  · have o : Order e T [y,x] := ⟨by simp [hx,hy],by simp [Ne.symm ne,z]⟩
    have := triOne s tri _ o; simp at this
  · have := s.unit x y; omega

theorem side (s : Simple e) (tri : Tri e T) (sub : T ⊆ U++H)
    (dis : ∀ x ∈ U, ∀ y ∈ H, x ≠ y)
    (c : cut e U H ≤ 1) : T ⊆ U ∨ T ⊆ H := by
  by_cases h : T ⊆ U
  · exact .inl h
  right
  intro x hx
  rcases List.mem_append.mp (sub hx) with m|m
  · exfalso
    apply h
    intro y hy
    rcases List.mem_append.mp (sub hy) with r|r
    · exact r
    · have xy := dis x m y r
      have h1 : e x y ≤ arcs e U H :=
        Nat.le_trans (tle r _) (tle m (fun z => tot (e z) H))
      have h2 : e y x ≤ arcs e H U :=
        Nat.le_trans (tle m _) (tle r (fun z => tot (e z) U))
      rw [here s tri hx hy xy] at h1
      rw [here s tri hy hx (Ne.symm xy)] at h2
      unfold cut at c
      omega
  · exact m

theorem shrink (n : A.Nodup) (p : A.Perm (U++H)) (r : A.Perm (T++B))
    (z : cut e T B = 0) (sub : T ⊆ H) :
    ∃ L, H.Perm (T++L) ∧ cut e T L = 0 ∧ cut e T U = 0 := by
  obtain ⟨L,w⟩ := factor (nd r n).1 sub
  have h : (T++B).Perm (T++(U++L)) := r.symm.trans (reorder p w)
  have cancel (P X Y : List V) (e : (P++X).Perm (P++Y)) : X.Perm Y := by
    induction P with
    | nil => exact e
    | cons x xs ih => exact ih e.cons_inv
  have b := cancel _ _ _ h
  rw [cp e b,ca] at z
  exact ⟨L,w,by omega,by omega⟩

theorem tilesClean (s : Simple e) (n : A.Nodup) (t : Tiles e A) : Clean e A := by
  induction t with
  | empty =>
    intro T B p h
    have := len p; rw [h.1] at this; simp at this; omega
  | @digon G U H p l _ z _ ih =>
    intro T B r h
    by_cases b : cut e T B = 0
    · have sub : T ⊆ U++H := fun _ m => p.subset (r.symm.subset (List.mem_append_left B m))
      rcases side s h sub (nd p n).2.2 (by omega) with u|v
      · obtain ⟨L,w⟩ := factor (nd r n).1 u
        have := len w; rw [h.1,l] at this; omega
      · obtain ⟨L,w,x,_⟩ := shrink n p r b v
        have := ih (nd p n).2.1 _ _ w h; omega
    · omega
  | @pair G U W H p tu tw j z _ ih =>
    intro T B r h
    by_cases b : cut e T B = 0
    · have pp : G.Perm ((U++W)++H) := by simpa using p
      have sub : T ⊆ (U++W)++H := fun _ m => pp.subset (r.symm.subset (List.mem_append_left B m))
      rcases side s h sub (nd pp n).2.2 (by omega) with u|v
      · have pu : G.Perm ((W++H)++U) := p.trans List.perm_append_comm
        have pw : G.Perm ((U++H)++W) := by
          have a := p.trans ((List.perm_append_comm (l₁:=W) (l₂:=H)).append_left U)
          simpa using a
        have same (X : List V) (l : X.length=3) (st : T ⊆ X) : X.Perm T := by
          obtain ⟨L,w⟩ := factor (nd r n).1 st
          have le := len w
          rw [l,h.1] at le
          have : L=[] := List.eq_nil_of_length_eq_zero (by omega)
          simpa [this] using w
        rcases side s h u (List.nodup_append.mp (nd pp n).1).2.2 (by omega) with a|a
        · obtain ⟨_,_,_,k⟩ := shrink n pu r b a
          rw [ca] at k
          rw [symm e U W,cp e (same U tu.1 a),symm e W T] at j
          omega
        · obtain ⟨_,_,_,k⟩ := shrink n pw r b a
          rw [ca] at k
          rw [cp e (same W tw.1 a),symm e U T] at j
          omega
      · obtain ⟨L,w,x,_⟩ := shrink n pp r b v
        have := ih (nd pp n).2.1 _ _ w h; omega
    · omega
end Sharp

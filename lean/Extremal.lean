import Components
namespace Sharp.Examples
-- Distinct first coordinates separate components. The second coordinate
-- selects a vertex of one of the two bidirected triples.
abbrev Pt := Nat × Nat
def adj (x y : Pt) : Nat :=
  if x.1=y.1 ∧ x.2 ≠ y.2 ∧ (x.2/3=y.2/3 ∨ (x.2=0 ∧ y.2=3)) then 1 else 0
theorem simple : Simple adj := by
  constructor
  · intro x; simp [adj]
  · intro x y; unfold adj; split <;> decide
def later (i : Nat) (L : List Pt) := ∀ x ∈ L, i ≤ x.1

theorem zero {A B : List Pt} (z : ∀ x ∈ A, ∀ y ∈ B, adj x y = 0) :
    arcs adj A B = 0 := by
  have aux (f : Pt → Nat) (L : List Pt) (h : ∀ x ∈ L, f x = 0) : tot f L = 0 := by
    induction L with
    | nil => rfl
    | cons x xs ih => rw [tot,h x (by simp),ih (fun y hy => h y (by simp [hy]))]
  exact aux _ _ (fun x hx => aux _ _ (z x hx))
theorem separate {i : Nat} {A B : List Pt}
    (m : ∀ x ∈ A, x.1=i) (l : later (i+1) B) (n : A.Nodup) (d : B.Nodup) :
    (A++B).Nodup ∧ cut adj A B = 0 ∧ later i (A++B) := by
  have neq (x) (hx : x ∈ A) (y) (hy : y ∈ B) : x.1 ≠ y.1 := by
    rw [m x hx]; have := l y hy; omega
  refine ⟨List.nodup_append.mpr ⟨n,d,fun x hx y hy h => neq x hx y hy (congrArg Prod.fst h)⟩,?_,?_⟩
  · unfold cut
    rw [zero (A:=A) (B:=B) (fun x hx y hy => by simp [adj,neq x hx y hy]),
        zero (A:=B) (B:=A) (fun y hy x hx => by simp [adj,Ne.symm (neq x hx y hy)])]
  · intro x h
    rcases List.mem_append.mp h with a|a
    · rw [m x a]; exact Nat.le_refl _
    · have := l x a; omega

def Made (i b c : Nat) := ∃ A : List Pt, A.Nodup ∧ Tiles adj A ∧ later i A ∧
  A.length = 2*b+6*c ∧ M adj A = 2*b+13*c

theorem pairs (i c : Nat) : Made i 0 c := by
  induction c generalizing i with
  | zero => exact ⟨[],by simp,.empty,by simp [later],rfl,rfl⟩
  | succ c ih =>
    obtain ⟨B,d,t,l,lenB,mB⟩ := ih (i+1)
    let U := [(i,0),(i,1),(i,2)]
    let W := [(i,3),(i,4),(i,5)]
    have u : Tri adj U := by simp [Tri,U,M,arcs,tot,adj]
    have w : Tri adj W := by simp [Tri,W,M,arcs,tot,adj]
    have j : cut adj U W = 1 := by simp [U,W,cut,arcs,tot,adj]
    obtain ⟨n,z,h⟩ := separate (A:=U++W) (by simp [U,W]) l (by simp [U,W]) d
    refine ⟨(U++W)++B,n,.pair (by simp [List.append_assoc]) u w j z t,h,?_,?_⟩
    · simp only [List.length_append,u.1,w.1]; omega
    · rw [Sharp.split adj (List.Perm.refl ((U++W)++B)),Sharp.split adj (List.Perm.refl (U++W)),u.2,w.2,j,z]; omega

theorem family (i b c : Nat) : Made i b c := by
  induction b generalizing i with
  | zero => exact pairs i c
  | succ b ih =>
    obtain ⟨B,d,t,l,lenB,mB⟩ := ih (i+1)
    let U := [(i,0),(i,1)]
    have u : M adj U = 2 := by simp [U,M,arcs,tot,adj]
    obtain ⟨n,z,h⟩ := separate (A:=U) (by simp [U]) l (by simp [U]) d
    refine ⟨U++B,n,.digon (List.Perm.refl _) rfl u z t,h,?_,?_⟩
    · rw [List.length_append,show U.length=2 from rfl]; omega
    · rw [Sharp.split adj (List.Perm.refl (U++B)),u,z]; omega

theorem attain (D L : Nat) (feas : L ≤ 2*D) :
    ∃ (A : List Pt) (a : Nat), A.Nodup ∧ Clean adj A ∧ Maximum adj A a ∧
      A.length+6*L = 14*D ∧ M adj A+L = 2*A.length ∧ 3*a = D+A.length := by
  obtain ⟨A,n,t,_,l,m⟩ := family 0 D (2*D-L)
  obtain ⟨a,u⟩ := maximumExists adj A
  have clean := tilesClean simple n t
  have eq := (full simple n (.stop clean) u).2.mpr t
  exact ⟨A,a,n,clean,u,by omega,by omega,by omega⟩
#print axioms attain
end Sharp.Examples

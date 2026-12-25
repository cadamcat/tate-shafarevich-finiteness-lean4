-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic

public section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u

theorem hoistAux {I : Obj} {α β : I → Sort u} {x : ∀ i, α i} {y : ∀ i, β i}
    (h : ∀ i, x i ≍ y i) : x ≍ y :=
  Function.hfunext rfl (by rintro i _ e; obtain rfl := eq_of_heq e; exact h i)






example {I : Obj} (D : I → Obj) (x : ∀ i, D i) (h : Petit D) (hx : Petit x) :
    Nonempty (∀ i, Subtype (· = x i)) := by
  (suffices q0 : ∀ (P : Probe) (r : Obj.El (Arr P.obj I)) (f : Obj.El (Arr I P.obj)), Nonempty ((i : Obj.El I) → { x_1 // x_1 = x (ieval r (ieval f i)) }) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := OnKernel.all (fun (q1 : Obj.El I) (q2 : Obj.El I) => trivial)
      have q4 := OnKernel.and (Petit.knotted h) (OnKernel.and (Petit.knotted hx) q3)
      have q26 := fun (q5 : Probe) (q6 : ∃ (u : Obj.El (Arr q5.obj I)) (r : Obj.El (Arr I q5.obj)), ∀ (i : Obj.El I), D (ieval u (ieval r i)) ≍ D i ∧ x (ieval u (ieval r i)) ≍ x i ∧ True) => have q24 := (fun (q7 : Obj.El (Arr q5.obj I))
        (q8 : ∃ r, ∀ (i : Obj.El I), D (ieval q7 (ieval r i)) ≍ D i ∧ x (ieval q7 (ieval r i)) ≍ x i ∧ True) => have q22 := (fun (q9 : Obj.El (Arr I q5.obj)) (q10 : ∀ (i : Obj.El I), D (ieval q7 (ieval q9 i)) ≍ D i ∧ x (ieval q7
        (ieval q9 i)) ≍ x i ∧ True) => have q16 := (fun (q11 : (i : Obj.El I) → Obj.El (D (ieval q7 (ieval q9 i)))) (q12 : (i : Obj.El I) → Obj.El (D (ieval q7 (ieval q9 i)))) (q13 : q11 ≍ q12) => have q14 := (@HEq.refl Prop (Nonempty
        ((i : Obj.El I) → { x // x = q11 i })) :); (@Eq.ndrec ((i : Obj.El I) → Obj.El (D (ieval q7 (ieval q9 i)))) q11 (fun x' => Nonempty ((i : Obj.El I) → { x // x = q11 i }) ≍ Nonempty ((i : Obj.El I) → { x // x = x' i })) q14 q12
        (eq_of_heq q13) :) :); have q18 := (hoistAux (fun (q17 : Obj.El I) => And.left (q10 q17)) :); have q20 := (fun (q19 : Obj.El I) => And.left (And.right (q10 q19)) :); have q21 := (@Eq.ndrec (Obj.El.{u_1} I → Obj.{u_2}) (fun i => D
        (ieval q7 (ieval q9 i))) (fun D' => ∀ (x : (i : Obj.El I) → Obj.El (D (ieval q7 (ieval q9 i)))) (x' : (i : Obj.El I) → Obj.El (D' i)), x ≍ x' → Nonempty ((i : Obj.El I) → { x_1 // x_1 = x i }) ≍ Nonempty
        ((i : Obj.El I) → { x // x = x' i })) q16 D (eq_of_heq q18) (fun i => x (ieval q7 (ieval q9 i))) x (hoistAux q20) :); (Eq.mp (eq_of_heq q21) (q0 q5 q7 q9) :) :); (@Exists.casesOn _ _ (fun x_1 => Nonempty
        ((i : Obj.El I) → { x_2 // x_2 = x i })) q8 q22 :) :); (@Exists.casesOn _ _ (fun x_1 => Nonempty ((i : Obj.El I) → { x_2 // x_2 = x i })) q6 q24 :)
      exact @Exists.casesOn _ _ (fun x_1 => Nonempty ((i : Obj.El I) → { x_2 // x_2 = x i })) (OnKernel.factor q4) q26); intro P r f)
  exact ⟨fun _ => ⟨_,rfl⟩⟩

theorem Knotted.proofs {I : Obj} {p : I → Prop} (x : ∀ i, p i) :
    Knotted x := OnKernel.all fun _ _ => proof_irrel_heq ..

end OAI.NumberTheory.RankCircuits.NSA

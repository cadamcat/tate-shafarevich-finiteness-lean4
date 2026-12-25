-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Bad
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Through

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

variable {T : Scale}

theorem tiny_weaker {x y : G.R} (hy : T.Tiny y.val) (n : 0 ≤ x) (e : x ≤ y) :
    T.Tiny x.val := by (set_option backward.isDefEq.respectTransparency false in
                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                        have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Scale.R.val x) fun h => Tropic.Op.sub q4
                          (Scale.R.val x) (Scale.R.val y)) }) 3 (Tropic.Op.sub q4 (Scale.R.val x) (Scale.R.val y)) 7 rfl rfl
                        have q6 := Tropic.Op.leSub q4 (Scale.R.val x) (Scale.R.val y)
                        have q7 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Scale.R.val x) (Scale.R.val y))) q6 (Iff.mp (@RTrop.le G x y) e)
                        have q8 := Tropic.Lin.ofGood _ _ _ (Scale.R.val x) _ _ _ q5 q7
                        have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Scale.R.val x) fun h => Tropic.Op.sub q4
                          (Scale.R.val x) (Scale.R.val y)) }) 0 (Scale.R.val y) 7 rfl rfl
                        have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v T) (Tropic.Step.one q4) (Scale.R.val y)) (Iff.refl (¬Grow (Scale.v T) 1 (Scale.R.val y))) hy
                        have q16 := @Iff.mp _ (Tropic.Good q4 true false (Scale.R.val x)) (@RTrop.le G 0 x) n
                        have q24 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Scale.R.val x) fun h => Tropic.Op.sub q4
                          (Scale.R.val x) (Scale.R.val y)) }) 1 (Tropic.Step.one q4) 7 rfl rfl
                        have q26 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Scale.R.val x) fun h => Tropic.Op.sub q4
                          (Scale.R.val x) (Scale.R.val y)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                        have q28 := fun (q1 : ¬Scale.Tiny T (Scale.R.val x)) => have q14 := (fun (q13 : ¬Tropic.Cmp q4 (Scale.v T) (Tropic.Step.one q4) (Scale.R.val x)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q18 := (fun
                          (q12 : Tropic.Good q4 true true (Scale.R.val x)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Step.sign_zero _ _ q16 q12) :); have q20 := (fun
                          (q2 : ¬Tropic.Promo q4 true (Scale.R.val x) (Scale.R.val y)) => have q10 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q9 q2) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 7 3))) q8 :); have q11 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _
                          (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q10 :); (Tropic.Lin.finish q4
                          ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.R.val y) fun h => Tropic.Step.one q4) (Tropic.fork q4 2 (fun h => Scale.R.val x) fun h => Tropic.Op.sub q4 (Scale.R.val x)
                          (Scale.R.val y)) }) true (Scale.R.val x) true (Tropic.Pack.spot (Nat.pow 7 2)) (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                          (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 7 3))))) q11 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q18 :) :); have q21 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q20) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
                          (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q15) :); have q23 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q21 q22 :); have q25 := (Tropic.Mag.plus _ _ _ _
                          (@Tropic.Mag.weak q4 _ _ _ _ _ q24 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ _ _ _
                          (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) _ _ q9 q21 q22 (@Tropic.Mag.twoMark q4 _)) :); have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q24 q15 q23 _ q25 q26 :); (Tropic.Mag.finish _ _ q27 :)
                        exact Classical.byContradiction q28)

theorem tiny_div_weaker {x y z : G.R} (hy : T.Tiny (y/z).val)
    (n : 0 ≤ x) (e : x ≤ y) (p : 0 ≤ z) :
    T.Tiny (x/z).val :=
  tiny_weaker hy (div_nonneg n p) (div_le_div_of_nonneg_right e p)

theorem tiny_fork {x y z : G.R} (n : 0 ≤ x) (m : 0 ≤ y) (l : 0 ≤ z) :
    T.Tiny ((x+y)/z).val ↔ T.Tiny (x/z).val ∧ T.Tiny (y/z).val := by
  constructor
  · exact fun t => ⟨tiny_div_weaker t n (le_add_of_nonneg_right m) l,
      tiny_div_weaker t m (le_add_of_nonneg_left n) l⟩
  · rintro ⟨a,b⟩; rw [add_div,Scale.R.val_add]; exact a.add b

variable (T) (a a' b b' c : O.Sub)

theorem apart_nn : 0 ≤ apart a a' :=
  add_nonneg (Sub.dim_nonneg _) (sub_nonneg.mpr (Sub.dim_le _))

theorem tiny_apart :
    T.Tiny (apart a a'/O.dim).val ↔
      T.Tiny ((a ⊓ a').dim / O.dim).val ∧
      T.Tiny ((O.dim - (a ⊔ a').dim)/O.dim).val :=
  tiny_fork (Sub.dim_nonneg _) (sub_nonneg.mpr (Sub.dim_le _)) O.dim_nonneg

theorem tiny_bad :
    T.Tiny (bad a a' b b' c / O.dim).val ↔
      (T.Tiny (apart a a' / O.dim).val ∧ T.Tiny (apart b b' / O.dim).val) ∧
      T.Tiny ((O.dim - ((a ⊓ b') ⊔ (a ⊓ b ⊓ c) ⊔ a').dim) / O.dim).val := by
  rw [bad,sup_assoc,sup_comm a',
    tiny_fork (add_nonneg (apart_nn ..) (apart_nn ..)) (sub_nonneg.mpr (Sub.dim_le _)) O.dim_nonneg,
    tiny_fork (apart_nn ..) (apart_nn ..) O.dim_nonneg]

theorem tiny_apart_pass {x y : V.Sector}
    (pos : 0 < O.dim) (tx : v.Tight x) (ty : v.Tight y) :
    T.Tiny (apart (v.pass x) (v.pass y) / O.dim).val ↔
      T.Tiny (v.mass (x ⊓ y)).val ∧ T.Tiny (1 - v.mass (x ⊔ y)).val := by
  rw [tiny_apart, mass,mass,v.pass_inf tx ty,v.pass_sup tx ty,sub_div,div_self pos.ne']

end OAI.NumberTheory.RankCircuits.XTR.Vertical

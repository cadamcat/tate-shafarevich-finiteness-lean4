-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Flux.Seat

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

/-- Positive, moderate and visible. -/
def RealSize (D : Scale) {G : Scale} (x : G.R) :=
  0 < x ∧ D.Mod x.val ∧ ¬ D.Tiny x.val

/-- Residue cardinal weights (use at indices in range). -/
def tier (z : Input) (n : ℕ) : z.G.R := z.G.res (Ej n)

theorem high_size (z : Input) [Regime z] : Ej 50 ≼ₐ[z.G.v] 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 50) q5) (@Iff.refl _) q2
   have q7 := Tropic.Step.cmp_link q4 (Scale.v (EjS 50)) (Ej 50) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
   let q8 := Tropic.Step.cost q4 (Scale.v (EjS 50))
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (EjS 50))) (Tropic.fork q4 3 (fun h => Ej 50) (Tropic.fork q4 4 (fun h => 2)
     fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) 1 q5 11 rfl rfl
   have q11 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q10)
   have q13 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q5 _ q10 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _
     (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q14 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (EjS 50))) (Tropic.fork q4 3 (fun h => Ej 50) (Tropic.fork q4 4 (fun h => 2)
     fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) 2 (Scale.v (EjS 50)) 11 rfl rfl
   have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (EjS 50))) (Tropic.fork q4 3 (fun h => Ej 50) (Tropic.fork q4 4 (fun h => 2)
     fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) 5 (Tropic.Op.sub q4 2 (Scale.v (EjS 50))) 11 rfl rfl
   have q16 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) (Tropic.Op.leSub q4 2 (Scale.v (EjS 50))) (Scale.two_le (EjS 50))
   have q19 := fun (q12 : ¬Tropic.Promo q4 true q5 (Scale.v (EjS 50))) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q12) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q15 q16) :);
     (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (EjS 50))) (Tropic.fork q4 3 (fun h => Ej 50) (Tropic.fork q4 4 (fun h => 2) fun h =>
        Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q17) 1 (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
   have q20 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q19)
   let q21 := Tropic.Step.two q4
   have q22 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ _ q10 (@Regime.high _ qi1) (Tropic.Step.cmp_link _ q21 _ _ q20 q7) (Tropic.Mag.rootMark q4 (Scale.v z.G))
   have q26 := fun (q24 : Tropic.Good q4 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q24)
   have q32 := fun (q23 : Tropic.Cmp q4 q21 q8 q5) => have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q8 11 rfl rfl) _ _ q10 q23 q26 (Tropic.Mag.twoMark q4 (Ej 0)) :); have q28 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q4 _ _ _ q11) _ q27 :); have q29 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q8 11 rfl rfl) _ q28 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q10 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6) q29 :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) q6 q7 _ q30
     (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q31 :)
   have q33 := Tropic.Mag.weak _ _ _ q21 _ _ (@Tropic.spot_intro q4 _ 0 q8 11 rfl rfl) _ _ q14 (Tropic.Step.cost_ub _ _ q32) q26 (Tropic.Mag.twoMark q4 (Scale.v z.G))
   have q34 := Tropic.Mag.ofUnit q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (EjS 50))) (Tropic.fork q4 3 (fun h => Ej 50) (Tropic.fork q4 4 (fun h => 2)
     fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) (Scale.v z.G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q11
   have q35 := Tropic.Mag.plus _ _ _ _ q22 _ q33
   have q36 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) (@Tropic.checked q4 _ _ 11 rfl rfl)
   have q37 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (EjS 50))) (Tropic.fork q4 3 (fun h => Ej 50) (Tropic.fork q4 4 (fun h => 2)
     fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) 3 (Ej 50) 11 rfl rfl
   have q38 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ q10 (And.right (EjS_cmp 50)) (Tropic.Step.cmp_z _ _ _ _ q6) q36
   have q39 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (EjS 50))) (Tropic.fork q4 3 (fun h => Ej 50) (Tropic.fork q4 4 (fun h => 2) fun h =>
     Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
   have q41 := fun (q1 : ¬Grow (Scale.v z.G) (Ej 50) 1) => have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q37 q1 q7 _ q38 q39 :); (Tropic.Mag.finish _ _ q40 :)
   exact Classical.byContradiction q41)

theorem tape_size (p : Job m) : RealSize compileScale p.V.dim := by
  have h : 0 < p.V.dim := by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1
                              have q2 := Input.instLightGMarks z
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Scale.R.val (Obj.dim p.V)
                              let q8 := Tropic.Step.one q4
                              have q9 := @Request.Valid.dim_visible _ _ _ qi1 _ (@ok _ qi1 m p)
                              have q11 := fun (q7 : ¬Tropic.Cmp q4 (Scale.v compileScale) q8 q5) => @Iff.mp _ (¬¬Grow (Scale.v compileScale) 1 q5) (@Iff.refl _) q9 (@Iff.mpr _ _ (@Iff.refl _) q7)
                              have q12 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                              have q13 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 5) q8) (@Iff.refl _) q12
                              have q14 := Tropic.Step.cmp_link q4 (Scale.v compileScale) (Ej 5) q8 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13)
                              have q15 := @Iff.mp _ (Tropic.Good q4 true false q5) (@RTrop.le z.G 0 (Obj.dim p.V)) (@Obj.dim_nonneg z.G (Input.sig z) m.C p.V)
                              have q17 := fun (q6 : Tropic.Good q4 true true q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q14 (Tropic.Step.sign_zero _ _ q15 q6)
                              have q18 := @Iff.mpr (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) q17
                              have q19 := fun (q1 : ¬0 < Obj.dim p.V) => q1 (Iff.mpr (@RTrop.lt z.G 0 (Obj.dim p.V)) q18)
                              exact Classical.byContradiction q19)
  exact ⟨h,p.ok.dim_mod,p.ok.dim_visible⟩

theorem target_size (p : Job m) (i) : RealSize compileScale (p.target i) :=
  ⟨p.ok.target_pos i,p.ok.target_mod i,p.ok.target_visible i⟩

theorem rate_size (p : Job m) (i) : payScale.Mod (p.rate i).val := p.ok.rate_mod i

theorem lip_size (m : Mill z) : (EjS 16).Mod m.lip.val ∧ Ej 14 ≤ m.lip.val := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   let q3 := Scale.R.val m.lip
   let q4 := Ej 14
   have q5 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
   have q6 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G (Input.L z)) (And.right q5)
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   let q10 := Input.L z - Scale.R.val (Scale.res z.G (Input.L z))
   have q11 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v z.G) q9 q10) (@Iff.refl _) q6
   have q13 := Tropic.Op.subRow q8 q3 (Scale.R.val (Scale.res z.G (Input.L z)))
   let q14 := Ej 15
   let q15 := Q 510000000
   let q16 := Tropic.Op.sub q8 (Ej 0) q14
   let q17 := Tropic.Op.sub q8 q4 q3
   let q18 : (Tropic.Basis q8) := { base := 31, env := Tropic.fork q8 8 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q9) (Tropic.fork q8 2 (fun h => q3) fun h => Tropic.Op.sub q8 q3 (Scale.R.val
                                      (Scale.res z.G (Input.L z))))) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => Scale.R.val (Scale.res z.G (Input.L z))) fun h => Input.L z) (Tropic.fork q8 6 (fun h => Tropic.Op.sub q8 q14 (Input.l z))
                                      (Tropic.fork q8 7 (fun h => Input.l z) fun h => q14)))) (Tropic.fork q8 12 (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => Tropic.Op.sub q8 (Ej 0) q15) fun h => q15) (Tropic.fork q8 11 (fun h => Ej 0)
     fun h => q16)) (Tropic.fork q8 14 (Tropic.fork q8 13 (fun h => Tropic.Op.sub q8 (Input.l z) (Input.L z)) fun h => Tropic.Step.cost q8 q4) (Tropic.fork q8 15 (fun h => q4) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 (Ej 0) q4)
     fun h => q17)))) }
   have q19 := Tropic.spot_intro q8 q18 3 (Tropic.Op.sub q8 q3 (Scale.R.val (Scale.res z.G (Input.L z)))) 31 rfl rfl
   have q20 := Tropic.spot_intro q8 q18 4 (Scale.R.val (Scale.res z.G (Input.L z))) 31 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ (Tropic.spot_intro q8 q18 2 q3 31 rfl rfl) q13
   have q22 := Tropic.spot_intro q8 q18 5 (Input.L z) 31 rfl rfl
   have q23 := Tropic.Op.subRow q8 (Input.L z) (Scale.R.val (Scale.res z.G (Input.L z)))
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q18 0 q10 31 rfl rfl) _ _ q20 _ _ q22 q23
   have q25 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzNeg _ _ _ q24)
   have q26 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q3 _) (@Iff.mp _ _ (@RTrop.eq _ _ _) (@Mill.lip_eq z m)))
   have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q19 q26)
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q17 _ (@Tropic.spot_intro q8 q18 17 q17 31 rfl rfl) q3 _ (Tropic.spot_intro q8 q18 2 q3 31 rfl rfl) q4 _
     (@Tropic.spot_intro q8 q18 15 q4 31 rfl rfl) (@Tropic.Op.subRow q8 q4 q3))) _ (@Tropic.Lin.rzPlus q8 q18 _ (@Tropic.Lin.rzNeg q8 q18 _ q21) _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 6 _ 31 rfl rfl) _ _
     (@Tropic.spot_intro q8 q18 7 _ 31 rfl rfl) q14 _ (@Tropic.spot_intro q8 q18 8 q14 31 rfl rfl) (@Tropic.Op.subRow q8 q14 _)))
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 9 _ 31 rfl rfl) q15 _ (@Tropic.spot_intro q8 q18 10 q15 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 11 _ 31 rfl rfl)
     (@Tropic.Op.subRow q8 _ q15))) _ q24
   have q33 := Tropic.Lin.rzPlus _ _ _ q32 _ (@Tropic.Lin.rzPlus q8 q18 _ (@Tropic.Lin.radd q8 q18 q16 _ (Tropic.spot_intro q8 q18 12 q16 31 rfl rfl) q14 _ (@Tropic.spot_intro q8 q18 8 q14 31 rfl rfl) _ _
     (@Tropic.spot_intro q8 q18 11 _ 31 rfl rfl) (@Tropic.Op.subRow q8 _ q14)) _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 13 _ 31 rfl rfl) _ _ q22 _ _ (@Tropic.spot_intro q8 q18 7 _ 31 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
   have q34 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q33)
   let q36 := Tropic.Step.two q8
   have q37 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 50 rfl)
   have q38 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 16) (Ej 50) q9) (@Iff.refl _) q37
   have q39 := Tropic.Step.cmp_link q8 (Scale.v z.G) (Ej 50) q9 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q38)
   have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q18 1 q9 31 rfl rfl)
   have q41 := Tropic.spot_intro q8 q18 14 (Tropic.Step.cost q8 q4) 31 rfl rfl
   have q42 := Tropic.Mag.marked _ _ _ _ _ q41 (Tropic.Mag.rootMark q8 q4)
   have q43 := Tropic.Mag.ofUnit _ _ q4 _ q40
   have q44 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
   have q45 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 0) q4 q9) (@Iff.refl _) q44
   have q46 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q18 15 q4 31 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q8 q4) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.twoMark q8 q4)
   have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 9 _ 31 rfl rfl) q15 _ (@Tropic.spot_intro q8 q18 10 q15 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 11 _ 31 rfl rfl)
     (@Tropic.Op.subRow q8 _ q15)) _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q16 _ (Tropic.spot_intro q8 q18 12 q16 31 rfl rfl) q14 _ (Tropic.spot_intro q8 q18 8 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 11 _ 31 rfl rfl)
     (@Tropic.Op.subRow q8 _ q14)))
   have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 16 _ 31 rfl rfl) q4 _ (Tropic.spot_intro q8 q18 15 q4 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 11 _ 31 rfl rfl) (@Tropic.Op.subRow q8 _ q4)) _
     (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 9 _ 31 rfl rfl) q15 _ (Tropic.spot_intro q8 q18 10 q15 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 11 _ 31 rfl rfl) (@Tropic.Op.subRow q8 _ q15)))
   have q54 := Tropic.spot_intro q8 q18 16 (Tropic.Op.sub q8 (Ej 0) q4) 31 rfl rfl
   have q55 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Ej 0) q4)) (Tropic.Op.leSub q8 (Ej 0) q4) (@And.left _ _ (@Ej_trigger _))
   have q56 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 (Ej 0) q15)) (Tropic.Op.eqSub q8 (Ej 0) q15) (And.left (And.right (Ej_trigger 50)))
   have q57 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q8 q18 9 _ 31 rfl rfl) (Tropic.Step.of_zero _ _ false q56)
   have q58 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q54 q55) (Tropic.Pack.spot (Nat.pow 31 9)) q57
   have q60 := fun (q50 : ¬Tropic.Promo q8 true q15 q4) => have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q18 15 q4 31 rfl rfl) q50 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q51)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q52 :); (Tropic.Lin.finish q8 q18 true q15 true (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro q8 q18 10 q15 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))
                                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 31 11)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.spot
                                                                      (Nat.pow 31 9)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q58) 0 (@Tropic.checked q8 q18 _ 31 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 _ q15) (@And.left _ _ (@Q_large _))) :)
   have q61 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60)
   have q64 := fun (q62 : Tropic.Good q8 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q15 true q62)
   have q65 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q18 10 q15 31 rfl rfl) _ _ (Tropic.spot_intro q8 q18 15 q4 31 rfl rfl) q61 q64 (Tropic.Mag.twoMark q8 q4)
   have q66 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 15 rfl)
   have q67 := @Iff.mp _ (¬Tropic.Cmp q8 q4 q14 q9) (@Iff.refl _) q66
   have q71 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))))))) 31 rfl rfl
   have q73 := fun (q49 : Tropic.Cmp q8 q36 q14 q15) => have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 8 q14 31 rfl rfl) _ _ (Tropic.spot_intro q8 q18 10 q15 31 rfl rfl) q49 (Tropic.Step.cmp_z _ _ _ _ q67)
     (Tropic.Mag.twoMark q8 q4) :); have q69 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q65 _ q68) :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q42) _ q69 :);
     have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 1 q9 31 rfl rfl) _ _ (Tropic.spot_intro q8 q18 8 q14 31 rfl rfl) q67 q39 _ q70 q71 :); (Tropic.Mag.finish _ _ q72 :)
   have q74 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q18 10 q15 31 rfl rfl) q73
   have q75 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q14 _ q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) q74
   have q77 := Tropic.Lin.ofGood _ _ false q14 true _ _ (@Tropic.spot_intro q8 q18 9 _ 31 rfl rfl) q56
   have q80 := fun (q47 : ¬Tropic.Cmp q8 q36 q14 q16) => have q76 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q18 12 q16 31 rfl rfl) q47 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 9))) q77 (Tropic.Pack.spot (Nat.pow 31 12)) q76 :); (Tropic.Lin.finish q8 q18 false q14 true (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro q8 q18 8 q14 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 31 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 31 11)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))
                                                                        (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q78) 0 (@Tropic.checked q8 q18 _ 31 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q67) :)
   have q81 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 8 q14 31 rfl rfl) _ _ (Tropic.spot_intro q8 q18 12 q16 31 rfl rfl) (Classical.byContradiction q80) (Tropic.Step.cmp_z _ _ _ _ q67) (Tropic.Mag.twoMark q8 q4)
   have q82 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) (Tropic.Step.cmp_z _ _ _ _ q67)
   have q86 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))))) 31 rfl rfl
   have q88 := fun (q35 : Tropic.Cmp q8 q36 q16 q4) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q18 12 q16 31 rfl rfl) _ _ (Tropic.spot_intro q8 q18 15 q4 31 rfl rfl) q35 q82 (Tropic.Mag.twoMark q8 q4) :);
     have q84 := (Tropic.Mag.plus _ _ _ _ q46 _ (Tropic.Mag.plus _ _ _ _ q81 _ q83) :); have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q42) _ q84 :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q18 1 q9 31 rfl rfl) _ _ (Tropic.spot_intro q8 q18 8 q14 31 rfl rfl) q67 q39 _ q85 q86 :); (Tropic.Mag.finish _ _ q87 :)
   have q89 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q18 15 q4 31 rfl rfl) q88
   have q90 := Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q89
   have q92 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q3 _) (@Iff.mp _ _ (@RTrop.eq _ _ _) (@Mill.lip_eq z m)))
   have q96 := fun (q94 : ¬Tropic.Good q8 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q94)
   have q97 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q8 q18 10 q15 31 rfl rfl) (Classical.byContradiction q96)
   have q98 := Tropic.spot_intro q8 q18 6 (Tropic.Op.sub q8 q14 (Input.l z)) 31 rfl rfl
   have q99 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q14 (Input.l z))) (Tropic.Op.leSub q8 q14 (Input.l z)) (@Regime.discount _ qi1)
   have q100 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q98 q99) (Tropic.Pack.spot (Nat.pow 31 10)) q97
   have q103 := Tropic.Mag.strong _ _ (Scale.v z.G) _ _ _ (Tropic.spot_intro q8 q18 1 q9 31 rfl rfl) _ _ (Tropic.spot_intro q8 q18 8 q14 31 rfl rfl) q67 q39
   have q106 := fun (q101 : Tropic.Promo q8 true q16 q10) => have q102 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q101) q82 :); have q104 := (Tropic.Mag.plus _ _ _ _ q103 _ (@Tropic.Mag.plus q8 q18 _ _
     (@Tropic.Mag.weak q8 q18 _ q36 q14 _ (Tropic.spot_intro q8 q18 8 q14 31 rfl rfl) q16 _ (Tropic.spot_intro q8 q18 12 q16 31 rfl rfl) (Classical.byContradiction q80) (Tropic.Step.cmp_z _ _ _ _ q67) (@Tropic.Mag.twoMark q8 _)) _
     (@Tropic.Mag.weak q8 q18 _ q36 q16 _ (Tropic.spot_intro q8 q18 12 q16 31 rfl rfl) q10 _ (Tropic.spot_intro q8 q18 0 q10 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q101) q82 (@Tropic.Mag.twoMark q8 _))) :);
     have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q10 31 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q9 31 rfl rfl) q11 q102 _ q104 (@Tropic.checked q8 q18 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q105 :)
   have q107 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q10 31 rfl rfl) q106
   have q108 := Tropic.spot_intro q8 q18 13 (Tropic.Op.sub q8 (Input.l z) (Input.L z)) 31 rfl rfl
   have q109 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Input.l z) (Input.L z))) (Tropic.Op.leSub q8 (Input.l z) (Input.L z)) (And.left q5)
   have q110 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q107 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q108 q109)
   have q111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 9)) (@Tropic.Lin.ofGood q8 q18 _ q16 _ _ _ (@Tropic.spot_intro q8 q18 9 _ 31 rfl rfl) (Tropic.Step.of_zero _ _ false q56)) _ q110
   have q116 := fun (q113 : Tropic.Good q8 true false q16) => have q114 := (Tropic.Step.sign_zero _ _ q113 (@Iff.mp _ _ (@Tropic.Op.leSub q8 _ q14) (@And.left _ _ (@Ej_trigger _))) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) (Tropic.Step.cmp_z _ _ _ _ q67) q114 :)
   have q118 := fun (q30 : ¬Tropic.Promo q8 false q16 q17) => have q91 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q18 17 q17 31 rfl rfl) q30 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 17)) q91
     (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q19 q92) :); have q112 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q90 _ q93) _ (Tropic.Lin.plus _ _ _ _ _ q100 _ q111) :);
     (Tropic.Lin.finish q8 q18 true q16 false (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q8 q18 12 q16 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot
        (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 10)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17))
        (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))))) q112 0 (@Tropic.checked q8 q18 _ 31 rfl rfl) q116 :)
   have q119 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q118)
   have q120 := @Iff.mpr _ (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q4 q3) (Tropic.Step.sign_cover _ _ q119)
   have q124 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q18 _ _ q98 _ _ (@Tropic.spot_intro q8 q18 7 _ 31 rfl rfl) q14 _ (Tropic.spot_intro q8 q18 8 q14 31 rfl rfl) (@Tropic.Op.subRow q8 q14 _)) _ (@Tropic.Lin.rzNeg q8 q18 _
     (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 9 _ 31 rfl rfl) q15 _ (Tropic.spot_intro q8 q18 10 q15 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 11 _ 31 rfl rfl) (@Tropic.Op.subRow q8 _ q15)))
   have q125 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ q21) _ q124
   have q126 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzPlus q8 q18 _ (@Tropic.Lin.radd q8 q18 q16 _ (Tropic.spot_intro q8 q18 12 q16 31 rfl rfl) q14 _ (Tropic.spot_intro q8 q18 8 q14 31 rfl rfl) _ _
     (@Tropic.spot_intro q8 q18 11 _ 31 rfl rfl) (@Tropic.Op.subRow q8 _ q14)) _ (@Tropic.Lin.radd q8 q18 _ _ q108 _ _ q22 _ _ (@Tropic.spot_intro q8 q18 7 _ 31 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
   have q127 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q125 _ q126)
   have q130 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q19 q92) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q98 q99)
   have q131 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q97 (Tropic.Pack.spot (Nat.pow 31 9)) (@Tropic.Lin.ofGood q8 q18 _ q16 _ _ _ (@Tropic.spot_intro q8 q18 9 _ 31 rfl rfl) (Tropic.Step.of_zero _ _ false q56))
   have q134 := fun (q123 : ¬Tropic.Promo q8 true q16 q3) => have q128 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q18 2 q3 31 rfl rfl) q123 :); have q129 := (Tropic.Lin.plus _ _ _ _ _ q127 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 2))) q128 :); have q132 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q129 _ q130) _ (Tropic.Lin.plus _ _ _ _ _ q131 _ q110) :);
     (Tropic.Lin.finish q8 q18 true q16 false (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro q8 q18 12 q16 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 10)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))))) q132 0 (@Tropic.checked q8 q18 _ 31 rfl rfl) q116 :)
   have q135 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q134)
   have q143 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q134)
   have q150 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))) 31 rfl rfl
   have q152 := fun (q1 : ¬(Scale.Mod (EjS 16) q3 ∧ q4 ≤ q3)) => have q122 := (fun (q29 : Tropic.Cmp q8 (Scale.v (EjS 16)) q3 q9) => q1 (@And.intro (Scale.Mod (EjS 16) q3) _ q29 q120) :); have q140 := (fun (q28 : Tropic.Promo q8 true q3
     (Input.L z)) => have q136 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q28) (Tropic.Step.cmp_link _ q36 _ _ q135 q82) :); have q137 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q8 q18 1 q9 31 rfl rfl)
     (@Regime.lip_bound _ qi1) q136 (Tropic.Mag.rootMark q8 (Scale.v (EjS 16))) :); have q138 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q18 2 q3 31 rfl rfl) _ _ q22 (Tropic.Step.promo_cmp _ _ _ _ q28)
     (Tropic.Step.cmp_link _ q36 _ _ q135 q82) (Tropic.Mag.twoMark q8 (Scale.v (EjS 16))) :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 1 q9 31 rfl rfl) _ _ (Tropic.spot_intro q8 q18 2 q3 31 rfl rfl) q122 q39 _
     (Tropic.Mag.plus _ _ _ _ q137 _ q138) (@Tropic.checked q8 q18 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q139 :) :); have q145 := (fun (q12 : ¬Tropic.Promo q8 false q3 q10) => have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q18 0 q10 31 rfl rfl) q12 :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q22 q140) (Tropic.Pack.spot (Nat.pow 31 0)) q141 :);
     (Tropic.Lin.finish q8 q18 true q3 true (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro q8 _ 2 q3 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.spot (Nat.pow 31 0))))
     (Tropic.Lin.plus _ _ _ _ _ q27 _ q142) 0 (@Tropic.checked q8 q18 _ 31 rfl rfl) q143 :) :); have q146 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q145) :); have q147 := (Tropic.Step.cmp_link _ q36 _ _ q146
     (Tropic.Step.cmp_link _ q36 _ _ q135 q82) :); have q148 := (Tropic.Mag.strong _ _ (Scale.v z.G) _ _ _ (Tropic.spot_intro q8 q18 1 q9 31 rfl rfl) _ _ (Tropic.spot_intro q8 q18 2 q3 31 rfl rfl) q122 q39 :);
     have q149 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q18 2 q3 31 rfl rfl) _ _ (Tropic.spot_intro q8 q18 0 q10 31 rfl rfl) q146 (Tropic.Step.cmp_link _ q36 _ _ q135 q82) (Tropic.Mag.twoMark q8 (Scale.v z.G)) :);
     have q151 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q18 0 q10 31 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q9 31 rfl rfl) q11 q147 _ (Tropic.Mag.plus _ _ _ _ q148 _ q149) q150 :); (Tropic.Mag.finish _ _ q151 :)
   exact Classical.byContradiction q152)

theorem discount_size (m : Mill z) : payScale.Tiny m.δ.val ∧ 0 ≤ m.δ := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   let q3 := Scale.R.val m.δ
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Ej 15
   let q9 := Scale.v z.G
   let q10 := Tropic.Step.one q6
   have q11 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
   let q12 := Ej 0
   let q13 := Ej 14
   have q14 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q13 q10) (@Iff.refl _) q11
   have q15 := Tropic.Step.cmp_link q6 (Scale.v payScale) q13 q10 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
   let q16 := (Input.l z)⁻¹
   let q17 := Tropic.Step.cost q6 (Scale.v payScale)
   let q18 := Q 510000000
   have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q20 := Input.d z - Scale.R.val (Scale.res z.G (Input.d z))
   let q21 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 11 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q7 (Input.l z)) (Tropic.fork q6 1 (fun h => Input.l z) fun h => q7)) (Tropic.fork q6 3
                                      (fun h => Tropic.Op.sub q6 (Input.d z) q16) (Tropic.fork q6 4 (fun h => q16) fun h => Input.d z))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 (Input.l z) (Input.L z))
                                      (Tropic.fork q6 7 (fun h => Input.L z) fun h => q10)) (Tropic.fork q6 9 (fun h => q17) (Tropic.fork q6 10 (fun h => Scale.v payScale) fun h => q3)))) (Tropic.fork q6 17 (Tropic.fork q6 14
     (Tropic.fork q6 12 (fun h => q18) (Tropic.fork q6 13 (fun h => q13) fun h => Tropic.Step.cost q6 q12)) (Tropic.fork q6 15 (fun h => q12) (Tropic.fork q6 16 (fun h => Tropic.Op.sub q6 q12 q18) fun h => 2))) (Tropic.fork q6 20
     (Tropic.fork q6 18 (fun h => Tropic.Op.sub q6 2 (Scale.v payScale)) (Tropic.fork q6 19 (fun h => Tropic.Op.sub q6 q3 (Scale.R.val (Scale.res z.G (Input.d z)))) fun h => Scale.R.val (Scale.res z.G (Input.d z)))) (Tropic.fork q6 22
     (Tropic.fork q6 21 (fun h => q20) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 23 (fun h => Ej 50) fun h => Tropic.Op.sub q6 q12 q7)))) }
   have q22 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl)
   have q23 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q22) 2
   have q24 := Tropic.spot_intro q6 q21 1 (Input.l z) 15 rfl rfl
   have q25 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 15 rfl)
   have q26 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q7 q10) (@Iff.refl _) q25
   let q27 := Tropic.Step.two q6
   have q31 := Tropic.Mag.strong _ _ q9 _ _ _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 2 q7 15 rfl rfl) q26 q15
   have q32 := Tropic.spot_intro q6 q21 5 (Input.d z) 15 rfl rfl
   have q35 := Tropic.spot_intro q6 q21 3 (Tropic.Op.sub q6 (Input.d z) q16) 15 rfl rfl
   have q36 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q16) (@Input.d_eq z))
   have q37 := Tropic.Lin.ofGood _ _ _ (Input.d z) _ _ _ q35 q36
   have q41 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 _ _ q35 q16 _ (Tropic.spot_intro q6 q21 4 q16 15 rfl rfl) _ _ q32 (@Tropic.Op.subRow q6 _ q16)))
   have q42 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q16) (@Input.d_eq z))
   have q65 := Tropic.spot_intro q6 q21 20 (Scale.R.val (Scale.res z.G (Input.d z))) 15 rfl rfl
   have q66 := Tropic.Op.subRow q6 (Input.d z) (Scale.R.val (Scale.res z.G (Input.d z)))
   have q67 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q21 21 q20 15 rfl rfl) _ _ q65 _ _ q32 q66
   have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 19 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 20 _ 15 rfl rfl) q3 _ (@Tropic.spot_intro q6 q21 11 q3 15 rfl rfl)
     (@Tropic.Op.subRow q6 q3 _))) _ q67
   have q71 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzPlus q6 q21 _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 19 _ 15 rfl rfl) _ _ q65 q3 _ (Tropic.spot_intro q6 q21 11 q3 15 rfl rfl) (@Tropic.Op.subRow q6 q3 _)) _
     (@Tropic.Lin.rzNeg q6 q21 _ q67))
   have q72 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 _) (@Iff.mp _ _ (@RTrop.eq _ _ _) (@Mill.δ_eq z m)))
   have q73 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q21 19 _ 15 rfl rfl) q72
   have q74 := Tropic.Lin.plus _ _ _ _ _ q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 19))) q73
   have q76 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q22) 2
   have q84 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q22)
   have q85 := Tropic.spot_intro q6 q21 10 (Scale.v payScale) 15 rfl rfl
   have q87 := Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q22)
   have q90 := fun (q88 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q88)
   have q95 := Tropic.spot_intro q6 q21 14 (Tropic.Step.cost q6 q12) 15 rfl rfl
   have q96 := Tropic.Mag.marked _ _ _ _ _ q95 (Tropic.Mag.rootMark q6 q12)
   have q97 := Tropic.Mag.ofUnit _ _ q12 _ q22
   have q99 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) q18 _ (Tropic.spot_intro q6 q21 12 q18 15 rfl rfl) q12 _
     (Tropic.spot_intro q6 q21 15 q12 15 rfl rfl) (@Tropic.Op.subRow q6 q12 q18)))
   have q101 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q12 q18)) (Tropic.Op.eqSub q6 q12 q18) (And.left (And.right (Ej_trigger 0)))
   have q102 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ false q101)
   have q105 := fun (q98 : ¬Tropic.Promo q6 true q18 q12) => have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q21 15 q12 15 rfl rfl) q98 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 15))) q100 (Tropic.Pack.spot (Nat.pow 15 16)) q102 :); (Tropic.Lin.finish q6 q21 true q18 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q6 q21 12 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Pack.spot (Nat.pow 15 16)))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q103) 0
                                                                           (@Tropic.checked q6 q21 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q18) (@And.left _ _ (@Q_large _))) :)
   have q106 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q105)
   have q109 := fun (q107 : Tropic.Good q6 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q6 true true q18) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q18) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q18 true q107)
   have q110 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q21 15 q12 15 rfl rfl) _ _ q95 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_link _ q27 _ _ q106 q109) (Tropic.Mag.twoMark q6 q12)
   have q114 := fun (q94 : Tropic.Cmp q6 q27 q13 q18) => have q111 := (Tropic.Mag.plus _ _ _ _ q110 _ (@Tropic.Mag.plus q6 q21 q12 _ (@Tropic.Mag.weak q6 q21 q12 q27 q18 _ (Tropic.spot_intro q6 q21 12 q18 15 rfl rfl) q12 _
     (Tropic.spot_intro q6 q21 15 q12 15 rfl rfl) q106 q109 (Tropic.Mag.twoMark q6 q12)) _ (@Tropic.Mag.weak q6 q21 q12 q27 q13 _ (Tropic.spot_intro q6 q21 13 q13 15 rfl rfl) q18 _ (Tropic.spot_intro q6 q21 12 q18 15 rfl rfl) q94
     (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q6 q12))) :); have q112 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q97 _ q96) _ q111 :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 13 q13 15 rfl rfl) q14 q15 _ q112 (@Tropic.checked q6 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q113 :)
   have q115 := Tropic.Mag.strong _ _ q27 _ _ _ (Tropic.spot_intro q6 q21 12 q18 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 13 q13 15 rfl rfl) q114 q109
   have q116 := @Iff.mp _ (¬Tropic.Cmp q6 q27 q18 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q117 := Tropic.checked q6 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))))) 15 rfl rfl
   have q119 := fun (q86 : Tropic.Cmp q6 q27 q17 q10) => have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 9 q17 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) q86 q90 (Tropic.Mag.rootMark q6 q27) :);
     have q92 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q21 9 q17 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q87 _ q91) (@Tropic.checked q6 q21 _ 15 rfl rfl) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q21 13 q13 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q14) q92 :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 12 q18 15 rfl rfl) q116 q15 _ (Tropic.Mag.plus _ _ _ _ q93 _ q115) q117 :); (Tropic.Mag.finish _ _ q118 :)
   have q120 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q21 9 q17 15 rfl rfl) _ _ q85 (Tropic.Step.cost_ub _ _ q119) q90 (Tropic.Mag.twoMark q6 q13)
   have q122 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q6 q21 _ (@Tropic.Lin.rscale q6 q21 _ _ (@Tropic.spot_intro q6 q21 17 _ 15 rfl rfl) q10 _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
     (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 18 _ 15 rfl rfl) _ _ q85 _ _ (@Tropic.spot_intro q6 q21 17 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q123 := Tropic.spot_intro q6 q21 18 (Tropic.Op.sub q6 2 (Scale.v payScale)) 15 rfl rfl
   have q124 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v payScale))) (Tropic.Op.leSub q6 2 (Scale.v payScale)) (Scale.two_le (EjS 14))
   have q127 := fun (q121 : ¬Tropic.Promo q6 true q10 (Scale.v payScale)) => have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q85 q121) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q123 q124) :); (Tropic.Lin.finish q6 q21 true q10 true (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 15 8)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 18)) (Tropic.Pack.spot (Nat.pow 15 10)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 15 18))))) (Tropic.Lin.plus _ _ _ _ _ q122 _ q125) 1 (@Tropic.checked q6 q21 _ 15 rfl rfl) (Tropic.Step.pos_one q6) :)
   have q128 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127)
   have q129 := Tropic.Mag.weak _ _ _ _ _ _ q85 _ _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q27 _ _ q128 q15) (Tropic.Mag.rootMark q6 q13)
   have q130 := Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q120 _ q129)
   have q131 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q21 9 q17 15 rfl rfl) _ q130 (@Tropic.checked q6 q21 _ 15 rfl rfl)
   have q145 := Tropic.Mag.weak _ _ _ _ _ _ q85 _ _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q27 _ _ q128 q15) (@Tropic.Mag.rightMark q6 _ q9 q13 (@Tropic.Mag.leftMark q6 _ _ q7
     (@Tropic.Mag.rootMark q6 _)))
   have q146 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q21 _ q27 q17 _ (Tropic.spot_intro q6 q21 9 q17 15 rfl rfl) _ _ q85 (Tropic.Step.cost_ub _ _ q119) q90 (@Tropic.Mag.twoMark q6 _)) _ q145
   have q147 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q21 _ _ (Tropic.Mag.negUnit _ _ _ q22)) _ q146
   have q148 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q21 9 q17 15 rfl rfl) _ q147 (@Tropic.checked q6 q21 _ 15 rfl rfl)
   have q152 := Tropic.spot_intro q6 q21 22 (Tropic.Step.cost q6 q7) 15 rfl rfl
   have q153 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q9 q13) q7)
   have q154 := Tropic.Mag.marked _ _ _ _ _ q152 (Tropic.Mag.rightMark _ _ _ _ q153)
   have q155 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q9 q13) q7)
   have q156 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q21 2 q7 15 rfl rfl) _ _ q152 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q26) q155
   have q157 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q21 _ _ q22) _ (Tropic.Mag.plus _ _ _ _ q154 _ q156)
   have q158 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 2 q7 15 rfl rfl) q26 q15 _ q157 (@Tropic.checked q6 q21 _ 15 rfl rfl)
   have q159 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 15) 50 rfl)
   have q160 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Ej 50) q10) (@Iff.refl _) q159
   have q161 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 23 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q160) (@Tropic.Mag.leftMark q6 _ q9 q13
     (@Tropic.Mag.leftMark q6 _ _ q7 q153))
   have q162 := Tropic.checked q6 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 23))))) 15 rfl rfl
   have q163 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 23 (Ej 50) 15 rfl rfl) q160 q15 _ q161 q162
   have q168 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 _) (@Iff.mp _ _ (@RTrop.eq _ _ _) (@Mill.δ_eq z m)))
   have q169 := Tropic.Lin.ofGood _ _ _ (Input.d z) _ _ _ (@Tropic.spot_intro q6 q21 19 _ 15 rfl rfl) q168
   have q176 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q22)
   have q177 := Tropic.spot_intro q6 q21 7 (Input.L z) 15 rfl rfl
   have q178 := And.right (@And.right _ _ (@And.right _ _ (@Input.j_size z)))
   have q180 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q21 _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 0 _ 15 rfl rfl) _ _ q24 q7 _ (Tropic.spot_intro q6 q21 2 q7 15 rfl rfl) (@Tropic.Op.subRow q6 q7 _)) _
     (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 6 _ 15 rfl rfl) _ _ q177 _ _ q24 (@Tropic.Op.subRow q6 _ _)))
   have q181 := Tropic.spot_intro q6 q21 0 (Tropic.Op.sub q6 q7 (Input.l z)) 15 rfl rfl
   have q182 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 (Input.l z))) (Tropic.Op.leSub q6 q7 (Input.l z)) (@Regime.discount _ qi1)
   have q183 := Tropic.Lin.plus _ _ _ _ _ q180 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q181 q182)
   have q184 := Tropic.spot_intro q6 q21 6 (Tropic.Op.sub q6 (Input.l z) (Input.L z)) 15 rfl rfl
   have q185 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Input.l z) (Input.L z))) (Tropic.Op.leSub q6 (Input.l z) (Input.L z)) (And.left q178)
   have q188 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 24 _ 15 rfl rfl) q7 _ (Tropic.spot_intro q6 q21 2 q7 15 rfl rfl) q12 _ (Tropic.spot_intro q6 q21 15 q12 15 rfl rfl)
     (@Tropic.Op.subRow q6 q12 q7)) _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) q18 _ (Tropic.spot_intro q6 q21 12 q18 15 rfl rfl) q12 _ (Tropic.spot_intro q6 q21 15 q12 15 rfl rfl)
     (@Tropic.Op.subRow q6 q12 q18)))
   have q191 := Tropic.spot_intro q6 q21 24 (Tropic.Op.sub q6 q12 q7) 15 rfl rfl
   have q192 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q12 q7)) (Tropic.Op.leSub q6 q12 q7) (@And.left _ _ (@Ej_trigger _))
   have q193 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 24))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q191 q192) (Tropic.Pack.spot (Nat.pow 15 16)) q102
   have q195 := fun (q187 : ¬Tropic.Promo q6 true q18 q7) => have q189 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q21 2 q7 15 rfl rfl) q187 :); have q190 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q188)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q189 :); (Tropic.Lin.finish q6 q21 true q18 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q6 q21 12 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 24)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))))
                                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 15 15)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 24))) (Tropic.Pack.spot
                                                                      (Nat.pow 15 16)))) (Tropic.Lin.plus _ _ _ _ _ q190 _ q193) 0 (@Tropic.checked q6 q21 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q18)
     (@And.left _ _ (@Q_large _))) :)
   have q196 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q195)
   have q198 := fun (q179 : ¬Tropic.Promo q6 true q7 (Input.L z)) => have q186 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q177 q179) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q184 q185) :); (Tropic.Lin.finish q6 q21 true q7 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q6 q21 2 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7)))
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q183 _ q186) 0
                                                                                            (@Tropic.checked q6 q21 _ 15 rfl rfl) q196 :)
   have q199 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q198)
   have q200 := Tropic.Step.cmp_link _ q27 _ _ q199 (Tropic.Step.cmp_z _ _ _ _ q26)
   have q201 := Tropic.Mag.weak _ _ _ _ _ _ q177 _ _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) (And.right q178) q200 (Tropic.Mag.rootMark q6 q9)
   have q207 := Tropic.Lin.ofGood _ _ _ (Input.l z) _ _ _ q184 q185
   have q217 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.radd q6 q21 _ _ q181 _ _ q24 q7 _ (Tropic.spot_intro q6 q21 2 q7 15 rfl rfl) (@Tropic.Op.subRow q6 q7 _))
   have q219 := fun (q1 : ¬(Scale.Tiny payScale q3 ∧ 0 ≤ m.δ)) => have q215 := (fun (q4 : Tropic.Promo q6 true q7 (Input.l z)) => have q28 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q4)
     (Tropic.Step.cmp_z _ _ _ _ q26) :); have q29 := (Tropic.Mag.ofInv _ _ _ _ q24 _ _ (Tropic.spot_intro q6 q21 4 q16 15 rfl rfl) rfl q28 :); have q30 := (Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q29) :); have q46 := (fun
     (q44 : Tropic.Good q6 true true q16) => Tropic.Step.promo_sign _ _ _ _ q4 (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q16 rfl _ _) q44) :); have q48 := (fun (q40 : ¬Tropic.Promo q6 true q16 (Input.d z)) =>
     have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q40) (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q35 q42) :);
     (Tropic.Lin.finish q6 q21 true q16 true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q6 q21 4 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
     (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 3))))
     (Tropic.Lin.plus _ _ _ _ _ q41 _ q43) 0 (@Tropic.checked q6 q21 _ 15 rfl rfl) q46 :) :); have q49 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q48) :); have q51 := (fun (q33 : ¬Tropic.Cmp q6 q27 (Input.d z) q16) =>
     have q34 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q21 4 q16 15 rfl rfl) q33 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q34 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 3))) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q21 _ _ _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 3 _ 15 rfl rfl) q16 _ (Tropic.spot_intro q6 q21 4 q16 15 rfl rfl) _ _ q32
     (@Tropic.Op.subRow q6 _ q16))) _ q38 :); (Tropic.Lin.finish q6 q21 true (Input.d z) true (Tropic.Pack.spot (Nat.pow 15 5)) q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
     (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) q39 0
     (@Tropic.checked q6 q21 _ 15 rfl rfl) q49 :) :); have q52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48) :); have q55 := (fun (q53 : Tropic.Good q6 false false q16) => Tropic.Step.cmp_link _ q27 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q4) (Tropic.Step.cmp_z _ _ _ _ q26) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q16 rfl _ _) q53) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q6 q21 4 q16 15 rfl rfl)
     (Classical.byContradiction q51) (Tropic.Step.cmp_link _ q27 _ _ q52 q55) (Tropic.Mag.twoMark q6 q9) :); have q57 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q21 2 q7 15 rfl rfl) _ _ q24 (Tropic.Step.promo_cmp _ _ _ _ q4)
     (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q6 q9) :); have q58 := (Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q56 _ q57) :); have q59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q23 _ q30) _ q58 :);
     have q61 := (fun (q8 : ¬Tropic.Cmp q6 q9 (Input.d z) q10) => have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 8 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 15 rfl rfl) q8 q15 _ q59
     (@Tropic.checked q6 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Op.impApp _ _ (@Scale.res_approx z.G (Input.d z)) (Classical.byContradiction q61) :); have q63 := (@Iff.mp _ (¬Tropic.Cmp q6 q9 q10 q20)
     (@Iff.refl _) q62 :); have q165 := (fun (q69 : Tropic.Promo q6 true (Input.d z) q3) => have q80 := (fun (q78 : ¬Tropic.Good q6 true false q3) => Tropic.Step.promo_sign _ _ _ _ q69 (Tropic.Step.sign_cover _ _ q78) :);
     have q81 := (@Iff.mpr _ (Tropic.Good q6 true false q3) (@RTrop.le z.G 0 m.δ) (Classical.byContradiction q80) :); have q83 := (fun (q77 : ¬Tropic.Cmp q6 (Scale.v payScale) q10 q3) => have q82 := (@And.intro (Scale.Tiny payScale q3) _
     (@Iff.mpr _ _ (@Iff.refl _) q77) q81 :); (q1 q82 :) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 11 q3 15 rfl rfl) (Classical.byContradiction q83) q15 q131 :);
     have q133 := (Tropic.Mag.plus _ _ _ _ q132 _ (@Tropic.Mag.ofUnit q6 q21 q13 _ (Tropic.Mag.negUnit _ _ _ q29)) :); have q134 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.promo_cmp _ _ _ _ q69)
     (Tropic.Step.cmp_link _ q27 _ _ q52 q55) :); have q139 := (fun (q75 : Tropic.Promo q6 true q3 (Input.d z)) => have q135 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q21 11 q3 15 rfl rfl) _ _ q32
     (Tropic.Step.promo_cmp _ _ _ _ q75) q134 (Tropic.Mag.twoMark q6 q13) :); have q136 := (Tropic.Mag.plus _ _ _ _ q135 _ (@Tropic.Mag.plus q6 q21 q13 _ (@Tropic.Mag.weak q6 q21 q13 q27 _ _ q32 q16 _
     (Tropic.spot_intro q6 q21 4 q16 15 rfl rfl) (Classical.byContradiction q51) (Tropic.Step.cmp_link _ q27 _ _ q52 q55) (Tropic.Mag.twoMark q6 q13)) _ (@Tropic.Mag.weak q6 q21 q13 q27 q7 _
     (Tropic.spot_intro q6 q21 2 q7 15 rfl rfl) _ _ q24 (Tropic.Step.promo_cmp _ _ _ _ q4) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q6 q13))) :); have q137 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q76 _ q133) _ q136 :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 2 q7 15 rfl rfl) q26 q15 _ q137
     (@Tropic.checked q6 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q138 :) :); have q143 := (fun (q70 : ¬Tropic.Promo q6 false q3 q20) => have q140 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q21 21 q20 15 rfl rfl) q70 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q139) (Tropic.Pack.spot (Nat.pow 15 21)) q140 :);
     (Tropic.Lin.finish q6 q21 true q3 true (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.spot_intro q6 q21 11 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 19)) (Tropic.Pack.spot (Nat.pow 15 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 21)) (Tropic.Pack.spot (Nat.pow 15 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 21))))
     (Tropic.Lin.plus _ _ _ _ _ q74 _ q141) 0 (@Tropic.checked q6 q21 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q69) :) :); have q144 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q143) :);
     have q149 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 11 q3 15 rfl rfl) (Classical.byContradiction q83) q15 q148 :); have q150 := (Tropic.Mag.plus _ _ _ _ q149 _
     (@Tropic.Mag.weak q6 q21 _ q27 q3 _ (Tropic.spot_intro q6 q21 11 q3 15 rfl rfl) q20 _ (Tropic.spot_intro q6 q21 21 q20 15 rfl rfl) q144 q134 (@Tropic.Mag.twoMark q6 _)) :); have q151 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q21 21 q20 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 8 q10 15 rfl rfl) q63 (Tropic.Step.cmp_link _ q27 _ _ q144 q134) _ q150 (@Tropic.checked q6 q21 _ 15 rfl rfl) :); have q164 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q151 q158) q163 :); (Tropic.Mag.finish _ _ q164 :) :); have q166 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q21 11 q3 15 rfl rfl) q165 :); have q167 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true (Input.d z) _ q68) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) q166 :); have q173 := (fun (q64 : ¬Tropic.Promo q6 true (Input.d z) q20) => have q170 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q21 21 q20 15 rfl rfl) q64 :); have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 19)) q169 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 21))) q170 :); (Tropic.Lin.finish q6 q21 true
     (Input.d z) true (Tropic.Pack.spot (Nat.pow 15 5)) q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.Pack.spot (Nat.pow 15 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 21)) (Tropic.Pack.spot (Nat.pow 15 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 21))))) (Tropic.Lin.plus _ _ _ _ _ q167 _ q171) 0
     (@Tropic.checked q6 q21 _ 15 rfl rfl) q49 :) :); have q174 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q173) :); have q175 := (Tropic.Step.cmp_link _ q27 _ _ q174 (Tropic.Step.cmp_link _ q27 _ _ q52 q55) :);
     have q202 := (Tropic.Mag.ofUnit _ _ q9 _ q29 :); have q203 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q176 2) _ (Tropic.Mag.plus _ _ _ _ q201 _ q202) :); have q204 := (Tropic.Mag.weak _ _ _ q27 _ _
     (Tropic.spot_intro q6 q21 4 q16 15 rfl rfl) _ _ q32 q52 q55 (Tropic.Mag.twoMark q6 q9) :); have q205 := (Tropic.Mag.weak _ _ _ q27 _ _ q32 _ _ (Tropic.spot_intro q6 q21 21 q20 15 rfl rfl) q174 (Tropic.Step.cmp_link _ q27 _ _ q52 q55)
     (Tropic.Mag.twoMark q6 q9) :); have q211 := (fun (q206 : ¬Tropic.Cmp q6 q27 (Input.l z) (Input.L z)) => have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q177 q206) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q207 :); have q209 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q21 _ _ _
     (@Tropic.Lin.radd q6 q21 _ _ q184 _ _ q177 _ _ q24 (@Tropic.Op.subRow q6 _ _))) _ q208 :); (Tropic.Lin.finish q6 q21 true (Input.l z) true (Tropic.Pack.spot (Nat.pow 15 1)) q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 6))))) q209 0 (@Tropic.checked q6 q21 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q4) :) :); have q212 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q177 (Classical.byContradiction q211) q28 (Tropic.Mag.twoMark q6 q9) :);
     have q213 := (Tropic.Mag.plus _ _ _ _ q204 _ (Tropic.Mag.plus _ _ _ _ q205 _ q212) :); have q214 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 21 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 8 _ 15 rfl rfl) q63 q175 _
     (Tropic.Mag.plus _ _ _ _ q203 _ q213) (@Tropic.checked q6 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q214 :) :); have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q215) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q181 q182) :);
     (Tropic.Lin.finish q6 q21 true q7 true (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro _ _ 2 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q217 _ q216) 0
        (@Tropic.checked q6 q21 _ 15 rfl rfl) q196 :)
   exact Classical.byContradiction q219)


/-- Positions of a menu. -/
abbrev Page := HFin (EjN 19)

instance : Nonempty Page := by
  have : 0 < EjN 19 := by exact_mod_cast (show (0 : ℝˢ) < EjN 19 by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                     let q4 := Q 510000000
                                                                     have q5 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) (Tropic.fork q3 1
                                                                                                          (fun h => Ej 19) fun h => hnatCast (EjN 19))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 19)) fun h =>
                                                                       Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 3 (Tropic.Op.sub q3 (Ej 0) (Ej 19)) 15 rfl rfl
                                                                     have q6 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) (Tropic.fork q3 1
                                                                                                          (fun h => Ej 19) fun h => hnatCast (EjN 19))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 19)) fun h =>
                                                                       Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 1 (Ej 19) 15 rfl rfl
                                                                     have q7 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) (Tropic.fork q3 1
                                                                                                          (fun h => Ej 19) fun h => hnatCast (EjN 19))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 19)) fun h =>
                                                                       Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 4 (Ej 0) 15 rfl rfl
                                                                     have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (Ej 0) (Ej 19))
                                                                     have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) q4 _ (@Tropic.spot_intro q3 _ 6 q4 15 rfl rfl) _ _ q7
                                                                       (@Tropic.Op.subRow q3 _ q4))
                                                                     have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 0 _ 15 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro q3 _ 2 _ 15 rfl rfl)
                                                                       (@Tropic.Op.subRow q3 _ _))
                                                                     have q11 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                                     have q14 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) (Tropic.fork q3 1
                                                                                                           (fun h => Ej 19) fun h => hnatCast (EjN 19))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 19)) fun h =>
                                                                       Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 2 (hnatCast (EjN 19)) 15 rfl rfl
                                                                     have q17 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) (Tropic.fork q3 1
                                                                                                           (fun h => Ej 19) fun h => hnatCast (EjN 19))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 19)) fun h =>
                                                                       Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 0 (Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) 15 rfl rfl
                                                                     have q18 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19))) (Tropic.Op.eqSub q3 (hnatCast (EjN 19)) (Ej 19)) (EjN_cast 19)
                                                                     have q19 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q17 (Tropic.Step.of_zero _ _ false q18)
                                                                     have q20 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Ej 0) (Ej 19))) (Tropic.Op.leSub q3 (Ej 0) (Ej 19)) (@And.left _ _ (@Ej_trigger _))
                                                                     have q21 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 (Ej 0) q4)) (Tropic.Op.eqSub q3 (Ej 0) q4) (And.left (And.right (Ej_trigger 0)))
                                                                     have q22 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) (Tropic.fork q3 1
                                                                                                           (fun h => Ej 19) fun h => hnatCast (EjN 19))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 19)) fun h =>
                                                                       Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 5 (Tropic.Op.sub q3 (Ej 0) q4) 15 rfl rfl
                                                                     have q23 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q22 (Tropic.Step.of_zero _ _ false q21)
                                                                     have q24 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q20) (Tropic.Pack.spot (Nat.pow 15 5)) q23
                                                                     have q25 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q19 _ q24
                                                                     have q27 := fun (q1 : @Not (@LT.lt (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast (EjN 19)))) => have q13 := (fun (q12 : ¬Tropic.Good q3 true true (hnatCast (EjN 19))) => q1
                                                                       (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q12) :); have q15 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 (Classical.byContradiction q13) :);
                                                                       have q16 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q15 :);
                                                                       (Tropic.Lin.finish q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) (Tropic.fork q3 1 (fun h => Ej 19)
                                                                                                  fun h => hnatCast (EjN 19))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 19)) fun h => Ej 0) (Tropic.fork q3 5
                                                                          (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) true q4 true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl) (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                                                                          (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                                                                          (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.spot (Nat.pow 15 5)))))
                                                                          (Tropic.Lin.plus _ _ _ _ _ q16 _ q25) 0 (@Tropic.checked q3 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q4) (@And.left _ _ (@Q_large _))) :)
                                                                     exact Classical.byContradiction q27))
  unfold Page
  (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → Nonempty (Fin capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q13 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 (EjN 19) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 19) _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q12 := (fun (q7 : Reidx q1)
        (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q9 := (Transfer.tr_nonempty (HFin (EjN 19)) _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q2 q3 q7))) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _ (q8 q10)) :); (Transfer.doneBase q7.stage _ q11 :) :); (Transfer.dischargeProof _ _ _ this _ q6 q12 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
      exact Transfer.doneClose _ _ q15); clear this; intro capture this)
  exact ⟨⟨0,this⟩⟩

instance : z.G.Small Page := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 _ _
                                                   let q2 : (Hy ℝ) := hnatCast (EjN 19)
                                                   have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 50 rfl)
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Tropic.Step.one q5
                                                   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 19) (Ej 50) q6) (@Iff.refl _) q3
                                                   have q8 := Tropic.Step.cmp_link q5 (Scale.v z.G) (Ej 50) q6 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                   have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 19)))
                                                                                        (Tropic.fork q5 3 (fun h => Ej 19) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 19))) }) 0 q6 9 rfl rfl
                                                   have q10 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v z.G) (Ej 19)) _ (Tropic.Mag.ofOne _ _ _ q9)
                                                   have q11 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 19)))
                                                                                         (Tropic.fork q5 3 (fun h => Ej 19) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 19))) }) 2 (Tropic.Step.cost q5
                                                     (Ej 19)) 9 rfl rfl
                                                   have q12 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v z.G) (Ej 19))
                                                   have q13 := Tropic.Mag.marked _ _ _ _ _ q11 (Tropic.Mag.rightMark _ _ _ _ q12)
                                                   have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 19 rfl)
                                                   have q15 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 19) q6) (@Iff.refl _) q14
                                                   let q16 := Tropic.Step.two q5
                                                   have q17 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 19)))
                                                                                         (Tropic.fork q5 3 (fun h => Ej 19) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 19))) }) 3 (Ej 19) 9 rfl rfl
                                                   have q18 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v z.G) (Ej 19))
                                                   have q19 := Tropic.Mag.weak _ _ _ q16 _ _ q17 _ _ q11 (Tropic.Step.cost_lb q5 (Ej 19)) (Tropic.Step.cmp_z _ _ _ _ q15) q18
                                                   have q21 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 19)))
                                                                                         (Tropic.fork q5 3 (fun h => Ej 19) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 19))) }) 5 (Tropic.Op.sub q5 q2
                                                     (Ej 19)) 9 rfl rfl
                                                   have q22 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@EjN_cast _))
                                                   have q33 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 19)))
                                                                                         (Tropic.fork q5 3 (fun h => Ej 19) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 19))) }) 1 q2 9 rfl rfl
                                                   have q34 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 19))) (Tropic.fork q5 3
                                                     (fun h => Ej 19) (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 19))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                   have q37 := fun (q1 : ¬Scale.Mod z.G q2) => have q27 := (fun (q25 : Tropic.Good q5 true true q2) => have q26 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 19)) q25 :);
                                                     (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1 q26 :) :); have q29 := (fun (q20 : ¬Tropic.Promo q5 true q2 (Ej 19)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 9 3))) (@Tropic.Lin.ofNotPromo q5 _ q2 _ _ _ q17 q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q21 q22) :);
                                                     have q24 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) _ _ q17 q2 _
                                                     (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q23 :); (Tropic.Lin.finish q5
                                                     ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 (Ej 19))) (Tropic.fork q5 3 (fun h => Ej 19)
                                                     (Tropic.fork q5 4 (fun h => Ej 50) fun h => Tropic.Op.sub q5 q2 (Ej 19))) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q24 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q27 :) :);
                                                     have q30 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29) :); have q31 := (Tropic.Mag.weak _ _ _ q16 _ _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q17 q30
                                                     (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) q18 :); have q32 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q10 _ q13) _ (Tropic.Mag.plus _ _ _ _ q19 _ q31) :);
                                                     have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q33 q1 q8 _ q32 q34 :); have q36 := (Tropic.Mag.joinOut _ _ _ _ q35 (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q9 _ _
                                                     (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q7 q8 _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q6 _ q9 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                     (@Tropic.Mag.leftMark q5 _ _ _ q12)) (@Tropic.checked q5 _ _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q36 :)
                                                   exact Classical.byContradiction q37))

omit [Regime z] in
theorem page_tier : z.G.res (hcard Page) = tier z 19 := by
  rw [Page,hcard_hFin]
  rfl
